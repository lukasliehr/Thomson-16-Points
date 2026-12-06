"""Prepared-coordinate screen of all ten N16 cap76 pair localizers.

The final combined cut80/cross D15 functional is hash-bound.  The compact
adapter row transform is independently reconstructed with one BLAS thread and
saved.  All ten cap76 localized faces are screened, and each negative square
is normalized by its reconstructed native constraint-plus-cost column norm.
Existing same-name, same-ambient-basis directions are reevaluated at cap76.
This is candidate triage only: no append or native solve is performed.
"""
import argparse
import copy
from fractions import Fraction as Q
import gc
import hashlib
import itertools
import json
import os
from pathlib import Path
import pickle
import resource
import signal
import sys
import time
from types import SimpleNamespace

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import mpmath as mp
import numpy as np
import scipy
import scipy.linalg as la

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT/"numerics"), str(ROOT/"cases/N16/experiments")]
import cand_common as CC
import native_result_io as IO
import pipeline2 as P2
import tetra_model as model
import tp_core as TP

BASE = ROOT/"cases/N16/work/research-20260920"
INPUT = BASE/"combined-cut80-cross-D15.pkl"
INPUT_SHA = "5a75e8bed13a919b53a8a151fe6e3a7bf535e80fe26366a42f3921212e95dbdc"
RESULT = BASE/"combined-cut80-cross-D15-sdpa.pkl"
RESULT_SHA = "a002116d366155b0dca58c65a2c33b96ed79d5c38b8ada4a505797ddb8ee12ee"
FUNCTIONAL = Path(str(RESULT)+".functional.json")
FUNCTIONAL_SHA = "95e0c60e4ba9d84e2e080b433e281583e11c828d9cc93d5da8b0192ed898bcad"
CAP_REPORT = ROOT/"cases/N16/proofs/pair_stability_localization.report.json"
CAP_REPORT_SHA = "53c44bf9f1976299c5f02fe7ea96c6dc4070774d6c3775a7083f029fb988e5f9"
ADAPTER = ROOT/"numerics/resolve_stationary_compact.py"
ADAPTER_SHA = "ca42980b9a196932135647cfbdf4ae318ba5ad8adc3e3676ed8ef870717ef665"
CAP = Q(19, 25)


def file_hash(path):
    return IO.file_sha256(path)


def array_hash(value):
    array = np.ascontiguousarray(value)
    digest = hashlib.sha256(repr((array.shape, array.dtype.str)).encode())
    digest.update(memoryview(array).cast("B"))
    return digest.hexdigest()


def definitions():
    gaps = [TP.padd(TP.pscale(TP.ONE, CAP), variable, -1)
            for variable in (TP.U, TP.V, TP.T)]
    weights = {
        "cutoff": (gaps[0], 1, "Z2"),
        "cutoff-det": (TP.pmul(gaps[0], TP.DET), 4, "Z2"),
        "cutoff-product": (TP.pmul(TP.pmul(gaps[0], gaps[1]), gaps[2]), 3, "S3"),
        "cutoff-sum": (TP.padd(TP.padd(gaps[0], gaps[1]), gaps[2]), 1, "S3"),
    }
    records = []
    for kind, (weight, degree, group) in weights.items():
        families = ("triv", "sign", "std") if group == "S3" else ("even", "odd")
        for family in families:
            records.append(dict(name=f"W[{kind}|{family}]", kind=kind, weight=weight,
                                weight_degree=degree, group=group, family=family))
    return weights, records


def raw_column(block, vector, rows):
    result = np.zeros(len(rows))
    for (i, j), entry in block.entries.items():
        factor = vector[i]*vector[j]*(1.0 if i == j else 2.0)
        for row, coefficient in entry.items():
            result[row] += factor*float(coefficient)
    return result


def prepared_record(column, functional, T, margin):
    response = float(functional@column)
    prepared = T@column
    constraint_norm = float(la.norm(prepared[:-1]))
    full_norm = float(la.norm(prepared))
    raw_norm = float(la.norm(column))
    assert raw_norm > 0 and constraint_norm > 0 and full_norm > 0
    return dict(response=response, raw_column_norm=raw_norm,
        prepared_constraint_column_norm=constraint_norm,
        prepared_full_column_norm=full_norm,
        response_per_prepared_constraint_norm=response/constraint_norm,
        response_per_prepared_full_norm=response/full_norm,
        absolute_prepared_full_response_over_margin=abs(response/full_norm)/abs(margin))


def main():
    assert __debug__ and sys.platform == "linux" and ROOT.name == "General_N_20260920"
    resource.setrlimit(resource.RLIMIT_AS, (5*1024**3, 5*1024**3))
    signal.signal(signal.SIGALRM,
                  lambda *_: (_ for _ in ()).throw(TimeoutError("235 second screen bound")))
    signal.alarm(235)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    args = parser.parse_args()
    output = Path(args.output).resolve()
    cache_output = Path(str(output)+".transform.npz")
    assert not output.exists() and not cache_output.exists()
    started = time.monotonic()
    available = int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                         if line.startswith("MemAvailable:")))*1024
    assert available >= 10*1024**3, available
    expected = {INPUT:INPUT_SHA, RESULT:RESULT_SHA, FUNCTIONAL:FUNCTIONAL_SHA,
                CAP_REPORT:CAP_REPORT_SHA, ADAPTER:ADAPTER_SHA}
    assert all(file_hash(path) == digest for path, digest in expected.items())
    cap = json.loads(CAP_REPORT.read_text())
    assert cap["pair_stability_localization_checks_passed"]
    assert Q(cap["strict_pair_dot_upper_bound"]) == CAP
    assert cap["all_sublevel_configurations_claim"] is False
    assert cap["global_optimality_proved"] is False
    assert "Stable stationary" in cap["scope"]

    data = pickle.load(INPUT.open("rb"))
    thin = pickle.load(RESULT.open("rb"))
    assert thin["format"] == IO.FORMAT and thin["input"]["sha256"] == INPUT_SHA
    saved = thin["result"]
    native = saved["sdpa_result"]
    assert native["input_sha256"] == INPUT_SHA and native["adapter_sha256"] == ADAPTER_SHA
    assert native["row_preconditioning_performed_upstream"] is False
    assert (data["report"]["N"], data["report"]["D"], data["report"]["rank"], len(data["b"])) == (16, 15, 1038, 1041)
    assert len(data["mats"]) == len(data["report"]["blocks"]) == 36
    assert "preconditioned_rows" not in data
    mats = data["mats"]
    metadata = data["report"]["blocks"]
    assert sum(len(item[3]) for item in mats) == 79657

    # Verbatim compact-adapter reconstruction.  The historical transform was
    # not serialized; saved-functional agreement below quantifies mismatch.
    whole = np.hstack([item[0] for item in mats])
    rs = np.maximum(la.norm(whole, axis=1), 1e-100)
    U, singular, V = la.svd(whole/rs[:, None], full_matrices=False)
    rank = data["report"]["rank"]
    R = (U[:, :rank]/singular[:rank]).T
    del whole, U, V
    gc.collect()
    margin_weights = np.asarray([record.get("margin_weight", 1.) for record in metadata])
    diagonal = sum(weight*Ab[:, iu[0] == iu[1]].sum(axis=1)
                   for weight, (Ab, nf, iu, fac, Z) in zip(margin_weights, mats))
    tr = R@(diagonal/rs)
    br = R@(data["b"]/rs)
    tr2 = float(tr@tr)
    Qmat = la.qr(tr[:, None], mode="full")[0][:, 1:]
    transform = (Qmat.T@R)/rs[None, :]
    cost_transform = (tr@R)/(tr2*rs)
    T = np.vstack([transform, cost_transform])
    assert T.shape == (1038, 1041) and np.all(np.isfinite(T))
    reconstructed_functional = (R.T@(tr/tr2-Qmat@saved["sdpa_y"]))/rs
    functional = np.asarray(saved["dual_functional"], dtype=float)
    residual = -data["b"].copy()
    offset = 0
    for Ab, nf, iu, fac, Z in mats:
        residual += Ab@saved["sdpa_w"][offset:offset+len(fac)]
        offset += len(fac)
    retained_residual = float(np.max(abs(R@(residual/rs))))
    agreement = dict(historical_transform_was_serialized=False,
        transform_reconstructed_from_hash_bound_input_with_one_BLAS_thread=True,
        trace_constant_reconstructed=float(tr@br/tr2),
        trace_constant_reported=native["trace_elimination_constant"],
        trace_constant_absolute_difference=abs(float(tr@br/tr2)-native["trace_elimination_constant"]),
        retained_residual_reconstructed=retained_residual,
        retained_residual_reported=native["original_residual"],
        retained_residual_absolute_difference=abs(retained_residual-native["original_residual"]),
        saved_functional_reconstruction_relative_L2=float(
            la.norm(reconstructed_functional-functional)/la.norm(functional)),
        saved_functional_reconstruction_Linf=float(np.max(abs(reconstructed_functional-functional))),
        same_formula_not_historical_bit_identity_claim=True)
    np.savez(cache_output, T=T, R=R, rs=rs, singular=singular,
             input_sha256=INPUT_SHA, result_sha256=RESULT_SHA,
             adapter_sha256=ADAPTER_SHA,
             convention="new one-thread reconstruction; historical transform not serialized")
    print("transform", json.dumps(agreement), flush=True)

    mp.mp.dps = 120
    root_path = ROOT/"cases/N16/proofs/stationary-root.json"
    root = json.loads(root_path.read_text())
    values = model.node_values(mp.sqrt, mp.mpf(root["u"]), mp.mpf(root["v"]))
    table = model.label_table()
    triangles = sorted({(table[i][j], table[i][k], table[j][k])
                        for i, j, k in itertools.permutations(range(16), 3)})
    mod = SimpleNamespace(N=16, LABELS=model.LABELS, MINUS_ONE=None,
                          label_table=lambda: table)
    weights, definitions_data = definitions()
    TP.WEIGHTS.update(weights)
    problem = TP.Problem(16, 15, weights=list(weights), kmax=0)
    block_lookup = {block.name:block for block in problem.blocks if block.kind == "sos"}
    rows = problem.rows
    assert len(rows) == len(functional) == 1041
    records = []
    for definition in definitions_data:
        block = block_lookup[definition["name"]]
        columns, retained_labels, omitted_labels, candidate_weights = [], [], [], []
        for labels in triangles:
            point = [values[label] for label in labels]
            weight = CC.poly_eval(definition["weight"], *point, P2.CTX)
            if abs(weight) < mp.mpf("1e-70"):
                omitted_labels.append(labels)
                continue
            assert weight > 0
            retained_labels.append(labels)
            candidate_weights.append(weight)
            columns.append([CC.poly_eval(poly, *point, P2.CTX) for poly in block.basis])
        generator = np.asarray(columns, dtype=float).T
        qr, triangular, pivots = la.qr(generator, mode="full", pivoting=True,
                                        check_finite=False)
        diagonal_qr = abs(np.diag(triangular))
        generator_rank = int(np.sum(diagonal_qr >
            max(diagonal_qr.max(initial=0), 1e-100)*1e-11))
        kernel = qr[:, generator_rank:]
        face_order = kernel.shape[1]
        response_matrix = np.zeros((block.order, block.order))
        for (i, j), entry in block.entries.items():
            response_matrix[i, j] = response_matrix[j, i] = sum(
                float(coefficient)*functional[row] for row, coefficient in entry.items())
        metric_block = copy.copy(block)
        metric_block.weight = "1"
        sample = P2.sample_gram(mod, metric_block, nconf=120)
        face_metric = kernel.T@sample@kernel
        metric_eigenvalues, metric_vectors = la.eigh((face_metric+face_metric.T)/2,
                                                      check_finite=False)
        floor = max(metric_eigenvalues.max(initial=0), 1e-100)*1e-12
        assert metric_eigenvalues[0] > 0
        conditioned = kernel@(metric_vectors/np.sqrt(np.maximum(metric_eigenvalues, floor)))
        restricted = conditioned.T@response_matrix@conditioned
        eigenvalues, eigenvectors = la.eigh((restricted+restricted.T)/2,
                                             check_finite=False)
        negative_count = int(np.sum(eigenvalues < 0))
        ray_reports = []
        for ray_index in range(min(8, negative_count)):
            vector = conditioned@eigenvectors[:, ray_index]
            column = raw_column(block, vector, rows)
            result = prepared_record(column, functional, T, native["lambda"])
            result.update(index=ray_index, sampled_metric_eigenvalue=float(eigenvalues[ray_index]),
                candidate_generator_residual=float(np.max(abs(generator.T@vector))))
            ray_reports.append(result)

        matches = []
        retained_vectors = []
        for old_index, (old_meta, old_mat) in enumerate(zip(metadata, mats)):
            old_Z = np.asarray(old_mat[4])
            if old_meta.get("name") != block.name or old_Z.ndim != 2 or old_Z.shape[0] != block.order:
                continue
            entries = []
            for column_index in range(old_Z.shape[1]):
                vector = old_Z[:, column_index].astype(float)
                result = prepared_record(raw_column(block, vector, rows), functional, T,
                                         native["lambda"])
                result.update(column_index=column_index)
                entries.append(result)
                retained_vectors.append(vector)
            matches.append(dict(old_block_index=old_index, old_face_order=old_Z.shape[1],
                old_recorded_weight=old_meta.get("weight"),
                old_recorded_dual_eigenvalues=old_meta.get("dual_eigenvalues"),
                cap76_reevaluated_columns=entries))
        retained_overlap = None
        if retained_vectors and ray_reports:
            retained_matrix = np.column_stack(retained_vectors)
            retained_q = la.qr(retained_matrix, mode="economic")[0]
            distances = []
            for ray_index in range(min(8, negative_count)):
                vector = conditioned@eigenvectors[:, ray_index]
                distances.append(float(la.norm(vector-retained_q@(retained_q.T@vector))/la.norm(vector)))
            retained_overlap = dict(combined_retained_order=len(retained_vectors),
                                    relative_Euclidean_distances_of_screened_rays=distances)

        all_candidates = ray_reports+[item for match in matches
                                      for item in match["cap76_reevaluated_columns"]]
        best = min(all_candidates, key=lambda item:item["response_per_prepared_full_norm"]) \
               if all_candidates else None
        record = dict(name=block.name, weight=definition["kind"], family=definition["family"],
            group=definition["group"], basis_order=block.order,
            retained_candidate_generator_count=len(retained_labels),
            numerical_zero_omission_count=len(omitted_labels),
            numerical_zero_omissions=omitted_labels,
            minimum_positive_candidate_weight=float(min(candidate_weights)),
            numerical_generator_rank=generator_rank, full_face_order=face_order,
            candidate_kernel_residual=float(np.max(abs(generator.T@kernel))),
            negative_response_eigenvalue_count=negative_count,
            first_six_sample_metric_response_eigenvalues=eigenvalues[:6].tolist(),
            screened_negative_squares=ray_reports,
            same_name_same_ambient_retained_blocks=matches,
            retained_subspace_overlap=retained_overlap,
            best_prepared_normalized_candidate=best)
        records.append(record)
        print("family", json.dumps(dict(name=block.name, face=face_order,
              negative=negative_count, best=None if best is None else
              best["response_per_prepared_full_norm"], matches=len(matches))), flush=True)

    useful = []
    for record in records:
        best = record["best_prepared_normalized_candidate"]
        if best is not None and best["response_per_prepared_full_norm"] < 0:
            useful.append(dict(name=record["name"],
                response_per_prepared_full_norm=best["response_per_prepared_full_norm"],
                absolute_normalized_response_over_margin=best["absolute_prepared_full_response_over_margin"],
                has_same_name_same_ambient_retained_block=bool(record["same_name_same_ambient_retained_blocks"])))
    useful.sort(key=lambda item:item["response_per_prepared_full_norm"])

    source_paths = [Path(__file__), INPUT, RESULT, FUNCTIONAL, CAP_REPORT, ADAPTER,
                    root_path, Path(CC.__file__), Path(P2.__file__), Path(model.__file__),
                    Path(TP.__file__), Path(IO.__file__),
                    ROOT/"cases/N16/experiments/probe_pair_domain.py",
                    ROOT/"cases/N16/experiments/probe_localizers.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain_d15_cut80.py",
                    ROOT/"cases/N16/experiments/merge_d15_cut80_cross.py"]
    sources = {str(path):file_hash(path) for path in source_paths}
    assert all(file_hash(path) == digest for path, digest in sources.items())
    report = dict(format="Thomson-N16-cap76-full-pair-localizer-prepared-screen-v1",
        N=16, D=15, cap=str(CAP), scope=cap["scope"],
        all_sublevel_configurations_claim=False,
        source_input=str(INPUT), source_input_sha256=INPUT_SHA,
        source_result=str(RESULT), source_result_sha256=RESULT_SHA,
        source_functional=str(FUNCTIONAL), source_functional_sha256=FUNCTIONAL_SHA,
        source_margin=native["lambda"], canonical_cap_report=str(CAP_REPORT),
        canonical_cap_report_sha256=CAP_REPORT_SHA,
        all_ten_pair_localizer_families_screened=True,
        response_normalization="saved-functional response divided by one-thread reconstructed native constraint-plus-cost column L2 norm",
        transform_provenance=agreement, transform_array_sha256=array_hash(T),
        transform_cache=str(cache_output), transform_cache_sha256=file_hash(cache_output),
        transform_shape=list(T.shape), one_BLAS_thread=True,
        smallest_retained_singular=float(singular[rank-1]),
        discarded_singular_values=singular[rank:].tolist(), records=records,
        useful_families=useful,
        prepared_normalization_used_for_margin_comparison=True,
        raw_coefficient_or_basis_norm_not_used_for_margin_comparison=True,
        numerical_zero_omissions_not_exact_support_claim=True,
        no_append=True, no_native_solve=True, numerical_candidate_triage_only=True,
        rigorous_feasibility_proved=False, rigorous_infeasibility_proved=False,
        global_optimality_proved=False, initial_MemAvailable_bytes=available,
        memory_limit_bytes=5*1024**3, elapsed_seconds=time.monotonic()-started,
        peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        source_sha256=sources)
    output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(dict(output=str(output), useful_families=useful,
          elapsed_seconds=report["elapsed_seconds"], peak_rss_kib=report["peak_rss_kib"]),
          indent=2), flush=True)
    signal.alarm(0)


if __name__ == "__main__":
    main()
