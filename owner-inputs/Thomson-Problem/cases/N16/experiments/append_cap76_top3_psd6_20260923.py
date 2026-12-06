"""Append three exact-root cap-19/25 order-six PSD blocks to raw N16 D15.

All 36 baseline blocks, their packing maps, target and margin trace are kept
literally.  The 63 new square/cross columns are reconstructed from the
reviewed dyad160 recipes, projected over the verified two-parameter root box,
and rounded only for raw binary64 storage.  A new one-thread augmented adapter
transform is frozen and used to bound raw, transformed, and native-upper-entry
rounding errors.  No native solver is launched.
"""
import argparse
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
import subprocess
import sys
import time

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import flint
from flint import arb, arb_mat
import numpy as np
import scipy.linalg as la

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT/"numerics"), str(ROOT/"cases/N16/experiments")]
import gate_cap76_top3_exact_root_20260923 as G
import native_result_io as IO
import tp_core as TP

GATE = ROOT/"docs/research/n16_cap76_top3_exact_root_gate_20260923.report.json"
GATE_SHA = "4b58a06ab5e01044fb34b9735ef462e75956d1aadb78e84000b3755ae8c9e863"
GATE_SOURCE_SHA = "b2643c7d1a35c5e07f808ab035d251c3e1c561834fc2b9aaa8f5d4d9cdd9ded7"


def digest_array(value):
    array = np.ascontiguousarray(value)
    result = hashlib.sha256(repr((array.shape, array.dtype.str)).encode())
    result.update(memoryview(array).cast("B"))
    return result.hexdigest()


def old_snapshot(data, count):
    payload = []
    for A, order, iu, fac, Z in data["mats"][:count]:
        payload.append(dict(A=digest_array(A), order=int(order),
                            iu=[digest_array(iu[0]), digest_array(iu[1])],
                            fac=digest_array(fac), Z=digest_array(Z)))
    encoded = json.dumps(dict(target=digest_array(data["b"]), maps=payload,
                              blocks=data["report"]["blocks"][:count]),
                         sort_keys=True, separators=(",", ":"), default=str).encode()
    return hashlib.sha256(encoded).hexdigest()


def native_trace(data):
    result = np.zeros(len(data["b"]))
    for meta, (A, order, iu, fac, Z) in zip(data["report"]["blocks"], data["mats"]):
        weight = float(meta.get("margin_weight", 1.0))
        if weight:
            result += weight*A[:, iu[0] == iu[1]].sum(axis=1)
    return result


def column(matrix, slot):
    return arb_mat(matrix.nrows(), 1, [matrix[i, slot] for i in range(matrix.nrows())])


def stats(vector):
    values = [vector[i, 0] for i in range(vector.nrows())]
    l2 = G.anorm(values)
    linf = max((abs(value).upper() for value in values), default=0)
    return dict(L2_interval=str(l2), L2_upper=float(l2.upper()), Linf_upper=float(linf))


def bound(value):
    return dict(interval=str(value), upper=float(value.upper()))


def matrix_from_columns(columns):
    return arb_mat(len(columns[0]), len(columns),
                   [columns[j][i] for i in range(len(columns[0])) for j in range(len(columns))])


def main():
    assert __debug__ and sys.platform == "linux" and ROOT.name == "General_N_20260920"
    resource.setrlimit(resource.RLIMIT_AS, (6*1024**3, 6*1024**3))
    signal.signal(signal.SIGALRM,
                  lambda *_: (_ for _ in ()).throw(TimeoutError("295 second append preparation bound")))
    signal.alarm(295)
    flint.ctx.prec = 768
    flint.ctx.threads = 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    args = parser.parse_args()
    output = Path(args.output).resolve()
    report_path = Path(str(output)+".report.json")
    root_report_path = Path(str(output)+".root.report.json")
    cache_path = Path(str(output)+".augmented-transform.npz")
    summary_path = Path(str(output)+".summary.json")
    assert not any(path.exists() for path in (output, report_path, root_report_path,
                                               cache_path, summary_path))
    output.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    available = int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                         if line.startswith("MemAvailable:")))*1024
    assert available >= 10*1024**3
    assert IO.file_sha256(GATE) == GATE_SHA
    assert IO.file_sha256(G.__file__) == GATE_SOURCE_SHA
    gate = json.loads(GATE.read_text())
    assert gate["all_three_six_by_six_response_matrices_negative_definite"]
    assert gate["all_63_square_cross_candidate_L0_L1_L2_identities_verified"]
    assert gate["transform_cache_sha256"] == G.TCACHE_SHA
    assert gate["canonical_cap_report_sha256"] == G.CAP_REPORT_SHA
    for path, digest in gate["source_sha256"].items():
        assert IO.file_sha256(path) == digest, path

    # Refresh the root proof report as an independent preparation prerequisite.
    subprocess.run([sys.executable, str(ROOT/"cases/N16/experiments/verify_stationary.py"),
                    str(G.ROOT_PROPOSAL), str(root_report_path), "--bits", "768"],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL, timeout=90)
    fresh_root = json.loads(root_report_path.read_text())
    assert fresh_root["parameter_root_unique_in_box"]
    assert fresh_root["exact_stationarity_verified"] and fresh_root["local_hessian_positive"]

    source = pickle.load(G.INPUT.open("rb"))
    old_count = 36
    assert len(source["mats"]) == len(source["report"]["blocks"]) == old_count
    assert len(source["b"]) == 1041 and source["report"]["rank"] == 1038
    assert "preconditioned_rows" not in source
    snapshot = old_snapshot(source, old_count)
    trace = native_trace(source).copy()
    target = np.asarray(source["b"]).copy()
    thin = pickle.load(G.RESULT.open("rb"))
    assert thin["input"]["sha256"] == G.INPUT_SHA
    functional = [G.a_float(value) for value in thin["result"]["dual_functional"]]

    root = json.loads(G.ROOT_PROPOSAL.read_text())
    center = [G.aq(Q(int(n), 2**root["center_scale"])) for n in root["center"]]
    radius = G.aq(Q(1, 2**root["radius_power"]))
    box = [value+arb(0, 1)*radius for value in center]
    nodes = G.model.node_values(lambda x: arb(x).sqrt(), *box)
    U = G.model.Jet(box[0], [arb(1), arb(0)])
    V = G.model.Jet(box[1], [arb(0), arb(1)])
    node_jets = G.model.node_values(lambda x: x.sqrt(lambda y: arb(y).sqrt()), U, V)
    table = G.model.label_table()
    mod = G.SimpleNamespace(N=16, LABELS=G.model.LABELS, MINUS_ONE=None,
                            label_table=lambda: table)
    weights = G.weights_at(G.CAP)
    TP.WEIGHTS.update(weights)
    problem = TP.Problem(16, 15, weights=list(weights), kmax=0)
    rows = problem.rows
    row_index = {exponent: i for i, exponent in enumerate(rows)}
    dependencies = G.candidate_functionals(node_jets, G.triangle_counts(table), rows)
    lookup = {block.name: block for block in problem.blocks if block.kind == "sos"}
    points = [[G.aq(Q(1, 7)), G.aq(Q(-2, 9)), G.aq(Q(1, 5))],
              [G.aq(Q(-3, 8)), G.aq(Q(2, 11)), G.aq(Q(4, 13))]]

    new_blocks = []
    for gated in gate["records"]:
        name = gated["name"]
        kind = "cutoff-det" if "cutoff-det" in name else "cutoff"
        family = "odd" if "|odd]" in name else "even"
        block = lookup[name]
        weight = weights[kind][0]
        all_labels, labels, structural = G.canonical_z2_labels(mod, family)
        assert [list(value) for value in structural] == gated["exact_structural_zero_omissions"]
        assert len(labels) == gated["exact_generator_rank"]
        if structural:
            assert all(G.odd_polynomial_zero_at_v_equals_t(poly) for poly in block.basis)
        weight_values = [G.CC.poly_eval(weight, *(nodes[label] for label in triple), G.ACTX)
                         for triple in all_labels]
        assert all(value > 0 for value in weight_values)
        generator = G.generator_matrix(block.basis, labels, nodes)
        inverse = (generator.transpose()*generator).inv()
        gram_identity = generator.transpose()*generator*inverse-arb_mat([
            [int(i == j) for j in range(len(labels))] for i in range(len(labels))])
        assert all(gram_identity[i, j].contains(0) for i in range(len(labels))
                   for j in range(len(labels)))
        seeds = []
        recipes = []
        for ray in gated["directions"]:
            denominator = 2**ray["seed_denominator_power"]
            values = [G.aq(Q(int(n), denominator)) for n in ray["seed_basis_numerators"]]
            assert len(values) == block.order
            seeds.append(values)
            recipes.append(dict(seed_denominator_power=ray["seed_denominator_power"],
                                seed_basis_numerators=ray["seed_basis_numerators"]))
        seed = arb_mat(block.order, 6,
                       [seeds[j][i] for i in range(block.order) for j in range(6)])
        Z = seed-generator*(inverse*(generator.transpose()*seed))
        residual = generator.transpose()*Z
        assert all(residual[i, j].contains(0) for i in range(residual.nrows())
                   for j in range(residual.ncols()))
        (Z.transpose()*Z).inv()
        iu = (np.array([i for j in range(6) for i in range(j+1)]),
              np.array([j for j in range(6) for i in range(j+1)]))
        fac = np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))
        physical_columns, packed_columns, controls = [], [], []
        numerical = np.empty((len(rows), 21))
        exact_response = arb_mat(6, 6)
        rounded_response = arb_mat(6, 6)
        for slot, (ii, jj) in enumerate(zip(*iu)):
            i, j = int(ii), int(jj)
            first = [Z[k, i] for k in range(block.order)]
            second = [Z[k, j] for k in range(block.order)]
            physical = G.raw_bilinear_column(block, first, second, len(rows))
            polynomial = G.polynomial_column(block.basis, first, second, weight, row_index)
            assert all((a-b).contains(0) for a, b in zip(physical, polynomial))
            packing = G.a_float(fac[slot])
            packed = [packing*value for value in physical]
            numerical[:, slot] = [float(value.mid()) for value in packed]
            leakage = [sum((ell[k]*physical[k] for k in range(len(rows))), arb(0))
                       for ell in dependencies]
            assert all(value.contains(0) for value in leakage)
            point_differences = []
            for point in points:
                encoded = G.symmetric_row_evaluation(physical, rows, point)
                direct = G.direct_symmetrized_evaluation(block.basis, first, second,
                                                          weight, point)
                assert (encoded-direct).contains(0)
                point_differences.append(str(encoded-direct))
            exact_value = sum((a*b for a, b in zip(functional, physical)), arb(0))
            rounded_value = sum((functional[k]*G.a_float(numerical[k, slot])
                                 for k in range(len(rows))), arb(0))/packing
            exact_response[i, j] = exact_response[j, i] = exact_value
            rounded_response[i, j] = rounded_response[j, i] = rounded_value
            physical_columns.append(physical)
            packed_columns.append(packed)
            controls.append(dict(slot=slot, indices=[i, j], packing_factor_exact_dyad=str(Q.from_float(float(fac[slot]))),
                                 physical_native_upper_entry_is_polynomial_product=True,
                                 candidate_L0_L1_L2_enclosures=[str(value) for value in leakage],
                                 all_candidate_dependencies_contain_zero=True,
                                 direct_point_product_differences=point_differences))
        exact_pivots = G.positive_ldlt(-exact_response)
        rounded_pivots = G.positive_ldlt(-rounded_response)
        metadata = dict(name=name+"-cap76-exact-root-psd6", kind="sos", weight=kind,
                        family=family, order=block.order, face=6, margin_weight=0.0,
                        basis_degree=(30-weights[kind][1])//2, polynomial_degree=30,
                        auxiliary_kind="cap76-isolated-root-projected-localized-SOS-block",
                        exact_root_projection_definition=dict(
                            formula="Z=(I-G*(G.T*G)^(-1)*G.T)*seed",
                            complete_canonical_generator_labels=labels,
                            exact_structural_zero_omissions=structural,
                            seed_recipes=recipes, coefficients_defined_at_unique_stationary_root=True),
                        basis_storage="binary64 midpoint; exact recovery uses root projector and dyad160 seeds",
                        source_gate=str(GATE), source_gate_sha256=GATE_SHA,
                        canonical_cap_report=str(G.CAP_REPORT), canonical_cap_report_sha256=G.CAP_REPORT_SHA)
        source["mats"].append((numerical, 6, iu, fac, G.midpoint(Z)))
        source["report"]["blocks"].append(metadata)
        new_blocks.append(dict(metadata=metadata, numerical=numerical, fac=fac, iu=iu,
                               physical=matrix_from_columns(physical_columns),
                               packed=matrix_from_columns(packed_columns), controls=controls,
                               generator_count=len(labels), exact_structural_zero_omissions=structural,
                               generator_kernel_residual_maximum=str(max(abs(residual[i, j]).upper()
                                   for i in range(residual.nrows()) for j in range(residual.ncols()))),
                               exact_response_negative_LDL_pivots=[str(x) for x in exact_pivots],
                               rounded_response_negative_LDL_pivots=[str(x) for x in rounded_pivots],
                               exact_and_rounded_response_matrices_negative_definite=True))
        print("constructed", name, time.monotonic()-started, flush=True)

    assert len(source["mats"]) == 39 and len(source["report"]["blocks"]) == 39
    assert old_snapshot(source, old_count) == snapshot
    assert np.array_equal(source["b"], target)
    assert np.array_equal(native_trace(source), trace)
    whole = np.hstack([item[0] for item in source["mats"]])
    rs = np.maximum(la.norm(whole, axis=1), 1e-100)
    U, singular, V = la.svd(whole/rs[:, None], full_matrices=False)
    rank = 1038
    assert singular[rank-1] > singular[rank]*1000
    R = (U[:, :rank]/singular[:rank]).T
    del whole, U, V
    gc.collect()
    tr = R@(trace/rs)
    br = R@(source["b"]/rs)
    tr2 = float(tr@tr)
    Qmat = la.qr(tr[:, None], mode="full")[0][:, 1:]
    transform = (Qmat.T@R)/rs[None, :]
    cost = (tr@R)/(tr2*rs)
    Tnew = np.vstack([transform, cost])
    assert Tnew.shape == (1038, 1041) and np.all(np.isfinite(Tnew))
    Tnew_arb = G.a_matrix_float(Tnew)
    block_reports = []
    for block in new_blocks:
        numerical_arb = G.a_matrix_float(block["numerical"])
        errors = numerical_arb-block["packed"]
        amplified = Tnew_arb*errors
        physical_prepared = Tnew_arb*block["physical"]
        native_upper = np.vstack([transform@block["numerical"],
                                  (cost@block["numerical"])[None, :]])/block["fac"][None, :]
        upper_error = G.a_matrix_float(native_upper)-physical_prepared
        diagonal = []
        for slot, control in enumerate(block["controls"]):
            raw_stats = stats(column(errors, slot))
            amplified_stats = stats(column(amplified, slot))
            upper_stats = stats(column(upper_error, slot))
            control.update(raw_packed_rounding_error=raw_stats,
                           augmented_transform_rounding_error=amplified_stats,
                           augmented_actual_native_upper_entry_total_error=upper_stats,
                           rounding_amplification_L2_ratio=(amplified_stats["L2_upper"]/
                               raw_stats["L2_upper"] if raw_stats["L2_upper"] else 0.0))
            i, j = control["indices"]
            packing = G.a_float(block["fac"][slot])
            packing_defect = abs(packing*packing-2) if i != j else arb(0)
            control["saved_svec_to_physical_trace_rounding_defect_per_unit_Xij"] = bound(
                packing_defect*G.anorm([physical_prepared[k, slot]
                                        for k in range(physical_prepared.nrows())]))
            if i == j:
                response = sum((functional[k]*block["physical"][k, slot]
                                for k in range(len(rows))), arb(0))
                prepared_norm = G.anorm([physical_prepared[k, slot]
                                         for k in range(physical_prepared.nrows())])
                assert response < 0 and prepared_norm > 0
                diagonal.append(dict(index=i, exact_response=str(response),
                                     augmented_prepared_column_norm=str(prepared_norm),
                                     response_per_augmented_prepared_norm=str(response/prepared_norm)))
        report_block = {key: value for key, value in block.items()
                        if key not in ("numerical", "fac", "iu", "physical", "packed")}
        report_block["diagonal_responses"] = diagonal
        block_reports.append(report_block)

    source["report"].update(dict(
        cap76_top3_psd6_block_count=3, cap76_top3_psd6_block_orders=[6, 6, 6],
        cap76_top3_psd6_new_packed_columns=63, cap76_top3_psd6_append_controls=block_reports,
        cap76_top3_psd6_parent_input=str(G.INPUT), cap76_top3_psd6_parent_sha256=G.INPUT_SHA,
        cap76_top3_psd6_original36_snapshot=snapshot,
        cap76_top3_psd6_all_original_maps_metadata_target_preserved=True,
        cap76_top3_psd6_margin_trace_preserved_literally=True,
        cap76_top3_psd6_all_new_margin_weights_zero=True,
        new_raw_rounding_augmented_transform_and_native_upper_bounds_checked=True,
        old_float_maps_exactly_recovered=False,
        rigorous_transformed_column_error_bounds_for_old_maps=False,
        augmented_transform_is_new_and_not_historical=True,
        preconditioned_rows_stored=False,
        solver_row_preparation_must_reproduce_one_thread_augmented_transform=True,
        augmented_numerical_row_rank=rank, augmented_raw_rows=1041,
        augmented_largest_row_scaled_singular=float(singular[0]),
        augmented_smallest_retained_row_scaled_singular=float(singular[rank-1]),
        augmented_first_discarded_row_scaled_singular=float(singular[rank]),
        augmented_discarded_singular_values=singular[rank:].tolist(),
        augmented_trace_constant=float(tr@br/tr2), block_count=39,
        packed_coordinates=sum(len(item[3]) for item in source["mats"]),
        gram_coordinates=sum(len(item[3]) for item in source["mats"]),
        coefficient_storage_bytes=sum(item[0].nbytes for item in source["mats"]),
        preparation_controls_passed=True, no_native_solve=True,
        global_optimality_proved=False))
    assert old_snapshot(source, old_count) == snapshot
    assert np.array_equal(source["b"], target) and np.array_equal(native_trace(source), trace)
    source_paths = {Path(__file__), GATE, Path(G.__file__), G.INPUT, G.RESULT, G.FUNCTIONAL,
                    G.TCACHE, G.CAP_REPORT, G.ROOT_PROPOSAL, G.ROOT_REPORT, G.ADAPTER,
                    Path(TP.__file__), Path(G.CC.__file__), Path(G.P2.__file__),
                    Path(G.model.__file__), Path(IO.__file__),
                    ROOT/"cases/N16/experiments/verify_stationary.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain_d15_cut80.py",
                    ROOT/"cases/N16/experiments/merge_d15_cut80_cross.py"}
    frozen_sources = {str(path): IO.file_sha256(path) for path in source_paths}
    with output.open("wb") as stream:
        pickle.dump(source, stream, protocol=5)
    output_sha = IO.file_sha256(output)
    np.savez(cache_path, R=R, rs=rs, T=Tnew, singular=singular,
             input_sha256=output_sha, parent_input_sha256=G.INPUT_SHA,
             adapter_sha256=G.ADAPTER_SHA,
             convention="new augmented one-thread reconstruction; not historical transform")
    assert all(IO.file_sha256(path) == digest for path, digest in frozen_sources.items())
    report = dict(source["report"], source_sha256=frozen_sources, sources_unchanged=True,
                  fresh_root_report=str(root_report_path),
                  fresh_root_report_sha256=IO.file_sha256(root_report_path),
                  output=str(output), output_sha256=output_sha,
                  augmented_transform_cache=str(cache_path),
                  augmented_transform_cache_sha256=IO.file_sha256(cache_path),
                  augmented_T_array_sha256=G.array_hash(Tnew),
                  new_raw_packed_rounding_error_L2_max=max(
                      control["raw_packed_rounding_error"]["L2_upper"]
                      for block in block_reports for control in block["controls"]),
                  new_augmented_transform_rounding_error_L2_max=max(
                      control["augmented_transform_rounding_error"]["L2_upper"]
                      for block in block_reports for control in block["controls"]),
                  new_actual_native_upper_entry_total_error_L2_max=max(
                      control["augmented_actual_native_upper_entry_total_error"]["L2_upper"]
                      for block in block_reports for control in block["controls"]),
                  new_rounding_amplification_factor_max=max(
                      control["rounding_amplification_L2_ratio"]
                      for block in block_reports for control in block["controls"]),
                  precision_bits=768, one_BLAS_thread=True,
                  initial_MemAvailable_bytes=available,
                  elapsed_seconds=time.monotonic()-started,
                  peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    report_path.write_text(json.dumps(report, indent=2)+"\n")
    summary = dict(input=str(output), input_sha256=output_sha,
                   report=str(report_path), report_sha256=IO.file_sha256(report_path),
                   source_script_sha256=IO.file_sha256(__file__), blocks=39, rows=1041,
                   rank=1038, new_blocks=3, new_packed_columns=63,
                   old_blocks_preserved=36,
                   augmented_transform_cache=str(cache_path),
                   augmented_transform_cache_sha256=report["augmented_transform_cache_sha256"],
                   augmented_T_array_sha256=report["augmented_T_array_sha256"],
                   largest_new_raw_packed_rounding_error=report["new_raw_packed_rounding_error_L2_max"],
                   largest_new_amplified_rounding_error=report["new_augmented_transform_rounding_error_L2_max"],
                   largest_new_actual_native_upper_error=report["new_actual_native_upper_entry_total_error_L2_max"],
                   elapsed_seconds=report["elapsed_seconds"], peak_rss_kib=report["peak_rss_kib"],
                   ready_for_parent_review=True, solver_run=False,
                   global_optimality_proved=False)
    summary_path.write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2), flush=True)
    signal.alarm(0)


if __name__ == "__main__":
    main()
