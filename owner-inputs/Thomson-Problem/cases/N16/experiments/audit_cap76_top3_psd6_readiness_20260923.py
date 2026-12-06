"""Immutable readiness audit for the N16 cap76 three-block proposal.

Reload the serialized proposal and parent, compare all old maps and the target,
recompose the complete adapter transform from cached R/row scales and the
preserved margin trace, and check the 63 new-column controls and transitive
source closure.  This is read-only and launches no solver.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import pickle
import resource
import signal
import sys
import time

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import flint
from flint import arb
import numpy as np
import scipy.linalg as la

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT/"numerics"), str(ROOT/"cases/N16/experiments")]
import gate_cap76_top3_exact_root_20260923 as G
import native_result_io as IO

BASE = ROOT/"cases/N16/work/research-20260920/cap76-top3-psd6-20260923"
INPUT = BASE/"combined-cut80-cross-D15-cap76-top3-psd6.pkl"
INPUT_SHA = "2b04e8c1bacd131f8d2cb31dbec2a371d6af69394c945b934a0cf404cd16d34d"
REPORT = Path(str(INPUT)+".report.json")
REPORT_SHA = "10e4f227552fd442fe6693041c43e4036ae29eee6d0ab78087b2c85f0c5fa782"
CACHE = Path(str(INPUT)+".augmented-transform.npz")
CACHE_SHA = "68f323058b305c70f0e1a1c04105072048bda4ed18756a322b85750d8753d65e"
T_SHA = "81e3994426010b98a93ae24bcfddf10c6b340e65f0705510952af6cccf589765"
GATE_REPORT = ROOT/"docs/research/n16_cap76_top3_exact_root_gate_20260923.report.json"
GATE_REPORT_SHA = "4b58a06ab5e01044fb34b9735ef462e75956d1aadb78e84000b3755ae8c9e863"
APPENDER = ROOT/"cases/N16/experiments/append_cap76_top3_psd6_20260923.py"
APPENDER_SHA = "a2f7abe6fb5ef28353e8ff40e795425ca344b33aa78b6ef520919f6d8248f89a"
GATE_SOURCE_SHA = "b2643c7d1a35c5e07f808ab035d251c3e1c561834fc2b9aaa8f5d4d9cdd9ded7"
OUTPUT = BASE/"native-readiness-20260923.json"


def array_hash(value):
    array = np.ascontiguousarray(value)
    digest = hashlib.sha256(repr((array.shape, array.dtype.str)).encode())
    digest.update(memoryview(array).cast("B"))
    return digest.hexdigest()


def same_array(first, second):
    return (first.shape == second.shape and first.dtype == second.dtype
            and np.array_equal(first, second))


def native_trace(data):
    result = np.zeros(len(data["b"]))
    for meta, (A, order, iu, fac, Z) in zip(data["report"]["blocks"], data["mats"]):
        weight = float(meta.get("margin_weight", 1.0))
        if weight:
            result += weight*A[:, iu[0] == iu[1]].sum(axis=1)
    return result


def check_closure(mapping):
    for text, digest in mapping.items():
        path = Path(text)
        if not path.is_absolute():
            path = ROOT/path
        assert IO.file_sha256(path) == digest, path


def finite_tree(value):
    if isinstance(value, float):
        return math.isfinite(value)
    if isinstance(value, dict):
        return all(finite_tree(item) for item in value.values())
    if isinstance(value, (list, tuple)):
        return all(finite_tree(item) for item in value)
    return True


def main():
    assert __debug__ and sys.platform == "linux" and ROOT.name == "General_N_20260920"
    resource.setrlimit(resource.RLIMIT_AS, (6*1024**3, 6*1024**3))
    signal.signal(signal.SIGALRM,
                  lambda *_: (_ for _ in ()).throw(TimeoutError("58 second readiness audit bound")))
    signal.alarm(58)
    flint.ctx.prec = 768
    flint.ctx.threads = 1
    assert not OUTPUT.exists()
    started = time.monotonic()
    available = int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                         if line.startswith("MemAvailable:")))*1024
    assert available >= 10*1024**3
    fixed = {INPUT: INPUT_SHA, REPORT: REPORT_SHA, CACHE: CACHE_SHA,
             G.INPUT: G.INPUT_SHA, GATE_REPORT: GATE_REPORT_SHA,
             APPENDER: APPENDER_SHA, Path(G.__file__): GATE_SOURCE_SHA}
    assert all(IO.file_sha256(path) == digest for path, digest in fixed.items())
    report = json.loads(REPORT.read_text())
    gate = json.loads(GATE_REPORT.read_text())
    cap = json.loads(G.CAP_REPORT.read_text())
    check_closure(report["source_sha256"])
    check_closure(gate["source_sha256"])
    check_closure(cap["source_sha256"])
    assert cap["pair_stability_localization_checks_passed"]
    assert cap["strict_pair_dot_upper_bound"] == "19/25"
    assert cap["all_sublevel_configurations_claim"] is False
    assert cap["global_optimality_proved"] is False
    assert report["preparation_controls_passed"] and report["no_native_solve"]
    assert report["output_sha256"] == INPUT_SHA
    assert report["augmented_transform_cache_sha256"] == CACHE_SHA
    assert report["augmented_T_array_sha256"] == T_SHA

    parent = pickle.load(G.INPUT.open("rb"))
    proposal = pickle.load(INPUT.open("rb"))
    assert len(parent["mats"]) == 36 and len(proposal["mats"]) == 39
    assert parent["report"]["blocks"] == proposal["report"]["blocks"][:36]
    assert same_array(np.asarray(parent["b"]), np.asarray(proposal["b"]))
    for index, (old, saved) in enumerate(zip(parent["mats"], proposal["mats"][:36])):
        old_A, old_order, old_iu, old_fac, old_Z = old
        A, order, iu, fac, Z = saved
        assert old_order == order
        assert same_array(old_A, A) and same_array(old_iu[0], iu[0]) and same_array(old_iu[1], iu[1])
        assert same_array(old_fac, fac) and same_array(old_Z, Z), index
    parent_trace = native_trace(parent)
    proposal_trace = native_trace(proposal)
    assert same_array(parent_trace, proposal_trace)
    assert all(meta.get("margin_weight") == 0.0 for meta in proposal["report"]["blocks"][36:])
    del parent

    cache = np.load(CACHE, allow_pickle=False)
    R, rs, stored_T, singular = (np.asarray(cache[key]) for key in ("R", "rs", "T", "singular"))
    assert str(cache["input_sha256"]) == INPUT_SHA
    assert str(cache["parent_input_sha256"]) == G.INPUT_SHA
    assert str(cache["adapter_sha256"]) == G.ADAPTER_SHA
    assert R.shape == (1038, 1041) and rs.shape == (1041,) and stored_T.shape == (1038, 1041)
    assert array_hash(stored_T) == T_SHA
    tr = R@(proposal_trace/rs)
    br = R@(proposal["b"]/rs)
    tr2 = float(tr@tr)
    Qmat = la.qr(tr[:, None], mode="full")[0][:, 1:]
    recomposed_T = np.vstack([(Qmat.T@R)/rs[None, :], (tr@R)/(tr2*rs)])
    assert same_array(recomposed_T, stored_T)
    assert float(tr@br/tr2) == report["augmented_trace_constant"]
    assert singular[1037] == report["augmented_smallest_retained_row_scaled_singular"]
    assert singular[1038] == report["augmented_first_discarded_row_scaled_singular"]
    assert singular[1037] > 1000*singular[1038]

    block_controls = report["cap76_top3_psd6_append_controls"]
    assert len(block_controls) == 3 and sum(len(block["controls"]) for block in block_controls) == 63
    stored_map_negative_definite = []
    for offset, (block_report, mat) in enumerate(zip(block_controls, proposal["mats"][36:])):
        assert block_report["exact_and_rounded_response_matrices_negative_definite"]
        assert all(arb(text) > 0 for text in block_report["exact_response_negative_LDL_pivots"])
        assert all(arb(text) > 0 for text in block_report["rounded_response_negative_LDL_pivots"])
        assert finite_tree(block_report)
        A, order, iu, fac, Z = mat
        assert A.shape == (1041, 21) and order == 6 and np.all(np.isfinite(A))
        response = np.zeros((6, 6))
        functional = np.asarray(pickle.load(G.RESULT.open("rb"))["result"]["dual_functional"])
        for slot, (i, j) in enumerate(zip(*iu)):
            value = float(functional@A[:, slot]/fac[slot])
            response[i, j] = response[j, i] = value
        la.cholesky(-(response+response.T)/2, lower=True)
        stored_map_negative_definite.append(True)
        for control in block_report["controls"]:
            assert control["all_candidate_dependencies_contain_zero"]
            assert all(arb(text).contains(0) for text in control["candidate_L0_L1_L2_enclosures"])
            assert all(arb(text).contains(0) for text in control["direct_point_product_differences"])
            assert control["raw_packed_rounding_error"]["L2_upper"] >= 0
            assert control["augmented_transform_rounding_error"]["L2_upper"] >= 0
            assert control["augmented_actual_native_upper_entry_total_error"]["L2_upper"] >= 0

    source_paths = {Path(__file__), *fixed.keys(), G.CAP_REPORT, G.ROOT_PROPOSAL,
                    G.ROOT_REPORT, G.ADAPTER, Path(G.CC.__file__), Path(G.P2.__file__),
                    Path(G.model.__file__), Path(G.TP.__file__), Path(IO.__file__),
                    ROOT/"cases/N16/experiments/verify_stationary.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain_d15_cut80.py",
                    ROOT/"cases/N16/experiments/merge_d15_cut80_cross.py"}
    sources = {str(path): IO.file_sha256(path) for path in source_paths}
    assert all(IO.file_sha256(path) == digest for path, digest in sources.items())
    audit = dict(format="Thomson-N16-cap76-top3-psd6-native-readiness-v1",
                 ready_for_native_review=True, input=str(INPUT), input_sha256=INPUT_SHA,
                 parent_input=str(G.INPUT), parent_input_sha256=G.INPUT_SHA,
                 preparation_report=str(REPORT), preparation_report_sha256=REPORT_SHA,
                 transform_cache=str(CACHE), transform_cache_sha256=CACHE_SHA,
                 transform_array_sha256=T_SHA, transform_shape=list(stored_T.shape),
                 transform_recomposed_bitwise_from_cached_R_rs_and_preserved_trace=True,
                 one_BLAS_thread_transform_recomposition=True,
                 expected_rank=1038, rows=1041,
                 smallest_retained_singular=float(singular[1037]),
                 first_discarded_singular=float(singular[1038]),
                 retained_to_discarded_gap=float(singular[1037]/singular[1038]),
                 trace_constant=float(tr@br/tr2),
                 serialized_parent_old36_metadata_literal_equal=True,
                 serialized_parent_old36_matrices_packing_bases_literal_equal=True,
                 serialized_parent_target_literal_equal=True,
                 serialized_parent_margin_trace_literal_equal=True,
                 new_zero_margin_blocks=3, new_packed_columns=63,
                 every_exact_and_rounded_response_ND_flag_rechecked=True,
                 every_stored_binary64_response_matrix_negative_definite=all(stored_map_negative_definite),
                 all_63_controls_finite=True,
                 all_63_candidate_dependencies_and_point_controls_rechecked=True,
                 gate_cap_and_transitive_source_closure_rechecked=True,
                 native_solver_launched=False, global_optimality_proved=False,
                 all_sublevel_configurations_claim=False, scope=cap["scope"],
                 suggested_frozen_adapter_guard=dict(
                     input_sha256=INPUT_SHA, transform_array_sha256=T_SHA,
                     transform_cache_sha256=CACHE_SHA, adapter_sha256=G.ADAPTER_SHA,
                     require_BLAS_threads_during_transform_recomposition=1,
                     native_threads_may_be_configured_only_after_transform_hash_check=True),
                 source_sha256=sources, initial_MemAvailable_bytes=available,
                 memory_limit_bytes=6*1024**3, threads=1,
                 elapsed_seconds=time.monotonic()-started,
                 peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    OUTPUT.write_text(json.dumps(audit, indent=2)+"\n")
    print(json.dumps({key: audit[key] for key in
          ("ready_for_native_review", "input_sha256", "transform_array_sha256",
           "retained_to_discarded_gap", "elapsed_seconds", "peak_rss_kib")}, indent=2))
    signal.alarm(0)


if __name__ == "__main__":
    main()
