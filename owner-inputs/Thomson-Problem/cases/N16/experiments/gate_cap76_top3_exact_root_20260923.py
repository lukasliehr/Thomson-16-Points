"""Exact-root gate for the three strongest N16 cap-19/25 localizers.

The earlier full screen only proposes six directions per family.  Here their
ambient coefficients are frozen as dyad160 seeds and projected in Arb onto
the exact candidate face over the verified two-parameter root box.  Canonical
Z2 generator lists, structural odd zeros, generator ranks, all 6x6 response
matrices, candidate value/parameter-derivative identities, direct polynomial
encoding, prepared-coordinate norms, and the one available old-map drift are
checked.  No SDP input is changed and no solver is run.
"""
import argparse
import copy
from collections import Counter
from fractions import Fraction as Q
import gc
import hashlib
import itertools
import json
import math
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

import flint
from flint import arb, arb_mat
import mpmath as mp
import numpy as np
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
SCREEN = ROOT/"docs/research/n16_cap76_full_pair_localizers_prepared_20260923.json"
SCREEN_SHA = "06f87ff3372bc75b4114550251684412654f5057a50719e2864fc12f187a215a"
TCACHE = BASE/"cap76-full-pair-localizer-prepared-screen-20260923.json.transform.npz"
TCACHE_SHA = "1015dd446ea0729a6eee543a90f7e661d495519b2f00d1a50fab42447f057143"
T_SHA = "87879659bc400c5c2d535996d1584bd391be839cd504f2aaf7baf9297864d7e4"
CAP_REPORT = ROOT/"cases/N16/proofs/pair_stability_localization.report.json"
CAP_REPORT_SHA = "53c44bf9f1976299c5f02fe7ea96c6dc4070774d6c3775a7083f029fb988e5f9"
ROOT_PROPOSAL = ROOT/"cases/N16/proofs/stationary-root.json"
ROOT_PROPOSAL_SHA = "38bf360dc0d8414eee24a135197ae1c3bf1fa13980e067940e4b133632d98169"
ROOT_REPORT = ROOT/"cases/N16/proofs/local_stationary.report.json"
ROOT_REPORT_SHA = "2a57eaab12d4762c3879a158e18ba13955185be86fd54266e9674e2e1da1d432"
ADAPTER = ROOT/"numerics/resolve_stationary_compact.py"
ADAPTER_SHA = "ca42980b9a196932135647cfbdf4ae318ba5ad8adc3e3676ed8ef870717ef665"
CAP = Q(19, 25)
DYAD_POWER = 160


def sha(path):
    return IO.file_sha256(path)


def array_hash(value):
    array = np.ascontiguousarray(value)
    digest = hashlib.sha256(repr((array.shape, array.dtype.str)).encode())
    digest.update(memoryview(array).cast("B"))
    return digest.hexdigest()


def aq(value):
    if isinstance(value, Q):
        return arb(value.numerator)/value.denominator
    return arb(value)


ACTX = CC.Ctx(aq, lambda x: arb(x).sqrt())


def a_float(value):
    return aq(Q.from_float(float(value)))


def a_matrix_float(value):
    value = np.asarray(value)
    return arb_mat(*value.shape, [a_float(x) for x in value.flat])


def midpoint(matrix):
    return np.array([[float(matrix[i, j].mid()) for j in range(matrix.ncols())]
                     for i in range(matrix.nrows())])


def anorm(values):
    return sum((value*value for value in values), arb(0)).sqrt()


def triangle_counts(table):
    return Counter(tuple(sorted((table[i][j], table[i][k], table[j][k])))
                   for i, j, k in itertools.combinations(range(len(table)), 3))


def candidate_functionals(node_jets, counts, rows):
    """Ordered-triple averages and the two parameter derivatives."""
    total = sum(counts.values())
    degree = max(max(e) for e in rows)
    powers = {label: [node.v**k for k in range(degree+1)]
              for label, node in node_jets.items()}
    dpowers = {label: [[arb(0)]+[k*powers[label][k-1]*node_jets[label].g[j]
                                 for k in range(1, degree+1)] for j in range(2)]
               for label in node_jets}
    out = [[], [], []]
    for exponents in rows:
        sums = [arb(0), arb(0), arb(0)]
        for a, b, c in set(itertools.permutations(exponents)):
            for (x, y, z), count in counts.items():
                A, B, C = powers[x][a], powers[y][b], powers[z][c]
                sums[0] += count*A*B*C
                for j in range(2):
                    sums[j+1] += count*(dpowers[x][j][a]*B*C
                                       + A*dpowers[y][j][b]*C
                                       + A*B*dpowers[z][j][c])
        for target, value in zip(out, sums):
            target.append(value/total)
    return out


def weights_at(cap):
    gaps = [TP.padd(TP.pscale(TP.ONE, cap), variable, -1)
            for variable in (TP.U, TP.V, TP.T)]
    return {
        "cutoff": (gaps[0], 1, "Z2"),
        "cutoff-det": (TP.pmul(gaps[0], TP.DET), 4, "Z2"),
        "cutoff-product": (TP.pmul(TP.pmul(gaps[0], gaps[1]), gaps[2]), 3, "S3"),
        "cutoff-sum": (TP.padd(TP.padd(gaps[0], gaps[1]), gaps[2]), 1, "S3"),
    }


def canonical_z2_labels(mod, family):
    order = {label: i for i, label in enumerate(mod.LABELS)}
    all_labels = sorted({(u,)+tuple(sorted((v, t), key=order.get))
                         for u, v, t in CC.ordered_triple_types(mod)},
                        key=lambda triple: tuple(order[label] for label in triple))
    structural = [triple for triple in all_labels if family == "odd" and triple[1] == triple[2]]
    retained = [triple for triple in all_labels if triple not in structural]
    return all_labels, retained, structural


def odd_polynomial_zero_at_v_equals_t(poly):
    substituted = {}
    for (a, b, c), coefficient in poly.items():
        key = (a, b+c)
        substituted[key] = substituted.get(key, Q(0))+coefficient
    return all(value == 0 for value in substituted.values())


def generator_matrix(basis, labels, nodes):
    columns = []
    for triple in labels:
        point = [nodes[label] for label in triple]
        columns.append([CC.poly_eval(poly, *point, ACTX) for poly in basis])
    return arb_mat(len(basis), len(labels),
                   [columns[j][i] for i in range(len(basis)) for j in range(len(labels))])


def response_matrix(block, functional):
    result = arb_mat(block.order, block.order)
    for (i, j), entry in block.entries.items():
        value = sum((functional[row]*aq(coefficient) for row, coefficient in entry.items()), arb(0))
        result[i, j] = result[j, i] = value
    return result


def raw_bilinear_column(block, first, second, nrows):
    result = [arb(0) for _ in range(nrows)]
    for (i, j), entry in block.entries.items():
        factor = first[i]*second[j] if i == j else first[i]*second[j]+first[j]*second[i]
        for row, coefficient in entry.items():
            result[row] += factor*aq(coefficient)
    return result


def combine_polynomial(basis, vector):
    result = {}
    for polynomial, value in zip(basis, vector):
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, arb(0))+value*aq(coefficient)
    return {exponent: value for exponent, value in result.items() if not value.is_zero()}


def arb_polynomial_product(first, second):
    result = {}
    for e, x in first.items():
        for f, y in second.items():
            exponent = tuple(a+b for a, b in zip(e, f))
            result[exponent] = result.get(exponent, arb(0))+aq(x)*aq(y)
    return result


def polynomial_column(basis, first, second, weight, row_index):
    polynomial = TP.sym_rows(arb_polynomial_product(
        weight, arb_polynomial_product(combine_polynomial(basis, first),
                                       combine_polynomial(basis, second))))
    result = [arb(0) for _ in row_index]
    for exponent, coefficient in polynomial.items():
        result[row_index[exponent]] = coefficient
    return result


def symmetric_row_evaluation(column, rows, point):
    total = arb(0)
    for coefficient, exponent in zip(column, rows):
        orbit = set(itertools.permutations(exponent))
        total += coefficient*sum((point[0]**a*point[1]**b*point[2]**c
                                 for a, b, c in orbit), arb(0))
    return total


def direct_symmetrized_evaluation(basis, first, second, weight, point):
    p = combine_polynomial(basis, first)
    q = combine_polynomial(basis, second)
    unsym = arb_polynomial_product(weight, arb_polynomial_product(p, q))
    total = arb(0)
    for permutation in itertools.permutations(range(3)):
        ordered = [point[permutation[i]] for i in range(3)]
        total += sum((coefficient*ordered[0]**e[0]*ordered[1]**e[1]*ordered[2]**e[2]
                      for e, coefficient in unsym.items()), arb(0))
    return total/6


def positive_ldlt(matrix):
    order = matrix.nrows()
    work = [[matrix[i, j] for j in range(order)] for i in range(order)]
    pivots = []
    for i in range(order):
        diagonal = work[i][i]-sum((work[i][k]*work[i][k]*pivots[k]
                                   for k in range(i)), arb(0))
        assert diagonal > 0, (i, diagonal)
        pivots.append(diagonal)
        for j in range(i+1, order):
            work[j][i] = (work[j][i]-sum((work[j][k]*work[i][k]*pivots[k]
                                          for k in range(i)), arb(0)))/diagonal
    return pivots


def map_columns(T, columns):
    matrix = arb_mat(len(columns[0]), len(columns),
                     [columns[j][i] for i in range(len(columns[0])) for j in range(len(columns))])
    mapped = [[] for _ in columns]
    for begin in range(0, T.shape[0], 48):
        piece = a_matrix_float(T[begin:begin+48])*matrix
        for j in range(len(columns)):
            mapped[j].extend(piece[i, j] for i in range(piece.nrows()))
    return mapped


def main():
    assert __debug__ and sys.platform == "linux" and ROOT.name == "General_N_20260920"
    resource.setrlimit(resource.RLIMIT_AS, (5*1024**3, 5*1024**3))
    signal.signal(signal.SIGALRM,
                  lambda *_: (_ for _ in ()).throw(TimeoutError("355 second exact gate bound")))
    signal.alarm(355)
    flint.ctx.prec = 768
    flint.ctx.threads = 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    args = parser.parse_args()
    output = Path(args.output).resolve()
    assert not output.exists()
    started = time.monotonic()
    available = int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                         if line.startswith("MemAvailable:")))*1024
    assert available >= 10*1024**3

    fixed = {INPUT: INPUT_SHA, RESULT: RESULT_SHA, FUNCTIONAL: FUNCTIONAL_SHA,
             SCREEN: SCREEN_SHA, TCACHE: TCACHE_SHA, CAP_REPORT: CAP_REPORT_SHA,
             ROOT_PROPOSAL: ROOT_PROPOSAL_SHA, ROOT_REPORT: ROOT_REPORT_SHA,
             ADAPTER: ADAPTER_SHA}
    assert all(sha(path) == digest for path, digest in fixed.items())
    screen = json.loads(SCREEN.read_text())
    assert screen["transform_array_sha256"] == T_SHA
    assert screen["transform_cache_sha256"] == TCACHE_SHA
    assert screen["numerical_zero_omissions_not_exact_support_claim"]
    cap_report = json.loads(CAP_REPORT.read_text())
    assert cap_report["pair_stability_localization_checks_passed"]
    assert Q(cap_report["strict_pair_dot_upper_bound"]) == CAP
    assert cap_report["all_sublevel_configurations_claim"] is False
    root_proposal = json.loads(ROOT_PROPOSAL.read_text())
    root_report = json.loads(ROOT_REPORT.read_text())
    assert root_report["parameter_root_unique_in_box"] and root_report["exact_stationarity_verified"]
    assert root_report["parameter_center_scale"] == root_proposal["center_scale"]
    assert root_report["parameter_radius_power"] == root_proposal["radius_power"]
    assert list(map(str, root_report["parameter_center"])) == root_proposal["center"]

    cache = np.load(TCACHE)
    T = np.asarray(cache["T"])
    assert T.shape == (1038, 1041) and array_hash(T) == T_SHA
    assert str(cache["input_sha256"]) == INPUT_SHA and str(cache["result_sha256"]) == RESULT_SHA
    thin = pickle.load(RESULT.open("rb"))
    assert thin["input"]["sha256"] == INPUT_SHA
    saved = thin["result"]
    functional_float = np.asarray(saved["dual_functional"])
    functional = [a_float(x) for x in functional_float]
    frozen_functional = json.loads(FUNCTIONAL.read_text())
    assert all(float(text) == float(value)
               for value, text in zip(functional_float, frozen_functional["functional"]))

    # The old map is read only to extract the one same-name ambient block.
    old_input = pickle.load(INPUT.open("rb"))
    old_index = 32
    old_meta = old_input["report"]["blocks"][old_index]
    old_A, old_order, old_iu, old_fac, old_Z = old_input["mats"][old_index]
    assert old_meta["name"] == "W[cutoff|even]" and old_order == 3
    assert old_Z.shape == (372, 3) and old_A.shape == (1041, 6)
    old_Z = np.asarray(old_Z).copy(); old_A = np.asarray(old_A).copy()
    old_iu = tuple(np.asarray(x).copy() for x in old_iu); old_fac = np.asarray(old_fac).copy()
    del old_input
    gc.collect()

    center = [aq(Q(int(n), 2**root_proposal["center_scale"])) for n in root_proposal["center"]]
    radius = aq(Q(1, 2**root_proposal["radius_power"]))
    box = [value+arb(0, 1)*radius for value in center]
    nodes = model.node_values(lambda x: arb(x).sqrt(), *box)
    assert all(-1 < value < aq(CAP) for value in nodes.values())
    U = model.Jet(box[0], [arb(1), arb(0)])
    V = model.Jet(box[1], [arb(0), arb(1)])
    node_jets = model.node_values(lambda x: x.sqrt(lambda y: arb(y).sqrt()), U, V)
    assert all((node_jets[label].v-nodes[label]).contains(0) for label in nodes)

    table = model.label_table()
    mod = SimpleNamespace(N=16, LABELS=model.LABELS, MINUS_ONE=None,
                          label_table=lambda: table)
    weights = weights_at(CAP)
    TP.WEIGHTS.update(weights)
    problem = TP.Problem(16, 15, weights=list(weights), kmax=0)
    rows = problem.rows
    row_index = {exponent: i for i, exponent in enumerate(rows)}
    assert len(rows) == len(functional) == 1041
    dependencies = candidate_functionals(node_jets, triangle_counts(table), rows)
    block_lookup = {block.name: block for block in problem.blocks if block.kind == "sos"}
    screen_lookup = {record["name"]: record for record in screen["records"]}
    point_tests = [[aq(Q(1, 7)), aq(Q(-2, 9)), aq(Q(1, 5))],
                   [aq(Q(-3, 8)), aq(Q(2, 11)), aq(Q(4, 13))]]

    definitions = [("W[cutoff|even]", "cutoff", "even"),
                   ("W[cutoff|odd]", "cutoff", "odd"),
                   ("W[cutoff-det|even]", "cutoff-det", "even")]
    records = []
    square_columns = []
    square_items = []
    even_face_data = None
    for name, kind, family in definitions:
        block = block_lookup[name]
        weight = weights[kind][0]
        all_labels, labels, structural = canonical_z2_labels(mod, family)
        assert len(all_labels) == 136
        if family == "odd":
            assert len(structural) == 9 and len(labels) == 127
            assert all(odd_polynomial_zero_at_v_equals_t(poly) for poly in block.basis)
            assert all(triple[1] == triple[2] for triple in structural)
        else:
            assert not structural and len(labels) == 136
        weight_intervals = [CC.poly_eval(weight, *(nodes[label] for label in triple), ACTX)
                            for triple in all_labels]
        assert all(value > 0 for value in weight_intervals)
        G = generator_matrix(block.basis, labels, nodes)
        gram = G.transpose()*G
        inverse = gram.inv()
        identity_error = gram*inverse-arb_mat([[int(i == j) for j in range(gram.ncols())]
                                               for i in range(gram.nrows())])
        assert all(identity_error[i, j].contains(0) for i in range(identity_error.nrows())
                   for j in range(identity_error.ncols()))
        Gf = midpoint(G)
        qfull, triangular = la.qr(Gf, mode="full")
        numerical_rank = G.ncols()
        assert np.min(abs(np.diag(triangular))) > 0
        kernel = qfull[:, numerical_rank:]
        metric_block = copy.copy(block); metric_block.weight = "1"
        sampled = P2.sample_gram(mod, metric_block, nconf=120)
        face_metric = kernel.T@sampled@kernel
        metric_eigenvalues, metric_vectors = la.eigh((face_metric+face_metric.T)/2,
                                                      check_finite=False)
        floor = max(metric_eigenvalues.max(initial=0), 1e-100)*1e-12
        assert metric_eigenvalues[0] > 0
        conditioned = kernel@(metric_vectors/np.sqrt(np.maximum(metric_eigenvalues, floor)))
        M = response_matrix(block, functional)
        Mfloat = midpoint(M)
        restricted = conditioned.T@Mfloat@conditioned
        response_eigenvalues, response_vectors = la.eigh((restricted+restricted.T)/2,
                                                          check_finite=False)
        prior = np.asarray(screen_lookup[name]["first_six_sample_metric_response_eigenvalues"])
        proposal_relative_change = float(np.max(abs(response_eigenvalues[:6]-prior)
                                         /np.maximum(abs(prior), 1e-100)))
        # Replacing the duplicated oriented generator matrix in the broad
        # screen by the canonical independent list changes the floating QR
        # proposal slightly.  It must preserve six negative proposals; all
        # conclusions below use the subsequent dyadic/Arb projection.
        assert np.all(prior < 0) and np.all(response_eigenvalues[:6] < 0)
        assert proposal_relative_change < .1
        directions = []
        direction_records = []
        for direction in range(6):
            proposal = conditioned@response_vectors[:, direction]
            numerators = [int(math.floor(float(value)*2**DYAD_POWER+0.5)) for value in proposal]
            seed = arb_mat(block.order, 1, [aq(Q(n, 2**DYAD_POWER)) for n in numerators])
            actual = seed-G*(inverse*(G.transpose()*seed))
            residual = G.transpose()*actual
            assert all(residual[i, 0].contains(0) for i in range(residual.nrows()))
            actual_values = [actual[i, 0] for i in range(block.order)]
            correction = [actual[i, 0]-seed[i, 0] for i in range(block.order)]
            directions.append(actual_values)
            item = dict(direction=direction, seed_denominator_power=DYAD_POWER,
                        seed_basis_numerators=list(map(str, numerators)),
                        exact_projector_definition=True,
                        candidate_generator_residual_maximum=str(max(abs(residual[i, 0]).upper()
                                                                      for i in range(residual.nrows()))),
                        relative_exact_projection_change=str(anorm(correction)/anorm(actual_values)))
            direction_records.append(item)

        Qmat = arb_mat(block.order, 6,
                       [directions[j][i] for i in range(block.order) for j in range(6)])
        response = Qmat.transpose()*M*Qmat
        negative_pivots = positive_ldlt(-response)
        columns = {}
        maximum_dependency_upper = [0.0, 0.0, 0.0]
        encoding_controls = []
        for j in range(6):
            for i in range(j+1):
                column = raw_bilinear_column(block, directions[i], directions[j], len(rows))
                polynomial_version = polynomial_column(block.basis, directions[i], directions[j],
                                                       weight, row_index)
                assert all((a-b).contains(0) for a, b in zip(column, polynomial_version))
                leakage = [sum((ell[k]*column[k] for k in range(len(rows))), arb(0))
                           for ell in dependencies]
                assert all(value.contains(0) for value in leakage), (name, i, j, leakage)
                for k in range(3):
                    maximum_dependency_upper[k] = max(
                        maximum_dependency_upper[k], float(abs(leakage[k]).upper()))
                if (i, j) in ((0, 0), (0, 5), (5, 5)):
                    differences = []
                    for point in point_tests:
                        encoded = symmetric_row_evaluation(column, rows, point)
                        direct = direct_symmetrized_evaluation(block.basis, directions[i],
                                                               directions[j], weight, point)
                        assert (encoded-direct).contains(0)
                        differences.append(str(encoded-direct))
                    encoding_controls.append(dict(pair=[i, j], point_test_differences=differences))
                columns[(i, j)] = column
                if i == j:
                    square_columns.append(column)
                    square_items.append((name, direction_records[i], response[i, i]))
        record = dict(name=name, ambient_order=block.order, basis_degree=(30-weights[kind][1])//2,
                      canonical_generator_type_count=len(all_labels),
                      retained_generator_count=len(labels),
                      exact_structural_zero_omission_count=len(structural),
                      exact_structural_zero_omissions=structural,
                      exact_structural_zero_reason=("odd Z2 basis vanishes identically at v=t"
                                                    if structural else None),
                      all_other_canonical_generators_included=True,
                      all_candidate_weight_intervals_strictly_positive=True,
                      minimum_candidate_weight_interval=str(min(weight_intervals)),
                      generator_Gram_inverse_certified=True,
                      generator_Gram_inverse_identity_error_maximum=str(max(
                          abs(identity_error[i, j]).upper() for i in range(identity_error.nrows())
                          for j in range(identity_error.ncols()))),
                      exact_generator_rank=len(labels), full_candidate_face_order=block.order-len(labels),
                      cube_metric_only_proposes_seeds=True,
                      relative_change_from_duplicated_generator_screen_proposal=proposal_relative_change,
                      first_six_proposal_response_eigenvalues=response_eigenvalues[:6].tolist(),
                      exact_projected_response_matrix=[[str(response[i, j]) for j in range(6)]
                                                       for i in range(6)],
                      negative_definite_response_LDL_pivots=[str(value) for value in negative_pivots],
                      all_six_by_six_square_cross_responses_negative_definite=True,
                      candidate_L0_L1_L2_maximum_absolute_upper_bounds=maximum_dependency_upper,
                      all_21_candidate_L0_L1_L2_enclosures_contain_zero=True,
                      direct_point_encoding_controls=encoding_controls,
                      directions=direction_records)
        records.append(record)
        if name == "W[cutoff|even]":
            even_face_data = (block, weight, G, inverse, directions)
        print(name, "rank", len(labels), "ND", [float(x.mid()) for x in negative_pivots],
              "seconds", time.monotonic()-started, flush=True)

    # Apply the actual frozen reconstructed transform to every selected square.
    mapped = map_columns(T, square_columns)
    for (name, item, response), prepared in zip(square_items, mapped):
        prepared_norm = anorm(prepared)
        normalized = response/prepared_norm
        assert prepared_norm > 0 and normalized < 0
        item.update(exact_pairing_interval=str(response),
                    prepared_full_column_norm_interval=str(prepared_norm),
                    prepared_normalized_response_interval=str(normalized),
                    prepared_normalized_response_midpoint=float(normalized.mid()))

    # The old input has only one same-name/same-ambient map among these families.
    block, new_weight, G, inverse, new_directions = even_face_data
    old_basis = a_matrix_float(old_Z)
    old_projected = old_basis-G*(inverse*(G.transpose()*old_basis))
    old_weight = weights_at(Q(4, 5))["cutoff"][0]
    old_fresh, old_stored, old_differences, old_controls = [], [], [], []
    for slot, (i, j) in enumerate(zip(*old_iu)):
        first = [old_projected[k, int(i)] for k in range(block.order)]
        second = [old_projected[k, int(j)] for k in range(block.order)]
        fresh = polynomial_column(block.basis, first, second, old_weight, row_index)
        factor = a_float(old_fac[slot])
        fresh = [factor*x for x in fresh]
        stored = [a_float(old_A[row, slot]) for row in range(len(rows))]
        difference = [a-b for a, b in zip(fresh, stored)]
        old_fresh.append(fresh); old_stored.append(stored); old_differences.append(difference)
        old_controls.append(dict(slot=slot, packed_indices=[int(i), int(j)],
                                 raw_exact_projected_vs_stored_column_norm=str(anorm(difference)),
                                 raw_exact_projected_column_norm=str(anorm(fresh))))
    fresh_mapped = map_columns(T, old_fresh)
    difference_mapped = map_columns(T, old_differences)
    for control, fresh, difference in zip(old_controls, fresh_mapped, difference_mapped):
        fresh_norm = anorm(fresh); difference_norm = anorm(difference)
        control.update(prepared_exact_projected_column_norm=str(fresh_norm),
                       prepared_exact_projected_vs_stored_column_change=str(difference_norm),
                       relative_prepared_exact_projected_vs_stored_map_drift=str(difference_norm/fresh_norm))
    old_projection_change = old_projected-old_basis
    old_drift = dict(same_name_same_ambient_old_map_exists=True, old_block_index=old_index,
                     old_endpoint="4/5", old_face_order=old_order,
                     maximum_basis_projection_change=str(max(abs(old_projection_change[i, j])
                         for i in range(old_projection_change.nrows())
                         for j in range(old_projection_change.ncols()))),
                     packed_column_controls=old_controls,
                     exact_projection_uses_cap76_candidate_face_which_equals_cap80_face_because_all_weights_positive=True,
                     stored_map_rounding_and_historical_projection_not_separated=True,
                     other_top_families_have_same_name_same_ambient_old_map=False)

    source_paths = {Path(__file__), INPUT, RESULT, FUNCTIONAL, SCREEN, TCACHE, CAP_REPORT,
                    ROOT_PROPOSAL, ROOT_REPORT, ADAPTER, Path(CC.__file__), Path(P2.__file__),
                    Path(model.__file__), Path(TP.__file__), Path(IO.__file__),
                    ROOT/"cases/N16/experiments/verify_stationary.py",
                    ROOT/"cases/N16/experiments/prepare_stationary_coulomb.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain.py",
                    ROOT/"cases/N16/experiments/prepare_pair_domain_d15_cut80.py",
                    ROOT/"cases/N16/experiments/screen_cap76_full_pair_localizers_prepared_20260923.py"}
    hashes = {str(path): sha(path) for path in source_paths}
    assert all(sha(path) == digest for path, digest in hashes.items())
    report = dict(format="Thomson-N16-cap76-top3-exact-root-gate-v1", N=16, D=15,
                  cap="19/25", precision_bits=768,
                  verified_unique_two_parameter_root_box=True,
                  root_parameter_enclosures=[str(value) for value in box],
                  canonical_complete_Z2_generator_extraction=True,
                  rank_certification_does_not_use_numerical_threshold=True,
                  top_three_families=[name for name, _, _ in definitions], records=records,
                  all_three_six_by_six_response_matrices_negative_definite=True,
                  all_63_square_cross_candidate_L0_L1_L2_identities_verified=True,
                  all_direct_point_tests_passed=True,
                  selected_square_count=len(square_columns), selected_cross_inclusive_count=63,
                  actual_frozen_reconstructed_T_used=True, transform_cache=str(TCACHE),
                  transform_cache_sha256=TCACHE_SHA, transform_array_sha256=T_SHA,
                  historical_transform_was_serialized=False,
                  same_formula_reconstruction_agreed_exactly_in_prior_screen=True,
                  old_map_drift=old_drift, source_input=str(INPUT), source_input_sha256=INPUT_SHA,
                  source_result=str(RESULT), source_result_sha256=RESULT_SHA,
                  source_functional=str(FUNCTIONAL), source_functional_sha256=FUNCTIONAL_SHA,
                  source_margin=saved["sdpa_result"]["lambda"],
                  canonical_cap_report=str(CAP_REPORT), canonical_cap_report_sha256=CAP_REPORT_SHA,
                  scope=cap_report["scope"], all_sublevel_configurations_claim=False,
                  new_SDP_assembled=False, appended_columns=0, native_solve_performed=False,
                  numerical_seed_selection_only=True, exact_projected_response_gate=True,
                  rigorous_dual_feasibility_proved=False, global_optimality_proved=False,
                  threads=1, memory_limit_bytes=5*1024**3, initial_MemAvailable_bytes=available,
                  elapsed_seconds=time.monotonic()-started,
                  peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  source_sha256=hashes)
    output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(dict(output=str(output), elapsed_seconds=report["elapsed_seconds"],
                          peak_rss_kib=report["peak_rss_kib"],
                          normalized=[[r["name"], [d["prepared_normalized_response_midpoint"]
                                      for d in r["directions"]]] for r in records]), indent=2), flush=True)
    signal.alarm(0)


if __name__ == "__main__":
    main()
