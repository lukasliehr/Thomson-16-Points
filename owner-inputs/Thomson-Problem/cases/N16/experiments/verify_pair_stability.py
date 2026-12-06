"""Exact fixed-pair separation for stable stationary N16 configurations.

Run on GCP. A successful cover applies to global minimizers, not to every
configuration below the energy bound. Numerical witness discovery is separate.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
# Bind source bytes before importing the coefficient and envelope helpers.
IMPORT_SOURCES = [Path(__file__), ROOT / 'numerics/tp_core.py',
                  ROOT / 'numerics/pair_stability_envelopes.py',
                  ROOT / 'cases/N07/experiments/triangle_bernstein.py']
IMPORT_HASHES = {str(path): hashlib.sha256(path.read_bytes()).hexdigest()
                 for path in IMPORT_SOURCES}
sys.path.insert(0, str(ROOT / 'numerics'))
import numpy as np
from flint import fmpq, fmpq_mat
import tp_core as TP
from pair_stability_envelopes import verify_envelope

HELPER = ROOT / 'cases/N07/experiments/triangle_bernstein.py'
spec = importlib.util.spec_from_file_location('pair_stability_bernstein', HELPER)
bernstein = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bernstein)

N = 16
D = 8
PAIR_COUNT = N * (N - 1) // 2
NEIGHBOR_MOMENT_FACTOR = Q(N - 2, 3)
PAIR_STABILITY_FACTOR = Q(2, N - 2)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def rational(value):
    assert isinstance(value, (str, int)) and not isinstance(value, bool)
    return Q(value)


def univariate(coefficients, axis):
    result = {}
    for k, value in enumerate(coefficients):
        exponent = [0, 0, 0]
        exponent[axis] = k
        if value:
            result[tuple(exponent)] = value
    return result


def moment_separator(cert, polynomials, upper):
    """Independently reconstruct the N16 fixed-pair moment separator."""
    readq = lambda value: Q(int(value[0]), int(value[1]))
    assert (cert['N'], cert['D']) == (N, D)
    H, c = list(map(readq, cert['H'])), readq(cert['c'])
    gap = upper - PAIR_COUNT*c
    assert gap > 0
    assert len(polynomials) == D+1
    assert all(len(row) == D+1-k for k, row in enumerate(polynomials))
    blocks = {block['name']: block for block in cert['blocks']}
    assert {f'F{k}' for k in range(D+1)} <= set(blocks)
    quadratics = []
    for k, polynomial in enumerate(polynomials):
        n = D+1-k
        entries = [[Q(0) for _ in range(n)] for _ in range(n)]
        saved = blocks[f'F{k}']['matrix']
        assert len(saved) == n
        for i, row in enumerate(saved):
            assert len(row) == n-i
            for j, value in enumerate(row):
                entries[i][i+j] = entries[i+j][i] = readq(value)
        matrix = fmpq_mat(n, n, [fmpq(x.numerator, x.denominator)
                                for row in entries for x in row])
        vector = fmpq_mat(n, 1, [fmpq(x.numerator, x.denominator)
                                for x in polynomial])
        solution = matrix.solve(vector)
        assert matrix*solution == vector
        form = (vector.transpose()*solution)[0, 0]
        quadratics.append(Q(int(form.p), int(form.q)))
        assert quadratics[-1] >= 0

    # Subtract every exact moment-matrix trace term from the lower-bound
    # target, leaving the complete nonnegative SOS polynomial S.
    problem = TP.Problem(N, D, weights=())
    coefficients = problem.target_rows(H, c)
    assert len(problem.blocks) == D+1
    for block in problem.blocks:
        assert block.kind == 'moment'
        for (i, j), column in block.entries.items():
            factor = readq(blocks[block.name]['matrix'][i][j-i])
            factor *= 1 if i == j else 2
            for row, value in column.items():
                coefficients[row] -= factor*value
    poly = {exponent: value
            for row, value in zip(problem.rows, coefficients) if value
            for exponent in set(itertools.permutations(row))}

    # In the N-point summed three-point identity the SOS coefficient is
    # 3/(N-2).  Multiplication by (N-2)/3 gives the neighbor coefficient
    # 14/3 for N16.  The two endpoint self terms and the distributed pair
    # constant retain coefficient 1/3.
    p = polynomials[0]
    for k, value in enumerate(p):
        for exponent, factor in (((k, 0, 0), NEIGHBOR_MOMENT_FACTOR),
                                 ((0, k, 0), NEIGHBOR_MOMENT_FACTOR),
                                 ((0, 0, k), Q(2, 3))):
            poly[exponent] = poly.get(exponent, Q(0)) + factor*value
    poly[(0, 0, 0)] = (poly.get((0, 0, 0), Q(0))
                       + (2*sum(p)-quadratics[0]-gap)/3)

    harmonics = TP.Q_polys(D)
    d = TP.padd(TP.ONE, TP.pmul(TP.T, TP.T), -1)
    dk = TP.ONE
    for k in range(1, D+1):
        dk = TP.pmul(dk, d)
        p = polynomials[k]
        pu, pv, pt = (univariate(p, axis) for axis in range(3))
        pt = TP.pscale(pt, Q(2))
        pt[(0, 0, 0)] = pt.get((0, 0, 0), Q(0))-quadratics[k]
        qi = {(a, c, b): value for (a, b, c), value in harmonics[k].items()}
        qj = {(c, a, b): value for (a, b, c), value in harmonics[k].items()}
        poly = TP.padd(poly, TP.pmul(pu, qi), NEIGHBOR_MOMENT_FACTOR)
        poly = TP.padd(poly, TP.pmul(pv, qj), NEIGHBOR_MOMENT_FACTOR)
        poly = TP.padd(poly, TP.pmul(dk, pt), Q(1, 3))
    return poly, quadratics, gap


def stability_majorants(envelopes):
    """Build exact upper bounds for the N16 H, R and -R pair sums."""
    one, u, v, t = TP.ONE, TP.U, TP.V, TP.T
    add, mul, scale = TP.padd, TP.pmul, TP.pscale
    d = add(one, mul(t, t), -1)
    lift = lambda name, axis: univariate(envelopes[name], axis)
    h = mul(TP.DET, add(lift('U2_13', 0), lift('U2_13', 1)))
    for axis, variable in ((0, u), (1, v)):
        signed = add(mul(add(one, variable, -1), lift('U1_13', axis)),
                     mul(add(one, variable), lift('L1_13', axis)), -1)
        h = add(h, mul(d, signed), Q(1, 2))
    h = add(h, mul(mul(d, add(one, t)), lift('L1_13', 2)),
            -PAIR_STABILITY_FACTOR)
    plus = scale(mul(d, lift('U1_14', 2)), PAIR_STABILITY_FACTOR)
    minus = scale(mul(d, lift('L1_14', 2)), -PAIR_STABILITY_FACTOR)
    for axis, variable, other in ((0, u, v), (1, v, u)):
        center = scale(add(add(scale(one, Q(2)), mul(variable, variable), -1),
                           mul(t, t), -1), Q(1, 2))
        difference = add(other, mul(variable, t), -1)
        positive = scale(add(center, difference), Q(1, 2))
        negative = scale(add(center, difference, -1), Q(1, 2))
        plus = add(plus, add(mul(lift('U1_14', axis), positive),
                              mul(lift('L1_14', axis), negative), -1))
        minus = add(minus, add(mul(lift('U1_14', axis), negative),
                                mul(lift('L1_14', axis), positive), -1))
    result = dict(Hessian=h, Rplus=plus, Rminus=minus)
    for polynomial in result.values():
        assert max(map(sum, polynomial), default=0) <= 16
        assert polynomial == {(b, a, c): value
                              for (a, b, c), value in polynomial.items()}
    return result


def main():
    if not __debug__:
        raise RuntimeError('Proof checks require assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness')
    parser.add_argument('envelopes')
    parser.add_argument('output')
    parser.add_argument('--max-nodes', type=int, default=30000)
    parser.add_argument('--max-depth', type=int, default=60)
    parser.add_argument('--scale-bits', type=int, default=44)
    args = parser.parse_args()
    started = time.monotonic()
    assert args.max_nodes > 0 and args.max_depth > 0
    assert 1 <= args.scale_bits <= 60
    assert np.iinfo(np.int64).min == -(1 << 63)
    assert np.iinfo(np.int64).max == (1 << 63)-1

    manifest_path = ROOT / 'cases/N16/proofs/manifest.json'
    manifest = json.loads(manifest_path.read_text())
    previous_entry = next(entry for entry in manifest['checks']
                          if entry['report'].endswith(
                              '/pair_harmonic_localization.report.json'))
    frozen_paths = set(IMPORT_SOURCES + [manifest_path, Path(args.witness),
                                         Path(args.envelopes)])
    frozen_paths.update(ROOT / name for name in previous_entry['sources'])
    frozen_hashes = {str(path): sha(path) for path in sorted(frozen_paths)}
    assert all(frozen_hashes[name] == digest
               for name, digest in IMPORT_HASHES.items())

    witness = json.loads(Path(args.witness).read_text())
    bundle = json.loads(Path(args.envelopes).read_text())
    assert witness['format'] == 'Thomson-N16-pair-stability-witness-proposal-v1'
    assert witness['N'] == N and witness['maximum_harmonic'] == D
    cap, upper = Q(4, 5), Q(92911655303, 1000000000)
    assert rational(witness['known_pair_cap']) == rational(bundle['cap']) == cap
    assert rational(witness['exact_upper_bound']) == upper
    assert witness['envelope_bundle_sha256'] == sha(args.envelopes)
    assert witness['numerical_search_only'] and not witness['new_cap_proved']
    threshold = rational(witness['strict_pair_dot_upper_bound'])
    assert 0 < threshold < cap < 1

    certificate = ROOT / 'cases/N16/certificates/lb_N16_D8.json'
    assert witness['lower_certificate_sha256'] == sha(certificate)
    previous = ROOT / 'numerics/pair_harmonic_localization.py'
    previous_witness = ROOT / 'cases/N16/proofs/pair_harmonic_witness.json'
    with tempfile.TemporaryDirectory(prefix='n16-pair-stability-') as directory:
        destination = Path(directory) / 'previous.json'
        subprocess.run(
            [sys.executable, str(previous), str(previous_witness), str(destination)],
            cwd=ROOT, check=True, stdout=subprocess.DEVNULL,
            env={**os.environ, 'PYTHONPATH': os.pathsep.join(
                [str(ROOT / 'numerics'), str(ROOT / 'cases/N16/experiments'),
                 os.environ.get('PYTHONPATH', '')])})
        prerequisites = json.loads(destination.read_text())
    assert prerequisites['pair_harmonic_localization_checks_passed']
    assert prerequisites['prerequisites_verified']
    assert prerequisites['rational_linear_solves_checked']
    assert Q(prerequisites['strict_pair_dot_upper_bound']) == cap
    assert Q(prerequisites['exact_upper_bound']) == upper
    assert prerequisites['certificate_sha256'] == sha(certificate)
    assert all(sha(ROOT / name if not Path(name).is_absolute() else name) == digest
               for name, digest in prerequisites['source_sha256'].items())

    assert bundle['format'] == 'thomson-pair-stability-envelope-bundle-v1'
    expected_envelopes = (
        ('U2_13', 2, 13, 'upper'), ('U1_13', 1, 13, 'upper'),
        ('L1_13', 1, 13, 'lower'), ('U1_14', 1, 14, 'upper'),
        ('L1_14', 1, 14, 'lower'))
    assert set(bundle['envelopes']) == {entry[0] for entry in expected_envelopes}
    envelopes = {}
    for name, order, degree, direction in expected_envelopes:
        record = bundle['envelopes'][name]
        assert record['order'] == order and record['direction'] == direction
        assert Q(record['cap']) == cap
        coefficients = verify_envelope(record)
        assert len(coefficients) == degree+1
        envelopes[name] = coefficients

    cert = json.loads(certificate.read_text())
    polynomials = [list(map(rational, row))
                   for row in witness['polynomial_coefficients']]
    polynomial, quadratics, gap = moment_separator(cert, polynomials, upper)
    majorants = stability_majorants(envelopes)
    assert set(witness['multipliers']) == set(majorants)
    multipliers = {name: rational(value)
                   for name, value in witness['multipliers'].items()}
    assert all(value >= 0 for value in multipliers.values())
    for name, value in multipliers.items():
        polynomial = TP.padd(polynomial, majorants[name], -value)
    assert max(map(sum, polynomial)) <= 16
    assert polynomial == {(b, a, c): value
                          for (a, b, c), value in polynomial.items()}

    bernstein.SCALE_BITS = args.scale_bits
    bernstein.SCALE = 1 << args.scale_bits
    bounds = ((Q(-1), cap), (Q(-1), cap), (threshold, cap))
    positive = bernstein.to_bernstein(polynomial, bounds)
    negative_gram = bernstein.to_bernstein(
        {exponent: -value for exponent, value in TP.DET.items()}, bounds)
    stack = [(bounds, positive, negative_gram, 0)]
    leaves, unresolved = [], []
    visited = 0
    while stack and visited < args.max_nodes:
        box, p, g, depth = stack.pop()
        visited += 1
        if int(np.min(p)) > 0:
            leaves.append(dict(
                box=[[str(x) for x in interval] for interval in box],
                kind='positive separator',
                bound=str(Q(int(np.min(p)), bernstein.SCALE))))
        elif int(np.min(g)) > 0:
            leaves.append(dict(
                box=[[str(x) for x in interval] for interval in box],
                kind='negative Gram determinant',
                bound=str(Q(int(np.min(g)), bernstein.SCALE))))
        elif depth >= args.max_depth:
            unresolved.append([[str(x) for x in interval] for interval in box])
            break
        else:
            scores = [float(np.max(abs(np.diff(p.astype(float), n=2, axis=axis))))
                      for axis in range(3)]
            axis = int(np.argmax(scores))
            pl, pr = bernstein.split_lower(p, axis)
            gl, gr = bernstein.split_lower(g, axis)
            lo, hi = box[axis]
            midpoint = (lo+hi)/2
            left, right = list(box), list(box)
            left[axis], right[axis] = (lo, midpoint), (midpoint, hi)
            stack.extend([(tuple(right), pr, gr, depth+1),
                          (tuple(left), pl, gl, depth+1)])
        if visited % 1000 == 0:
            print('nodes', visited, 'pending', len(stack),
                  'seconds', time.monotonic()-started, flush=True)
    passed = not stack and not unresolved

    prerequisite_sources = [ROOT / name if not Path(name).is_absolute()
                            else Path(name)
                            for name in prerequisites['source_sha256']]
    sources = [Path(__file__), HELPER, Path(TP.__file__),
               ROOT / 'numerics/pair_stability_envelopes.py', certificate,
               previous, previous_witness, Path(args.witness), Path(args.envelopes)]
    sources += prerequisite_sources
    assert frozen_hashes == {str(path): sha(path)
                             for path in sorted(frozen_paths)}
    assert all(sha(path) == digest for path, digest in
               ((ROOT / name if not Path(name).is_absolute() else Path(name), digest)
                for name, digest in prerequisites['source_sha256'].items()))
    sources += list(frozen_paths)
    report = dict(
        N=N, D=D, pair_stability_localization_checks_passed=passed,
        prerequisites_verified=True, derivative_envelopes_verified=True,
        rational_linear_solves_checked=True,
        strict_pair_dot_upper_bound=str(threshold),
        previous_pair_dot_upper_bound=str(cap), exact_upper_bound=str(upper),
        exact_defect_budget=str(gap),
        neighbor_moment_factor=str(NEIGHBOR_MOMENT_FACTOR),
        pair_stability_factor=str(PAIR_STABILITY_FACTOR),
        scope=('Stable stationary N16 configurations in the energy sublevel, '
               'including all global minimizers'),
        all_sublevel_configurations_claim=False, global_optimality_proved=False,
        envelope_bundle_sha256=sha(args.envelopes),
        multipliers={name: str(value) for name, value in multipliers.items()},
        exact_inverse_quadratic_forms=list(map(str, quadratics)),
        previous_localization=prerequisites, visited_nodes=visited,
        leaf_count=len(leaves), pending_nodes=len(stack),
        unresolved_boxes=unresolved, cover=leaves,
        dyadic_scale_bits=bernstein.SCALE_BITS,
        arithmetic=('Exact rational map and transforms; Arb derivative '
                    'enclosures; checked downward int64 subdivision'),
        source_sha256={str(path): sha(path) for path in sorted(set(sources))},
        elapsed_seconds=time.monotonic()-started)
    Path(args.output).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ('cover', 'previous_localization',
                                     'source_sha256')}, indent=2), flush=True)
    if not passed:
        sys.exit(2)


if __name__ == '__main__':
    main()
