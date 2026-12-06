"""Screen contact-squared low-degree N16 pair-stability rays.

This is a numerical response diagnostic against a frozen D15 functional.
The scalar derivative envelopes are nevertheless rigorous: their confluent
matrices are inverted over Q, Arb encloses the Coulomb derivative data, and
an exact dyadic coefficient correction is reconstructed before use.

Run only on the project GCP host.  No SDP is solved.
"""
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import resource
import sys
import time

import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT / "numerics") not in sys.path:
    sys.path.insert(0, str(ROOT / "numerics"))
if str(ROOT / "cases/N16/experiments") not in sys.path:
    sys.path.insert(0, str(ROOT / "cases/N16/experiments"))

from flint import ctx
import tetra_model as model
import tp_core as TP
from pair_stability_envelopes import (
    ceiling_dyadic,
    coefficient_enclosure,
    normalized_conditions,
    rational,
    rounded_dyadic,
)
from prepare_stationary_coulomb import antiprism, functionals, triangle_counts


N = 16
D = 15
CAP = F(4, 5)
PAIR_FACTOR = F(2, N - 2)
EXPECTED_FUNCTIONAL_SHA256 = (
    "95e0c60e4ba9d84e2e080b433e281583e11c828d9cc93d5da8b0192ed898bcad"
)
FORMAT = "Thomson-N16-contact-squared-pair-stability-screen-v1"
BITS = 768
DYADIC_BITS = 160


GRIDS = (
    dict(name="balanced", upper3="-1/3", lower3=("-3/4", "3/5"),
         upper4=("-3/4", "1/2"), lower4=("-1/3", "3/5")),
    dict(name="wide", upper3="0", lower3=("-7/8", "2/3"),
         upper4=("-7/8", "3/5"), lower4=("-4/9", "2/3")),
    dict(name="left", upper3="-1/2", lower3=("-4/5", "1/2"),
         upper4=("-4/5", "3/5"), lower4=("-1/5", "7/10")),
)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def univariate(coefficients, axis):
    out = {}
    for degree, coefficient in enumerate(coefficients):
        if coefficient:
            exponent = [0, 0, 0]
            exponent[axis] = degree
            out[tuple(exponent)] = coefficient
    return out


def mul1(a, b):
    out = [a[0] * 0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def low_sign_controls(name, order, nodes, cap, direction):
    """Prove the fixed sign of the low-degree Hermite remainder product."""
    nodes = normalized_conditions(nodes)
    cap = rational(cap)
    require(F(-1) < cap < 1, "cap outside (-1,1)")
    require(all(F(-1) <= x <= cap for x, _ in nodes), "node outside interval")
    count = sum(m for _, m in nodes)
    degree = count - 1
    require(order in (1, 2), "unsupported Coulomb derivative")
    require(direction in ("upper", "lower"), "bad envelope direction")
    multiplicities = dict(nodes)
    left = multiplicities.get(F(-1), 0)
    right = multiplicities.get(cap, 0)
    interior = [(x, m) for x, m in nodes if F(-1) < x < cap]
    if name in ("U2_3", "U1_3"):
        require(degree == 3 and direction == "upper" and left == right == 1,
                "bad degree-3 upper endpoint pattern")
        require(len(interior) == 1 and interior[0][1] == 2,
                "degree-3 upper needs one doubled interior node")
        product_sign = -1
        pattern = "(t+1)(t-cap)(t-x)^2 <= 0"
    elif name == "L1_3":
        require(degree == 3 and direction == "lower" and left == right == 0,
                "bad degree-3 lower endpoint pattern")
        require(len(interior) == 2 and all(m == 2 for _, m in interior),
                "degree-3 lower needs two doubled interior nodes")
        product_sign = 1
        pattern = "(t-x1)^2(t-x2)^2 >= 0"
    elif name == "U1_4":
        require(degree == 4 and direction == "upper" and left == 0 and right == 1,
                "bad degree-4 upper endpoint pattern")
        require(len(interior) == 2 and all(m == 2 for _, m in interior),
                "degree-4 upper needs two doubled interior nodes")
        product_sign = -1
        pattern = "(t-cap)(t-x1)^2(t-x2)^2 <= 0"
    elif name == "L1_4":
        require(degree == 4 and direction == "lower" and left == 1 and right == 0,
                "bad degree-4 lower endpoint pattern")
        require(len(interior) == 2 and all(m == 2 for _, m in interior),
                "degree-4 lower needs (t+1) and two doubled interior nodes")
        product_sign = 1
        pattern = "(t+1)(t-x1)^2(t-x2)^2 >= 0"
    else:
        raise ValueError("unknown low-degree envelope pattern")
    require(product_sign == (-1 if direction == "upper" else 1),
            "remainder product has wrong side")
    derivative_order = order + count
    numerator = math.prod(range(1, 2 * derivative_order, 2))
    require(numerator > 0 and 2 - 2 * cap > 0,
            "Coulomb remainder derivative positivity failed")
    return dict(
        name=name,
        degree=degree,
        condition_count=count,
        remainder_product_sign=product_sign,
        remainder_product_pattern=pattern,
        coulomb_derivative_order=derivative_order,
        positive_coulomb_derivative_numerator=str(numerator),
        derivative_formula="phi^(j)(t)=(2j-1)!!*(2-2t)^(-j-1/2)>0",
        interval_includes_antipodal_endpoint=True,
    )


def generate_low_envelope(name, order, nodes, direction):
    nodes = normalized_conditions(nodes)
    controls = low_sign_controls(name, order, nodes, CAP, direction)
    previous = ctx.prec
    try:
        ctx.prec = BITS
        intervals, midpoints, matrix = coefficient_enclosure(order, nodes, BITS)
        rounded = [rounded_dyadic(x, DYADIC_BITS) for x in midpoints]
        errors = [max(abs(lo - q), abs(hi - q))
                  for (lo, hi), q in zip(intervals, rounded)]
        error_sum = sum(errors, F(0))
        correction = ceiling_dyadic(error_sum, DYADIC_BITS)
        coefficients = list(rounded)
        coefficients[0] += correction if direction == "upper" else -correction
        record = dict(
            name=name,
            order=order,
            direction=direction,
            cap=str(CAP),
            nodes=[[str(x), m] for x, m in nodes],
            bits=BITS,
            dyadic_bits=DYADIC_BITS,
            coefficients=list(map(str, coefficients)),
            rounded_coefficients=list(map(str, rounded)),
            constant_correction=str(correction),
            coefficient_error_sum=str(error_sum),
            sign_controls=controls,
            matrix_controls=matrix,
        )
    finally:
        ctx.prec = previous
    return record


def verify_low_envelope(record):
    name = record["name"]
    order = record["order"]
    direction = record["direction"]
    nodes = normalized_conditions(record["nodes"])
    require(rational(record["cap"]) == CAP, "cap changed")
    controls = low_sign_controls(name, order, nodes, CAP, direction)
    require(record["sign_controls"] == controls, "remainder controls changed")
    rounded = list(map(rational, record["rounded_coefficients"]))
    coefficients = list(map(rational, record["coefficients"]))
    correction = rational(record["constant_correction"])
    require(len(coefficients) == controls["condition_count"], "wrong coefficient count")
    require(correction >= 0, "negative rational correction")
    require(coefficients[1:] == rounded[1:], "nonconstant coefficient corrected")
    require(coefficients[0] == rounded[0] + (correction if direction == "upper" else -correction),
            "constant correction has wrong sign")
    require(all((1 << DYADIC_BITS) % x.denominator == 0
                for x in rounded + [correction]), "non-dyadic rounded data")
    previous = ctx.prec
    try:
        ctx.prec = BITS
        intervals, _, matrix = coefficient_enclosure(order, nodes, BITS)
        error_sum = sum((max(abs(lo - q), abs(hi - q))
                         for (lo, hi), q in zip(intervals, rounded)), F(0))
    finally:
        ctx.prec = previous
    require(correction >= error_sum, "correction misses fresh Arb enclosure")
    require(rational(record["coefficient_error_sum"]) == error_sum,
            "recorded coefficient error changed")
    require(record["matrix_controls"] == matrix, "exact confluent matrix changed")
    require(matrix["exact_inverse_identity_checked"] is True,
            "exact inverse identity not checked")
    return coefficients


def envelope_bundle(grid):
    u3 = F(grid["upper3"])
    l31, l32 = map(F, grid["lower3"])
    u41, u42 = map(F, grid["upper4"])
    l41, l42 = map(F, grid["lower4"])
    patterns = {
        "U2_3": (2, [(-1, 1), (u3, 2), (CAP, 1)], "upper"),
        "U1_3": (1, [(-1, 1), (u3, 2), (CAP, 1)], "upper"),
        "L1_3": (1, [(l31, 2), (l32, 2)], "lower"),
        "U1_4": (1, [(u41, 2), (u42, 2), (CAP, 1)], "upper"),
        "L1_4": (1, [(-1, 1), (l41, 2), (l42, 2)], "lower"),
    }
    records = {name: generate_low_envelope(name, order, nodes, direction)
               for name, (order, nodes, direction) in patterns.items()}
    coefficients = {name: verify_low_envelope(record)
                    for name, record in records.items()}
    return records, coefficients


def stability_majorants(envelopes):
    one, u, v, t = TP.ONE, TP.U, TP.V, TP.T
    add, mul, scale = TP.padd, TP.pmul, TP.pscale
    lift = lambda name, axis: univariate(envelopes[name], axis)
    d = add(one, mul(t, t), -1)
    h = mul(TP.DET, add(lift("U2_3", 0), lift("U2_3", 1)))
    for axis, variable in ((0, u), (1, v)):
        signed = add(mul(add(one, variable, -1), lift("U1_3", axis)),
                     mul(add(one, variable), lift("L1_3", axis)), -1)
        h = add(h, mul(d, signed), F(1, 2))
    h = add(h, mul(mul(d, add(one, t)), lift("L1_3", 2)), -PAIR_FACTOR)
    plus = scale(mul(d, lift("U1_4", 2)), PAIR_FACTOR)
    minus = scale(mul(d, lift("L1_4", 2)), -PAIR_FACTOR)
    for axis, variable, other in ((0, u, v), (1, v, u)):
        center = scale(add(add(scale(one, 2), mul(variable, variable), -1),
                           mul(t, t), -1), F(1, 2))
        difference = add(other, mul(variable, t), -1)
        positive = scale(add(center, difference), F(1, 2))
        negative = scale(add(center, difference, -1), F(1, 2))
        plus = add(plus, add(mul(lift("U1_4", axis), positive),
                              mul(lift("L1_4", axis), negative), -1))
        minus = add(minus, add(mul(lift("U1_4", axis), negative),
                                mul(lift("L1_4", axis), positive), -1))
    result = dict(Hessian=h, Rplus=plus, Rminus=minus)
    require(all(max(map(sum, p), default=0) <= 6 for p in result.values()),
            "low-degree majorant exceeds degree 6")
    require(all(p == {(b, a, c): x for (a, b, c), x in p.items()}
                for p in result.values()), "majorant lost u-v symmetry")
    return result


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    require(sys.platform == "linux" and ROOT.name == "General_N_20260920",
            "run numerical work only on the project GCP host")
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    ctx.threads = 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("functional")
    parser.add_argument("output")
    args = parser.parse_args()
    started = time.monotonic()
    functional_path = Path(args.functional)
    require(sha(functional_path) == EXPECTED_FUNCTIONAL_SHA256,
            "wrong frozen N16 final functional")
    data = json.loads(functional_path.read_text())
    require((data.get("N"), data.get("D")) == (N, D), "wrong N or D")
    rows = TP.sorted_triples(2 * D)
    require(len(data["functional"]) == len(rows), "functional coordinate count changed")
    mp.mp.dps = 160
    dual = list(map(mp.mpf, data["functional"]))

    root_path = ROOT / "cases/N16/proofs/stationary-root.json"
    root = json.loads(root_path.read_text())
    u, v = mp.findroot(lambda a, b: tuple(model.energy_jet(mp.sqrt, a, b).g),
                       (mp.mpf(root["u"]), mp.mpf(root["v"])),
                       tol=mp.mpf("1e-140"), maxsteps=50)
    nodes = model.node_values(mp.sqrt, u, v)
    contacts = list(nodes.values())
    require(len(contacts) == len(set(map(str, contacts))) == 12,
            "candidate does not have twelve distinct numerical contacts")
    require(all(-1 < x < mp.mpf(CAP.numerator) / CAP.denominator for x in contacts),
            "candidate contact outside proved cap interval")

    g = [mp.mpf(1)]
    for contact in contacts:
        g = mul1(g, [-contact, mp.mpf(1)])
    require(len(g) == 13 and abs(g[-1] - 1) == 0, "contact polynomial is not monic degree 12")
    g2 = mul1(g, g)
    require(len(g2) == 25 and abs(g2[-1] - 1) == 0, "contact square is not monic degree 24")
    g2t = univariate(g2, 2)

    ju = model.Jet(u, [mp.mpf(1), mp.mpf(0)])
    jv = model.Jet(v, [mp.mpf(0), mp.mpf(1)])
    candidate_nodes = model.node_values(lambda z: z.sqrt(mp.sqrt), ju, jv)
    candidate_functionals = functionals(candidate_nodes,
                                        triangle_counts(model.label_table()),
                                        rows, True)
    _, other_nodes, other_counts, antiprism_stationarity = antiprism()
    other = functionals(other_nodes, other_counts, rows)[0]
    require(max(other_nodes.values()) < mp.mpf(CAP.numerator) / CAP.denominator,
            "antiprism lies outside cap interval")

    results = []
    bundles = []
    for grid in GRIDS:
        records, coefficients = envelope_bundle(grid)
        bundles.append(dict(grid=grid, envelopes=records))
        majorants = stability_majorants(coefficients)
        for name, polynomial in majorants.items():
            ray = TP.pmul(g2t, polynomial)
            maximum_degree = max(map(sum, ray), default=0)
            require(maximum_degree <= 30, "contact-squared ray exceeds D15 degree")
            symmetric = TP.sym_rows(ray)
            column = [symmetric.get(row, mp.mpf(0)) for row in rows]
            pairing = mp.fdot(dual, column)
            dependencies = [mp.fdot(ell, column) for ell in candidate_functionals]
            require(max(map(abs, dependencies)) < mp.mpf("1e-90"),
                    "candidate value/gradient was not annihilated")
            aggregate = mp.fdot(other, column)
            require(aggregate > 0, "positive antiprism aggregate check failed")
            results.append(dict(
                grid=grid["name"],
                ray=name,
                maximum_total_degree=maximum_degree,
                raw_monomial_functional_pairing=str(pairing),
                strictly_negative=bool(pairing < 0),
                candidate_value_gradient_residuals=list(map(str, dependencies)),
                antiprism_aggregate=str(aggregate),
                nonzero_sorted_monomial_coordinates=sum(x != 0 for x in column),
                column=list(map(str, column)),
            ))
            print(json.dumps({k: value for k, value in results[-1].items()
                              if k != "column"}), flush=True)

    strict = [dict(grid=row["grid"], ray=row["ray"],
                   raw_monomial_functional_pairing=row["raw_monomial_functional_pairing"])
              for row in results if row["strictly_negative"]]
    source_paths = [
        Path(__file__), functional_path, root_path,
        ROOT / "cases/N16/experiments/tetra_model.py",
        ROOT / "cases/N16/experiments/prepare_stationary_coulomb.py",
        ROOT / "numerics/tp_core.py",
        ROOT / "numerics/pair_stability_envelopes.py",
    ]
    report = dict(
        format=FORMAT,
        N=N,
        D=D,
        proved_input_pair_cap=str(CAP),
        final_functional=str(functional_path),
        final_functional_sha256=sha(functional_path),
        functional_coordinate_basis="tp_core.sorted_triples(30), raw sorted-monomial coordinates",
        functional_coordinate_count=len(rows),
        functional_coordinate_basis_sha256=hashlib.sha256(
            json.dumps(rows, separators=(",", ":")).encode()).hexdigest(),
        contact_count=len(contacts),
        candidate_parameters=dict(u=str(u), v=str(v)),
        candidate_contacts={name: str(value) for name, value in nodes.items()},
        contact_polynomial_normalization="monic product over the twelve candidate contacts",
        contact_polynomial_coefficients=list(map(str, g)),
        multiplier="g(t)^2 before S3 symmetrization",
        envelope_bundles=bundles,
        exact_confluent_inverse_checks=True,
        outward_arb_coefficient_checks=True,
        exact_dyadic_correction_checks=True,
        rigorous_scalar_envelope_sides=True,
        pair_stability_factor=str(PAIR_FACTOR),
        global_validity_reason=(
            "Every scalar envelope holds on [-1,4/5]; Gram-domain coefficients in the "
            "H and signed-R majorants are nonnegative; multiplication by the real square "
            "g(t)^2 preserves nonnegativity. The endpoint -1 is included directly, so no "
            "factor (1+t) is needed for validity."
        ),
        results=results,
        strict_negative_raw_responses=strict,
        retained_transform_column_norm_computed=False,
        response_normalization=(
            "unnormalized raw pairing: monic g and the frozen sorted-monomial functional; "
            "no retained-coordinate transform norm"
        ),
        antiprism_stationarity_residual=str(antiprism_stationarity),
        numerical_response_screen_only=True,
        new_cap_proved=False,
        global_optimality_proved=False,
        elapsed_seconds=time.monotonic() - started,
        peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        source_sha256={str(path): sha(path) for path in source_paths},
    )
    Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(dict(
        output=args.output,
        strict_negative_raw_responses=strict,
        elapsed_seconds=report["elapsed_seconds"],
        peak_rss_kib=report["peak_rss_kib"],
        new_cap_proved=False,
    ), indent=2), flush=True)


if __name__ == "__main__":
    main()
