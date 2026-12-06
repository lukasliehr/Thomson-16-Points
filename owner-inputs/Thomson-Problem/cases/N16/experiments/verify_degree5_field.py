"""Exact analytic controls for the N16 degree-five stationary field.

The checks establish the tetrahedral harmonic identity, the Coulomb product
rule, the signed split identities, the rational tangent-speed bound, and the
degree budget.  They do not construct an SDP or prove global optimality.
"""
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import sympy as sp

import tetra_model as model


SIGNS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))


def _remainder_on_sphere(expr, variables):
    """Reduce a polynomial by the unit-sphere equations, exactly.

    The two constraints have distinct leading variables, so successive monic
    univariate remainders give the same normal form as Groebner reduction.
    This is deliberately used below instead of cancelling a pre-factored
    expression.  It therefore checks the tangent projection on the constraint
    variety rather than repeating the claimed identity.
    """
    a, b, c, x, y, z = variables
    parameter = a*a + b*b + c*c - 1
    sphere = x*x + y*y + z*z - 1
    reduced = sp.Poly(sp.expand(expr), c, domain='EX').rem(
        sp.Poly(parameter, c, domain='EX')).as_expr()
    reduced = sp.Poly(sp.expand(reduced), z, domain='EX').rem(
        sp.Poly(sphere, z, domain='EX')).as_expr()
    return sp.expand(reduced)


def orbit_moment_controls():
    """Derive the third and fifth moments from the actual 4+12 orbit.

    The moving orbit is kept symbolic.  The only parameter relation used is
    a^2+b^2+c^2=1, and the only field constraint used is x^2+y^2+z^2=1.
    """
    a, b, c, x, y, z = sp.symbols('a b c x y z')
    abc = (a, b, c)
    fixed = [tuple(sp.Rational(s[j], 1)/sp.sqrt(3) for j in range(3))
             for s in SIGNS]
    moving = [tuple(s[j] * abc[(j + shift) % 3]
                    for j in range(3))
              for shift in range(3) for s in SIGNS]
    orbit = fixed + moving
    linear = lambda p: sum(p[j] * (x, y, z)[j] for j in range(3))
    s3 = sp.expand(sum(linear(p)**3 for p in orbit))
    s5 = sp.expand(sum(linear(p)**5 for p in orbit))
    moment = sp.expand(sum(p[0] * p[1] * p[2] for p in orbit))
    sphere_x = x*x + y*y + z*z
    assert sp.expand(s3 - 6*moment*x*y*z) == 0
    fifth_defect = sp.expand(s5 - sp.Rational(10, 9)*s3*sphere_x)
    assert _remainder_on_sphere(
        fifth_defect, (a, b, c, x, y, z)) == 0

    # This is the actual tangential-gradient check.  The Euclidean gradient
    # is generally nonzero; its projection vanishes only after both sphere
    # constraints are imposed.
    field_defect = sp.expand(s5/5 - sp.Rational(2, 9)*s3)
    gradient = [sp.expand(sp.diff(field_defect, q)) for q in (x, y, z)]
    radial = sp.expand(x*gradient[0] + y*gradient[1] + z*gradient[2])
    projected_numerator = [sp.expand(sphere_x*g - q*radial)
                           for q, g in zip((x, y, z), gradient)]
    assert any(g != 0 for g in gradient)
    assert any(p != 0 for p in projected_numerator)
    assert all(_remainder_on_sphere(p, (a, b, c, x, y, z)) == 0
               for p in projected_numerator)
    return {
        'derived_moment': 'M=sum_orbit(z1*z2*z3), S3=6*M*x*y*z',
        'derived_fifth_relation':
            'S5-(10/9)*S3*(x^2+y^2+z^2)=0 modulo a^2+b^2+c^2-1',
        'parameter_constraint': 'a^2+b^2+c^2=1',
        'field_constraint': 'x^2+y^2+z^2=1',
        'euclidean_gradient_nonzero': True,
        'tangent_projection_zero_on_constraints': True,
        'projection_method':
            '(x^2+y^2+z^2) grad(F)-x (x.grad(F)) modulo both constraints',
    }


def model_controls():
    """Check the orbit table and proper tetrahedral action in tetra_model.py."""
    table = model.label_table()
    actual = {label: sum(table[i][j] == label
                         for i in range(model.N) for j in range(i))
              for label in model.LABELS}
    assert actual == dict(zip(model.LABELS, model.COUNTS))
    assert sum(actual.values()) == model.N * (model.N - 1) // 2
    action = model.symmetry_permutations()
    assert len(action) == 12 and len({tuple(p) for p in action}) == 12
    return {
        'orbit_sizes': [4, 12],
        'pair_multiplicities': actual,
        'ordered_pair_count': model.N * (model.N - 1) // 2,
        'proper_tetrahedral_group_order': len(action),
    }


def speed_cover():
    """Positive Bernstein cover for 1/100-z^2(z-2/3)^2(1-z)."""
    coefficients = [F(1, 100), F(0), -F(4, 9), F(16, 9), -F(7, 3), F(1)]
    degree = len(coefficients) - 1
    initial = [sum(coefficients[j] * F(math.comb(i, j), math.comb(degree, j))
                    for j in range(i + 1)) for i in range(degree + 1)]
    stack = [(F(0), F(1), initial, 0)]
    leaves = []
    while stack:
        lo, hi, coeff, depth = stack.pop()
        if min(coeff) > 0:
            leaves.append({'interval': [str(lo), str(hi)],
                           'lower': str(min(coeff))})
            continue
        assert depth < 30
        cur = coeff
        left, right = [cur[0]], [cur[-1]]
        while len(cur) > 1:
            cur = [(a + b) / 2 for a, b in zip(cur[:-1], cur[1:])]
            left.append(cur[0])
            right.append(cur[-1])
        mid = (lo + hi) / 2
        stack.extend([(mid, hi, right[::-1], depth + 1),
                      (lo, mid, left, depth + 1)])
    leaves.sort(key=lambda item: F(item['interval'][0]) )
    assert leaves[0]['interval'][0] == '0'
    assert leaves[-1]['interval'][1] == '1'
    for left, right in zip(leaves, leaves[1:]):
        assert left['interval'][1] == right['interval'][0]
    assert all(F(item['lower']) > 0 for item in leaves)
    return leaves


def coulomb_product_controls():
    """Derive the distance-variable identities used by the envelopes.

    The envelope polynomials approximate ``phi'(t)`` for
    ``phi(t)=(2-2*t)**(-1/2)``.  Writing the positive distance variable
    ``d=2(1-t)`` makes the differentiation rule independent of any claimed
    interpolation identity.
    """
    distance = sp.symbols('distance', positive=True)
    derivative = distance ** (-sp.Rational(1, 2))
    coefficient = sp.Integer(1)
    for order in range(7):
        expected = coefficient * distance ** (-order - sp.Rational(1, 2))
        assert sp.simplify(derivative - expected) == 0
        derivative = sp.simplify(-2 * sp.diff(derivative, distance))
        coefficient *= 2 * (order + 1) - 1
    phi = distance ** (-sp.Rational(1, 2))
    phi_prime = distance ** (-sp.Rational(3, 2))
    assert sp.simplify(distance * phi_prime - phi) == 0
    return {
        'coulomb_distance_variable': 'd=2(1-t)>0, phi=d^(-1/2)',
        'coulomb_derivative_formula':
            'd^n phi/dt^n=(2n-1)!! d^(-n-1/2), checked for 0<=n<=6',
        'coulomb_product_rule':
            'd phi_prime=phi, hence 2(1-t) phi_prime(t)=phi(t)',
    }


def signed_bound_controls():
    """Check the signed majorant decompositions used by both columns.

    These identities only claim nonnegativity after imposing the envelope
    inequalities ``L <= phi <= U`` and the geometric split ``P,Q >= 0``.
    The signed aggregate columns themselves are not asserted pointwise
    nonnegative.
    """
    L, U, phi_t = sp.symbols('L U phi_t')
    A = sp.symbols('A')
    P = sp.Rational(1, 10) + A / 2
    Q = sp.Rational(1, 10) - A / 2
    Bplus = U * P - L * Q
    Bminus = U * Q - L * P
    assert sp.expand(Bplus - phi_t * A
                     - ((U - phi_t) * P + (phi_t - L) * Q)) == 0
    assert sp.expand(Bminus + phi_t * A
                     - ((U - phi_t) * Q + (phi_t - L) * P)) == 0

    u = sp.symbols('u')
    g = u**4 - sp.Rational(2, 3) * u**2
    hp = u**4 * (1 - u*u)
    hq = sp.Rational(2, 3) * u*u * (1 - u*u)
    assert sp.expand(g * (1 - u*u) - (hp - hq)) == 0
    anchor_plus = U * hp - L * hq
    anchor_minus = U * hq - L * hp
    assert sp.expand(anchor_plus - phi_t * (hp - hq)
                     - ((U - phi_t) * hp + (phi_t - L) * hq)) == 0
    assert sp.expand(anchor_minus + phi_t * (hp - hq)
                     - ((U - phi_t) * hq + (phi_t - L) * hp)) == 0
    return {
        'signed_bound_decomposition_verified': True,
        'pointwise_signed_nonnegativity_claim': False,
        'off_diagonal_decomposition':
            'UP-LQ=phi*A+(U-phi)P+(phi-L)Q; '
            'UQ-LP=-phi*A+(U-phi)Q+(phi-L)P',
        'anchor_decomposition':
            'U*hp-L*hq=phi*(hp-hq)+(U-phi)hp+(phi-L)hq; '
            'U*hq-L*hp=-phi*(hp-hq)+(U-phi)hq+(phi-L)hp',
    }


def exact_controls():
    x, y, z, M, u, v, t = sp.symbols('x y z M u v t')
    moment_controls = orbit_moment_controls()
    coulomb_controls = coulomb_product_controls()
    signed_controls = signed_bound_controls()
    geometry_controls = model_controls()
    s2 = x*x + y*y + z*z
    g = lambda q: q**4 - sp.Rational(2, 3)*q**2
    A = g(u)*(v-u*t) + g(v)*(u-v*t)
    P = sp.Rational(1, 10) + A/2
    Q = sp.Rational(1, 10) - A/2
    assert sp.expand(P-Q-A) == 0
    assert sp.expand(g(u)*(1-u*u) -
                     (u**4*(1-u*u)-sp.Rational(2, 3)*u*u*(1-u*u))) == 0
    # The Gram determinant is exactly the squared tangent-coordinate bound
    # used by the splitter.  This is the missing link between the one-variable
    # speed cover and nonnegative P,Q on the feasible three-point domain.
    gram = 1 + 2*u*v*t - u*u - v*v - t*t
    tangent_square = (1-u*u)*(1-t*t) - (v-u*t)**2
    assert sp.expand(gram-tangent_square) == 0
    assert sp.expand((1-v*v)*(1-t*t) - (u-v*t)**2 - gram) == 0
    assert sp.expand(A - (P-Q)) == 0
    hp = u**4 * (1-u*u)
    hq = sp.Rational(2, 3) * u*u * (1-u*u)
    assert sp.expand(g(u)*(1-u*u) - (hp-hq)) == 0
    contacts = len(model.LABELS)
    envelope_degree = 2*contacts + 1 - 1
    geometric_degree = sp.Poly(A, u, v, t).total_degree()
    assert contacts == 12
    assert envelope_degree == 24
    assert geometric_degree == 6
    assert envelope_degree + geometric_degree == 30 == 2*15
    return {
        'tetrahedral_moment_identity': moment_controls['derived_moment'],
        'fifth_moment_derivation': moment_controls['derived_fifth_relation'],
        'stationary_field_identity':
            'tangent projection of W[t^4-(2/3)t^2] is zero on S^2',
        'tangent_projection_check': moment_controls,
        'tetra_model_check': geometry_controls,
        'coulomb_split_identity': 'P-Q=A with P=1/10+A/2, Q=1/10-A/2',
        **coulomb_controls,
        **signed_controls,
        'gram_tangent_identity':
            'Gamma=(1-u^2)(1-t^2)-(v-u*t)^2'
            '= (1-v^2)(1-t^2)-(u-v*t)^2',
        'splitter_nonnegative_factors':
            'P,Q from |A|<=1/5; anchor g(u)(1-u^2)=hp-hq with '
            'hp=u^4(1-u^2), hq=(2/3)u^2(1-u^2)',
        'tangent_speed_bound': '|t^2(t^2-2/3)sqrt(1-t^2)|<1/10',
        'interior_contacts': contacts,
        'hermite_conditions_per_envelope': 2*contacts + 1,
        'hermite_contact_multiplicity': 2,
        'hermite_endpoint_conditions': 1,
        'envelope_degree': envelope_degree,
        'geometric_factor_degree': geometric_degree,
        'total_degree': envelope_degree + geometric_degree,
        'degree_budget': '30=2*15',
    }


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('output')
    args = ap.parse_args()
    controls = exact_controls()
    cover = speed_cover()
    assert len(cover) == 4
    report = dict(N=16, D=15, analytic_reduction_certified=True,
                  signed_bound_decomposition_verified=controls[
                      'signed_bound_decomposition_verified'],
                  pointwise_signed_nonnegativity_claim=controls[
                      'pointwise_signed_nonnegativity_claim'],
                  exact_algebraic_controls=controls,
                  exact_speed_cover=cover,
                  global_optimality_proved=False,
                  scope='Exact tetrahedral harmonic and split identities; no SDP or global proof',
                  source_sha256={})
    root = Path(__file__).resolve().parents[3]
    sources = [Path(__file__),
               root/'cases/N16/experiments/degree5_field.md',
               root/'cases/N16/experiments/tetra_model.py']
    report['source_sha256'] = {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sources}
    Path(args.output).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
