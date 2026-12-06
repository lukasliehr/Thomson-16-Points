# N = 16 tetrahedral research, 20 September 2026

The two-parameter candidate is now specified exactly as the unique stationary
point in a dyadic box. A separate interval verifier proves strict local
minimality modulo rotations. Global optimality is not yet established.

## Selection and primary sources

The [Cambridge Cluster Database](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html)
lists tetrahedral rotational symmetry for N=16 and octahedral rotational
symmetry for N=24. Its [N16 coordinate file](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/xyz/16.xyz)
agrees with the family below. The associated
[Wales–Ulker paper](https://www-wales.ch.cam.ac.uk/pdf/PRB.74.212101.2006.pdf)
reports numerical candidate minima, not rigorous global certificates.
The certificate method follows the three-point framework of
[Cohn and Woo](https://arxiv.org/abs/1103.0485), with exact reconstruction as
in the project's completed N32 case.

The analytic triage is:

| Candidate | Symmetry family | Free parameters | Pair values | Starting sharp half-degree |
|---|---|---:|---:|---:|
| N16 | tetrahedron + generic tetrahedral orbit | 2 | 12 | D=12 |
| N17 | two poles + three pentagons | 1 | 14 | D=13 |
| N24 | generic rotational-octahedral orbit | 2 | 16 | D=16 |

These contact counts are derived from orbit formulas, not a numerical
clustering threshold. N17 has thirteen interior contacts and the endpoint
-1. N16 and N24 have only interior contacts; the standard interpolation
adds one condition at -1. This makes N16 the smallest initial SDP among
these candidates. N22 is being investigated independently by the parent task.

## Exact family and its energy

Let `S={(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)}`. Define

```text
(a,b,c) = (1,u,v)/sqrt(1+u^2+v^2).
```

Take the four fixed vertices `s/sqrt(3)` for `s in S`, and all twelve points
obtained from `(a,b,c)` by cyclic coordinate permutations and the sign
changes in S. These twelve signed permutation matrices have determinant
one and preserve the configuration. Their two orbits have sizes 4 and 12,
with stabilizer orders 3 and 1.

The twelve pair values, with their unordered multiplicities, are:

- `-1/3`, multiplicity 6;
- `(s1*a+s2*b+s3*c)/sqrt(3)` for `s in S`, multiplicity 12 each;
- `2a^2-1, 2b^2-1, 2c^2-1`, multiplicity 6 each;
- `s1*a*b+s2*b*c+s3*c*a` for `s in S`, multiplicity 12 each.

The multiplicities sum to 120. Summing `(2-2t)^(-1/2)` with these weights
defines an explicit analytic function `E(u,v)`. The source
`experiments/tetra_model.py` constructs the full pair-label table using
integer polynomial coefficients and checks every group permutation against
it. Unit norms follow identically from the displayed normalization.

The stationary solution is approximately

```text
u =  0.368188624547887039621260196197843149755925149772977390710116465742...
v = -0.267416355433705475613025134335610688446058318748655277284398445320...
E = 92.911655302544943690723691923951042198452464041432594654645150541361...
```

The exact definition uses the dyadic center in `proofs/stationary-root.json`
and a closed parameter box of radius `2^(-300)` in each coordinate.
The numerical proposal is not itself a certificate.

## Root existence, full stationarity and local stability

`experiments/verify_stationary.py` evaluates the gradient and Hessian of E
by second-order automatic differentiation in Arb. Let `F=grad E`, let x0
be the exact dyadic center, and let C be the accepted dyadic inverse proposal.
It proves, on the whole box X of radius r,

```text
q = ||I-C F'(X)||_infinity < 1,
||C F(x0)||_infinity + q*r < r.
```

Thus the map `x -> x-C F(x)` is a contraction taking X strictly inside
itself. It has a unique fixed point, and C is invertible because `C F'(x)`
is within norm one of the identity. The fixed point is the unique stationary
parameter pair in X.

At a fixed tetrahedral vertex, the order-three stabilizer rotates its tangent
plane nontrivially, so the invariant tangential force vanishes. On the
twelve-point orbit, group invariance makes all forces transforms of the
force at `(a,b,c)`. Differentiating E along u and v gives twelve times the
two tangent components of that force. The chart `(1,u,v)/sqrt(1+u^2+v^2)`
has rank two, so the two root equations make this force vanish too.
This proves stationarity in the full configuration space, rather than only
within a symmetry ansatz.

For each pair put `d=x_i-x_j`, `r=|d|` and
`A=3dd^T/r^5-I/r^3`. In orthonormal tangent frames the Riemannian Hessian
has diagonal pair contribution `T_i^T A T_i+I/(2r)` and off-diagonal
contribution `-T_i^T A T_j`. The verifier encloses the full Hessian on the
parameter box. Removing fixed tangent coordinates `[0,1,3]` leaves a 29 by
29 principal minor with all interval LDL pivots positive. The corresponding
three infinitesimal rotation rows have nonzero determinant. At the stationary
root, rotational invariance puts the rotation directions in the Hessian
kernel. The retained coordinate space is transverse to them, so positivity
of the minor proves strict local minimality modulo rotations.

The verifier passed at 768 bits. An independent source review and GCP rerun
at 1024 bits also passed; see `proofs/independent_review.md` and
`proofs/local_independent_1024.report.json`. It uses only the standard library
and python-flint. The saved primary report is `proofs/local_stationary.report.json`.

## Initial sharp-face dimensions

At D=12 the minorant has double contact at all twelve pair values and one
condition at -1, hence degree at most 24. Its remainder is a positive
25th derivative times `(t+1)` and twelve squared factors. It is therefore
a global minorant on `[-1,1)`.

The numerical face scan finds 263 ordered triangle types and 6,857 symmetric
matrix coordinates after projection. The nonzero SOS face orders are
`(52,12,64,67,34,17,8)`. The coefficient map has 575 rows. Three exact row
dependencies are expected: evaluation on the candidate and its two parameter
derivatives at the stationary root. The scans give:

| D | Coefficient rows | Retained rank | Gram coordinates | Numerical margin |
|---:|---:|---:|---:|---:|
| 12 | 575 | 572 | 6,857 | -1.16959e-4 (pdFEAS) |
| 13 | 710 | 707 | 19,201 | -1.32809e-5 (pdOPT) |
| 14 | 865 | 862 | 42,090 | -5.00898e-6 (pdOPT) |

At D13 the solver's normalized residual is `1.14e-15` and its duality gap
is `4.09e-13`; the two-core run took 150 seconds. At D14 the smallest retained
singular value is `9.99e-11`, followed by three values near `1.24e-15`.
The D14 four-core solve took 209 seconds, used at most 12.3 GiB, and returned
a retained-equation residual `9.34e-16` and duality gap `3.70e-13`.
These are search diagnostics. A negative numerical margin proves neither
global suboptimality nor impossibility of a higher-degree certificate.
All floating rank and solver results remain exploratory.

## Analytic minorant reduction and additional localizers

At D14, write every polynomial sharp at the twelve interior pair values as
`H23+W24*q`, where H23 interpolates the Coulomb function and its derivative
at all contacts, `W24=product(t-contact)^2`, and `degree(q)<=4`. For any
positive functional on these five q coefficients, a positive three-node
Gauss--Radau formula including -1 bounds the functional on all admissible q.
The bound is attained by the degree-28 Hermite minorant with the twelve
double contacts, a simple condition at -1, and two additional double nodes.
Thus this gives the exact analytic support optimization once the functional
and quadrature are certified; the present extraction is only numerical.

`experiments/minorant_best_response.py` recovered the D14 numerical dual
target as `-5.0089752676e-6`, consistent with the primal margin. The Radau
nodes are `(-1,0.6071615982,0.9635362751)`, all weights are positive, and the
support maximum over all sharp degree-28 minorants is `-4.9824678879e-6`.
Changing the minorant alone therefore does not overcome this numerical
dual. The script does not claim rigorous infeasibility.

The next bounded diagnostic is `experiments/probe_localizers.py`: it tests
the nonnegative Gram scalar forms `3+2(u+v+t)` and `3+2(u-v-t)`, together
with `det(Gram)*(1+u)` and `det(Gram)*(1-u)`. Their projected negative dual
eigenvectors propose additional scalar SOS directions. Original SOS weights
serve as a control for numerical coefficient reconstruction and scaling.

The D14 controls have minimum eigenvalue about `-1.91e-11`, much smaller
than the new determinant-product cuts: `det*(1+u)` reaches `-1.87e-6`
and `det*(1-u)` reaches `-3.77e-6`, with thirteen exported negative
directions altogether. The Gram scalar forms are positive, as are the
tested weights `det*(1-u^2)`, `(1-v^2)*(1-t^2)`, and
`(1+u)*(1+v)*(1+t)` and `(1-u)*(1-v)*(1-t)`.
No new SDP was launched from these atoms: analogous N14/N17 scalar-cut
runs produced very little improvement, so further structural analysis
takes priority over an expensive repeat.

## Reproduction

All mathematical computations ran on the GCP worker. From the repository
root, with `PYTHONPATH=numerics:cases/N16/experiments`, run

```sh
python cases/N16/experiments/propose_stationary.py cases/N16/work/research-20260920/stationary-root.json
python cases/N16/experiments/verify_stationary.py cases/N16/proofs/stationary-root.json cases/N16/proofs/local_stationary.report.json
python cases/N16/experiments/prepare_face.py 12 cases/N16/proofs/stationary-root.json cases/N16/work/research-20260920/face-D12.pkl
```

The preparation uses two BLAS threads and is capped at 8 GiB. No optimization
result is accepted as a proof without exact reconstruction and independent
verification.
