# Independent review of the N16 scalar pair cutoff

The review covers `experiments/pair_localization.py`, the relevant exact
geometry in `experiments/tetra_model.py`, and the rational Bernstein
helper `cases/N07/experiments/certificate_localization.py`. The conclusion
is a separation bound on the entire energy sublevel
`E <= 92.911655303`, not a local or global minimality assertion.

The script first reruns `numerics/lb_verify.py` on the exact D8 certificate
and checks its SHA-256 hash. This establishes the minorant inequality and
the exact identity with positive matrices. In particular, for its
polynomial H and constant c, `E_H >= L = 120c`.

The exact dyadic centre in `proofs/stationary-root.json` supplies only a
competitor. Its stationarity is not used. Normalizing `(1,u,v)` and applying
the twelve cyclic-coordinate/even-sign symmetries gives unit vectors;
the four fixed tetrahedral vertices are also unit vectors. The symbolic
label table separates tetrahedron pairs, fixed/moving pairs, and pairs
in the moving orbit. Its signed quadratic coefficients give respectively
the tetrahedral value, four linear cross values, three half-turn values,
and four cyclic-permutation values in `node_values`. The multiplicities
are 6, four times 12, three times 6, and four times 12, totaling 120.
The exact table checks these counts. The Arb inequalities put every pair
value strictly between -1 and 1 and enclose the energy strictly below U.
Thus the competitor is collision-free and gives the claimed upper bound.

For every configuration with energy at most U, each nonnegative pair
defect `phi(t)-H(t)` is at most `Delta=U-L`. The script constructs exactly
`P(t)=1-(2-2t)(H(t)+Delta)^2`. Positivity on `[89/100,1]` implies
`|H(t)+Delta|<phi(t)` for `t<1`, so `phi(t)-H(t)>Delta` throughout the
excluded interval. No sign assumption on `H+Delta` is needed.

The helper substitutes `t=a+(b-a)s` using rational arithmetic. If the
resulting power coefficients are a_j, its Bernstein coefficient of index
i is `sum_{j<=i} a_j*binom(i,j)/binom(m,j)`. This is the exact change of
basis in degree m. Positive coefficients prove positivity by the
partition of unity. The midpoint de Casteljau recursion is also exact
and covers both halves whenever subdivision is needed. Here the returned
proof uses one interval and no subdivision. The manifest requires the
specific reported cutoff `89/100`, successful lower-certificate
verification, the exact U, and no global optimality claim.

The only source repair was to resolve the shared N7 helper import from
the repository root, so the declared auxiliary runner works without an
extra caller-supplied PYTHONPATH entry. No mathematical formula changed.
The earlier exploratory report remains in `experiments/logs/` with its
original source hash. The current registered report and log are
`proofs/pair_localization.report.json` and
`proofs/pair_localization.report.log`; the auxiliary runner records all current
source and command hashes.

No mathematical gap was found in the stated separation result.
