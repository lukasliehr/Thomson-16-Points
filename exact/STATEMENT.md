# What `check16.py` proves

*29 November 2026. Part of `N16/exact/` (see `README.md` there). This file states the theorem that the checker
implements, with its proof, and lists what a reader has to trust. Nothing of it is formalized (no Lean), and no person
has read it.*

Notation: `f(t) = (2 − 2t)^(−1/2)` (the Coulomb potential of two unit vectors with inner product `t`), `T_i` the
Chebyshev polynomials, `P_n` the Legendre polynomials (`P_n(1) = 1`).

## 1. Cells

A **cell** consists of

* classes `0, …, C − 1` with sizes `n_a ≥ 1`, `N = Σ n_a ≥ 3`;
* for every **pair type** `(a, b)`, `a ≤ b` (`a = b` only if `n_a ≥ 2`), a rational interval `[lo_ab, hi_ab]` with
  `lo_ab < hi_ab < 1`, and optionally a polynomial `extra_ab` with rational coefficients.

A **configuration of the cell** is a family of `N` unit vectors of `ℝ³`, `n_a` of them assigned to the class `a`, such
that for any two of them, `x` of class `a` and `y` of class `b`, the inner product `⟨x, y⟩` lies in `[lo_ab, hi_ab]`.
The **box coordinate** of a pair type is `x_ab(t) = (2t − lo_ab − hi_ab)/(hi_ab − lo_ab)`; it lies in `[−1, 1]` on the
cell. A **triple type** is a multiset `T = (a ≤ b ≤ c)` of classes in which no class occurs more often than it has
points.

The cells of `N16/cfg` are of this kind: `class_sizes`, `pair_bounds`, and `pair_extra` (which the certificate
replaces by exact rational polynomials, see Section 5).

## 2. Certificates

A certificate (format `N16-typed-cert-1`, a JSON file, possibly compressed with gzip) names a cell and holds the
following numbers. The data of the cell and `s0`, `s1` are rationals `p/q`; all other numbers are dyadic: every matrix
and every list of coefficients comes with an exponent `e`, and an integer `m` in it stands for `m / 2^e`.

| Key | Content | Meaning |
|---|---|---|
| `pairs[·].lo, hi, extra` | rationals | the cell (`extra`: coefficients of `1, t, t², …`) |
| `pairs[·].shares[c]` | Chebyshev coefficients | the **share** `p^c_ab(t) = Σ_j coef_j T_j(x_ab(t))`, for a class `c` that has a point besides the two of the pair |
| `pairs[·].s0, s1` | rationals | an interval that contains `√(2 − 2t)` for all `t ∈ [lo_ab, hi_ab]` (checked: `0 < s0`, `s0² ≤ 2 − 2 hi`, `s1² ≥ 2 − 2 lo`) |
| `pairs[·].minor.lo, .hi` | matrices `V` | sums of squares `σ(ξ) = Σ_columns (Σ_j V[j][col] T_j(ξ))²` of the minorant identity (Section 3, step 5) |
| `roots[·]`: `a, k, feats, Y` | matrix `Y`, one row per feature | the **rooted block** `F^a_k = Y Yᵀ` of the class `a` and the order `k ≥ 0`. A feature is `["g"]` (only for `k = 0`) or `[b, i]` |
| `zonal[·]`: `n, V` | matrix `V`, one row per class | the **two-point matrix** `C^(n) = V Vᵀ`, `n ≥ 1` |
| `triples[·]`: `t`, `blocks[·]`: `w, deg, U` | matrix `U`, one row per basis element | for the triple type `t` a sum of squares `σ = Σ_columns (Σ_p U[p][col] b_p)²` with the basis `b_p = T_i(x) T_j(y) T_k(z)`, `i + j + k ≤ deg`, and the weight `w` |

Every matrix `F`, `C^(n)` and every `σ` is positive semidefinite, respectively a sum of squares, **by its form**: the
file holds factors, never the matrices themselves. Blocks that are absent count as zero. There is nothing in a
certificate that could be false: the checker computes from it a number `B`, and Theorem 1 holds for that number
whatever the entries are. A badly rounded or meaningless certificate gives a small (useless) `B`, never a wrong one.

**Features.** For a root `x` of class `a` and another point `y` of class `b` with `u = ⟨x, y⟩`, the feature `[b', i]`
has the value `T_i(x_ab(u))` if `b' = b` and `0` otherwise; the feature `["g"]` has the value `1` at every `y` **and at
the root itself**. `φ^{a,k}(y)` is the vector of these values, and `ρ` is the vector with `1` at the features `g` and
`0` elsewhere.

**Weights of a triple type** `(a, b, c)` with the variables `u = ⟨x_a, x_b⟩`, `v = ⟨x_a, x_c⟩`, `t = ⟨x_b, x_c⟩` and
their box coordinates `x, y, z`: `one` = 1; `lo0, lo1, lo2` = `1 + x`, `1 + y`, `1 + z`; `hi0, hi1, hi2` = `1 − x`,
`1 − y`, `1 − z`; `det` = `1 + 2uvt − u² − v² − t²`. All are nonnegative at three points of a configuration of the
cell (the last one is the Gram determinant of three unit vectors).

## 3. What the checker computes

With the **kernels of the circle** `Q_0 = 1`, `Q_1(u, v, t) = t − uv`,
`Q_k = 2 Q_1 Q_{k−1} − (1 − u²)(1 − v²) Q_{k−2}`, the **rooted form** of a root of class `a` with endpoints of the
classes `b` and `c` is

    S_a(b, c)(u, v, t) = Σ_k Q_k(u, v, t) · φ^{a,k}_b(u)ᵀ F^a_k φ^{a,k}_c(v).

1. **Triple types.** For every triple type `T = (a, b, c)` the polynomial

       P_T = p^c_ab(u) + p^b_ac(v) + p^a_bc(t) − 2 [ S_a(b, c)(u, v, t) + S_b(a, c)(u, t, v) + S_c(a, b)(v, t, u) ] − Σ_blocks w · σ

   is expanded in the box coordinates `(x, y, z)`, and `c_T` is its constant coefficient in the basis
   `T_i(x) T_j(y) T_k(z)` minus the sum of the absolute values of all its other coefficients. So `P_T ≥ c_T` on
   `[−1, 1]³`. (If the identities of the program of `tby.py` held exactly, `P_T` would be a constant. What the solver
   and the rounding leave over is absorbed here.)
2. **Rooted diagonal.** `r_a = ρᵀ F^a_0 ρ` for every class.
3. **Two-point terms.** `z_n = Σ_a n_a C^(n)_aa`.
4. **Pair polynomials.** With `m_c(a, b) = n_c − [c = a] − [c = b]` and

       R_ab(t) = r_{a→b}(t) + r_{b→a}(t),    r_{a→b}(t) = 2 ρᵀ F^a_0 φ^{a,0}_b(t) + Σ_k (1 − t²)^k φ^{a,k}_b(t)ᵀ F^a_k φ^{a,k}_b(t),

   the pair polynomial is

       K_ab = Σ_c m_c(a, b) p^c_ab + R_ab − extra_ab + 2 Σ_n C^(n)_ab P_n.

5. **Minorant.** With `s = (s0 + s1)/2 + (s1 − s0)/2 · ξ` and `t = 1 − s²/2` the polynomial

       r(ξ) = 1 − s · K_ab(t) − (1 + ξ) σ_lo(ξ) − (1 − ξ) σ_hi(ξ)

   is expanded in the Chebyshev basis, `r_min` is its constant coefficient minus the sum of the absolute values of
   the others, and `ε_ab = max(0, −r_min)/s0`.
6. **The bound.** With the number of triples `N_T = Π_a binom(n_a, multiplicity of a in T)` and the number of pairs
   `N_ab` of a type,

       B = Σ_T N_T c_T − Σ_a n_a r_a − Σ_n z_n − Σ_ab N_ab ε_ab.

All of this is arithmetic with rational numbers (Python integers and fractions).

## 4. The theorem

**Theorem 1.** Let `B` be the number that `check16.py` computes from a certificate. Then every configuration of the
cell of the certificate satisfies

    Σ_{pairs {x, y}} ( f(⟨x, y⟩) + extra_{cl x, cl y}(⟨x, y⟩) )  ≥  B.

In particular, for a cell without added polynomials, `E ≥ B` on the cell; and for a cell with
`extra_ab(t) = −c (t − τ_ab)²` (the checker says so and prints `c`), `E − c Σ_pairs (t_xy − τ_xy)² ≥ B` on the cell.

*Proof.* Fix a configuration of the cell; all inner products of different points are below 1, so the points are
distinct and `f` is defined.

*(a) Rooted forms are nonnegative.* Let `x` be a point of class `a`, `e₁, e₂` an orthonormal basis of the plane
orthogonal to `x`, and `ζ_y = ⟨y, e₁⟩ + i ⟨y, e₂⟩` for the other points `y`. Then `|ζ_y|² = 1 − ⟨x, y⟩²` and
`Re(ζ_y ζ̄_z) = ⟨y, z⟩ − ⟨x, y⟩⟨x, z⟩`, and the recursion `Re(w^k) = 2 Re(w) Re(w^{k−1}) − |w|² Re(w^{k−2})` for
`w = ζ_y ζ̄_z` gives `Re(ζ_y^k ζ̄_z^k) = Q_k(⟨x, y⟩, ⟨x, z⟩, ⟨y, z⟩)`. For `k ≥ 0` put
`w_k(x) = [k = 0] ρ + Σ_{y ≠ x} φ^{a,k}(y) ζ_y^k`, a complex vector. Since `F^a_k = Y Yᵀ` is real and positive
semidefinite, `W_k(x) := w_k(x)* F^a_k w_k(x) ≥ 0`. Expanding the product, and sorting the terms by `y = z` and
`y ≠ z`:

    Σ_k W_k(x) = ρᵀ F^a_0 ρ + Σ_{y ≠ x} r_{a→cl y}(⟨x, y⟩) + Σ_{{y, z}, y ≠ z} 2 S_a(cl y, cl z)(⟨x, y⟩, ⟨x, z⟩, ⟨y, z⟩).      (1)

(`S_a(b, c)(u, v, t) = S_a(c, b)(v, u, t)` because `F` is symmetric, so the last sum does not depend on the order
within a pair `{y, z}`.)

*(b) Triples.* Take three points and name them `x₁, x₂, x₃` so that their classes are `a ≤ b ≤ c`. All weights are
nonnegative at `(u, v, t) = (⟨x₁, x₂⟩, ⟨x₁, x₃⟩, ⟨x₂, x₃⟩)` and every `σ` is a sum of squares, so by the definition
of `P_T` and step 1

    p^c_ab(u) + p^b_ac(v) + p^a_bc(t) − 2 [ S_a(b, c)(u, v, t) + S_b(a, c)(u, t, v) + S_c(a, b)(v, t, u) ] = P_T + Σ w σ ≥ c_T.      (2)

The left side is the same for every admissible naming of the three points (classes that are equal can be exchanged):
the three shares and the three rooted forms are permuted among themselves. Sum (2) over all triples of points. A pair
`{x, y}` of type `(a, b)` lies in `m_c(a, b)` triples whose third point has the class `c`, so the shares sum to
`Σ_pairs Σ_c m_c p^c_ab(⟨x, y⟩)`. The rooted forms sum to `Σ_x Σ_{{y,z}} 2 S_{cl x}(…)`, every point `x` being the root
once for every pair `{y, z}` of other points. Summing (1) over all points `x` (each unordered pair occurs with both
of its points as the root, which gives `R_ab = r_{a→b} + r_{b→a}`) and using (a),

    − Σ_x Σ_{{y,z}} 2 S = Σ_a n_a r_a + Σ_pairs R_ab(⟨x, y⟩) − Σ_x Σ_k W_k(x) ≤ Σ_a n_a r_a + Σ_pairs R_ab(⟨x, y⟩).

Hence

    Σ_pairs [ Σ_c m_c p^c_ab + R_ab ](⟨x, y⟩)  ≥  Σ_T N_T c_T − Σ_a n_a r_a.      (3)

*(c) Two-point terms (Lemma 8 of `STRATEGY.md`, without square roots).* Let `Y_nm`, `|m| ≤ n`, be real spherical
harmonics of degree `n`, orthonormal on the sphere; the addition theorem says
`P_n(⟨x, y⟩) = (4π/(2n + 1)) Σ_m Y_nm(x) Y_nm(y)`. With `s^m_a = Σ_{x of class a} Y_nm(x)`,

    Σ_{x, y} C^(n)_{cl x, cl y} P_n(⟨x, y⟩) = (4π/(2n + 1)) Σ_m (s^m)ᵀ C^(n) s^m ≥ 0

because `C^(n) = V Vᵀ` is positive semidefinite; the sum runs over all ordered pairs, `x = y` included. The terms
`x = y` are `Σ_a n_a C^(n)_aa = z_n`, the others are twice the sum over unordered pairs. Hence
`Σ_pairs 2 C^(n)_{cl x, cl y} P_n(⟨x, y⟩) ≥ −z_n`. (The matrix `C̃_ab = √(n_a n_b) C_ab` of `STRATEGY.md` is
positive semidefinite exactly when `C` is, and `trace C̃ = z_n`.)

*(d) Minorant.* Let `t ∈ [lo_ab, hi_ab]` and `s = √(2 − 2t)`. Then `s ∈ [s0, s1]` by the two inequalities that the
checker tests, so `ξ ∈ [−1, 1]`, `t = 1 − s²/2`, and by step 5
`1 − s K_ab(t) = (1 + ξ) σ_lo + (1 − ξ) σ_hi + r(ξ) ≥ r_min ≥ −ε_ab s0 ≥ −ε_ab s`. So `s (K_ab(t) − ε_ab) ≤ 1`, that is
`K_ab(t) − ε_ab ≤ 1/s = f(t)`.

*(e) Sum.* Adding (3) and (c) for all `n`, and the definition of `K_ab`:
`Σ_pairs (K_ab + extra_ab)(⟨x, y⟩) ≥ Σ_T N_T c_T − Σ_a n_a r_a − Σ_n z_n`. With (d),
`Σ_pairs (f + extra_ab) ≥ Σ_pairs (K_ab + extra_ab) − Σ_ab N_ab ε_ab ≥ B`. ∎

Remarks.

* The theorem needs no assumption on degrees: features, shares and sums of squares of any degree are allowed, and
  absent blocks are zero. The certificates of this folder use the shapes of `tby.py` (degree `D` for shares, features
  and sums of squares; `minor_deg` for the minorant; `zonal` for the two-point terms).
* Compared with the program of `tby.py`: the pair polynomial `H_ab`, the constants of the triple types and the link
  equations do not occur. `H_ab + extra_ab` is *defined* as `Σ_c m_c p^c_ab + R_ab`, and `c_T` is *computed*. The gauge
  of `tb2.py` (shares without constant coefficient) is not needed either.
* An invariant cell needs no special treatment: `symcert.py` writes the group average of the reduced solution as a
  certificate with all triple types, and the checker does not know that there is a group.
* How a certificate was found is irrelevant for the theorem. In particular the option `--sharp` of `symcert.py`
  (blocks that vanish on the moments of the centre of the penalty) is a device of the search: it makes the computed
  `B` equal to the value at the centre up to rounding, and the checker neither knows nor needs it.

## 5. What has to be trusted

1. **This proof** (Sections 3 and 4). It follows the proof of the typed bound for 11 points (kernels of the circle, a
   root with a feature of its own, shares) and Lemma 8; the absorbed remainders (steps 1 and 5) are elementary.
2. **`check16.py`**, 858 lines, standard library only: that it computes the `B` of Section 3. Evidence for it,
   none of which is a proof (`README.md` has the commands and the outputs):
   * `selftest16.py identity`: for random certificates (classes of several points, all kinds of features, two-point
     terms, added polynomials) and random configurations, the checker's polynomials `P_T` and `K_ab` agree with an
     evaluation from the geometry (tangent planes, Legendre polynomials) to 15 digits;
   * the bound agrees to 12 digits with the objective of the floating-point program after the repair;
   * `selftest16.py soundness`: on small solved cells the values at sampled configurations lie above the bound;
   * `selftest16.py fuzz`: damaged certificates give bounds below the value at a configuration of the cell, and
     malformed files are refused;
   * `spot16.py`: for the three inner cells the bound lies below the value at the centre configuration, computed with
     60 digits, by `1.0·10⁻¹³` to `1.6·10⁻¹³`. An error of the checker in the direction "bound too large" would have to
     be smaller than that to go unnoticed there.
3. **Python's integers and `fractions.Fraction`**; with `gmpy2` installed its rationals are used instead (flag
   `--pure` avoids them; both give the same number).
4. **The reading of the cell.** The checker prints the cell's data only in summary. `--cfg FILE` compares it with a
   configuration file of `N16/cfg`: class sizes and intervals must be equal as rational numbers. The added
   polynomials of the configuration files are floating-point numbers; the certificate has exact ones, of the form
   `−c (t − τ_ab)²` with `c` the intended rational penalty (`3/1000`, `3/200`) and `τ_ab` the centre of the
   configuration file rounded to a multiple of `2⁻⁴⁰`. The statement that is proved is the one with these `c` and
   `τ` (they are in the report of the checker); the difference to the floating-point polynomial is printed.

Not part of what is proved here: that a cell is the right cell for the argument of `STRATEGY.md` (for example that
`B(G*, 0.12)` is contained in the box of the certificate, or that the centre `τ` is close to the Gram matrix of the
configuration of the local theorem), the upper bound `Ẽ` for the least energy, and everything else of the route.
