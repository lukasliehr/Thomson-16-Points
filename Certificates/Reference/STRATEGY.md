# Strategy for the Thomson problem with 16 points on S²

*Session of 27 and 28 November 2026. Labels: **[P]** proved (complete argument written here or cited), **[V]** verified in exact
or interval arithmetic (by the owner, cited), **[N]** numerical (floating point; evidence only). Every number computed in
this session is [N]. Records: `rec/`, logs: `logs/`, programs: `src/` (see `README.md`).*

Notation. `t_ij = ⟨x_i, x_j⟩`, `f(t) = (2 − 2t)^(−1/2)`, `E = Σ_{i<j} f(t_ij)`, `U_i = Σ_{j≠i} f(t_ij)`. `X*` is the candidate,
`E* = E(X*)`, `Ẽ = 92.911655303 > E*`. `G(X)` is the Gram matrix of a labelled configuration, `G* = G(X*)`. A *cell* is a
product of intervals for the 120 inner products of a labelled configuration (or of some labelled points and a class of
unlabelled ones); `B(G, δ)` is the box of half-width `δ` around `G`. `D` is the degree of a typed three-point bound
(`D = 6`: the bound of the Lean proof for 11 points), `K` the half-degree of an untyped one.

> **Addendum, 28 November 2026** (added by the main session after the study had ended; floating point, [N]). The two
> solves of degree 6 without symmetry that were still running when this file was written (Sections 4.5 and 4.6) have
> finished. Both came out as the text below expects. The text is unchanged and still calls them "running".
>
> | solve | least energy of the cell − `E*` | bound − `E*` (corrected for the residuals) | status, solve time, memory |
> |---|---|---|---|
> | the worst of the 23 torn cells between the two copies (`rec/torn-r030-r-30-b120-q05_11-D6.json`) | +0.00321 | +0.003214 (+0.003206) | Solved@1e-08; 6,693 s; 12.2 GB |
> | the slab inside `B(G*, 0.12)`, started as a timing test (`rec/slab-star-p+0002p-d060-o120.json`) | +0.00098 | +0.001012 (+0.000919) | NumericalError after 36 iterations; 8,481 s; 12.2 GB |
>
> What follows from them:
>
> * The torn cell with the least energy is excluded by one certificate, and its bound equals its least energy: on this
>   cell the bound of degree 6 has no gap. The other 22 torn cells (least energies up to +0.0046), the slabs further
>   out and the neighbour cells were not solved.
> * A solve of degree 6 with 16 labelled points and no symmetry took 1.9 and 2.4 hours on one thread, against the
>   3 hours that Section 3.5 uses.
> * The slab solve stopped with a numerical error. Its value is 3·10⁻⁵ above the least energy of its cell and its
>   corrected value is below it, so it is accurate to about 10⁻⁴ only (risk 7 of Section 5).

> **Second addendum, 29 November 2026** (added by the session that carried out step 3 of Section 6; floating point, [N]).
> The enumeration up to 12 labelled points was run with real solves; the account is the new Section 7 at the end.
> **Its gate is not met.** With the bound and the threshold of Section 3 about 1.07 million states (± 0.27 million;
> 0.92 million patterns) are not excluded at 12 labelled points, where Section 3.5 expects some thousands of graphs
> (21,000 states in the units of the run). The levels up to 7 are complete (2,789 kept states at level 7); the levels 8
> to 12 are estimates from a random part of the family.
>
> What this changes in the text below, which is otherwise unchanged:
>
> * The counts and costs of the enumeration in Sections 0, 3.5, 3.6 and 6 do not hold. A complete run up to 12 points
>   would take 6·10⁴ to 2.5·10⁵ CPU-hours instead of 540, and the levels 13 to 16 about 10⁶ (2·10⁵ to 5·10⁶,
>   extrapolated) instead of 6,900 (7.8).
> * The reasons are in 7.5. On cells with several closed points of low degree the bound of degree 4 is 0.3 and more
>   below the least energy, not 0.13 to 0.19 as on the cells of 4.4. And the walks behind 3.5 miss 5 to 20 times as
>   many low patterns as they meet, not 2.5 times.
> * Of the other choices measured (7.6, 7.7): degree 6 as the deciding bound leaves about 90,000 states at 12
>   points. A contact threshold of 1/5 with a first point of least degree leaves 28,000 ± 9,000, and that family has
>   stopped growing (0.87 from 11 to 12 points). Both together leave about 3,000 states at 9 points, 2,000 ± 1,200 at 11
>   and none of 30 sampled states at 12 (below 2,700 to 8,000): the only combination measured whose families are in the
>   thousands. It is not the enumeration of Section 3. Its levels 13 to 16 were not run, and the top of the proof is not
>   available at that threshold (7.9).
> * Step 4 of Section 6 should not be started as it stands (7.9).

> **Third addendum, 30 November 2026, 07:05** (same session as the second; floating point, [N]; an interim state). After
> the owner had allowed the whole server, the contact threshold was scanned and the way the solves are run was
> measured; the account is the new Section 8 at the end.
>
> * **The first complete level of the enumeration at θ = 3/10 is done: level 8 has 1,809 kept states** (1,614
>   patterns; 46 process-hours), among them the five states of the candidate. Nothing beyond it is started: that
>   waits for the owner's word (8.6).
> * With real solves of degree 6 on random parts the families do not differ within their errors for θ = 1/5, 1/4 and
>   3/10: about 1,500 states at 8 points (the random parts were 11 to 26 % low against the complete level), 3,000 at 9
>   and 3,000 to 4,500 at 10 (errors of 5 to 45 %). At 11 points the random part at θ = 3/10 has 2,314 ± 944 with real
>   solves; above that there is only a forecast from solves of degree 4 (1,300 states at 12 points; a second random
>   part has 2.6 times the first at 11). θ = 3/20 is worse; θ = 7/20 is larger at 10 and 11 points. **My choice of
>   the threshold is 3/10** (8.6): the cost does not decide between 1/5, 1/4 and 3/10, and the top level favours the
>   highest.
> * With 13 labelled points degree 6 gains 0.03 to 0.08 over degree 4 and the family all but ends: of the 12 states
>   that the forecast keeps there, real solves exclude 9, and the forecast has no state left at 15 points. The kept
>   states of the random parts with 8 to 14 points are not states of the candidate (which has 1 to 7 per level).
> * The enumeration with real solves is reckoned at 10,000 to 15,000 process-hours for the levels 9 to 13 (eleven to
>   sixteen days of the whole machine), and at up to about 25,000 if the second random part is right. Measured so
>   far: 0.075, 0.10, 0.35 and 0.87 process-hours per kept state of the level below for the levels 8, 9, 10 and 11;
>   the levels 12 and 13 are running on the random part. Neither degree 8 on small patterns nor deciding a candidate
>   by a smaller sub-pattern first brings the cost down; setting the limit for the second degree level by level saves
>   of the order of one per cent.
> * A solve of the enumeration now leads to an exact certificate: the solver's solution of an excluding solve is
>   kept, `exact/mkcert.py` makes a certificate from it without solving again, and `exact/check16.py` accepts it; tried
>   on five patterns, among them the smallest margins on record (8.4).
> * The machine is fastest with 32 to 48 single-thread solves at a time, not with 64; no setting of the solver gains
>   anything; more threads per solve help only where memory limits the number of solves (12 and more points); the
>   driver now decides with two degrees and can forecast the family of degree 6 from solves of degree 4.
> * Section 8 changes nothing in the text below; it continues 7.6 and 7.9.

> **Fourth addendum, 30 November 2026, 16:10** (same session; floating point, [N], in part with sampled conditions; an
> interim state). The owner asked for an attack on the computing time; the account is the new Section 9 at the end.
>
> * **No reduction by a large factor was found; the estimate of 8.4 stands** (10,000 to 15,000 process-hours for the
>   levels 9 to 13, two weeks of the whole machine, up to four).
> * The kept states at 8 and 10 labelled points are cells whose best configuration is 0.1 to 0.3 above `E*` (one in
>   ten within 0.05). The bounds do not see that until 11 to 13 points are labelled, and the missing part is in the
>   free points, not in the labelled geometry (9.2).
> * A new bound with kernels of degree 6 to 10 and sampled conditions, with its own solver, gains 0.1 to 0.25 on small
>   patterns but stops just below `E*` on those cells, like the typed bound. A hybrid of both kinds of kernels at
>   degree 8 puts three of four such cells at `E* + 0.02` to `+ 0.05`; its survey was running at 16:10. If it holds,
>   a filter at 8 points could save a factor 2 to 3, at the price of a new kind of certificate (9.6, 9.7).
> * Measured and of no use: a degree per pair in the typed bound, lean variants of the new bound, splitting the
>   intervals of a cell, a lemma on the number of contact neighbours, the choice of the next point of the chain (9.5).
> * Level 12 on the random part (10:00): 20 live states, 571 ± 224 kept states. The random part was stopped by me in
>   its level 13 at 11:09 with 18 solves open, to free memory for the attack.
> * Section 9 changes nothing in the text below.

> **Fifth addendum, 30 November 2026, 20:25** (same session; floating point, [N], in part with sampled conditions). The
> attack of Section 9 is closed, and Section 9 is rewritten where the fourth addendum was open.
>
> * **The possibility of a factor 2 to 3 named in the fourth addendum does not exist. The estimate of 8.4 stands:
>   10,000 to 15,000 process-hours for the levels 9 to 13, two weeks of the whole machine, up to four.**
> * The reason is a measurement that needs no new bound (9.2, `red/proxylin.py`): the states of the levels 10 to 12
>   descend from the few states of level 8 whose cells reach within 0.05 of `E*`. A tenth of the states of level 8
>   carries 45 % of level 10, 64 % of level 11 and 90 % of level 12. A filter at 8 points that excluded *every* cell
>   whose best configuration is 0.14 or more above `E*` (61 % of the states) would remove 25 %, 17 % and 0 % of these
>   levels: a fifth of the time, for solves that cost more than that.
> * The hybrid bound itself does what the three cells suggested: of 14 cells with 8 points it ends above `E*` on three
>   (best configurations 0.20 to 0.34 above `E*`), stays positive but unfinished on nine, and keeps the two cells within
>   0.035. But a solve takes three to four hours and more, and my solver broke off for numerical reasons in 8 of the
>   14. I stopped the survey at 20:16 with 10 of its 44 verdicts.
> * Nothing of mine runs on the machine. Nothing beyond the complete level 8 is started.

> **Sixth addendum, 1 December 2026, 00:45** (same session; floating point, [N]; interim, pilots running). The
> enumeration beyond level 8 was started on the owner's word on 30 November at 23:01 (`STATE.md`). The same night the
> owner asked for a design of the top of the proof at the threshold 3/10, "if it yields additional completion
> confidence": **Section 10.**
>
> * **The warning of 8.5 and of 3.4 as I had applied it to this threshold was too dark by a factor two.** The cells of
>   8.5 had been solved without the two-point terms that every solve of the enumeration has. With them the bound on
>   the whole cell of the candidate's graph at θ = 3/10 is `E* − 0.021`, not `E* − 0.042`, and on other graphs it is
>   0.007 to 0.016 below the least energy of the cell. The enumeration should leave 18 to 25 graphs on 16 vertices,
>   not hundreds.
> * **The top is designed as about 190 cells of 14 GB and two to four hours each** (about 600 process-hours; 200 to
>   400 solves with an allowance): three shells of slabs on the near side of the saddle and 23 torn cells for the
>   candidate's own cell, and for every other graph one cell with its soft edges "really in contact" and one cell
>   for each soft edge in the twilight between 0.30 and 0.40.
> * **It is a design with measured least energies and predicted margins** (0.002 to 0.005 on the candidate's cell,
>   0.001 and less on some cells of the neighbour graphs). Whether cells without symmetry are as sharp as the
>   invariant cells around them is being measured: two pilots running, nine queued (10.6).
> * Products of interval constraints do not improve the bound on wide cells; two-point terms of degree 24 give
>   nothing over degree 12 (10.4).

---

## 0. Summary

**The route (Section 3): Route G of the proof for 11 points, with four changes** that this study found necessary or
decisive for 16 points.

1. **Two-point terms in the typed bound** (Lemma 8). The typed bound of the Route G study contains no Delsarte terms above
   degree 3. For a cell with free points it is then far below the linear-programming bound: `E* − 0.83` with 8 labelled and
   8 free points, and 0.11 worse for every further free point. With PSD class matrices times Legendre polynomials up to
   degree 12 added to the pair polynomials the same cell gives `E* − 0.076`, and `E* − 0.079` at degree 4 in 12 seconds.
   Without this change no enumeration of contact graphs is possible for 16 points.
2. **Degree 4 for cells with free points, degree 6 where every pair is confined.** On cells around `X*` with free points
   the bound is governed by its two-point part; degree 6 buys 0.003 and costs eight times as much. (On cells without a
   low-energy configuration degree 6 does help; where to use it is a matter of tuning, Section 3.5.)
3. **Chains that grow breadth first.** The families of the enumeration then hold 5 to 18 times fewer graphs at 7 to 13
   labelled points than families that are closed under all induced subgraphs.
4. **Invariant certificates for invariant cells** (Lemma 9). The cells around `X*` (group T) and around the T_d saddle
   and the whole contact cells of `X*` and of the second minimum are solved in 75 seconds and 1.9 GB instead of hours and
   13 GB.

**What closes in floating point (Section 4).**

* **The inner region is three invariant certificates.** The contact cell of `X*` contains a second copy `G′` of its Gram
  matrix (the mirror image, reached through the T_d saddle; the 24 pairs that differ most tell the copies apart). Let
  `N⁺` be the smallest box
  that contains `B(G*, 0.12)` and `B(G′, 0.12)`, cut off 0.03 behind the saddle in these 24 pairs: it contains `X*` and the
  saddle and reaches up to 0.23 from `G*`. The bound of degree 6 for `E − c Σ (t − t*)²` is `E* + 2·10⁻⁵` on `N⁺` and
  `E* + 9·10⁻⁶` on `B(G*, 0.12)` with `c = 0.003`, and `E* + 3·10⁻⁶` on `B(G*, 0.06)` with `c = 0.015`. The last one confines
  to `|τ|₂ ≤ 0.0035` (for an offset of `10⁻⁶`), inside the owner's local theorem (1/250).
* **The saddle and the second minimum are not a problem.** On boxes of half-width up to 0.12 the bound of degree 6
  equals the least energy up to `10⁻⁵`: `E* + 1.07·10⁻³` on `B(G_S, 0.05)`, `E* + 8.7·10⁻³` on `B(G_2, 0.10)`. **The whole
  contact cell of the second minimum is excluded by one certificate** (`+6.9·10⁻⁴`); the whole contact cell of `X*` has the
  bound `E* − 0.0060`.
* **Exclusion works, and its threshold is known.** For three parent patterns of `X*` (8, 10 and 12 labelled points) 144
  one-point extensions were solved at degree 4: 123 are excluded (half of those from 8 points with an unbounded value),
  18 have cells with configurations within 0.055 of `E*` and stay, 3 with least energies of `E* + 0.15` to `+ 0.17` are not
  excluded (degree 6 excludes the two that were tried). E4 excludes a cell when its least energy exceeds `E*` by about
  0.17 with 9 to 13 labelled points and by about 0.12 with 16 (whole cells of three graphs of the bulk with least
  energies 0.12, 0.23, 0.31: bounds +0.005, +0.040, +0.082).

**Cost (Section 3.5), an estimate with a factor of 2 down and 5 up:** about 46,000 certificates and **10⁴ CPU-hours on the
loaded server** (perhaps half on an idle one): 45,000 certificates of degree 4 (6 seconds to 25 minutes), about 1,000 of
degree 6 with 16 labelled points (13 GB and about 3 hours each; the time is extrapolated, Section 4.6), three invariant
ones. More than nine tenths of it are spent at 13 to 16 labelled points. The unmodified Route G would need more than
10⁵ CPU-hours; the creation of the certificates for 11 points took 324.

**What is not established.**

* No certificate was rounded to exact arithmetic.
* **The enumeration was not run.** Its size is estimated from the patterns that walks in sublevel sets meet (12,700
  patterns on 7 to 15 points at the level `E* + 0.17`, and still 29 % more when the sample is doubled) times 2.5 for what
  the walks miss. A direct test gives at least 1.75: of the 21 extensions that the pilots leave alive the walks had met
  12. If the families are five times the estimate, the cost is 5·10⁴ CPU-hours. The levels up to 12 labelled points cost
  about 500 CPU-hours and decide this.
* **The cover of the top cells outside `N⁺` is designed with measured least energies and not solved** (Sections 3.4,
  4.5): 23 cells between the two copies (least energies `E* + 0.0032` to `+ 0.0046`; the solve of the worst one was
  started and is running), 14 or 15 types of slabs further out (from `+0.0033`, or from `+0.0047` with a second
  invariant certificate), and the remainders of the cells of the neighbour graphs (from `+0.004`). Each is a solve of
  about 3 hours; about 200 are expected (100 to 1,000). A complication found late: the cells of some neighbour graphs
  contain `X*` in a second labelling pressed against a wall (`E* + 0.0024`, far from both copies), so the statement has
  to be made up to relabelling, and that part of the design is a sketch.

---

## 1. Candidate and landscape

All [N] (`src/basics16.py`, `local16.py`; log `logs/basics16.log`, `logs/local16.log`), except where marked.

| | |
|---|---|
| `E*` | 92.911655302544943 ([V] by the owner: Krawczyk, 768 and 1024 bits) |
| symmetry | rotation group T (order 12), no improper symmetry; orbits 12 + 4; the 4 points ("hubs") are the vertices of a regular tetrahedron and have stabilizer C₃ |
| inner products (multiplicity) | −0.8815 (6), −0.8595 (12), −0.7754 (6), −0.4450 (12), −1/3 (6), −0.1915 (12), −0.1651 (12), 0.0019 (12), **0.4725 (12), 0.5785 (12), 0.6081 (12), 0.6569 (6)** |
| contact graph Γ* | the 42 pairs with `t ≥ 0.4725`; gap `(0.0019, 0.4725)`; a triangulation, degrees 5¹² 6⁴; every hub has 3 neighbours at 0.4725 and 3 at 0.5785; **24 automorphisms, of which 12 are symmetries of `G*`** |
| potentials | `U = 11.6438` (12 points), `11.5243` (hubs); deepest hole `min_y Σ 1/|y − x_i| = 14.2197` |
| Hessian modulo rotations | 0.32892 (×3), 0.39170, 1.0865 (×2), …, 13.97 |
| Jacobian of the 120 inner products in 29 coordinates | singular values 2.3094 … 2.9305: `|τ|₂ ≤ 0.433 |G − G*|₂` to first order |
| penalty threshold | `E − c Σ (t − t*)²` has a local minimum at `X*` iff `c < 0.0308` (half the smallest generalized eigenvalue 0.06162 of the Hessian relative to `JᵀJ`) |
| Taylor coefficients along 400 directions | cubic `≤ 2.06 |τ|³`, quartic `≤ 2.12 |τ|⁴` (sampled, not maximized): `λ/2 − c₃ r − c₄ r² > 0` up to `r = 0.074` |

**The second copy of `X*` in its contact cell.** The 12 automorphisms of Γ* that are not symmetries map `G*` to one other
matrix `G′`, with `|G′ − G*|_∞ = 0.16697` and `|G′ − G*|₂² = 1.0735` (60 pairs differ by more than 0.05; the 12 pairs at
0.0019 and the 12 pairs at −0.1651 change places). `G′` is the Gram matrix of the mirror image of `X*` in the labels that
are transported along the path through the T_d saddle.

**Stationary points** (list of 43 of the earlier attack, re-evaluated; gradients below `10⁻¹⁴`):

| point | `E − E*` | index | symmetry | sup-distance to `G*` (best relabelling) | remarks |
|---|---|---|---|---|---|
| `X*` | 0 | 0 | T | 0 | |
| S | 0.002515 | 1 (−0.2005) | T_d (24 symmetries of the Gram matrix) | 0.0857 | same contact graph; fixed by all 24 automorphisms; inner products −0.861 (12), −0.832 (12), −0.444 (12), −1/3 (6), −0.193 (12), −0.084 (24), 0.527 (24), 0.612 (12), 0.665 (6); `|G_S − G*|₂² = 0.2693` |
| | 0.007925 | 1 | | 0.2457 | degrees 4,4,4,5,…,6 at θ = 0.35 |
| `X_2` | 0.008699 | 0 | D_4d (16) | 0.4517 | second local minimum; softest eigenvalue 0.1998 (×2); two square faces (diagonals 0.2312), 40 edges above 0.4536 |
| | 0.011585, 0.011789 | 1, 2 | | 0.30, 0.36 | pairs between 0.12 and 0.37 |
| | 0.0330 | 2 | | 0.41 | |
| | 0.0752, 0.0753, 0.0768 | 1, 2, 3 | | 0.34–0.45 | antipodal or nearly antipodal pair |
| 33 more | 0.124 … 0.551 | 2–5 | | | |

In 300 starts of the feasibility study only `X*` (222 hits) and `X_2` occur.

**Valley from S to `X*`** (steepest descent, `src/pen16.py`): at sup-distance 0.0857, 0.074, 0.064, 0.047, 0.026 from `G*`
the excess is 0.002515, 0.00241, 0.00218, 0.00157, 0.00066 and the ratio `(E − E*)/|G − G*|₂²` is 0.0093, 0.0122, 0.0149,
0.0198, 0.0267 (limit 0.0363 at `X*` along this path).

**Relaxation gaps for the whole problem [N].**

| bound | `E* −` bound |
|---|---|
| linear programming, degree 6 / 10 / 12 / 16 / 24 | 0.1298 / 0.1008 / 0.0907 / 0.0895 / 0.0885 ([V]: 0.0884884) |
| untyped three-point, `K = 8, 10, 12` (`t ≤ 0.80`; FINDINGS) | 0.0386, 0.0209, 0.0175 |
| untyped three-point, `K = 14`, `t ≤ 0.76`, two-point terms to degree 40 (`tp16.py`, 10 rounds, 29 cuts in the last) | **0.0163** (corrected 0.01634): no collapse |
| typed model of Route G with one class of 16 points and two-point terms of degree 24, `D = 6, 8, 10, 12` | 0.08848, 0.08848, 0.08848, 0.08528: its three-point part does almost nothing for free points up to degree 12 |

---

## 2. Analytic reductions

Each lemma: statement, proof or source, constants, and what it does to the computation (measured in this session unless
marked). "Minimizer" means a global minimizer of `E` on `(S²)¹⁶`. Samples for the measurements (`src/apriori16.py`,
`logs/apriori16.log`): *bulk* = 1,920 uniform samples of `{t_max ≤ 0.80}` (hard-wall walks; excess energy 1.2 to 4.6, median
2.4), *A_LP* = 1,920 uniform samples of `{t_max ≤ 0.76, S ≤ β}` (Lemma 3).

### 2.1 Conditions on a minimizer and on the sublevel set

**Lemma 1 (stationarity) [P, classical].** A minimizer satisfies `Σ_{j≠i} (x_i − x_j)/|x_i − x_j|³ = ½ U_i x_i` for every `i`.
Consequences: (a) `Σ_i U_i = 2E`; (b) `Σ_i U_i x_i = 0`; (c) for all `i ≠ k`:
`Σ_{j≠i} [(t_ik − t_jk)(2 − 2t_ij)^(−3/2) − ½ t_ik (2 − 2t_ij)^(−1/2)] = 0`.
*Proof.* The tangential part of `∇_i E` vanishes and `⟨x_i, ∇_i E⟩ = −½ U_i`, which is the displayed equation. (a) holds for
every configuration. (b): `E` is invariant under translations of `ℝ³`, so `Σ_i ∇_i E = 0`. (c) is the inner product of the
equation with `x_k`. ∎
*Effect.* (c) is the three-body form in which stationarity can enter a typed bound (key `stat` of `tbx.py`). The Route G
study found that it helps cells with every pair confined and not cells with free points; the route below does not need
it. (b) is not a condition on inner products alone. **No reduction of the region by itself.**

**Lemma 2 (separation) [V, owner].** (i) `E(X) ≤ Ẽ` implies `t_ij < 4/5` for all pairs (moment matrices of the certified
bound of degree 16). (ii) A minimizer has `t_ij < 19/25` (pair stability: first and second variation of a pair).
(iii) Some pair has `t_ij > 291/500`.
*Effect.* Every interval of every cell ends at `19/25`. Of the bulk samples 0.16 % have `t_max ≤ 0.76`. The contact
neighbours of a point lie at angular distance between 40.54° and `arccos θ`.

**Lemma 3 (linear programming, soft packing) [V, owner].** There is a polynomial `h ≤ f` on `[−1, 1)` with nonnegative
Legendre coefficients such that `E(X) ≥ Λ₀ + Σ_{i<j} s(t_ij)`, `s = f − h ≥ 0`, `Λ₀ = 92.8231669`. Hence
`S(X) := Σ_{i<j} s(t_ij) ≤ β := Ẽ − Λ₀ ≤ 0.0884884` whenever `E(X) ≤ Ẽ`.
*Effect [N].* None of the bulk samples passes (smallest `S` = 0.241; 1 % quantile 0.365). In A_LP the excess energy is
0.21 / 0.37 / 0.64 (quantiles 1, 50, 99 %), the sup-distance to `G*` after the best relabelling is at most 0.50, and
the 1,920 samples have 622 different contact graphs. So soft packing removes everything far from `X*`, but as a test of
single configurations: it is not a cover. Inside a certificate the same information is Lemma 8.

**Lemma 4 (removing points) [P, given the cited bounds].** Let `E(X) ≤ Ẽ`, `A ⊂ {1,…,16}`, `|A| = m`, and let `L_n` be a
proved lower bound for `n` points. Then `Σ_{i∈A} U_i − E(X_A) ≤ Ẽ − L_{16−m}`, where `E(X_A)` is the energy of the removed
points among themselves.
*Proof.* `E(X ∖ X_A) = E(X) − Σ_{i∈A} U_i + E(X_A) ≥ L_{16−m}`. ∎
*Constants.* `m = 1`: `U_i ≤ 12.2737` with `L_15 = 80.638033` (certified bound of degree 16 for 15 points; the owner's
12.3297 uses the linear-programming bound). `m = 2`: **`U_i + U_j − f(t_ij) ≤ Ẽ − E_14 = 23.605292`** with the theorem for
14 points (`E_14 = 69.3063632966…`). `m = 5, …, 9` with the theorems for 11, 10, 9, 8, 7 points: right sides 52.3152,
60.1947, 67.1517, 73.2364, 78.4587. At `X*`: `U_i ≤ 11.644`, `U_i + U_j − f ≤ 22.77`.
*Effect [N].* Bulk: 4.4 % pass `m = 1`, 1.35 % pass `m = 2`. A_LP: 98.9 % and 99.8 % pass. After soft packing these
tests remove almost nothing; they are consequences of `E ≤ Ẽ`, cheap as tests of cells with narrow intervals, useless
for the coarse cells of the route.

**Lemma 5 (adding a point: no deep hole) [P, given the cited bound].** If `E(X) ≤ Ẽ`, then for every `y ∈ S²`
`V_X(y) := Σ_i 1/|y − x_i| ≥ L_17 − Ẽ ≥ 13.0890` (`L_17 = 106.000732`, certified; 13.1195 with the owner's 106.03116).
A minimizer satisfies in addition `V_{X∖x_i}(y) ≥ U_i` for all `y` and `i` (every point is a global minimum of the
potential of the others).
*Proof.* `E(X ∪ {y}) = E(X) + V_X(y) ≥ L_17`. ∎
*Corollary.* Every open cap of angular radius 75.4° contains a point (`V_X(y) ≤ 16/(2 sin(ρ/2))` if the cap of radius `ρ`
around `y` is empty).
*Effect [N].* `X*`, S, `X_2` have deepest holes 14.220, 14.242, 13.953. Bulk: 7.0 % pass; A_LP: 94.5 % pass.

**Lemma 6 (local theorem) [V, owner].** `X*` is the only stationary configuration within distance 1/250 of itself, and
the Hessian modulo rotations is at least 0.32.
*Effect.* The end game needs a confinement `|τ|₂ ≤ 0.004`; by the Jacobian of Section 1 this is `|G − G*|₂ ≤ 0.0092`.
A Taylor theorem with the sampled coefficients of Section 1 would reach `|τ|₂ ≈ 0.07`; it is not needed.

**Lemma 7 (proved symmetric classes) [V, owner].** `X*` is the only stationary configuration with `E ≤ E*` that is
invariant under a rotation of order 3, 5 or 7 or under a half-turn with a point on its axis.
*Effect.* **None on the general case**: no cell of a cover consists of symmetric configurations only. Two consistency
checks from this session: the open class (half-turn without a point on the axis) contains `X_2`, and the whole contact
cell of `X_2` is excluded by one certificate (Section 4.3); the T_d-invariant certificate on `B(G_S, 0.05)` (`+1.07·10⁻³`)
agrees with the least energy found there (`+1.068·10⁻³`).

### 2.2 Two lemmas about the relaxation (they are what makes the CAP small)

**Lemma 8 (two-point terms with class matrices) [P].** Let the points be divided into classes with sizes `m_a`, let `n ≥ 1`
and let `C̃` be a real symmetric PSD matrix indexed by the classes. With `C_ab = C̃_ab/√(m_a m_b)` and the Legendre polynomial
`P_n`,

    Σ_{pairs {x,y}} 2 C_{cl(x) cl(y)} P_n(⟨x, y⟩)  ≥  − trace C̃ .

*Proof.* By the addition theorem `P_n(⟨x, y⟩) = (4π/(2n+1)) Σ_m Y_nm(x) Y_nm(y)`. Hence
`Σ_{x,y} C_{cl x, cl y} P_n(⟨x,y⟩) = (4π/(2n+1)) Σ_m v_mᵀ M v_m` with `v_m = (Y_nm(x))_x` and `M_xy = C_{cl x, cl y}`. For
`w_a = m_a^(−1/2) Σ_{x∈a} v_x` one has `vᵀ M v = wᵀ C̃ w ≥ 0`. The terms `x = y` are `Σ_x C_{cl x, cl x} = trace C̃`. ∎
*Use.* In the typed bound the pair polynomial that has to stay below `f` on the interval of the pair type `(a, b)` becomes
`K_ab = H_ab + 2 Σ_{n≤L} C^(n)_ab P_n`, where `H_ab` is the polynomial that the triple identities distribute as before; the
bound loses `Σ_n trace C̃^(n)`. Nothing else changes: the new unknowns are `L` PSD matrices of the order of the number of
classes, and the minorant identity has degree `L` instead of `D` (`src/tby.py`, keys `zonal`, `minor_deg`; the self-test
checks both identities to `10⁻¹³`).
*Why it is needed.* The rooted forms of the model contain these terms only for `n ≤ D/2` and only for the 15 points other
than the root. For a cell with free points the model of degree 6 is therefore much weaker than the linear-programming
bound of degree 6 (0.130).
*Effect [N]* (first `k` points of a breadth-first order of `X*` labelled with their contact graph, the others one class;
bound − `E*`):

| `k` labelled, `16 − k` free | 4 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|
| model of Route G, `D = 6` | | | −0.826 | −0.721 | −0.606 | −0.497 | −0.402 |
| the same with closed points (see 3.3) | | | −0.816 | −0.700 | −0.574 | −0.460 | −0.362 |
| with two-point terms to degree 24, `D = 6` | −0.0885 | −0.0753 | −0.0747 | −0.0737 | −0.0726 | | |
| with two-point terms to degree 12, `D = 6` / `D = 4` | | | −0.0759 / **−0.0787** | | | | |
| solve, `D = 6` plain / `D = 6`, degree 24 / `D = 4`, degree 12 | | | 41 s / 113 s / **12 s** | 104 s / 409 s | 253 s / 782 s | 582 s | 1,250 s |

**Lemma 9 (invariant cells) [P].** Let a cell and the potential of every pair type be invariant under a group Γ of
relabellings. Then the typed bound on the cell is attained by Γ-invariant multipliers, and the conic program restricted to
invariant pseudo-moments has the same value.
*Proof.* The program is convex and Γ permutes its constraints; the average of an optimal solution over Γ is feasible and
has the same value. ∎
*Use.* One unknown per orbit of coefficient equations, one PSD block per orbit of blocks (`src/tbsym.py`). The Gram
matrices of a full certificate are the transported matrices of the representatives divided by the orbit size.
*Effect [N].* T on the 16 points: 50 orbits of triples instead of 560 and 12 orbits of pairs instead of 120; 4,182
equations instead of 49,560; 40 s to build and 35 s to solve, 1.9 GB. T_d (cells around S, whole cell of Γ*): 32 orbits
of triples, 9 of pairs, 2,334 equations. D_4d (`X_2`): 3,393 equations. A solve without symmetry (560 triple types) was
measured at 12.7 GB; its time is discussed in Section 4.6. Validation: the box `B(X*, 0.1)` for 11 points gives `+6·10⁻⁷`
with its 4 symmetries in 28 s, `+4·10⁻⁶` in 173 s without.

### 2.3 What chirality and the T_d saddle imply

**Lemma 10 [P for (a), (b), (d); N for the constants].**
(a) A Gram matrix does not see orientation: `G(RX) = G(X)` for `R ∈ O(3)`. The mirror image of `X*` is therefore not a
second point of Gram space; what a relaxation in inner products meets is the copy `G′ = σ·G*` of Section 1 in the *same*
contact cell, at sup-distance 0.167, with the saddle `G_S` (fixed by σ) at 0.0857 from both.
(b) On a region that contains `G*` and `G′` no bound that is a function of the labelled inner products exceeds `E*` at
either, and no bound of the form `E − c Σ (t − t*)² ≥ E* − ε` holds unless `ε ≥ c · 1.0735`.
(c) [N] On a box `B(G*, δ)` the penalized energy has its minimum at `X*` only for `c ≤ c(δ)`: `c(0.03) = c(0.04) = 0.02`,
`c(0.05) = c(0.06) = 0.015`, `c(0.08) = 0.01`, `c(0.10) = 0.006`, `c(0.11) = 0.004`, `c(0.12) = 0.003`, and no `c ≥ 0.001` for
`δ = 0.15` (largest values of a grid that pass, `src/pen16.py`). The limit is the valley through S: `(E − E*)/|G − G*|₂²`
falls from 0.036 at `X*` to 0.0093 at S (so `c < 0.00934` if the box contains S) and to zero at `G′`.
(d) On a σ-invariant cell that contains both copies, a linear inequality `ℓ ≥ 0` with `ℓ∘σ = −ℓ`, added as a cut with a
multiplier, does not raise the bound above `E*`: the mixture `½ δ_{G*} + ½ δ_{G′}` satisfies `ℓ = 0`.
*Effect.* The inner certificates are centred at `G*` and come in a cascade: first a cell with `c = 0.003` that contains
the saddle, then the box of half-width 0.06 with `c = 0.015`. What limits the first cell is the valley beyond the saddle
and nothing else: a *box* reaches to 0.12, but a cell that is cut off 0.03 behind the saddle in the 24 swapped pairs can
reach 0.23 in the other pairs (the cell `N⁺` of 3.4; bound `E* + 2·10⁻⁵`). The region between the copies is covered by
cells that contain neither copy; their margins are bounded by `E(S) − E* = 0.0025` if they touch the saddle. The cover is
made for one copy and transported by σ (Section 3.4).

### 2.4 Contact graphs

Threshold `θ = 2/5` (Section 3.1 for the choice). The *contact graph* of points of a configuration has the pairs with
`t ≥ θ` as edges.

**Lemma 11 (elementary constraints) [P; (c) cites a theorem].** For a minimizer:
(a) *No crossings of short edges.* If the minor arcs `ab` and `cd` cross and `⟨a,b⟩, ⟨c,d⟩ ≥ τ > 1/2`, then one of the four
pairs `ac, ad, bc, bd` has inner product at least `√τ`. With Lemma 2: arcs with `t ≥ (19/25)² = 0.5776` do not cross, so
the graph of these pairs is planar. (`X*`: 30 of the 42 edges.)
*Proof.* `a, c, b, d` are the vertices of a convex spherical quadrilateral with diagonals `ab`, `cd`. Its angle sum exceeds
`2π`, so one angle, say at `a`, is at least `π/2`. In the triangle `c a d`:
`cos|cd| = cos|ac| cos|ad| + sin|ac| sin|ad| cos A ≤ cos|ac| cos|ad|`, so `cos|ac| cos|ad| ≥ τ`. The crossing point `p` has
distance at most `arccos τ` from `a` and at most `½ arccos τ` from the nearer of `c, d`, so the smaller of `|ac|, |ad|` is
below `1.5 arccos τ < π/2`; both cosines are then positive and the larger is at least `√τ`. ∎
(b) *Degrees.* Every point has at most 8 contact neighbours. *Proof.* Two neighbours of `x` at angular distances
`a, b ∈ [40.54°, 66.42°]` with azimuth difference `φ` around `x` have `cos φ < (0.76 − cos a cos b)/(sin a sin b) ≤ 0.76554`
(the maximum over the square is at a corner, `cos a = 0.76`, `cos b = 0.4`; checked on a grid), so `φ > 40.04°`, and nine
gaps would exceed 360°. ∎
(c) *Independent sets.* At most 9 points are pairwise not in contact: ten points on the sphere have two at angular
distance at most 66.147° < 66.42° (Tammes' problem for 10 points, Danzer).
*Effect.* These bound the tables of the enumeration (no certificate for graphs with a vertex of degree 9, with ten
independent vertices, or with crossing strong edges). **Measured effect on the count: none** — no pattern met by the
samplers violates them; they replace certificates only for graphs that no configuration realizes.

**Lemma 12 (Euler) [P, classical; context only].** If the contact graph of 16 points is a triangulation of the sphere with
all degrees 5 or 6, it has twelve vertices of degree 5 and four of degree 6. There are three triangulations of the
sphere with 16 vertices and minimum degree 5, two of them with degrees 5 and 6 only (the duals of the two fullerenes with
28 atoms, of symmetry T_d and D_2); these counts are quoted from the tables of Brinkmann and McKay from memory and were
not checked here. Γ* is the one with tetrahedral symmetry. **Not used:** nothing proves a priori that the contact graph
of a minimizer is a triangulation (that of `X_2` is not), and the samples of `{E ≤ E* + 0.03}` have 50 contact graphs at
θ = 0.40.

### 2.5 Reductions that were measured and do not work [N]

| Idea | Measurement | Verdict |
|---|---|---|
| Untyped three-point bound of higher degree | gap 0.0175 (`K = 12`), 0.0163 (`K = 14`) | no collapse; no localisation from it |
| Slack budget of the untyped certificate: `E = e₀ + Σ_T λ₀(T) + (PSD terms)`, so `Σ_T λ₀(T) ≤ 0.0163` when `E ≤ E*`; test subconfigurations against the budget (`lam16.py`) | the slack carries 5 to 30 % (median 10 %) of `E − e₀`; `X*` uses 0.0021 of the budget; configurations up to `E* + 0.1` pass, from `E* + 0.2` on 98 % fail; of the 8-point subsets of bulk configurations 43 % fail, of the 5-point subsets 1 % | a test as weak as `E ≤ E* + 0.2`, and only for many points: dropped. In A_LP it removes 93 % of the samples, but pointwise |
| Free points as classes of their own / variance blocks (a PSD condition that says that the free points are distinct, `tby.py`) | −0.826196 against −0.826198 | no gain: the loss is in the unconfined intervals, not in the exchangeability |
| "Closed" labelled points (all their neighbours labelled, so the free points are not in contact with them) | with two-point terms: −0.07235 against −0.07257 (`k = 10`) | no gain on cells that contain `X*`; needed only against chains that close a point too early (4.4) |
| Rooted features on contact pairs only (42 pairs), or on the 78 pairs above −0.25, or on the 96 pairs above −0.6, box `B(G*, 0.1)` | −1.40, −0.081, −0.0018 (all pairs: `+9·10⁻⁷`) | every pair needs its features; no sparse variant of this kind |
| Lower threshold for the contact graph (fewer graphs near `X*`) | whole cell of Γ*: −0.060, −0.053, −0.042, −0.029, −0.0060, −0.0009 for θ = 0.24, 0.27, 0.30, 0.33, 0.40, 0.44 | the bound needs short intervals for the edges; θ = 0.40 |
| Typed kernels with orbit classes, labels by the closest pair, four-point extension (earlier attack `~/N16`) | margins −5·10⁻⁵ per triple at `K = 8`, i.e. `E* − 0.03` | consistent with this study: labelled points with unconfined pairs give no sharp bound |

### 2.6 Summary: what each reduction does to the computation

| Reduction | Status | Used by the route | Measured effect |
|---|---|---|---|
| separation `t < 19/25` (Lemma 2) | [V] | every cell ends at 19/25 | 0.16 % of the uniform samples of `{t ≤ 0.80}` remain |
| soft packing (Lemma 3) | [V] | not as a test; its content enters every certificate through Lemma 8 | no bulk sample passes; what passes has excess 0.21 to 0.64 and 622 contact graphs in 1,920 samples |
| potentials, two points removed, holes (Lemmas 4, 5) | [P] | no | after soft packing 98.9 %, 99.8 %, 94.5 % pass: almost nothing gained |
| two-point terms with class matrices (Lemma 8) | [P] | every certificate with free points | bound of a cell with 8 free points from `E* − 0.83` to `E* − 0.08`; makes the enumeration possible |
| invariant cells (Lemma 9) | [P] | inner cascade, saddle, cell of `X_2`, pilots | 4,182 equations instead of 49,560; 75 s and 1.9 GB instead of about 3 h and 13 GB |
| the copy `G′` and the saddle (Lemma 10) | [P]/[N] | shape of the inner cells and of the cover | admissible boxes `(δ, c)`: `(0.06, 0.015)`, `(0.12, 0.003)`, none beyond 0.12; the cell `N⁺` cut off behind the saddle reaches 0.23 with `c = 0.003` |
| crossing, degree, independence (Lemma 11) | [P] | bounds the tables | none on the counts; by certificates: 2 ≤ degree ≤ 7 |
| breadth-first chains (3.3) | design | the enumeration | 5 to 18 times fewer graphs at 7 to 13 labelled points |
| proved symmetric classes (Lemma 7), Euler count (Lemma 12) | [V], [P] | no | none |

---

## 3. The CAP route ("Route G⁺")

### 3.1 Statements

Let `θ = 2/5` and `top = 19/25`. The *contact pattern* of labelled points `p_1, …, p_k` of a configuration is the graph on
`{1,…,k}` with the edges `{i,j}`, `⟨p_i, p_j⟩ ≥ θ`. The *cell* of a graph `H` on `k ≤ 16` vertices: `k` labelled points with
`t ∈ [θ, top]` on the edges of `H` and `t ∈ [−1, θ]` on the other pairs, the remaining `16 − k` points one class with
`t ∈ [−1, top]` to everything. `H` is *excluded* if `E > Ẽ` on its cell; then no minimizer has `k` points with the pattern
`H`, and every graph that contains `H` as an induced subgraph is excluded.

| | Statement | Kind | Status |
|---|---|---|---|
| (U) | an explicit rational configuration has `E ≤ Ẽ = 92.911655303` | exact evaluation | [V] owner |
| (SEP) | a minimizer has `t_ij < 19/25` | Lemma 2 | [V] owner |
| (ENUM) | the points of a minimizer can be labelled so that their contact pattern is one of the graphs of a list `F₁₆` | exclusion certificates **E4** (cells with free points: degree 4 with two-point terms of degree 12) and **E6** (16 labelled points, degree 6); a table of the breadth-first enumeration with one witness per entry | pilots in 4.2–4.4; not run |
| (CELL) | for `Γ ∈ F₁₆`: the points of a configuration of the cell of Γ with `E ≤ Ẽ` can be relabelled so that its Gram matrix lies in the cell `N⁺` around `G*` (3.4) | certificates **C6** on cells in which every pair is confined (degree 6) | design and least energies in 3.4 and 4.5; one solve running, none finished |
| (IN) | `E − c Σ_{i<j} (t_ij − t*_ij)² > Ẽ − ε` on `N⁺` with `c = 0.003`, on `B(G*, 0.12)` with `c = 0.003` and on `B(G*, 0.06)` with `c = 0.015` | invariant certificates **I6** (degree 6, group T) | pilots in 4.1: all three obtained in floating point (the first at a solver accuracy of `2·10⁻⁵`) |
| (LOC) | a stationary configuration within 1/250 of `X*` is congruent to `X*` | Lemma 6, and a rigidity lemma `|τ|₂ ≤ 0.44 |G − G*|₂` on `|G − G*|₂ ≤ 0.01` | [V] owner; rigidity lemma to be written (constant 0.433 to first order [N]). *1 December: written and proved with the constant 0.673 and no restriction (10.11); with the exact inner certificate that is enough by a factor 15* |

Theorem: every minimizer is congruent to `X*`. Proof from the statements: (SEP) puts a minimizer into the domain of all
cells; (ENUM) into the cell of some `Γ ∈ F₁₆`; (CELL) into `N⁺` after a relabelling; the first certificate of (IN) gives
`Σ (t_ij − t*_ij)² < ε/c ≤ 0.0144` (for `ε ≤ 4.3·10⁻⁵`, `c = 0.003`), so the configuration lies in `B(G*, 0.12)`; the second
gives `Σ < 3.4·10⁻³` (for `ε = 10⁻⁵`), so it lies in `B(G*, 0.06)`; the third gives `Σ < 6.7·10⁻⁵` (for `ε = 10⁻⁶`,
`c = 0.015`), hence `|τ|₂ < 0.0036 < 1/250`; (LOC) finishes.

### 3.2 The bound and what it costs

The typed three-point bound of the Route G study (`tb2.py`: classes, an interval for every pair type, rooted kernels of
the circle, shares, one polynomial identity for every triple type, exact minorant conditions) with the two-point terms of
Lemma 8. Measured values on cells derived from `X*` (bound − `E*`; these cells contain `X*`, so the number is minus the
gap of the relaxation):

| labelled points `k` (free points) | 4 (12) | 8 (8) | 10 (6) | 12 (4) | 13 (3) | 14 (2) | 15 (1) | 16 (0) |
|---|---|---|---|---|---|---|---|---|
| `D = 4`, two-point degree 12 | −0.0907 | −0.0787 | −0.0813 | −0.0837 | −0.0729 / −0.0616 | −0.0580 / −0.0525 | −0.0413 | −0.0295 |
| `D = 6`, two-point degree 12 or 24 | −0.0885 | −0.0747 | −0.0726 | −0.0828 | −0.0667 | −0.0425 | −0.0177 | **−0.0060** (−0.0042 with two-point terms) |

(Columns 4 and 12 to 16: the free points are hubs, or orbit points where a second value is given; invariant cells, solved
with `tbsym.py`. Columns 8 and 10: the first points of a breadth-first order; first row, column 10: the six neighbours of
a hub free.)

Reading: **on a cell that contains `X*` and has free points the bound is the linear-programming bound plus a little**
(0.0885 → 0.06 to 0.08), whatever the degree of the three-point part; each of the last three free points is worth about
0.015; only the cell with every pair confined is sharp, and only at degree 6 (0.0295 → 0.0060). On boxes of half-width up
to 0.12 the bound of degree 6 is the least energy up to the accuracy of the solver (4.1). **On cells that contain no
low-energy configuration the three-point part matters**: there degree 4 is 0.13 to 0.19 below the least energy that was
found and degree 6 closer (4.4).

Sizes and times (one thread; Clarabel; the server had a load of 60 to 70 on 64 logical cores throughout, so an idle
machine is perhaps twice as fast):

| certificate | triple types | equations | time | memory |
|---|---|---|---|---|
| E4, `k = 8` | 93 | 4,402 | 12 s | 0.3 GB |
| E4, `k = 9` | 130 | 5,976 | 13 to 41 s | 0.4 GB |
| E4, `k = 11` | 232 | 9,939 | 1.4 to 2.5 min | 0.8 GB |
| E4, `k = 13` | 378 | 16,082 | 3.3 to 9 min | 1.6 GB |
| E4, `k = 15` or 16 | 560 | 23,320 | 15 to 25 min | 2.9 GB |
| degree 6 with free points, `k = 9 / 10 / 12 / 13` | 130 / 176 / 299 / 378 | 12,438 / 15,960 / 26,775 / 34,788 | 4.5 / 4 to 13 / 18 to 21 / 57 min | 1.4 / 1.8–3 / 4.2 / 6.8 GB |
| E6 / C6, 16 labelled points | 560 | 49,560 | 2.3 to 3.8 h, extrapolated (4.6); 3 h used below | 12.7 GB |
| I6, invariant under T / T_d | 50 / 32 orbits | 4,182 / 2,334 | 75 s | 1.9 / 1.2 GB |

### 3.3 (ENUM): enumeration along breadth-first chains

*Chain.* Start with any point of the minimizer. A *state* is `(H, c, v)`: the contact pattern `H` of the labelled points, the
set `c` of *closed* labelled points (no unlabelled point is in contact with them), and the *current* point `v`, the first
labelled point that is not closed. Step: if an unlabelled point is in contact with `v`, label one such point; the new
pattern is `H` plus a vertex joined to a set `S ∋ v` of labelled points that are not closed. Otherwise `v` becomes closed.
(If all labelled points are closed and `k < 16`, the contact graph is disconnected: label any further point, `S = ∅`.)
After at most 31 steps all 16 points are labelled and closed.

*Table.* For every state that is not excluded and every admissible `S` (`2^(open−1)` sets) one entry: the extension is a
state of the list, or it contains an excluded graph (a witness: vertices and a relabelling onto a member of the list `ℬ`
of excluded graphs). Graphs with a vertex of degree 9 or with ten independent vertices need no certificate (Lemma 11).
*[1 December, from the review `REVIEW-enum.md`, L4: this sentence and Lemma 11 (b), (c) are for θ = 2/5. At θ = 3/10 the
same computation gives at most 11 neighbours, not 8, and at most 8 points pairwise not in contact, not 9. The program
uses neither rule, so the run is not affected; the written proof must not quote the lemma at 3/10 as it stands.]*
By induction along the chain the minimizer realizes a non-excluded state at every step; at the end its contact graph is in
`F₁₆`. This is the scheme of the Lean theorem for 11 points (`N11E.enum`) with one change: the added point is chosen by
the rule above, so that the families need not be closed under all induced subgraphs, and closed points restrict `S`.

*Certificates.* E4 for the patterns of `ℬ` on `k ≤ 15` vertices (and for 16 vertices as a first cheap test: gap 0.03), E6
for the graphs on 16 vertices that E4 does not exclude. Every excluded extension is first *minimized* (labelled points
are dropped while the bound stays above `Ẽ`), so that `ℬ` consists of small patterns that cover many extensions (4.4:
patterns on 6 to 8 of 9 points at degree 4, on 5 of 9 at degree 6 in the one case tried). A cell may use the closed
points (the unlabelled points are at most θ from them). On cells that contain `X*` this changes nothing (2.5); it is what
excludes a chain that closes a point with fewer than two neighbours (4.4), and it does not exclude one that closes a
point with two to four.

*Why breadth first [N].* Number of different induced graphs met at the level `E* + 0.01`, θ = 0.40 (first row: 96,000
samples of walks from `X*`; second row: 28,800 samples of walks from `X*` and the two saddles below `E* + 0.008`):

| `k` | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|
| induced graphs on 4 random `k`-subsets per sample (the families of the proof for 11 points; undercounted) | 176 | 476 | 1,064 | 1,767 | 1,915 | 1,441 | 794 | 310 | 71 |
| induced graphs along breadth-first chains (3 chains per sample) | 19 | 35 | 68 | 98 | 109 | 78 | 58 | 80 | 48 |

### 3.4 (CELL) and (IN): the top of the proof

`F₁₆` consists of the graphs whose cells meet `{E ≤ E* + 0.006}` (the gap of E6): by the samples Γ* and graphs obtained
from it by deleting one, two or three of the 12 edges at 0.4725 (4 graphs at the level 0.006; least energy of the cell of
Γ* without one such edge: `E* + 0.00185`).

Notation. `ℋ_b`: the smallest box that contains `B(G*, b)` and `B(G′, b)`; it is invariant under the 24 automorphisms and
reaches `b + |t* − t′|` from `G*`. The 24 *swapped pairs* (12 at 0.0019 and 12 at −0.1651 in `G*`, exchanged in `G′`) are
all at −0.0838 in `G_S`; for a swapped pair `p` let `u_p` be its displacement from −0.0838 towards its value in `G*`
(`u_p = 0.0857` at `G*`, 0 at the saddle, −0.0857 at `G′`). The 24 automorphisms permute the swapped pairs simply
transitively; σ changes the sign of `u`.

1. **The near side: one invariant penalized certificate (I6).** `N⁺ = {G ∈ ℋ_0.12 : u_p ≥ −0.03 for all swapped pairs}`.
   It is invariant under T, contains `G*` and the saddle, not `G′`, and reaches 0.23 from `G*` (an edge at 0.4725 may be
   anywhere in `[0.3525, 0.6985]`). Bound of degree 6 for `E − 0.003 Σ (t − t*)²` on `N⁺`: **`E* + 2.2·10⁻⁵`** (70 s). So a
   configuration of `N⁺` with `E ≤ Ẽ` has `Σ (t − t*)² ≤ ε/0.003`: it lies in `B(G*, 0.12)` if the offset ε of the exact
   certificate is below `4.3·10⁻⁵`, and in `B(G*, 0.058)` if it is below `10⁻⁵`. The cascade continues with the boxes
   `(0.12, 0.003)` (needed only if the first offset is above `10⁻⁵`) and `(0.06, 0.015)`. `N⁻ = σ N⁺` is the same statement
   around `G′`. Variants (4.1): cut at the saddle value (`u_p ≥ 0`) `+7·10⁻⁶`; the same inside `ℋ_0.15` `+9·10⁻⁶`; with
   `c = 0.006` and `u_p ≥ 0.02`: `+4·10⁻⁶`. Limits: inside `ℋ_0.20` the relaxation has a gap of `1.9·10⁻³`, inside `ℋ_0.15`
   with the cut 0.03 behind the saddle `1.3·10⁻⁴` (the least value found by minimisation is 0 in all these cells).
2. **Between the copies: 23 torn cells (C6).** A point of `ℋ_0.12` outside `N⁺ ∪ N⁻` has `u_p > 0.03` for one swapped
   pair and `u_q < −0.03` for another. The cells `T(p, q) = {G ∈ ℋ_0.12 : u_p ≥ 0.03, u_q ≤ −0.03}` contain neither copy and
   not the saddle; there are 24 · 23 of them, 23 up to automorphisms *(wrong: 29; corrected on 1 December, 10.5 (b)
   and 10.10)*. **Least energy found: `E* + 0.0032` to `+ 0.0046`**
   (median 0.0036; `src/mkinv16.py torn`). They have no symmetry: one solve of 3 hours each. What is known about the gap
   on cells of this size: on all of `ℋ_0.12`, which contains both copies, the bound is `1.1·10⁻³` below the least energy;
   on the T_d-invariant cell in the middle of `ℋ_0.12` (all `|u_p| ≤ 0.05`, the other pairs anywhere in the hull), which
   contains none, it is exact (`E* + 1.078·10⁻³` against a least energy of `1.07·10⁻³`), and it stays exact when the other
   96 pairs range over `ℋ_0.30` (4.5). A torn cell restricts two swapped pairs and leaves 22 free. With a gap of `10⁻³`
   the margin of the worst torn cell would be 0.002. The solve of that cell (least energy 0.00321) was started and is
   running (`STATE.md`).
   (With the cut at the saddle value and that middle cell the torn cells are `{u_p ≥ 0.05, u_q ≤ 0}`: least energies 0.0024
   to 0.0031.)
3. **Outside `ℋ_0.12`: slabs of one standard cell (C6).** Let `M` be the cell with the 24 edges at 0.4725 or 0.5785 in
   `[0.3525, 0.76]`, the 18 other edges of Γ* in `[0.40, 0.76]` and the other pairs in `[−1, 0.40]`. It is invariant under
   the 24 automorphisms and contains the cell of Γ* and the part of every neighbour cell in which the deleted edges are
   above 0.3525. `M ∖ ℋ_0.12` is the union of the slabs "one pair outside its interval of `ℋ_0.12`": 15 types up to
   automorphisms. Least energies found (4.5): 0.0033, 0.0039, 0.0046, 0.0058, 0.0069, 0.0079, 0.0081, 0.0093, 0.0106,
   0.0176, 0.0215, 0.0264, 0.0314, 0.0425, 0.0583. The lowest of these configurations lie on the near side, where a
   second invariant certificate reaches further: the cell `{G ∈ ℋ_0.15 : u_p ≥ 0}` with `c = 0.003` has the bound
   `E* + 9·10⁻⁶`. Outside `ℋ_0.15` (edges down to 0.3225 in `M`) there are 14 types of slabs, with least energies 0.0047,
   0.0058, 0.0071, 0.0077, 0.0092, 0.0108, 0.0113, 0.0142, 0.0156, 0.0235, 0.0298, 0.0431, 0.0473, 0.0736. Against these
   stand the gaps of C6 that were measured: `2·10⁻⁵` on the middle cell (which contains no copy and is 0.2 wide in 96
   pairs); on cells that contain a copy at most `1.3·10⁻⁴` on the near side of `ℋ_0.15`, `2·10⁻³` on the near side of
   `ℋ_0.20`, `6·10⁻³` on the whole cell of Γ*. So the eight types from 0.0113 on should close as whole-cell slabs, and the
   six below need one or two inner shells first (the part of the slab inside `ℋ_0.2` or `ℋ_0.25`). **No slab of this kind
   was solved**; each is a solve without symmetry. About 45 solves if the gaps of slabs are those of the cells above.
4. **The rest of the neighbour cells, and relabelled copies.** What is left of the cell of Γ* without the edge `e` is
   `{t_e ≤ 0.3525}`: least energy 0.0042 (0.0061 for `t_e ≤ 0.3225`, 0.0133 for `t_e ≤ 0.25`): shells as in 3.
   **For graphs with three deleted edges there is a second low region**: the cell of Γ* without three edges at 0.4725
   that are permuted by a rotation of order 3 contains a configuration at `E* + 0.0024` at sup-distance 0.40 from both
   copies (`src/probe16.py`). It is `X*` in another labelling, with three of *its* edges at 0.4725 pressed down to the wall
   θ: that graph can be completed to a copy of Γ* in two ways. In its own labelling this configuration is 0.083 from `G*`
   and lies in `N⁺`. So (CELL) is a statement up to relabelling: the low parts of the cells of `F₁₆` are covered by the
   images of `N⁺`, of the torn cells and of the slabs of `M` under the relabellings that complete the graph to a copy of
   Γ*, and what remains of a neighbour cell (every completion broken by more than 0.12) by a few cells per graph and
   completion with least energies from 0.004. This part is not designed in detail; the number of graphs in `F₁₆` and of
   their completions is known only after the enumeration.
5. **Count.** 2 invariant certificates (I6); 23 torn cells; about 45 solves for the 15 types of slabs with their shells;
   the remainders of the neighbour cells: 30 to 150. **About 200 solves of 3 hours (100 to 1,000).** A device that was
   not tried: the linear inequality `ℓ(G) = Σ_{p∈P⁺} t_p − Σ_{p∈P⁻} t_p ≥ 0` over the swapped pairs (`ℓ(G*) = 2.0 = −ℓ(G′)`,
   `ℓ∘σ = −ℓ`), which holds without loss of generality and which `tbx.py` accepts as a cut with a multiplier; by Lemma 10
   (d) it helps only cells that do not contain `G*`.

### 3.5 Counts and cost

**Method.** (i) *Gaps:* the table of 3.2 for cells that contain low-energy configurations (0.085 up to `k = 12`, then
0.07, 0.055, 0.041 and 0.030 at degree 4; 0.006 at degree 6 with 16 labelled points); for cells that do not, the pilots
of 4.4: a pattern is excluded by E4 when the least energy of its cell exceeds `E*` by about 0.17 (levels 9, 11, 13), 0.14
(level 15) or 0.12 (level 16). (ii) *Patterns that are not excluded at level `k` ("alive"):* the induced graphs that
breadth-first chains meet in the sublevel set `{E ≤ E* + g, t_max ≤ 0.76}` (`src/bfs16.py`, `bfskeys16.py`: hard-wall
walks from all known stationary points below the level, 28,800 samples per level, 3 chains per sample). A pattern is
alive iff the least energy of its cell is below the threshold, and then the minimizer of its cell is a configuration of
that sublevel set; so the count at the level of the threshold is a lower bound. It grows with the sample: from half to
all samples by 15 % at the level 0.08, by 21 % at 0.12, by 29 % at 0.17. *Calibration against real solves*
(`src/calib16.py`, `logs/calib16.log`): of the 21 extensions that the pilots of 4.4 leave alive, the sampler had met 12 at
some level up to 0.17: all 11 whose cells have a least energy up to `E* + 0.023`, one of the 7 between 0.038 and 0.055,
none of the 3 at 0.15 to 0.17. So the families of a real run are at least 1.75 times the sampled ones, and the patterns
that are missed are those realized only in a small part of the sublevel set. Factor used for the undercount: 2.5 (1.75
to 5). (iii) *Certificates per alive pattern:* in the run for 11 points 5,215 exclusions for 2,793 alive patterns (1.9);
here 1.5 (1 to 2). The pilots of 4.4 (three parents, 144 extensions: 123 excluded, 21 not) do not measure this number:
it depends on how many excluded extensions share a minimal excluded pattern, and that is known only after a run.

Induced graphs along breadth-first chains (θ = 0.40):

| level `g` | graphs on 16 | `k = 7` | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | sum 7–15 | states `(H, c, v)` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.006 | 4 | 15 | 22 | 44 | 67 | 73 | 52 | 34 | 54 | 28 | 389 | 4,235 |
| 0.01 | 7 | 19 | 35 | 68 | 98 | 109 | 78 | 58 | 80 | 48 | 593 | 8,324 |
| 0.02 | 28 | 26 | 68 | 121 | 177 | 184 | 141 | 164 | 199 | 152 | 1,232 | 21,949 |
| 0.03 | 50 | 34 | 85 | 147 | 230 | 251 | 201 | 266 | 337 | 281 | 1,832 | 32,431 |
| 0.05 | 93 | 40 | 105 | 189 | 315 | 358 | 325 | 490 | 617 | 536 | 2,975 | 53,047 |
| 0.08 | 159 | 40 | 124 | 236 | 391 | 471 | 452 | 759 | 931 | 865 | 4,269 | 86,841 |
| 0.12 | 308 | 44 | 138 | 301 | 503 | 661 | 677 | 1,158 | 1,464 | 1,476 | 6,422 | 123,623 |
| **0.17** | 720 | 57 | 210 | 456 | 824 | 1,105 | 1,327 | 2,339 | 3,086 | 3,307 | **12,711** | 205,440 |

(The sampler of FINDINGS, θ = 0.237 and `t ≤ 0.80`, gives 1, 8, 43, 111, 464, 1,570 graphs on 16 vertices at the levels
0.01, 0.02, 0.05, 0.1, 0.2, 0.3: like 15 points, more than 13.) From the level 0.08 to the level 0.17 the sum triples: the
patterns of the bulk that E4 cannot exclude are two thirds of the work.

**Estimate.** Alive patterns: the row 0.17 for `k ≤ 13`, the mean of the rows 0.12 and 0.17 for `k = 14, 15` (threshold
0.14): 3,979 for `k = 7, …, 12` and 7,006 for `k = 13, 14, 15`; times 2.5: 10,000 and 17,500. Graphs on 16 vertices that
E4 does not exclude (threshold 0.12): 308 × 2.5 = 770. Graphs on 16 vertices that are tested with E4: the extensions of
the 6,000 alive patterns on 15 points that no smaller excluded pattern covers (taken as two each), each graph arising
from four or five patterns on 15 points (ratio of the last two columns): 2,700, and the 770 that stay.

| piece | certificates | each (loaded server) | CPU-hours |
|---|---|---|---|
| E4, `k ≤ 12` | 10,000 alive × 1.5 ≈ 15,000 | 6 s to 4 min | 540 |
| E4, `k = 13, 14, 15` | 17,500 alive × 1.5 ≈ 26,000 | 7, 14, 20 min | 6,000 |
| E4 as a first test at `k = 16` | 3,500 | 16 min | 930 |
| E6 on whole cells of graphs on 16 vertices | 770 | about 3 h (2.3 to 3.8, extrapolated, 4.6), 13 GB | 2,300 |
| C6 for (CELL) (3.4) | 200 (100 to 1,000) | about 3 h, 13 GB | 600 (300 to 3,000) |
| I6 | 3 | 75 s | below 1 |
| table of the enumeration | 205,000 states at the level 0.17, times 2.5, about 60 extensions each: 3·10⁷ entries | 2–3 ms in the Lean kernel (rate of the proof for 11 points) | about 20 |
| Lean kernel for the certificates (rate of the proof for 11 points after optimization: about 20 ms per triple type, 4 CPU-s for 93 types) | all | 3 to 15 s | about 130, plus the conversion to the normal form (as much again) |
| **in all** | **about 46,000 certificates (20,000 to 200,000)** | | **about 10,000 on the loaded server (5,000 to 50,000)** |

The range: the factor for the undercount (1.75 to 5 instead of 2.5), the certificates per alive pattern (1 to 2), the
time of a solve of degree 6 with 16 labelled points (2.3 to 3.8 hours), and the number of solves for (CELL).

For comparison: 11 points took 5,693 certificates and 324 CPU-hours of solves; the projection of FINDINGS for 13 points
with the unmodified route is 10⁵ certificates and 7,000 CPU-hours. 95 % of the cost is at 13 to 16 labelled points,
where the solves are slow and the junk of the bulk is still alive (4.4). Memory: the E6/C6 solves need 13 GB each, two at
a time under a limit of 30 GB.

**What would reduce it** (not measured, in the order of expected gain): an idle machine; SDPA instead of Clarabel (the
mass production for 11 points used it); degree 6 at the levels 9 to 13, where it excludes cells from 0.11 to 0.15 above
`E*` and degree 4 needs 0.14 to 0.17, at 7 to 8 times the cost of a solve (4.4): whether this pays depends on how many
descendants a pattern of the bulk has at the expensive levels, which only a run shows; degree 6 only for the triple
types with at least two edges (124 of 560) in E6/C6; the linear cut of 3.4.

### 3.6 Comparison of the routes, with the numbers of this study

| Route | Decisive measurement | Verdict |
|---|---|---|
| **A** sharp untyped three-point certificate | gap 0.0175 (`K = 12`), **0.0163 (`K = 14`)**; the owner's face searches end at a margin of −2·10⁻⁶ at degree 30 | no collapse; nothing to build on |
| **B** typed certificate on a coarse class (orbit classes, closest-pair labels: earlier attack) | `E* − 0.03` at `K = 8` with all 16 points labelled but the pairs unconfined; here: any cell with free points is at `E* − 0.04` or worse, whatever the degree of its three-point part | not sharp; cannot localise below the saddle (0.0025) or the second minimum (0.0087) |
| **(b) of the brief**: localisation by a non-sharp certificate, then a covering of stationary configurations | the best non-sharp global bound localises to `{E ≤ E* + 0.016}`, a set that contains `X_2`, five saddles and more than ten contact graphs; the covering in 29 dimensions needs more than 2·10⁷ cells for a box of half-width 0.0009 (owner) | dominated twice: the localisation is too weak by a factor 10, and the covering is not needed, because the bound of degree 6 is exact on labelled cells that reach 0.12 to 0.23 from `G*` (three invariant certificates replace it) |
| slack budget of the untyped certificate on subconfigurations (2.5) | the slack carries 10 % of the excess | no |
| **G unmodified** (contact graphs, typed bound of degree 6 without two-point terms, families closed under induced subgraphs) | gap 0.83, 0.72, 0.61, 0.50, 0.40 for 8, …, 12 labelled points (0.11 per free point); induced graphs on 12, 13, 14 points in `{E ≤ E* + 0.3}`: 16,144, 15,725, 12,298 (undercounted) | at least 10⁵ certificates of 20 minutes to 3 hours: **more than 10⁵ CPU-hours**; not a route |
| **G⁺** (3.1–3.5) | gap 0.08 with free points at degree 4 in seconds; breadth-first families 5 to 18 times smaller; invariant inner certificates | **recommended**: about 10⁴ CPU-hours on the loaded server (5·10³ to 5·10⁴) |

---

## 4. Pilot evidence

All [N]. "Bound" is the value of the solver; where a corrected value (bound minus a bound for all residuals) exists it
agrees to the digits shown. "Least energy" is the lowest value that constrained minimisation (SLSQP, several starts) finds
in a cell: an upper estimate of the true minimum. Invariant solves: `rec/*.sym.json`; others: `rec/*.json`.

### 4.1 The inner certificates (I6): penalized energy on cells around `X*`, degree 6, group T, 75 s each

| box `B(G*, δ)` | `c` | bound − `E*` | least value of `E_c − E*` found in the box |
|---|---|---|---|
| 0.04 | 0.020 | `+9.8·10⁻⁶` | 0 (at `X*`) |
| **0.06** | **0.015** | **`+2.6·10⁻⁶`** | 0 |
| 0.10 | 0.005 | `+6.7·10⁻⁶` | 0 |
| **0.12** | **0.003** | **`+9.2·10⁻⁶`** | 0 |
| 0.06 | 0.030 / 0.045 / 0.055 / 0.065 | −1.847·10⁻³ / −3.80·10⁻³ / −5.12·10⁻³ / −6.47·10⁻³ | −1.85·10⁻³ / … (the valley towards the saddle) |
| 0.12 | 0.004 | −4.32·10⁻⁴ | −4.34·10⁻⁴ |
| 0.15 | 0.002 / 0.003 | −1.335·10⁻³ / −2.193·10⁻³ | −1.35·10⁻³ / −2.21·10⁻³ |

The certificate exists exactly when the penalized energy has its minimum at `X*`, and where it does not, the bound equals
the true minimum to three digits: **the relaxation of degree 6 is exact on these boxes for the penalized energy as well.**
The values `+3·10⁻⁶` to `+10⁻⁵` are the accuracy of Clarabel at the status "AlmostSolved"; for 11 points the same
certificates lost `4·10⁻⁷` to `7·10⁻⁷` after exact rounding of SDPA solutions.
Confinement from `(0.06, 0.015)`: `Σ (t − t*)² ≤ ε/c`, `|τ|₂ ≤ 0.433 √(ε/c)` = 0.0035 for `ε = 10⁻⁶`, 0.0061 for `ε = 3·10⁻⁶`
(needs then a Taylor theorem instead of the radius 1/250; Section 5).

*Near-side cells* (3.4; `src/mkinv16.py`; records `rec/near-*.sym.json`; group T, 50 to 80 s each): the 24 swapped pairs
with `u_p ≥ r₁` and at most `d` beyond their value in `G*`, the other pairs in `ℋ_b`, `b = d`.

| `r₁` (cut relative to the saddle value) | `d = b` | `c` | bound − `E*` | least value of `E_c − E*` found |
|---|---|---|---|---|
| **−0.03** | **0.12** | **0.003** | **`+2.2·10⁻⁵`** | 0 |
| −0.02 | 0.12 | 0.003 | `+1.2·10⁻⁵` | 0 |
| 0 | 0.12 | 0.003 | `+7.4·10⁻⁶` | 0 |
| 0.02 | 0.12 | 0.003 / 0.006 / 0 (plain energy) | `+2.1·10⁻⁶` / `+4.3·10⁻⁶` / `+4.2·10⁻⁵` | 0 |
| 0 | 0.15 | 0.003 | `+8.9·10⁻⁶` | 0 |
| 0.02 | 0.15 | 0.003 | `+1.1·10⁻⁵` | 0 |
| −0.02 / −0.03 | 0.15 | 0.003 | −3.9·10⁻⁵ / −1.35·10⁻⁴ | 0: a gap of the relaxation |
| 0.02 | 0.20 | 0.003 | −1.93·10⁻³ | 0: a gap of the relaxation |

So the relaxation of degree 6 is exact, to the accuracy of the solver, on cells around `X*` that reach 0.23 from `G*`, as
long as they end at most 0.03 behind the saddle; it loses `10⁻⁴` when the hull is taken with 0.15 and the cut is behind
the saddle, and `2·10⁻³` with 0.20. Seven of these eleven solves end with the status "NumericalError" at an accuracy of
`10⁻⁵` to `4·10⁻⁵` (among them the cell in bold); the status "AlmostSolved" was reached for the penalized cells with the
cuts at 0 and 0.02 and `d = 0.12`. For the cascade the first certificate needs an offset below `4.3·10⁻⁵` (then the configuration is in
`B(G*, 0.12)`), the box `(0.12, 0.003)` one below `1.08·10⁻⁵`, the box `(0.06, 0.015)` one below `1.2·10⁻⁶`.

### 4.2 Boxes with every pair confined (C6, plain energy), degree 6

| centre | half-width | bound − `E*` | least energy − `E*` | group, time |
|---|---|---|---|---|
| `X*` | 0.05, 0.08, 0.10, 0.12 | `+4.8·10⁻⁵`, `+1.3·10⁻⁵`, `+9·10⁻⁷`, `+1.5·10⁻⁵` | 0 | T, 75 s |
| `X*` | 0.15 / 0.20 (the box 0.20 contains the copy `G′`) | −2.6·10⁻⁵ / −4.27·10⁻³ | 0 | |
| T_d saddle S | 0.05 | **+1.067·10⁻³** | +1.068·10⁻³ | T_d, 75 s |
| S | 0.08 | +4.9·10⁻⁵ | +4.0·10⁻⁵ | |
| S | 0.10, 0.12 (contain `X*` and `G′`) | `+7·10⁻⁶`, `+9·10⁻⁶` | 0 | |
| S | 0.15 / 0.20 | −1.0·10⁻⁴ / −2.86·10⁻³ | 0 | |
| smallest box containing `B(G*, r)` and `B(G′, r)`, `r` = 0.10, 0.12, 0.15 (half-widths up to 0.18, 0.20, 0.23) | | −2.4·10⁻⁴, −1.10·10⁻³, −3.77·10⁻³ | 0 | T_d |
| second minimum `X_2` | 0.05, 0.08, 0.10 | **+8.70·10⁻³**, +8.72·10⁻³, +8.72·10⁻³ | +8.699·10⁻³ (`X_2` itself) | D_4d, 70 s |
| `X_2` | 0.15 / 0.20 | +7.96·10⁻³ / +5.7·10⁻⁴ | | |

The bound is the least energy up to `10⁻⁵` for half-widths up to 0.12; the gap is `10⁻⁴` at 0.15 and `3·10⁻³` to `4·10⁻³` at
0.20 to 0.23. (11 points: exact up to 0.175; 13 points: up to 0.10.) **The neighbourhoods of the saddle (margin
0.0025) and of the second minimum (margin 0.0087) are not a problem for the relaxation**: a box of half-width 0.05
around S has the bound `E* + 0.00107`, a box of half-width 0.20 around `X_2` is excluded.

Features of the rooted forms on fewer pairs destroy this (2.5): contact pairs only −1.40, pairs above −0.25: −0.081.

### 4.3 Whole contact cells (16 labelled points), degree 6, invariant solves

| cell | bound − `E*` |
|---|---|
| Γ*, θ = 0.24 / 0.27 / 0.30 / 0.33 / **0.40** / 0.44 | −0.0603 / −0.0531 / −0.0420 / −0.0293 / **−0.0060** / −0.0009 |
| Γ*, three states `[−1, θ₁]`, `[θ₁, 0.5255]`, `[0.5255, 0.76]` with `θ₁` = 0.25 / 0.33 | −0.0059 / −0.0009 |
| graph of `X_2`, θ = 0.24 / 0.27 / 0.30 / 0.33 / **0.40** / 0.44 | −0.0229 / −0.0278 / −0.0274 / −0.0226 / **+0.00069** / +0.0083 |
| graph of `X_2`, three states, `θ₁` = 0.25 / 0.33 | +0.0082 / +0.0052 |
| Γ*, θ = 0.40, degree 4 with two-point terms | −0.0295 |

Number of contact graphs met by the sublevel sets (same walks for all θ, `src/thscan16.py`):

| level above `E*` | θ = 0.20 | 0.24 | 0.27 | 0.30 | 0.33 | 0.36 | 0.40 |
|---|---|---|---|---|---|---|---|
| 0.005 | 1 | 1 | 1 | 1 | 1 | 1 | 2 |
| 0.01 | 4 | 8 | 4 | 4 | 4 | 4 | 8 |
| 0.02 | 16 | 18 | 14 | 15 | 12 | 13 | 28 |
| 0.03 | 18 | 25 | 15 | 17 | 19 | 19 | 45 |
| 0.05 | 29 | 39 | 36 | 25 | 30 | 39 | 100 |
| 0.08 | 51 | 60 | 65 | 49 | 53 | 83 | 177 |

The choice θ = 0.40: a lower threshold meets a third of the graphs but makes the whole-cell bound useless (0.04 to 0.06
below `E*`, more than the excess of 20 to 40 graphs); a higher one puts the 12 edges of `X*` at 0.4725 next to the wall.
The three-state cells are an option for the top level only: the 24 pairs of the saddle at 0.5268 sit on the wall 0.5255.

### 4.4 Cells with free points (E4), and what they exclude

*Gap on cells that contain `X*`:* the table of 3.2; degree 6 for comparison: one hub free −0.0177 (degree 4: −0.0413), two
hubs free −0.0425 (−0.0580), four hubs free −0.0828 (−0.0837).

*One step of the enumeration with real solves* (`src/ext16.py`; parent: a hub of `X*`, its six neighbours and one more
point, with the hub closed; all 64 extensions by a ninth point in contact with the current point; degree 4, two-point
degree 12; 13 to 41 s each; `logs/ext8_table.log`):

| | number | bound − `E*` |
|---|---|---|
| extensions excluded | **56 of 64** | 29 unbounded (the cell has no configuration: values of 10³ to 10⁶, once the status "primal infeasible"), 27 between +0.0065 and +0.88 |
| not excluded, least energy in the cell below `E* + 0.06` (they stay in the family, as they must) | 6 (among them the extension that `X*` realizes) | −0.033 to −0.078 for least energies 0, 0.0019, 0.0055, 0.019, 0.038, 0.055 |
| not excluded although the least energy found is `E* + 0.15` and `+ 0.17` | 2 | −0.019, −0.008; **degree 6 excludes both: +0.0296, +0.0227** (212 s, 280 s) |
| excluded with least energy found `E* + 0.14` and `+ 0.175` | 3 | +0.013, +0.013, +0.0065 |

So at this level the bound of degree 4 separates patterns that occur near `X*` from patterns that do not, with an
effective gap of 0.13 to 0.19 on the latter, and degree 6 lowers it. *The excluded patterns are smaller than the
extension:* removing labelled points greedily while the bound stays above `E* + 10⁻³` (`src/minpat16.py`) leaves 7, 8, 7 and
6 of the 9 labelled points in four cases at degree 4, and 5 of 9 in the one case tried at degree 6 (the bound of the
extension rises from +0.043 to +0.148). So one certificate on a pattern of 5 to 8 points covers many extensions at
higher levels by the induced-subgraph rule, as in the proof for 11 points.

*Patterns from the bulk* (`src/junk16.py`: 12 configurations of `{t_max ≤ 0.76}` with excess 0.11 to 3.6; the first `k` points
of a breadth-first chain; least energy found in the cell of the pattern minus `E*`):

| `k` | least energies of the 12 cells (sorted) |
|---|---|
| 9 | 0, 0, 0.002 (×6), 0.003, 0.003, 0.033, 0.087 |
| 11 | 0, 0, 0.002, 0.002, 0.003, 0.003, 0.004, 0.048, 0.050, 0.069, 0.073, 0.087 |
| 13 | 0.002, 0.017, 0.019, 0.026, 0.047, 0.052, 0.053, 0.067, 0.069, 0.107, 0.121, 0.131 |
| 15 | 0.019, 0.053, 0.069, 0.120, 0.123, 0.126, 0.142, 0.155, 0.180, 0.191, 0.429, 0.435 |

**A pattern on 9 to 11 points of an arbitrary configuration is, as a rule, also the pattern of 9 to 11 points of a
configuration within 0.005 of `E*`** (a patch of Γ* with one or two of the weak edges missing). No bound can exclude such
patterns; the junk of the bulk dies at 13 to 16 labelled points. This is the structural difference to 11 points, where
most graphs on 8 and 9 vertices were excluded: with 16 points a pattern on 9 points leaves 7 points free to repair it.

*Bounds of degree 4 on these cells* (`k = 15` and 16: 23,320 equations, 15 to 25 minutes, 2.9 GB):

| cell | least energy − `E*` | bound − `E*` |
|---|---|---|
| bulk 4, whole cell of its contact graph (`k = 16`) | 0.313 | **+0.0824** (excluded) |
| bulk 9, whole cell (`k = 16`) | 0.231 | **+0.0396** (excluded) |
| bulk 0, whole cell (`k = 16`) | 0.120 | **+0.0052** (excluded) |
| bulk 4, `k = 15` | 0.142 | **+0.0094** (excluded) |
| bulk 0, `k = 15` | 0.120 | −0.0150 |
| bulk 1, `k = 15` | 0.069 | −0.0278 |
| bulk 4, `k = 13` (16,082 equations, 7 to 9 minutes, 1.5 GB) | 0.131 | −0.0194 |
| **the same cell at degree 6** (34,788 equations, 57 minutes, 6.8 GB) | 0.131 | **+0.0217** (excluded) |
| bulk 9, `k = 13` | 0.121 | −0.0344 |
| bulk 0, `k = 13` | 0.107 | −0.0499 |
| bulk 1, `k = 13` | 0.069 | −0.0512 |

So on cells without a low-energy configuration the bound of degree 4 is 0.13 to 0.16 below the least energy found (0.115
to 0.23 on the three whole cells): a pattern of the bulk is excluded by E4 only when its cell is that far above `E*`,
which for the chains of the table above happens at 15 or 16 labelled points. All three whole cells are excluded at
degree 4, so the expensive certificate E6 is needed only for graphs whose cells come within about 0.12 of `E*`. Degree 6
is 0.11 below on the one cell with 13 labelled points that was tried and excludes it, at 7.5 times the cost of degree 4
(57 against 7.6 minutes).


*The same step at 10 and at 12 labelled points* (parents: the first 10 and 12 points of the same order of `X*`; degree 4;
`logs/ext10_table.log`, `logs/ext12_table.log`):

| parent | extensions solved | excluded | not excluded: least energy found in the cell (bound − `E*`) |
|---|---|---|---|
| 8 points (above) | 64 of 64, 13 to 41 s | 56 | 0 to 0.055 (6 extensions), **0.149 (−0.019), 0.172 (−0.008)** |
| 10 points | 64 of 64, 83 to 149 s | 56 | 0 to 0.055 (7 extensions; −0.075 to −0.013), **0.172 (−0.003)** |
| 12 points | 16 of 40 sampled, 3.3 to 8.6 min | 11 | 0 to 0.055 (5 extensions; −0.066 to −0.004) |

Smallest least energy among the excluded extensions: 0.175 (bound +0.0065 from 8 points, +0.024 from 10) and 0.230 from
12 points (+0.088). **So E4 excludes a cell when its least energy exceeds `E*` by about 0.17 with 9 to 13 labelled
points**, and keeps everything below; the patterns of the bulk fit (0.107 to 0.131 not excluded at 13 points), and the
threshold falls at the top: 0.14 with 15 labelled points (0.142 excluded, 0.120 not), 0.12 with 16 (0.120 excluded).

*Does the sampler of 3.5 know the patterns that stay alive?* (`src/calib16.py`, `logs/calib16.log`.) Of the 21 extensions
above that are not excluded, the graphs of 12 occur among the patterns that the walks of 3.5 met at some level up to
0.17: all 11 with a least energy up to 0.023; one of the 7 with a least energy of 0.038 to 0.055 (and that one only at
the level 0.17); none of the 3 at 0.149 to 0.172. So the walks undercount the alive patterns at these three parents by a
factor 1.75, and by more among the patterns that lie higher.


*Local statements with few labelled points do not work.* A point with exactly `d` contact neighbours (the point closed,
its neighbours labelled, nothing said about their mutual pairs): bound − `E*` = +0.236, +0.012, −0.055, −0.077, −0.086,
−0.091, −0.082, −0.020 for `d = 0, …, 7` (degree 4; degree 6 the same), +0.320 for 8 and +1.245 for 9 neighbours. So one
certificate each proves that a minimizer has no point with fewer than 2 or more than 7 contact neighbours, and nothing
between: the least energy of a configuration with a vertex of degree 4 is `E* + 0.008` (a saddle), and the bound with 11
or more free points is the linear-programming bound. A point with five pairwise non-adjacent neighbours (not realizable):
−0.00014; four points pairwise in contact: −0.067. Closed sets of labelled points (a connected component of the contact
graph with fewer than 16 points) are excluded: +0.005 (a triangle), +0.011 (4 points), +0.068 (8 points); so the case
"all labelled points closed" of the chain needs one cheap certificate per pattern.

### 4.5 The cover of the cells of `F₁₆` (C6)

*Least energy on slabs around `X*`* (`src/local16.py`; one pair orbit at distance `δ` or more from its value in `G*`, all
pairs within `2δ`; 12 orbits × 2 sides):

| `δ` | smallest | median | largest |
|---|---|---|---|
| 0.04 | 0.00046 (pairs at 0.0019) | 0.0011 | 0.0057 (pairs at 0.6569) |
| 0.06 | 0.00098 | 0.0021 | 0.0138 |
| 0.08 (the slabs reach to within 0.007 of the copy `G′`) | 0.00007 | 0.0037 | 0.0263 |

Since the cascade of 4.1 covers `B(G*, 0.12)` without slabs, these numbers are needed only as a fallback (a peeling
around `B(G*, 0.06)` with 24 types of slabs and margins of `10⁻³`).

*Least energy on slabs of the whole cell of Γ*, one pair at distance 0.25 or more from `G*`* (`oracle16.py`): 0.0442 (a pair
at 0.0019 upwards), 0.0262 (a pair at −0.445 upwards), 0.0480 (an edge at 0.4725 upwards), 0.0040 (a pair at 0.0019
downwards: this slab contains the neighbourhood of the copy `G′`), no configuration found (a pair at −0.445 downwards).
Against the gap 0.006 of the whole cell these slabs close with room, except those that reach the copy; this is why the
cover is made around both copies (3.4).

*The region between the copies* (`src/mkinv16.py`; `cfg/mid-r*-D6.json`). Middle cell: all 24 swapped pairs within `r` of
their saddle value, the other pairs in `ℋ_0.12`; degree 6, T_d-invariant, 75 s:

| `r` | bound − `E*` | least energy − `E*` |
|---|---|---|
| 0.03 | +1.931·10⁻³ | +1.91·10⁻³ |
| **0.05** | **+1.078·10⁻³** | +1.068·10⁻³ |
| 0.07 | +2.70·10⁻⁴ | +2.6·10⁻⁴ |

The bound is the least energy also on this cell, which is 0.2 wide in the 96 other pairs and contains no copy. It stays
so when the other pairs are given more room: with `r = 0.05` and the other pairs in `ℋ_b`, `b` = 0.15, 0.20, 0.25, 0.30
(reach up to 0.38), the bound is `+1.098·10⁻³`, `+1.087·10⁻³`, `+1.073·10⁻³`, `+1.089·10⁻³` against the least energy
`+1.068·10⁻³` in all of them (differences of `10⁻⁵`: the accuracy of the solver). **With the 24 swapped pairs confined to
a range of 0.1, the width in the other 96 pairs costs the relaxation nothing**; with the swapped pairs free over both
copies the hull `ℋ_0.12` has a gap of `1.1·10⁻³`, and the near-side cells of 4.1, where the swapped pairs range over 0.19
to 0.27, are exact inside `ℋ_0.12`, lose up to `1.3·10⁻⁴` inside `ℋ_0.15` and `1.9·10⁻³` inside `ℋ_0.20`. The torn cells
restrict two swapped pairs and leave 22 free; where they stand between these cases is what the running solve measures. (An attempt to measure it with invariant cells
failed: cells in which a whole orbit of pairs lies outside `ℋ_0.12` have no configuration or least energies of 0.9 and
more, `mkinv16.py … orbslab`.)

*Torn cells* (`mkinv16.py torn`, `logs/torn_*.log`; 23 cells, which are all cells of their kind up to automorphisms
*[wrong: there are 29 kinds, and nine of them are not among these 23; corrected on 1 December, 10.5 (b)]*).
Least energy found on `{G ∈ ℋ_0.12 : u_p ≥ 0.03, u_q ≤ −0.03}`: **0.00321 to 0.00455**, median 0.0036. On
`{G ∈ ℋ_0.12 : u_p ≥ 0.05, u_q ≤ 0}` (the cells that remain when the near-side cell is cut at the saddle value and the
middle cell with `r = 0.05` is used): 0.00242 to 0.00308, median 0.0026. The cell with the least energy 0.00321
(`cfg/torn-r030-r-30-b120-q05_11-D6.json`) is being solved at degree 6 (no symmetry; started 28 Nov 00:38; `STATE.md`).

*Slabs outside the hull* (`mkinv16.py outside`, `logs/outside_*.log`): one pair outside its interval of `ℋ_b`, the other
pairs anywhere in the cell; one pair for every orbit of T, both sides; least energy found:

| cell | `b` | slabs with a configuration | smallest | median | largest |
|---|---|---|---|---|---|
| cell of Γ* | 0.12 | 19 | 0.0040 | 0.0093 | 0.063 |
| cell of Γ* | 0.15 | 18 | 0.0076 | 0.0165 | 0.076 |
| `M` of 3.4 (the 24 edges at 0.4725 or 0.5785 down to `0.4725 − b`) | 0.12 | 19 | 0.0033 | 0.0081 | 0.058 |
| the same | 0.15 | 18 | 0.0047 | 0.0110 | 0.074 |
| cell of Γ* with the 12 edges at 0.4725 free in `[−1, 0.76]` | 0.12 / 0.15 | 20 / 19 | 0.0024 / 0.0024 | 0.0053 / 0.0061 | 0.029 / 0.056 |

Orbits of T that σ exchanges give the same value: up to the 24 automorphisms there are 15 types for `b = 0.12` and 14 for
`b = 0.15` (their values: 3.4). The lowest slabs are those of a swapped pair pushed beyond its value in `G*` (0.0033;
0.0047) and of a pair at −0.445 (0.0039 and 0.0046; 0.0058 and 0.0071).

*The value 0.0024 of the last row is `X*` in a second labelling* (`src/probe16.py`, `logs/probe_0_4.log`). The configuration
has the three edges (0,4), (2,12), (10,14) of Γ* at 0.085 and the three pairs (0,6), (10,15), (12,13), which are not edges
of Γ*, at the wall 0.40. Its sup-distance from `G*` is 0.40, from `G′` 0.57. After the relabelling
(4, 0, 3, 6, 15, 8, 1, 10, 14, 5, 7, 2, 11, 12, 13, 9) it is 0.083 from `G*`, and an unconstrained relaxation leads to `X*`.
The contact graph of `X*` in that labelling has 39 edges in common with Γ*: it lacks the three edges named (edges at
0.4725, permuted by a rotation of order 3 of `X*`) and has the three pairs at the wall instead (pairs at 0.0019 in `G*`).
From starts near `X*` the same slab (the edge (0,4) below 0.3525) has the least energy 0.0042. So the cell of the graph
"Γ* without these three edges" has two low regions that no automorphism of Γ* relates (3.4, item 4).

*Neighbour cell* (`mkinv16.py edge`, `logs/edge_cell.log`): the cell of Γ* without one edge `e` at 0.4725 has the least
energy 0.00185; with `t_e ≤ 0.3525`: 0.0042; with `t_e ≤ 0.3225`: 0.0061; with `t_e ≤ 0.25`: 0.0133 (at sup-distances
0.076, 0.125, 0.152, 0.22 from `G*`).

*An earlier design* peeled the cells beside the middle cell around `B(G*, 0.12)` (`src/side16.py`): slabs "one swapped pair
at least 0.05 on the near side, one more pair at distance 0.12 or more from `G*`" have least energies 0.0040 to 0.0118
(ten slabs). The near-side cell makes these slabs unnecessary.

*One slab as a solve without symmetry.* `slab-star-p+0002p-d060-o120`: the pair (0, 1) at 0.0019 between 0.06 and 0.12 above
its value, all other pairs within 0.12 of `G*` (the widest and softest slab of the first shell; least energy found
`E* + 0.00098`). This slab belonged to an earlier design (a peeling around `B(G*, 0.06)`); it was kept as the measurement of
the time of a solve without symmetry. It was not finished when this was written (2 h 14 min, 12.7 GB) and is left
running; `STATE.md` says how to read it.

### 4.6 Cost of a solve without symmetry

A cell with 16 labelled points and no symmetry has 560 triple types, 49,560 coefficient equations and about 3.6·10⁵
scalars in PSD blocks (11 points: 165 types, 15,015 equations, 1.1·10⁵ scalars). Three such solves were started with
Clarabel on one thread; none had finished when this was written:

* `box-star-d080-D6` (the box `B(G*, 0.08)`, whose value the invariant solve gives in 75 s): 12.7 GB; stopped after 51
  minutes, unfinished, to free memory.
* `slab-star-p+0002p-d060-o120` (the slab of 4.5): 12.7 GB; started 27 Nov 22:35, unfinished after 2 h 14 min, left running.
* `torn-r030-r-30-b120-q05_11-D6` (the torn cell of 4.5): 12.7 GB, reached after 7 minutes (the time to build the
  program); started 28 Nov 00:38, left running.

The time of 3 hours used in 3.5 is an extrapolation from the solves of degree 6 with free points, which have the same
structure: 253 s, 582 s and 1,250 s for 15,960, 20,895 and 26,775 equations without two-point terms (exponent 3.1: 8,300 s
or 2.3 hours for 49,560 equations), and 3,441 s for 34,788 equations with them (1.2 times that rule; the exponent 3.9 of
the last two points gives 3.8 hours). It is consistent with the unfinished runs and is not a measurement. All times are
those of a server with a load of 40 to 70 on 64 logical cores.

---

## 5. Risks, and what could break

1. **The size of the enumeration is an estimate.** The counts of 3.5 are the patterns that walks in sublevel sets meet at
   the level of the threshold of E4 (0.17), times 2.5. The walks miss patterns that are realized only in a small part of
   the sublevel set: of the 21 extensions that the pilots leave alive they had met 12 (4.4), and the count at the level
   0.17 still grows by 29 % when the sample is doubled. Chains that close a point too early add patterns of their own (a
   point with 2 to 4 neighbours is not excluded by a local certificate, 4.4). All of this dies late, at 13 to 16
   labelled points, where a certificate costs 7 to 25 minutes (degree 4) or hours (degree 6). If the families at these
   levels are five times the estimate, the cost is 5·10⁴ CPU-hours instead of 10⁴. **This is decided by running the
   levels up to 12, which cost about 500 CPU-hours.** Degree 6 at the levels 9 to 13 may pay (3.5).
2. **Nothing is exact yet.** All margins are floating point. The exclusions would be accepted with a corrected bound of
   `10⁻⁴` as for 11 points; the inner cascade needs an offset below `1.2·10⁻⁶` at its last step for the radius 1/250
   (Clarabel: `3·10⁻⁶` at "AlmostSolved"; SDPA with exact rounding gave `4·10⁻⁷` to `7·10⁻⁷` for 11 points). Fallbacks: the
   box `(0.04, 0.02)`, or a Taylor theorem at `X*` (sampled radius 0.07 against the 0.006 that `ε = 3·10⁻⁶` needs). The
   near-side certificate needs an offset below `4.3·10⁻⁵`; Clarabel ended it at the status "NumericalError" with an error
   of `2·10⁻⁵`, so it has to be solved again with SDPA, or the cell cut at the saddle value is taken (status
   "AlmostSolved", `7·10⁻⁶`) with the torn cells that belong to it (least energies from 0.0024).
3. **The cover of the top cells outside the near-side cell is designed and not solved** (3.4). Obtained: the near-side
   cell (invariant, `+2·10⁻⁵`) and the middle cell between the copies (invariant, `+1.08·10⁻³`). Known as least energies
   only: the 23 torn cells (0.0032 to 0.0046), the slabs outside the hull (15 types from 0.0033; 14 types from 0.0047
   outside `ℋ_0.15`), the neighbour cells (0.0042 to 0.0133). Solved: none; the worst torn cell is running, and each is a
   solve of about 3 hours. The lowest margins are 0.003 to 0.005, against gaps that are known only for cells of other
   shapes: `10⁻⁵` to `10⁻⁴` on the near side up to a reach of 0.23, `10⁻³` on `ℋ_0.12`, `4·10⁻³` on `ℋ_0.15`, `6·10⁻³` on the
   whole cell. A slab that does not close is cut into shells; the count of 100 to 1,000 allows for that, and the peeling
   covers for 11 points had 87 to 194 cells per graph.
4. **`F₁₆` and relabelled copies.** Every graph whose cell has a least energy below the gap of E6 stays; the samples find
   4 at the level 0.006 and 7 to 9 at 0.01. The gap of E6 on a whole cell was measured for two graphs only, both with
   symmetry (0.006 for Γ*, 0.008 for the graph of `X_2`); a solve for a graph without symmetry takes 3 hours and was not
   made. If the gap is 0.02 on typical graphs, `F₁₆` has about 30 graphs. The cells of some of them contain `X*` in a second
   labelling pressed against a wall (found at `E* + 0.0024` for Γ* without three edges, 4.5). (CELL) therefore has to
   list, for every graph of `F₁₆`, the ways to complete it to a copy of Γ*, and to cover what no completion reaches.
   **This part of the design is a sketch**; it was found in the last hour of the study.
5. **The kernel side.** The two-point terms (Lemma 8) need a soundness theorem and a place in the normal form of a
   certificate (the proof for 11 points has the positivity of Legendre kernels from the kernels of the circle, `lp_psd`);
   invariant certificates have to be expanded to all 560 triple types or the soundness theorem has to know the group;
   breadth-first chains with closed points need a new enumeration theorem. Certificates with 560 triple types are 3.4
   times the largest of the proof for 11 points (165 types): Lean time and memory per certificate grow accordingly.
6. **Memory.** E6/C6 need 13 GB each; under a limit of 30 GB two run at a time, so 3,000 CPU-hours of them are two
   months of wall time unless more memory is allowed.
7. **Solver accuracy.** Many solves end with the status "NumericalError" at an accuracy of `10⁻⁵`; margins below `10⁻⁴`
   are not resolved. The cells with margins of `5·10⁻⁴` to `10⁻³` need SDPA or more precision. Half of the exclusions at
   the low levels are cells without any configuration: there the value is unbounded, the solver stops at a large number,
   and an exact certificate needs a point of bounded size (a cap on the objective), as for 11 points.
8. **Lemma 11 (c)** cites the solution of Tammes' problem for ten points; if that is unwanted in a formal proof, graphs
   with ten independent vertices are excluded by certificates like all others.

What would break the route: a family at the levels 13 to 15 in the hundreds of thousands (then the two-point terms have
to be complemented by three-point terms of higher degree for the free points, which the model of exact identities
cannot afford), or a cell of `F₁₆` whose cover needs boxes of half-width above 0.2 where the least energy is below 0.003.

---

## 6. First steps, in order

1. **Kernel and normal form:** add the two-point terms with class matrices to the typed certificate on S² (Lemma 8) and
   check one E4 certificate end to end (take `cfg/ext8-002.json`: 9 labelled points, bound `E* + 0.043`, 27 s).
2. **The inner cascade, exactly:** `near-r-30-d120-b120-D6-c0030`, `box-star-d120-D6-c0030`, `box-star-d060-D6-c0150` (and
   `box-star-d040-D6-c0200`) with SDPA and exact rounding; gate: offsets below `4·10⁻⁵`, `10⁻⁵`, `10⁻⁶`. Expand the
   invariant solution to all triple types (`tbsym.py` keeps the representatives only). Write the rigidity lemma for
   `|G − G*|₂ ≤ 0.01`.
3. **The enumeration up to 12 labelled points** with real solves (degree 4, two-point degree 12; about 500 CPU-hours):
   states, table, minimized excluded patterns (`minpat16.py` shows the minimization). Gate: the families at 12 points
   number in the thousands, not in the hundreds of thousands. Compare degree 6 at the levels 9 to 12.
4. **Levels 13 to 16**, then E6 on the graphs on 16 vertices that remain; this fixes `F₁₆`.
5. **The cover of the top cells:** read the solve of the torn cell that is running
   (`rec/torn-r030-r-30-b120-q05_11-D6.json`; least energy of the cell 0.00321). Then the other 22 torn cells, the slabs
   of `M` starting with the lowest (a swapped pair beyond `G* + 0.15`: 0.0047), one remainder of a neighbour cell
   (`t_e ≤ 0.3225`: 0.0061); list the completions of the graphs of `F₁₆` to copies of Γ*; try the linear cut of 3.4.
6. **Exclusion of the cell of `X_2`** and of the box around S as the first exact certificates of their kind (both are
   invariant and take a minute).

---

## 7. The enumeration up to 12 labelled points, measured (28 and 29 November 2026)

*Added on 29 November 2026 by the session that carried out step 3 of Section 6. Everything in this section is floating
point ([N]): counts of solver outcomes, estimates from random samples, results of numerical minimisation. Nothing here is a
certificate or a proof; "excluded" means that a floating-point bound exceeds `E*` by more than `10⁻⁴`. Programs:
`src/enum16*.py` (see `README.md`). Records: `rec/enum16/` (`solves.jsonl`: one line per solve; `level-L<k>.json`,
`states-L<k>.jsonl`, `cands-L<k>.jsonl` for the complete levels; one sub-folder for each other run; `side/` for the samples,
the solves of other degrees and the least energies). Logs: `logs/enum16/`.*

### 7.1 Result

**The gate of step 3 is not met.** With the bound that Section 3 specifies for the enumeration (E4: degree 4, two-point
terms of degree 12, θ = 2/5) the families at 12 labelled points do not number in the thousands. They pass the thousands at
8 labelled points and the hundreds of thousands at 10; at 12 about a million states are not excluded.

| labelled points | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| kept states (graph, closed points, current point, first point) | 118 | 588 | 2,789 | 12,400 ± 500 | 48,000 ± 6,000 | 166,000 ± 20,000 | 539,000 ± 82,000 | 1,070,000 ± 270,000 |
| kept patterns (graph, closed points) | 91 | 417 | 1,872 | 8,400 ± 600 | 37,000 ± 5,000 | 136,000 ± 18,000 | 461,000 ± 73,000 | 920,000 ± 230,000 |
| kept graphs | 18 | 71 | 329 | | | | | |
| growth of the states from the level before | 4.7 | 5.0 | 4.7 | 4.5 | 3.9 | 3.4 | 3.2 | 2.0 |
| estimate of 3.5 for the graphs that stay (row 0.17 times 2.5) | | | 142 | 525 | 1,140 | 2,060 | 2,760 | 3,320 |

(Levels up to 7: complete enumeration, counts of solver outcomes. Levels 8 to 12: a random part of the family with known
inclusion probabilities, 7.2; the numbers are unbiased estimates with their standard errors. Graphs were not estimated
above level 7.)

*Why* (7.5). **The bound of degree 4 is far weaker on the cells of this enumeration than on the cells on which Section 4.4
measured it.** There, on one-point extensions of patches of `X*`, it excluded what lies more than about 0.17 above `E*`.
Here minimisation finds no configuration within 0.17 of `E*` in the cells of most kept states (71 % at 6 points, 91 % at
9, 96 % at 12), and the bound is 0.3 below the least energy found (median; up to 1.4). The cells that survive this way
have closed points with few neighbours. One such closing is cheap (a point that is closed after two, three or four
neighbours: least energy found `E* + 0.088`, `+ 0.016`, `+ 0.002`) and cannot be refuted; several together are
expensive, and the bound does not see it. In addition the walks of 3.5 miss most of the states that do contain a
low-energy configuration: the factor is 5 to 20 at 6 to 12 points, against the 2.5 that was assumed.

*Cost* (7.8). A complete run of the levels 8 to 12 as specified would take 6·10⁴ to 2.5·10⁵ CPU-hours instead of 540, and
the levels 13 to 16 about 10⁶ (2·10⁵ to 5·10⁶; an extrapolation, these levels were not run), against 6,900 in Section 3.5.

*What was tried against it* (7.6). Degree 6 as the deciding bound removes 40 % of the kept states at 6 and 7 points, 88 %
at 11 and 92 % at 12; that leaves about 90,000 states at 12 points, at 20 minutes and 5 GB a solve. Degree 8 removes 80 %
at 7 points, at 5.4 minutes and 3.4 GB a solve. A lower contact threshold (1/5) with the first point of the chain chosen
as a point of least degree gives 33,000 ± 6,000 states at 11 points and 28,000 ± 9,000 at 12, against 539,000 and
1,070,000: that family has stopped growing.

**One changed enumeration has families in the thousands, on the evidence of samples.** With θ = 1/5, a first point of
least degree and degree 6 as the deciding bound, the states that remain are estimated at 500 ± 55, 1,700 ± 300,
3,200 ± 700, 2,600 ± 1,000 and 2,000 ± 1,200 at 7 to 11 labelled points; at 12 points degree 6 excludes all 30 sampled
states, which bounds that family by a few thousand (7.6). It is not the enumeration that Section 3 specifies, and it is
not yet a route: its levels 13 to 16 were not run; a solve of degree 6 takes 19 minutes and 5 GB at 12 points and one to
three hours and 7 to 13 GB above; and the top of the proof is not available at this threshold, where by 4.3 the bound for
a whole contact cell is 0.06 below `E*` instead of 0.006 (7.6, 7.8, 7.9).

### 7.2 What was run

*Patterns and cells* as in 3.1 and 3.3. A *pattern* is a graph `H` on `k` labelled points with a set `c` of closed points;
its cell has `t ∈ [θ, 19/25]` on the edges, `t ∈ [−1, θ]` on the other labelled pairs, and the `16 − k` unlabelled points as
one class with `t ∈ [−1, θ]` to the closed points and `t ∈ [−1, 19/25]` to everything else. A *sub-pattern* on a set `U` of
the labelled points: the induced graph, with those closed points of `U` closed whose neighbours all lie in `U`. The cell of
a pattern is contained in the cell of each of its sub-patterns, and the relaxation is monotone under refinement of the
classes; so a pattern with an excluded sub-pattern is excluded, and the sub-patterns of a pattern that is not excluded are
not excluded.

*States and steps* as in 3.3: a state is a pattern with its current point `v` and the first point of the chain; a step adds
a point in contact with a set `S ∋ v` of points that are not closed (`2^(open−1)` candidates), or closes `v`. Level `k` =
the states with `k` labelled points. **One deviation from 3.3:** there the next current point is "the first labelled point
that is not closed", which depends on the order of labelling, while the states were counted up to isomorphism of (graph,
closed points, current point), which forgets that order. Here the rule depends on the state only: among the points that
are not closed the lowest layer (graph distance from the first point: breadth first), then the most closed neighbours,
then the most labelled neighbours, then the first in a canonical labelling. Any such rule gives a valid chain. The
sampler of 3.5 was run again with this rule (`enum16samp.py`, 7.4), so that the counts of the run and of the sampler refer
to the same families.

*Decisions.* A candidate state is kept unless its pattern is excluded. A pattern is excluded when the bound, corrected for
the residuals of the solution (solver tolerance `10⁻⁸`), exceeds `E*` by more than `10⁻⁴`, as in 4.4; a solve that ends with
the status "primal infeasible" counts as an exclusion (the relaxation of the cell is empty). Every decision is a solve on
the cell of the pattern itself, or follows from solves by the monotonicity above: *cover* (a sub-pattern has an excluded
solve) or *infer* (the same graph with more closed points has a solve that is not excluded). No decision uses minimisation
or sampling. Solves are spent smallest first: for a candidate with the new point (or the newly closed point) `f`, the
sub-patterns on the `m` points nearest to `f` are decided before the pattern itself; an excluded pattern with a margin of
`10⁻³` is minimized (points removed, closed points opened, one at a time: the procedure of `minpat16.py`) and stored, and
candidates that contain a stored pattern need no solve.

*Complete levels: 1 to 7.* Level 8 complete would have taken about 60 CPU-hours and level 9 about 500, so the complete
enumeration stops at 7 (a complete level 8 was started and stopped after 4.4 CPU-hours; its solves were reused).

*Levels 8 to 12: a random part with known probabilities.* Every state above level 7 gets one canonical predecessor (the
least key among its predecessors that can be reached from level 7; those that add a point, if there are any). A state of
level 7 is live with probability `q₇`; a state above is live iff its canonical predecessor is live and, when that
predecessor has one point less, a hash of its own key is below `q` of its level. Only live candidates are solved. Every
kept state of level `L` is then live with the same probability `p_L = q₇ ⋯ q_L`, so (live kept states)`/p_L` is an unbiased
estimate of the number of kept states; the number of kept patterns is estimated by the sum of `1/m` over the live states,
divided by `p_L`, where `m` is the number of reachable states with the pattern of the state (`enum16est.py`). The
standard errors are the spread over four groups of seeds of level 7, which contains the clustering by ancestry. (That the
predecessors of a kept state are kept is the monotonicity above.) Here `q₇ = 1` and `q = 0.05, 0.2, 0.3, 0.3, 0.3` at the
levels 8 to 12. Test: with a combinatorial rule in place of the solver, the means of 400 thinned runs are 48, 453 ± 11,
4,879 ± 134 states and 39, 326 ± 9, 3,277 ± 99 patterns against the exact 48, 460, 4,949 and 39, 327, 3,331.

*Checks of the machinery.* (i) With a monotone combinatorial rule in place of the solver, the driver (with covers,
inferences, chains, minimization, restarts) keeps exactly the states of a direct search, at all levels tried (up to 4,949
states). (ii) The compiled sub-pattern test agrees with a brute-force test on 3,000 random pairs. (iii) The small cells
reproduce the numbers of 4.4: a closed point without neighbours `+0.236`, with one `+0.012`, a closed triangle `+0.005`,
four closed points `+0.011`. (iv) Every state that the sampler met at the levels 0.03 to 0.35 is among the kept states
of the complete levels (for instance all 223 states of level 7 met at 0.35). (v) No bound is above the least energy that
minimisation found in the same cell: 2,599 solves of degree 4 (167 of them exclusions), 571 of degree 6 and about 270 of
degree 8 with θ = 2/5, and 1,397 of degree 4 and 319 of degree 6 with θ = 1/5; the smallest difference is
0.065 (`enum16sum.py check`). Of 240 excluded cells with 6 to 9 labelled points, minimisation finds no
configuration in 73 and least energies from `E* + 0.144` in the others.

*Compute.* worldstream, at most 32 single-thread processes at nice 19 and 40 GB as agreed with the owner (cap 600
CPU-hours). Recorded: 392 CPU-hours of solves and minimisations (289 for degree 4 at the two thresholds, 75 for
degree 6, 17 for degree 8, 11 for the least energies; `run/enum16-side/cpuh.py`). Solves that were stopped, the drivers,
the sampler, the estimates and the tests are not in the records: an estimated 10 to 20 CPU-hours more, so about 410 of
the 600. The last job ended at 05:03 on 29 November; nothing of this task runs any more.
The machine carried 10 to 40 threads of other sessions; a solve took 1.1 to 2 times the time measured on an idle core
(7.3).

### 7.3 Tables

**Complete levels** (E4, θ = 2/5; `rec/enum16/level-L<k>.json`). *Extensions*: entries of the table of 3.3 (a kept state of
the level before and a set `S`). *With a stored pattern*: extensions that contain a stored excluded pattern and need no
solve. *Candidate patterns*: different patterns among the remaining extensions; the closings of the kept states are
further candidates of the same level.

| level | parents | extensions | with a stored pattern | candidate states | candidate patterns | kept states | (graph, closed, current) | kept patterns | kept graphs | solves | CPU-h | stored patterns |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 0.00 | 1 |
| 2 | 1 | 1 | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 0.00 | 2 |
| 3 | 1 | 2 | 0 | 2 | 2 | 5 | 5 | 5 | 2 | 6 | 0.00 | 3 |
| 4 | 5 | 13 | 0 | 9 | 9 | 25 | 22 | 22 | 6 | 27 | 0.00 | 6 |
| 5 | 25 | 85 | 0 | 57 | 53 | 118 | 94 | 91 | 18 | 111 | 0.03 | 22 |
| 6 | 118 | 598 | 90 | 323 | 262 | 588 | 447 | 417 | 71 | 459 | 0.30 | 123 |
| 7 | 588 | 4,437 | 1,566 | 1,821 | 1,375 | 2,789 | 2,086 | 1,872 | 329 | 2,817 | 5.25 | 882 |

How the candidate patterns of the complete levels were decided (extensions / closings):

| level | kept by a solve | kept by inference | excluded by a solve | excluded by a stored pattern (after the first test) | solves for the minimization |
|---|---|---|---|---|---|
| 5 | 35 / 42 | 9 / 5 | 9 / 8 | 0 / 15 | 17 |
| 6 | 101 / 117 | 110 / 89 | 51 / 46 | 0 / 69 | 155 |
| 7 | 488 / 484 | 537 / 363 | 350 / 270 | 0 / 389 | 1,299 |

(No state with all points closed is kept at any level: a contact graph with a component of fewer than 16 points does not
occur. The minimization ends with all 7 points in 572 of 591 cases at level 7: what it removes there are closed points
that are opened, not labelled points.)

**Levels 8 to 12** (`rec/enum16/thinA/`). *Live parents*: live kept states of the level before. *Live candidates*:
candidate patterns whose state is live; only these are decided.

| level | live parents | their extensions | with a stored pattern | candidate states | live candidates | kept / excluded among the live extensions | kept / excluded among the closings | live kept states | probability `p_L` | kept states (estimate) | kept patterns (estimate) | extensions in all (estimate) | solves | CPU-h |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 8 | 2,789 | 31,310 | 17,555 | 8,972 | 457 | 338 / 119 | 273 / 248 | 621 | 0.05 | 12,420 ± 520 | 8,370 ± 560 | 31,310 | 1,699 | 4.7 |
| 9 | 621 | 9,668 | 5,436 | 3,610 | 473 | 279 / 194 | 202 / 202 | 482 | 0.01 | 48,200 ± 6,000 | 37,100 ± 5,100 | 193,000 | 618 | 4.9 |
| 10 | 482 | 10,978 | 6,203 | 3,986 | 895 | 277 / 618 | 221 / 237 | 498 | 0.003 | 166,000 ± 19,800 | 136,400 ± 18,300 | 1.1·10⁶ | 1,314 | 19.2 |
| 11 | 498 | 14,544 | 7,913 | 5,455 | 1,329 | 270 / 1,059 | 215 / 248 | 485 | 0.0009 | 538,900 ± 82,500 | 460,600 ± 72,700 | 4.8·10⁶ | 2,355 | 46.3 |
| 12 | 485 | 16,764 | 10,002 | 5,841 | 1,354 | 180 / 1,174 | 109 / 166 | 289 | 0.00027 | 1,070,000 ± 267,000 | 922,000 ± 227,000 | 1.9·10⁷ | 3,178 | 66.2 |

(The solves of level 8 include 918 for the minimization of excluded patterns up to 8 points; from level 9 on only patterns
up to 7 points were minimized. The solves of level 11 include 812 on sub-patterns with 7 and 8 points, those of level 12
1,780 on sub-patterns with 7 to 9 points. Solves on the cell of a candidate itself per live kept state: 1.3, 2.6, 3.2, 4.8
at the levels 9 to 12. Decisions are counted per pattern, and a pattern can belong to several live states: hence 621
live kept states for 338 + 273 kept patterns at level 8. The live kept states of level 12 have 3 to 9 closed points, most
of them 5 to 8.)

**Solves by size** (E4, θ = 2/5, all runs; `enum16sum.py solves`). Times on the shared machine, one thread. *Idle core*:
one solve as a command of its own before the batch, on the cell of the first `k` points of `X*`; the memory is that of
this process.

| labelled points | solves | not excluded | excluded | status other than Solved | time per solve: median (s) | 90 % (s) | largest (s) | idle core (s) | memory (GB) | equations | CPU-h |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 29 | 26 | 3 | 0 | 0.4 | 0.5 | 0.5 | 0.6 | 0.10 | 866 | 0.00 |
| 5 | 121 | 92 | 29 | 3 | 1.1 | 1.4 | 1.7 | 1.0 | 0.12 | 1,406 | 0.04 |
| 6 | 588 | 356 | 232 | 5 | 2.5 | 3.5 | 5.0 | 1.7 | 0.15 | 2,152 | 0.43 |
| 7 | 3,071 | 1,578 | 1,493 | 57 | 6.6 | 8.9 | 11.1 | 3.2 | 0.21 | 3,139 | 5.81 |
| 8 | 3,862 | 2,531 | 1,331 | 269 | 11.0 | 15.4 | 28.9 | 7.1 | 0.28 | 4,402 | 12.49 |
| 9 | 2,187 | 1,692 | 495 | 224 | 21.1 | 33.5 | 47.5 | 14.6 | 0.39 | 5,976 | 14.33 |
| 10 | 1,305 | 495 | 810 | 352 | 51.5 | 66.0 | 97.1 | 28.9 | 0.55 | 7,896 | 19.22 |
| 11 | 1,543 | 482 | 1,061 | 550 | 87.8 | 154.6 | 206.6 | 69.5 | 0.77 | 10,197 | 42.93 |
| 12 | 1,398 | 289 | 1,109 | 480 | 141.0 | 177.6 | 286.2 | 124.3 | 1.12 | 12,914 | 57.26 |

(14,114 solves and 152.5 CPU-hours in all, with the 10 solves on fewer than 4 points. The times agree with the table of
3.2.)

*Solver status* (`enum16sum.py status`). 1,940 of the 14,114 solves end with a status other than "Solved", nearly all with
"NumericalError": 2 % at 7 points, 7 % at 8, 10 % at 9, 27 % at 10, 36 % at 11, 34 % at 12 (risk 7 of Section 5). The
decision uses the corrected bound whatever the status. Of the solves that are not excluded, 638 have such a status; in all
of them the primal and the dual value agree to `10⁻³`, and in 3 the primal value is above `E* + 10⁻⁴`. Of the excluded ones,
1,302 have such a status, 37 of them with a corrected bound less than `10⁻³` above `E*`. In all, 531 solves have a
corrected bound within `10⁻³` of `E*` (303 not excluded, 228 excluded): these are the decisions that a different margin or
tolerance would move.

### 7.4 The measured families next to the estimates of Section 3.5

The estimate of 3.5 takes the induced graphs that walks in `{E ≤ E* + 0.17}` meet along random breadth-first chains, times
2.5. Rows 1 to 4 repeat it, with the two other counts of the same log (`logs/bfskeys16_th040.log`). Rows 5 to 7: the same
walks with the chain rule of this run (`enum16samp.py`, 86,400 chains per level; `logs/enum16/enum16samp.log`). Rows 8 to
10: the run. Rows 11 and 12: the kept states whose cell contains a configuration of low energy (7.5).

| labelled points | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| 1. graphs met by the walks of 3.5 at the level 0.17 | 10 | 28 | 57 | 210 | 456 | 824 | 1,105 | 1,327 |
| 2. the same times 2.5 (the estimate of 3.5) | | | 142 | 525 | 1,140 | 2,060 | 2,760 | 3,320 |
| 3. the same walks: (graph, closed points) | 14 | 43 | 132 | 418 | 1,134 | 2,642 | 4,810 | 6,175 |
| 4. the same walks: states (graph, closed points, current point) | 19 | 56 | 241 | 716 | 1,773 | 3,696 | 6,231 | 8,408 |
| 5. walks with the rule of this run, level 0.17: graphs | 9 | 21 | 39 | 82 | 158 | 315 | 603 | 888 |
| 6. patterns (graph, closed points) | 13 | 34 | 83 | 171 | 337 | 627 | 1,265 | 2,235 |
| 7. states | 13 | 35 | 97 | 230 | 463 | 770 | 1,323 | 2,246 |
| 8. run: kept graphs | 18 | 71 | 329 | | | | | |
| 9. kept patterns | 91 | 417 | 1,872 | 8,400 | 37,000 | 136,000 | 461,000 | 920,000 |
| 10. kept states | 118 | 588 | 2,789 | 12,400 | 48,000 | 166,000 | 539,000 | 1,070,000 |
| ratio of row 10 to row 7 | 9 | 17 | 29 | 54 | 104 | 216 | 407 | 477 |
| 11. kept states whose cell contains a configuration within 0.17 of `E*` | | 170 | 600 | 2,100 | 4,500 | 13,000 | 27,000 | 44,000 |
| 12. within 0.10 of `E*` | | 80 | 240 | 760 | 1,600 | 2,300 | 3,300 | none among 289 sampled (below about 11,000) |

Reading. (a) In the units of the run, the expectation of 3.5 at 12 labelled points is 3,300 graphs, or 15,000 patterns and
21,000 states (rows 3 and 4 times 2.5). The run keeps 920,000 patterns and 1,070,000 states. (b) The factor for the
undercount of the walks, which 3.5 takes as 2.5 (1.75 to 5), is the ratio of row 11 to row 7: 5, 6, 9, 10, 17, 20, 20 at
6 to 12 points. Row 11 is itself a lower estimate: the minimisation misses about one low cell in eight (7.5). (c) The
remaining factor between row 11 and row 10 (3.4, 4.6, 6, 11, 13, 20, 24) is the weakness of the bound: states that are
kept although their cell contains no configuration within 0.17 of `E*`. (d) With the rule of this run the walks meet fewer
graphs than with random chains (888 against 1,327 at 12 points): the rule is the more economical of the two, and the
excess of the run is not caused by it.

### 7.5 Why the families are large

**Least energy in the kept cells** (`enum16orc.py`: constrained minimisation from 24 to 40 starts; an upper estimate of the
minimum of the cell; on 80 patterns of 11 points that walks had met below a level, it found a configuration below that
level in 72). Share of the kept states by the least energy found in their cell, minus `E*` (`enum16sum.py least`):

| level (states checked) | ≤ 0.05 | ≤ 0.10 | ≤ 0.17 | ≤ 0.25 | ≤ 0.35 | above 0.35 or none found |
|---|---|---|---|---|---|---|
| 6 (all 588) | 6.1 % | 13.9 % | 29.3 % | 49.5 % | 75.3 % | 24.7 % |
| 7 (441 of 2,789) | 3.2 % | 8.6 % | 21.5 % | 43.1 % | 66.9 % | 33.1 % |
| 8 (all 621 live) | 1.3 % | 6.1 % | 16.7 % | 36.2 % | 59.1 % | 40.9 % |
| 9 (all 482 live) | 0.4 % | 3.3 % | 9.3 % | 26.6 % | 46.7 % | 53.3 % |
| 10 (all 498 live) | 0.0 % | 1.4 % | 7.8 % | 21.5 % | 45.2 % | 54.8 % |
| 11 (all 485 live) | 0.0 % | 0.6 % | 4.9 % | 17.7 % | 40.2 % | 59.8 % |
| 12 (all 289 live) | 0.0 % | 0.0 % | 4.2 % | 15.2 % | 30.1 % | 69.9 % |

(No configuration at all was found in 9 to 15 % of the cells at the levels 8 to 12.) So the bound of degree 4 keeps cells
whose least energy is 0.25, 0.35 and more above `E*`, in growing proportion. On the kept patterns that have a solve of
their own, the least energy found exceeds the bound by 0.29 (median) at 6 points and 0.34 at 7, at most by 1.25 and 1.46.
Section 4.4 found 0.13 to 0.19 on extensions of patches of `X*` and built the count on a threshold of 0.17. Patches of
`X*` itself and of its neighbourhood are a vanishing part of the family: the states with a configuration within 0.05 of
`E*` are 6 % at 6 points and none of the 1,272 sampled at 10 to 12 points.

**The decisions crowd at the threshold.** Of the solves on 8 labelled points that do not exclude, 47 % have a bound
within 0.02 below `E*`, and of those that exclude with a bounded value, 67 % have it within 0.02 above. Of the 289 kept
cells of level 12, 66 % have a bound within 0.01 below `E*` and 88 % within 0.02. A small gain in sharpness therefore
removes a large part of a family (7.6), and a small loss adds one.

**Closed points with few neighbours.** By the least number of neighbours of a closed point, the kept patterns of level 7
divide into 41 % (two neighbours), 37 % (three), 16 % (four), 4 % (five or six) and 1 % without a closed point; the live
kept states of level 12 into 18 %, 70 % and 12 % (two, three, four). A kept state of level 9 has mostly 3 to 5 closed
points among its 9, one of level 12 mostly 5 to 8 among its 12 (a chain through `X*` has one or two at 9 points). What
such a closing costs, alone (least energy found; the bound of degree 4; the neighbours pairwise not in contact / in a
path / in a cycle):

| closed point with | 2 neighbours | 3 neighbours | 4 neighbours | 5 neighbours |
|---|---|---|---|---|
| least energy found − `E*` | 0.088 / 0.122 | 0.016 / 0.051 / 0.223 | 0.067 / 0.002 / 0.038 | none / 0.002 / 0.000 |
| bound of degree 4 − `E*` | −0.055 / −0.055 | −0.075 / −0.077 / −0.046 | −0.073 / · / · | +0.013 / · / −0.089 |

A point of `X*` loses a neighbour at 0.4725 for 0.002: with θ = 2/5 the twelve weak edges of `X*` sit 4.6° from the
threshold, and every way of breaking some of them is a pattern of low energy. Single closings are thus real and cannot be
excluded; what is not real is most of their combinations, and those the bound does not see: a triangle with two closed
points has the least energy `E* + 0.37` and the bound `E* − 0.025`; a triangle of three closed points with a fourth point
attached `+0.46` and `−0.015`.

**What the walks miss.** Rows 7 and 11 of 7.4: of the kept states of level 7 about 600 contain a configuration within 0.17
of `E*`; the walks met 97 states at that level (and 223 at the level 0.35).

### 7.6 Other degrees, and other choices

**Degree 6 and degree 8 on the kept states.** A state is kept at a higher degree iff its own pattern is not excluded
at that degree (its predecessors have sub-patterns). So the family of a sharper bound is the part of the family of
degree 4 whose patterns survive it, and a uniform sample of the kept states measures its size without a second
enumeration (`enum16deg.py`, `enum16sum.py compare`; two-point terms of degree 12 as before; times on the shared machine).

| level | sample | degree 6 excludes | a solve of degree 6 | family of degree 6 (states) | degree 8 excludes | a solve of degree 8 |
|---|---|---|---|---|---|---|
| 6 | 80 kept patterns | 32 (40 %) | 21 s, 0.4 GB | 350 | 51 (64 %) | 180 s, 2.2 GB |
| 7 | 80 kept patterns | 32 (40 %) | 44 s, 0.6 GB | 1,700 | 63 (79 %) | 326 s, 3.4 GB |
| 8 | 150 kept states | 94 (63 % ± 4) | 105 s, 0.9 GB | 4,600 ± 500 | | |
| 9 | 150 kept states | 101 (67 % ± 4) | 219 s, 1.4 GB | 15,700 ± 2,700 | | |
| 10 | 100 kept states | 75 (75 % ± 4) | 337 s, 2.2 GB | 41,500 ± 8,700 | | |
| 11 | 60 kept states | 53 (88 % ± 4) | 672 s, 3.2 GB | 63,000 ± 24,000 | | |
| 12 | 36 kept states | 33 (92 % ± 5) | 1,231 s, 4.9 GB | 89,000 ± 54,000 | | |

Degree 6 never excludes a pattern that degree 8 keeps. The family of degree 6 grows by 2.8, 3.4, 2.6, 1.5, 1.4 from level
to level: an order of magnitude below the family of degree 4 at 11 and 12 points, and still an order above the thousands.
A solve of degree 6 takes 6 to 10 times as long as one of degree 4 at 8 to 12 points.

The same samples by the least energy found in the cell (states, and how many of them degree 6 excludes;
`enum16sum.py cross`):

| level | least energy ≤ 0.17 above `E*` | 0.17 to 0.35 | above 0.35 | none found |
|---|---|---|---|---|
| 8 | 24, 4 | 59, 34 | 52, 42 | 15, 14 |
| 9 | 9, 0 | 56, 35 | 53, 39 | 32, 27 |
| 10 | 6, 1 | 43, 30 | 39, 33 | 12, 11 |
| 11 | 4, 0 | 17, 17 | 33, 32 | 6, 4 |
| 12 | 1, 1 | 8, 6 | 20, 20 | 7, 6 |

At 11 and 12 labelled points degree 6 does what 3.5 assumes of degree 4: it excludes 85 of the 91 sampled states without
a configuration within 0.17 of `E*`, and 1 of the 5 with one. Its family is then about twice row 11 of 7.4. At 8 to 10
points it still keeps 21 to 29 % of the states without one.

**No bound tried comes close to the least energy of a cell with free points.** Over all cells where minimisation found a
configuration (check (v) of 7.2), the smallest difference between the least energy found and the bound is 0.083 at
degree 4, 0.078 at degree 6 and 0.067 at degree 8 with θ = 2/5, and 0.073 at degree 4 and 0.065 at degree 6 with θ = 1/5. This is the gap of 3.2
(0.06 to 0.09 on cells that contain `X*`, whatever the degree) seen on all cells: a state whose cell contains a
configuration within about 0.06 of `E*` is kept by every bound of this kind.

On the smallest patterns degree 6 gains nothing (the triangle with two closed points: −0.0245 at degree 4 and 6, +0.058 at
degree 8, +0.169 at degree 10; 0.3, 1.8, 17.5 and 219 s), and four points pairwise in contact, which 4.4 lists as not
excluded (−0.067), are excluded at degree 8 (+0.028).

**Degree 8 on the small patterns only** (run `B5`: degree 8 for patterns with at most 5 points, degree 4 above; 30 to 90 s
and up to 1.4 GB a solve): 51, 267 and 1,395 kept states at levels 5, 6, 7 instead of 118, 588, 2,789. Half the family,
the same growth: the patterns that survive at 6 and 7 points need certificates on 6 and 7 points. (A run with degree 8 up
to 6 points, `B6`, was stopped at level 6 for its memory.)

**A lower threshold, and a first point of least degree.** (i) θ = 1/5 (run `C20`): a closed point then has no other point
within 78.5° instead of 66.4°, and a closing with two neighbours is excluded by a certificate on three points
(`+0.17`; least energy found `+0.47`); with three neighbours the bound is −0.001 to −0.02 (least energies 0.16 to 0.39),
with four neighbours in a path or a cycle the cell is low (0.02, 0.01). (ii) The first point of the chain may be taken
with the least number of contact neighbours; once it is closed, no point can be closed with fewer (option
`--root-mindeg`; needs no certificate). Kept states at level 7: 2,789 as specified; 1,741 with (ii) (run `M`); 1,019 with
(i); 857 with both (run `MC20`; 791 patterns, 276 graphs). Above level 7 the run with both was followed on a random part
(`rec/enum16/thinMC20/`), as in 7.2:

| level | live kept states | probability | kept states (estimate) | kept patterns (estimate) | growth | solves | CPU-h | least energy found ≤ 0.10 / ≤ 0.17 / ≤ 0.35 above `E*` (share of the live states) | states within 0.17 |
|---|---|---|---|---|---|---|---|---|---|
| 7 (complete) | | 1 | 857 | 791 | 5.5 | | | 7 % / 27 % / 83 % (60 sampled) | 230 |
| 8 | 449 | 0.12 | 3,740 ± 420 | 3,310 ± 380 | 4.4 | 832 | 3.3 | 9 % / 25 % / 89 % | 950 |
| 9 | 389 | 0.036 | 10,800 ± 1,100 | 9,000 ± 900 | 2.9 | 1,424 | 10.5 | 4 % / 22 % / 84 % | 2,400 |
| 10 | 243 | 0.0108 | 22,500 ± 3,200 | 19,000 ± 2,900 | 2.1 | 1,731 | 21.0 | 2 % / 24 % / 89 % | 5,400 |
| 11 | 247 | 0.00756 | 32,700 ± 6,300 | 28,900 ± 6,900 | 1.45 | 3,453 | 50.4 | 2 % / 24 % / 83 % | 7,800 ± 1,600 |
| 12 | 107 | 0.00378 | 28,300 ± 9,400 | 27,500 ± 8,800 | 0.87 | 2,715 | 46.9 | 3 % / 30 % / 87 % | 8,500 ± 3,500 |

Against the run as specified the family is 3.3, 4.5, 7.4, 16 and 38 times smaller at 8 to 12 points, and it stops
growing: 0.87 from 11 to 12 points (0.4 to 1.1 in the four groups of seeds). Its cells are tighter: minimisation finds a
configuration within 0.35 of `E*` in 83 to 89 % of them (30 to 59 % as specified) and none at all in 4 of 1,435. So what
the bound of degree 4 keeps here is mostly real up to 0.35: its reach is about 0.3 where 3.5 assumed 0.17. The closed
points of the kept states have at least four neighbours from level 9 on (as specified: two or three). The price is in the
solves: 92 and 94 % of the live candidates are excluded at the levels 11 and 12, and there are 14 and 25 solves per live
kept state (4.9 and 11 as specified). In all 11,888 solves of degree 4 were made with θ = 1/5 (135.7 CPU-hours); 5, 10,
17, 21 and 17 % of them at 8 to 12 points end with a status other than "Solved", and 251 have a corrected bound within
`10⁻³` of `E*` (143 not excluded, 108 excluded).

**Degree 6 on that run** (uniform samples of its kept states, read as in the first table of this section;
`rec/enum16/side/deg-V-L<k>.jsonl`). The last five columns divide the sample by the least energy found in the cell, minus
`E*`: states, and how many of them degree 6 excludes.

| level | sample | degree 6 excludes | a solve of degree 6 | states that remain with degree 6 (estimate) | share of the family of degree 4 | ≤ 0.10 | 0.10 to 0.17 | 0.17 to 0.25 | 0.25 to 0.35 | above 0.35 or none found |
|---|---|---|---|---|---|---|---|---|---|---|
| 7 | 60 of 857 | 25 (42 % ± 6) | 20 s, 0.6 GB | 500 ± 55 | 58 % | 4, 0 | 12, 0 | 22, 9 | 12, 7 | 10, 9 |
| 8 | 60 of 449 live | 33 (55 % ± 6) | 50 s, 0.9 GB | 1,680 ± 310 | 45 % | 8, 0 | 14, 3 | 10, 6 | 20, 16 | 8, 8 |
| 9 | 60 of 389 live | 42 (70 % ± 6) | 130 s, 1.4 GB | 3,240 ± 730 | 30 % | 2, 0 | 11, 4 | 18, 11 | 16, 14 | 13, 13 |
| 10 | 60 of 243 live | 53 (88 % ± 4) | 281 s, 2.2 GB | 2,630 ± 1,000 | 12 % | 1, 0 | 15, 9 | 14, 14 | 23, 23 | 7, 7 |
| 11 | 50 of 247 live | 47 (94 % ± 3) | 579 s, 3.2 GB | 1,960 ± 1,160 | 6 % | 2, 1 | 11, 9 | 18, 18 | 11, 11 | 8, 8 |
| 12 | 30 of 107 live | 30 (100 %) | 1,116 s, 4.9 GB | none in the sample: below 2,700 to 8,000 | below 10 to 28 % | 1, 1 | 10, 10 | 14, 14 | 2, 2 | 3, 3 |

Reading. (a) The family of degree 6 rises to about 3,000 states at 9 points and falls from there, while the family of
degree 4 grows up to level 11: the share that degree 6 keeps falls from 58 % at 7 points to 6 % at 11 and to none of 30
at 12. (b) At 10 to 12 points degree 6 excludes all 100 sampled states without a configuration within 0.17 of `E*`, 28 of
the 36 between 0.10 and 0.17, and 2 of the 4 within 0.10 (with θ = 2/5, at 11 and 12 points: 85 of 91 without one, 1 of
5 with one). (c) The exclusions at the upper levels are not close calls: the corrected bound of an excluded state exceeds
`E*` by 0.015 to 0.035 (median of a level) and by at least 0.0018, 0.0074 and 0.0115 at 10, 11 and 12 points; at 7, 8
and 9 points one exclusion per level is within `10⁻³`. The three states kept at 11 points have bounds 0.005 to 0.008
below `E*` and least energies 0.056, 0.142 and 0.152 above. A status other than "Solved" ends 1, 5, 12, 14, 13 and 5 of
the solves at the six levels. (d) The limit at 12 points: with none of 30 kept, the share kept is below 10 % with 95 %
confidence if the 30 states count as independent, and below 28 % if only their 9 ancestors at level 8 do (the states of a
sample are related by descent, 7.10); that is 2,700 to 8,000 states. The family is not empty: a cell that contains `X*`
is never excluded.

The lemmas of 2.4 and the top of the proof (3.4) are written for θ = 2/5; what they become for θ = 1/5 was not examined.
Two things can be read off the text above. The contact graph of `X*` is the same Γ* at both thresholds (no inner product
of `X*` lies between 0.0019 and 0.4725, Section 1); at 1/5 its twelve weak edges are 16.7° from the threshold instead of
4.6°, so the patterns that break some of them (7.5) are no longer low. And the top level becomes harder: by 4.3 the bound
of degree 6 for the whole cell of Γ* is 0.060 below `E*` at θ = 0.24 against 0.006 at θ = 0.40. With three states per pair
(thresholds 0.25 and 0.5255) it is 0.006 again, so the graphs on 16 vertices that an enumeration at 1/5 leaves would need
a second threshold before the certificates of 3.4 apply.

**Two-point terms of degree 24** instead of 12 (80 kept patterns of level 7; 14 s a solve): 2 are excluded; the bound
rises by 0.0005 (median) and at most by 0.0011. The two-point part is not what is missing.

**The potential bound of Lemma 4** (`U_i ≤ 12.2737`, key `ubar`) added to the bound of degree 4 changes no value by more
than `10⁻⁴` on 16 kept patterns tried.

### 7.7 The gate

Gate of step 3 (Section 6): *the families at 12 points number in the thousands, not in the hundreds of thousands.*

**It is not met.** At 12 labelled points the run as specified keeps an estimated 1,070,000 ± 270,000 states and
920,000 ± 230,000 patterns, where 3.5 expects 3,300 graphs (15,000 patterns and 21,000 states in the units of the run,
7.4). The statement does not rest on the precision of the estimate. With four groups of seeds a 95 % interval is ± 3.2
standard errors, 0.2 to 1.9 million states; the complete level 7 already has 2,789 kept states against 600 expected; and
the 289 kept states of level 12 that the solves produced are the part of the family that was reached with probability
0.00027.

**The other choices that were measured** (7.6), at 12 labelled points:

| enumeration | states that remain at 12 points | against the gate |
|---|---|---|
| as specified: degree 4, θ = 2/5 | 1,070,000 ± 270,000 | not met |
| degree 6 as the deciding bound, θ = 2/5 | 89,000 ± 54,000 (3 of 36 sampled states kept) | not met |
| degree 4, θ = 1/5, a first point of least degree | 28,300 ± 9,400 | tens of thousands |
| degree 6, θ = 1/5, a first point of least degree | none of 30 sampled states kept: below 2,700 to 8,000 (2,000 ± 1,200 at 11 points) | in the thousands at most |

So the number that the gate asks for is reached by one of the enumerations measured, on the evidence of samples and in
floating point. That does not make the gate met. The gate is the condition for going on to step 4 with the bound and the
threshold of Section 3, and that enumeration fails it by more than two orders of magnitude. The enumeration of the last row
differs from it in the threshold, in the first point and in the degree; its levels 13 to 16 were not run, and the top of
the proof (3.4) is not available at its threshold (7.6, 7.9).

### 7.8 Cost, revised

**The levels that were run.** A complete level costs between one solve on the cell of each kept state (the rate of the
complete level 7, minimization included) and the solves of the random part divided by its probability (which overstates:
in a complete run more candidates are covered by stored patterns or decided by inference).

| level | kept states | time of a solve (median) | complete level, CPU-hours | 3.5 |
|---|---|---|---|---|
| 8 | 12,400 | 11 s | 40 to 60 | |
| 9 | 48,200 | 21 s | 280 to 490 | |
| 10 | 166,000 | 52 s | 2,400 to 6,400 | |
| 11 | 539,000 | 88 s | 13,000 to 42,000 | |
| 12 | 1,070,000 | 141 s | 42,000 to 210,000 | |
| 8 to 12 | | | **6·10⁴ to 2.5·10⁵** | 540 (all levels up to 12) |

**Levels 13 to 16: an extrapolation.** These levels were not run, and nothing measured here says how the families develop
there. For: the growth has fallen from 4.5 to 2.0 between 8 and 12 points, and the bound gains as the free points go
(3.2). Against: up to 12 points the bound loses ground on the cells that matter (7.5), and in the walks of 3.5 the number
of (graph, closed points) at the level 0.17 keeps growing (6,175, 7,864, 15,106, 27,519 at 12 to 15 points). With the
times of 3.5 for a solve (7, 14, 20 and 16 minutes at 13, 14, 15, 16 points on the loaded server; about half of that by
the times of 7.3):

| assumption | CPU-hours for the levels 13 to 16 |
|---|---|
| the families halve from level 14 on; one solve per kept state | 4·10⁵ |
| the families stay at the size of level 12; one solve per kept state | 1·10⁶ |
| the same with the 4.8 solves per kept state of level 12 | 5·10⁶ |
| the families grow by 1.5 per level; one solve per kept state | 3·10⁶ |
| Section 3.5 (26,000 certificates at 13 to 15 points, 3,500 first tests at 16) | 6,900 |

**So: about 10⁶ CPU-hours (2·10⁵ to 5·10⁶) for the levels 13 to 16 with the bound and the threshold of Section 3, and 10⁶
to 10⁷ exclusion certificates** (3.8 excluded candidates were solved per kept state at level 12; minimal patterns cover
several), against 6,900 CPU-hours and 46,000 certificates in 3.5. The table of the enumeration has 1.9·10⁷ entries at
level 12 alone (3.5: 3·10⁷ in all). The number of graphs on 16 vertices that E4 leaves for E6 (770 in 3.5) rests on the
same walks and the same factor 2.5 and is open in the same way; it was not measured.

**With the other choices of 7.6** (rough; what was measured is the size of the families, not these runs).

* *Degree 6 as the deciding bound, θ = 2/5.* Every state that degree 4 keeps among the extensions of the family of
  degree 6 needs a solve of degree 6: about 7,400, 18,000, 54,000, 135,000 and 125,000 solves at the levels 8 to 12, in all
  7·10⁴ CPU-hours, of which 4·10⁴ at level 12 (20 minutes and 5 GB each), plus 1 to 4·10⁴ for the solves of degree 4. By the
  table of 3.2 a solve of degree 6 takes about an hour and 7 GB at 13 points.
* *Threshold 1/5 and a first point of least degree, degree 4.* Complete levels 8 to 12: 2,300 to 21,000 CPU-hours (11 to
  27, 60 to 290, 330 to 1,900, 800 to 6,700 and 1,100 to 12,400; the lower figure is one solve per kept state, the upper
  one the random part divided by its probability). If the family stayed at 3·10⁴ states from 13 to 16 points, these
  levels would take 3·10⁴ to 3·10⁵ CPU-hours (2 to 11 full solves per kept state).
* *The same with degree 6 as the deciding bound.* The extensions of every state that remains are first decided at degree
  4 (0.03, 0.08, 0.18, 0.30 and 0.38 CPU-hours per parent at the levels 8 to 12: the rate of the random part), and those
  that degree 4 keeps get a solve of degree 6 (their number taken as the remaining states of the level before times the
  growth of the family of degree 4: 2,200, 4,900, 6,700, 3,800 and 1,700 solves). That is about 50, 300, 1,100, 1,400 and
  1,300 CPU-hours for the levels 8 to 12: 4,000 in all (2,000 to 10,000), nearly half of it for degree 6. For the levels
  13 to 16 nothing is measured. *If* about 2,000 states remained at each of them: 1 to 2·10⁴ CPU-hours for degree 4 (the
  equivalent of 11 full solves per parent, as at level 12, with the times of 3.5) and 2 to 4·10⁴ for degree 6 (1 to 2.5
  solves per remaining state; 1.3 to 2.6 by the same reckoning at 8 to 11 points; about 1, 2, 3 and 3 hours each: 3.2).
  Together **3 to 7·10⁴ CPU-hours**, against 6,900 + 2,300 for these levels in 3.5; with 1,000 or 3,000 states a level,
  half or one and a half times as much.
  Memory, not CPU time, decides the duration: a solve of degree 6 takes 7 GB at 13 points and 13 GB at 15 and 16 (3.2), so
  under the limit of 40 GB three to five run at a time and the solves of degree 6 alone take 7 to 18 months; with 100 GB,
  three to seven.

### 7.9 What follows for the route

1. **Step 4 of Section 6 should not be started as it stands.** With the bound and the threshold of Section 3 the levels
   13 to 16 cost about 10⁶ CPU-hours and 10⁶ to 10⁷ certificates. The enumeration is the part of the route that fails;
   this measurement says nothing against the lemmas of Section 2 or the top of the proof (3.4, 4.1 to 4.3, 4.5).
2. **What does not hold in the text above.** The counts and costs of the enumeration in 3.5, and what Sections 0, 3.6, 5
   and 6 take from them (10,000 and 17,500 alive patterns, 46,000 certificates, 540 + 6,000 + 930 CPU-hours, "about
   10,000 CPU-hours"). The factor 2.5 for the undercount of the walks: 5 to 20 measured, growing with the level. The
   reading of 4.4 that degree 4 excludes what lies 0.17 above `E*`: true for one-point extensions of patches of `X*`; on
   cells with several closed points of low degree its reach is 0.3 and more. The 770 graphs on 16 vertices for E6 rest on
   the same walks and the same factor.
3. **What decides the size of the families** is how far above `E*` the least energy of a cell must lie for the cell to be
   excluded. By rows 11 and 12 of 7.4, a bound that excluded every cell without a configuration within 0.17 of `E*` would
   leave 27,000 to 44,000 states at 11 and 12 points for θ = 2/5, and about 8,000 for θ = 1/5 with a first point of least
   degree; with 0.10 in place of 0.17, a few thousand and 500 to 800. Degree 4 reaches about 0.3. Degree 6 reaches 0.17
   to 0.25 at 11 and 12 points with θ = 2/5, and 0.10 to 0.17 at 10 to 12 points with θ = 1/5. No bound tried comes within
   0.065 of the least energy of a cell (7.6), so the states with a configuration that low stay whatever is done: with
   θ = 2/5 about 160 and 190 states have one within 0.05 at 8 and 9 points, and none of the 1,272 states sampled at 10 to
   12 points has one.
4. **One changed enumeration has families in the thousands: θ = 1/5, a first point of least degree, degree 6 as the
   deciding bound** (7.6: about 3,000 states at 9 points, 2,000 ± 1,200 at 11, none of 30 sampled states at 12). This is a
   result on samples and in floating point, and it is not yet a route:
   * *Its levels 13 to 16 were not run.* The family of degree 4 has stopped growing at 12 points, and the share of it
     that degree 6 keeps falls from level to level. Whether both go on is open, and it decides the cost: 3 to 7·10⁴
     CPU-hours if about 2,000 states remain per level, and months of wall time for the memory of degree 6 (7.8).
   * *The top of the proof is not available at this threshold.* By 4.3 the bound of degree 6 on the whole cell of Γ* is
     0.060 below `E*` at θ = 0.24, against 0.006 at θ = 0.40; with a second threshold at 0.5255 (three states per pair) it
     is 0.006 again, measured for Γ* and for the graph of `X_2` only. So the graphs on 16 vertices that an enumeration at
     1/5 leaves would have to be divided by a second threshold, which is an enumeration of its own, and the cover of 3.4
     and the lemmas of 2.4 would have to be redone for the new cells.
   * *The threshold was not chosen.* Only 2/5 and 1/5 were run; 4.3 says that the top level gains from a higher one and
     this section that the enumeration gains from a lower one.
5. **Measurements that would decide next** (none was started; each needs compute to be agreed).
   (a) Thresholds between 1/5 and 2/5 on the complete levels up to 7, with degree 4 and with degree 6 on the kept states
   (a few CPU-hours each).
   (b) The second threshold: the complete levels up to 7 with three states per pair, to see what it does to the families
   (a few CPU-hours); and the whole-cell bound for the graphs on 16 vertices near `X*` other than Γ* and the graph of
   `X_2` (3 hours and 13 GB each without symmetry, 4.6).
   (c) The enumeration of item 4 on a random part through the levels 13 to 16, with degree 6 as the second test: whether
   the families stay in the thousands. About 1,500 to 3,000 CPU-hours for 100 live states per level, and two to four
   weeks under the limit of 40 GB, because a solve of degree 6 takes one to three hours and 7 to 13 GB there.
   (d) A bound that sees several closed points at once. What the cells that survive degree 4 have in common is three to
   eight closed points of low degree, and the smallest such cell, a triangle with two closed points, needs degree 8.
   (a) and (b) are cheap and say with which threshold (c) should be run.

### 7.10 Limits of this measurement, and slips

*Limits.*

* Floating point throughout. "Kept" means that no solve gave a corrected bound above `E* + 10⁻⁴`. An exclusion counted
  here may have no exact certificate when its margin is small (228 exclusions within `10⁻³`), and a kept state may fall to
  a solve that converges (638 kept with a solver status other than "Solved"). Neither moves a family by more than a few
  per cent.
* Complete only up to level 7. The task was the enumeration up to 12 labelled points; above 7 the numbers of candidates,
  of excluded and of kept patterns are those of a random part of the family (7.3), and the totals are estimates. Their
  standard errors come from four groups and are themselves uncertain (a 95 % interval is ± 3.2 of them). Graphs were not
  estimated above level 7.
* The chain rule differs from that of 3.3 (7.2).
* A least energy is an upper estimate of the minimum of a cell. "Contains a configuration within 0.17" is therefore a
  lower estimate (about one low cell in eight is missed), and "none found" does not mean that the cell is empty.
* The samples for degree 6 are small at 11 and 12 points (60 and 36 states with θ = 2/5, 50 and 30 with θ = 1/5), and
  the states of a sample are related by descent (`run/enum16-side/anc.py`, which follows the canonical predecessors):
  with θ = 1/5 the 30 states of level 12 descend from 9 states of level 8 and the 50 of level 11 from 23; with θ = 2/5
  the 36 of level 12 descend from 18 and the 60 of level 11 from 30. The binomial errors given for the shares that degree
  6 keeps ignore this. "None of 30 kept" bounds the family of degree 6 at 12 points with θ = 1/5 by a few thousand
  states; it does not show that the family is small. The live states themselves descend from few states of level 8 (13
  for the 107 of level 12 with θ = 1/5, 28 for the 289 with θ = 2/5); the standard errors of the families, which come
  from the four groups of seeds, contain that.
* With θ = 2/5 the samples for degree 6 at 6 and 7 points are samples of patterns, not of states. Degree 8 was measured
  up to 7 points only.
* Times and memory are those of a shared machine (load 13 to 40 on 64 logical cores).
* The variant with θ = 1/5 was run as an enumeration only; Sections 2.4 and 3.4 were not redone for it, and by 4.3 the
  bound for a whole contact cell is much weaker near that threshold (7.6, 7.9). Only θ = 2/5 and θ = 1/5 were run.
* The costs of 7.8 for the other choices are reckoned, not measured: the number of solves of degree 6 assumes that a
  state kept by degree 6 has as many children kept by degree 4 as an average state of the family of degree 4.
* The levels 13 to 16 were not run; 7.8 extrapolates.

*Slips.*

* The plan at the start was a complete enumeration up to 12 points within about a day. That the families make this
  impossible (level 9 alone about 500 CPU-hours) showed only at level 8. The complete level 8 was stopped, its solves
  were reused, and the thinned continuation was written and tested instead.
* 28 November, early afternoon: 42 single-thread processes of mine ran for about a minute (limit 32), and later 34 for
  about 20 seconds; the memory of my jobs touched 39.7 GB once (limit about 40). Each time I stopped or shrank a job, and
  from then on counted the busy processes before every launch.
* A `pgrep -f` pattern of mine matched the shell it ran in and ended that shell (my own ssh command; nothing else).
  After that, processes were found with `ps` and stopped by PID only.
* The run `B6` was stopped unfinished (7.6).
* An interim report of mine gave "about 60,000" for the states of level 12 with a configuration within 0.17 of `E*`, from
  179 of the 289 live states; with all 289 it is 44,000 ± 18,000.
* The version of this section of 29 November, 02:00, set the 14 solves per live kept state of the run with θ = 1/5 at
  level 11 against "3.2 as specified". The 3.2 counted only the solves on the cell of a candidate itself; like for like
  it is 14 against 4.9 (7.6).

---

## 8. Threshold scan, a forecast of the families of degree 6, and how the solves are run (29 November 2026)

*Added on 29 November 2026 by the session that wrote Section 7, after the owner had allowed the whole server (all cores,
up to 115 GB) and asked for an efficient way of running. Everything in this section is floating point ([N]); nothing is a
certificate or a proof. A **forecast** run (8.3) does not even compute the bound it speaks about: it predicts the outcome
of degree 6 from a solve of degree 4. Programs: `src/enum16run.py` (new options), `run/enum16-side/` (`speed16.py`,
`benchpar.sh`, `mktop16.py`, `relax16.py`, `gaptest.py`, `scan2.sh`, `scan3.sh`, `fcheck.py`, `side13.sh`, `starchain.py`,
`starhit.py`, `gaptest6.py`, `gap6.sh`, `skip6test.sh`, `skipdist.py`, `levelcost.py`).
Records: `rec/enum16/` (runs `MC15`, `MC25`, `MC30`, `MC35`; `T*`; `P*`, `thinP*`; `U30`), `rec/top-*.sym.json`,
`rec/enum16/side/` (timings in `speed/`).*

### 8.1 Result

*State of 30 November, 07:05. The first complete level of the enumeration at θ = 3/10, level 8, is done: 1,809 kept
states (1,614 patterns), the five states of the candidate among them, 46 process-hours (8.4). On the random part with
real solves of degree 6 at θ = 3/10 level 11 is done as well: 81 live states, that is 2,314 ± 944 kept states, at 0.87
process-hours per kept state of level 10; its levels 12 and 13 are running (8.6). The forecast is final up to level 12
for θ = 1/5, up to level 14 for θ = 1/4 and up to level 16 for θ = 3/10 (no state is left at 14 and at 15 points);
θ = 7/20 has level 11 and is paused in level 12. Real solves of degree 6 on random parts are done up to level 10 for
θ = 1/5, up to level 9 for θ = 1/4 (paused in level 10) and up to level 11 for θ = 3/10. The check with 13 points has
ended (8.3 (vi)). Degree 8 on small patterns does not shrink the families of the upper levels, and deciding a candidate
by a sub-pattern with one or two points fewer first gains nothing at 9 and at 10 points (8.4). The limit below which a
candidate is kept without its solve of degree 6 never kept a state for nothing up to 11 points, but it was too
cautious at 8 to 10 points; it is now set level by level (8.4). The cost of the enumeration with real solves stands at
10,000 to 15,000 process-hours; a second random part has families at 10 and 11 points that are 1.5 and 2.6 times those
of the first, and if it is right the cost is up to about 25,000 (8.4). **My choice of the threshold is 3/10** (8.6).
Nothing beyond the complete level 8 is started: that waits for the owner's word (8.6).*

**(i) Up to 12 labelled points the contact threshold makes no difference that can be measured between 1/5 and 3/10: the
families of degree 6 rise to 2,000 to 2,700 states at 9 to 10 points and fall after that, to 800 to 1,800 at 12.**
With degree 4 the complete level 7 has 858, 857, 906, 979, 1,196 and 1,741 kept states for θ = 3/20, 1/5, 1/4, 3/10, 7/20
and 2/5. For the families of degree 6 (a forecast from solves of degree 4, 8.3; real solves of degree 6 where marked):

| labelled points | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|
| θ = 3/20 | 627 | 1,825 ± 233 | stopped | | | |
| θ = 1/5 | 588 (real: 493) | 1,471 ± 113 (real: 1,412 ± 74) | 2,518 ± 771 (real: 2,918 ± 904) | 2,471 ± 942 (real: 3,059 ± 1,367) | 2,188 ± 1,352 | 1,765 ± 1,115 |
| θ = 1/4 | 599 (real: 520) | 1,459 ± 58 (real: 1,518 ± 62) | 2,259 ± 563 (real: 2,894 ± 699) | 1,906 ± 697 | 1,671 ± 784 | 824 ± 444 |
| θ = 3/10 | 691 (real: 617) | 1,557 ± 184 (second sample: 1,340 ± 127; real: 1,614 ± 169; **the complete level: 1,809**) | 2,143 ± 405 (second sample: 2,490 ± 319; real: 3,114 ± 607) | 2,686 ± 674 (second sample: 4,067 ± 638; real: 3,657 ± 799) | 2,514 ± 1,157 (second sample: 6,556 ± 1,730; real: 2,314 ± 944) | 1,314 ± 760 |
| θ = 7/20 | 816 | 1,750 ± 166 | 2,500 ± 776 | 3,967 ± 1,295 | 7,433 ± 3,431 | paused |
| θ = 2/5 | 1,204 | not continued | | | | |

The family shrinks from 10 points on at all three thresholds (factors from 10 to 11 and from 11 to 12 points: 0.89 and
0.81 at 1/5, 0.88 and 0.49 at 1/4, 0.94 and 0.52 at 3/10); the errors are too large to rank the three. The second
random part at θ = 3/10 does not show that fall: 4,067 ± 638 states at 10 points and 6,556 ± 1,730 at 11 (236 live
states, from all four groups of seeds; the first part has 88, more than half of them from one group). The two parts
together give 3,400 ± 460 and 3,800 ± 960, so whether the family at θ = 3/10 falls or still grows from 10 to 11
points is open, and the first random part is on the low side from 10 points on. At θ = 7/20 the
family still grows at 11 points (1.9 from 10 to 11; more than half of its live states descend from one of the four
groups of seeds, hence the error); its level 12 was paused at 19:53 with 1,095 requests open, to give its processes to
the tests of 8.4 and 8.6. The forecast is low from 9 points on: the run with real solves of degree 6 at θ = 1/5 keeps
16 % more at 9 points and 24 % more at 10, the one at θ = 3/10 45 % more at 9 points and 36 % more at 10, the one
at θ = 1/4 28 % more at 9 (8.3). At 13 points the forecast
keeps 343 ± 343 states at θ = 3/10 (12 live states, all descendants of one group of seeds; level 12: 46) and 94 ± 38
at θ = 1/4 (4 live states), and there it errs to the other side: with 13 labelled points degree 6 gains 0.03 to 0.08
over degree 4 (8.3 (vi)): of those 12 states, real solves of degree 6 exclude 9 and keep 3. At 14 points the forecast
keeps no state at θ = 1/4 and 2 live states at θ = 3/10 (57 ± 57), and none at 15 points: the chains of both random
parts end there. **The picture at 07:05 on 30 November. At θ = 3/10 the family has exactly 1,809 states at 8 points (the complete
level); the random parts had said 1,614 ± 169 with real solves and 1,557 ± 184 and 1,340 ± 127 in the forecast, so
they were 11 to 26 % low there. Real solves on random parts give about 3,000 and 3,000 to 4,500 states at 9 and 10
points, the same at θ = 1/5, 1/4 and 3/10 within the errors (8 points: 1,412 ± 74, 1,518 ± 62 and 1,614 ± 169; 9
points: 2,918 ± 904, 2,894 ± 699 and 3,114 ± 607; 10 points: 3,059 ± 1,367 at θ = 1/5 and 3,657 ± 799 at θ = 3/10).
At 11 points the first random part at θ = 3/10 has 2,314 ± 944 with real solves (its forecast: 2,514 ± 1,157): on that
part the family no longer grows from 10 to 11 points. Nothing real is known at 12 points; at 13 points the family all
but ends.** The kept states
of level 12 still have 7 to 9 of their 12 points open, so the chains are far from their ends, and no state of these
levels has every point closed. **Almost none of these states is a state of the candidate:** the chains on `X*` itself
pass through 1 to 7 states per level (2, 4, 6, 5, 4, 5, 4, 3, 3, 7 states with 7 to 16 labelled points for a first point
with 5 neighbours; `starchain.py`, combinatorics only). These are the states that no valid bound can exclude; everything
else in the families above is what the bound of degree 6 fails to exclude with that many labelled points. The complete
levels 4 to 8 of the run with two degrees at θ = 3/10 contain all of them, as they must (3, 3, 3, 4 and 5 states; both
kinds of first point together); of the live states of the random parts with 8 to 14 points none is one of them, and
neither is any of the four patterns with 13 points that degree 6 keeps (`starhit.py`; a random part holds one state in
14 to 29, so this is what is to be expected).
The top of the proof pulls towards a high threshold: the bound of degree 6 for the whole
cell of Γ* is 0.063, 0.058, 0.042, 0.021 and 0.006 below `E*` at θ = 1/5, 1/4, 3/10, 7/20 and 2/5 (8.5); a second
threshold between the weak and the other edges removes most of that loss (4.3: 0.0059 below `E*` at 0.25, 0.0009 at 0.33).

**(ii) How the solves are run** (8.4). The machine is fastest with 32 to 48 single-thread solves at a time and slower
with 64; the runs now use about 40. The solver was already using its fastest linear algebra, and neither a looser
tolerance nor any other setting that was tried gains anything; a second and a fourth thread per solve gain 1.55 and 2.2
and pay only where memory limits the number of solves. What does gain is to spend fewer and smaller solves: the bound of
degree 4 predicts what degree 6 will do (above `E* − 0.02`: degree 6 excluded 191 of 192 sampled states with θ = 1/5; below
`E* − 0.04`: 0 of 31), and the driver now uses that in three ways (a mode with two degrees, a selective second degree,
a forecast mode). The forecast of the levels 8 to 10 at one threshold took 8 to 15 process-hours.

### 8.2 The contact threshold: complete levels up to 7

The run of 7.6 with θ = 1/5 and a first point of least degree (`MC20`) was repeated with θ = 3/20, 1/4, 3/10 and 7/20
(`MC15`, `MC25`, `MC30`, `MC35`: degree 4, two-point degree 12, complete up to level 7; 13 to 15 minutes and 3.2 to 3.8
CPU-hours each), and then with two degrees (`T15` … `T35`: a candidate that degree 4 does not exclude is solved again with
degree 6 on its own cell, and that solve decides; 8.4).

| θ | 3/20 | 1/5 | 1/4 | 3/10 | 7/20 | 2/5 |
|---|---|---|---|---|---|---|
| degree 4: kept states at 5, 6, 7 points | 21, 126, 858 | 30, 157, 857 | 33, 178, 906 | 42, 218, 979 | 67, 300, 1,196 | 91, 410, 1,741 |
| growth from 6 to 7 points | 6.8 | 5.5 | 5.1 | 4.5 | 4.0 | 4.2 |
| degree 6 decides: kept states at 5, 6, 7 points | 19, 98, not finished | 25, 113, 493 | 29, 131, 520 | 36, 162, 617 | 56, 223, not finished | |
| forecast (8.3): 5, 6, 7 points | 20, 109, 627 | 24, 121, 588 | 29, 142, 599 | 35, 165, 691 | 52, 222, 816 | 82, 342, 1,204 |
| bound of degree 6 for the whole cell of Γ* minus `E*` (8.5) | −0.057 | −0.063 | −0.058 | −0.042 | −0.021 | −0.006 |

(θ = 1/5: run `MC20` of 7.6, and 2/5: run `M`. The two runs with two degrees marked "not finished" were paused at level 7
to make room for the forecast runs: `T15` with 98 states kept and 322 solves of degree 6 open, `T35` with 77 kept and 499
open.)

Reading. (a) Up to 7 labelled points the threshold matters little between 3/20 and 3/10: 857 to 979 kept states
with degree 4, against 1,196 at 7/20 and 1,741 at 2/5. (b) A lower threshold starts with fewer states and grows faster (6.8
per level at 3/20, 4.0 at 7/20): the complete levels do not say which threshold has the smaller families higher up, where
the families of 7.6 separate (growth 4.5 and 4.4 at 8 points for θ = 2/5 and 1/5, then 3.9 against 2.9, 3.4 against 2.1). So
the scan had to be continued above level 7 (8.3). (c) With degree 6 as the deciding bound 493 states remain at 7 points
for θ = 1/5; the sample of 7.6 gave 500 ± 55.

### 8.3 Degree 4 predicts degree 6, and a forecast of the families above level 7

**The observation.** On every cell that has a solve of both degrees, the bound of degree 6 exceeds the bound of degree 4
by an amount that varies little: 0.012 to 0.042 (10 % and 90 % quantiles) with 7 to 9 labelled points, 0.025 to 0.058
with 10 to 12 (θ = 1/5; with θ = 2/5: 0.008 to 0.052 and 0.019 to 0.067). So the corrected bound of degree 4 says in
advance what degree 6 will do. Sampled kept states of the runs of 7.6, by the bound of degree 4 minus `E*` (states, and
how many of them degree 6 excludes):

| | above −0.02 | −0.03 to −0.02 | −0.04 to −0.03 | below −0.04 |
|---|---|---|---|---|
| θ = 1/5, 7 to 9 points | 80, 79 | 33, 18 | 17, 1 | 30, 0 |
| θ = 1/5, 10 to 12 points | 112, 112 | 21, 17 | 6, 1 | 1, 0 |
| θ = 2/5, 7 to 9 points | 179, 167 | 33, 16 | 40, 7 | 34, 1 |
| θ = 2/5, 10 to 12 points | 138, 137 | 33, 21 | 18, 3 | 7, 0 |

The threshold that separates best is −0.015 to −0.02 with 5 to 7 labelled points and −0.025 to −0.03 from 8 on, at all
six contact thresholds (`T*` runs for 5 to 7 points; the samples of 7.6 above), with 5 to 10 % of the cells on the wrong
side, about as many in one direction as in the other.

**Two uses.** (i) *In a run with real solves* (8.4): no solve of degree 6 where degree 4 is below `E* − 0.04` (degree 6
excluded 1 of 72 such cells), and a solve of degree 6 on a small sub-pattern as soon as its bound of degree 4 is above
`E* − 0.02`. (ii) *A forecast run:* a run of degree 4 in which a pattern counts as excluded when its bound exceeds
`E* − 0.015` (5 to 7 points), `E* − 0.025` (8 points) or `E* − 0.03` (9 and more) (`--margins 5:-0.015,8:-0.025,9:-0.03`).
The rule is monotone under sub-patterns, so the machinery of the enumeration applies unchanged, and the run needs no solve
of degree 6. It keeps about the family of degree 6. It is a prediction of sizes: none of its exclusions is a bound above
`E*`.

**Check of the forecast against the real families.** (i) *Complete levels.* With degree 6 as the deciding bound 493, 520 and 617 states
are kept at 7 points for θ = 1/5, 1/4 and 3/10 (runs `T20`, `T25`, `T30`); the forecast keeps 588, 599 and 691, that is 12
to 19 % more (at 5 and 6 points 0 to 8 % more or less). (ii) *Level 8 with θ = 1/5, the same random part of the family.*
The run with real solves of degree 6 (`thinT20`) keeps 120 live states, the forecast (`thinP20`) 125; 115 states are in
both, 5 only in the real run and 10 only in the forecast (estimates 1,412 ± 74 and 1,471 ± 113 kept states). At level 9
the real run keeps 124 live states and the forecast 107; 96 are in both, 28 only in the real run, 11 only in the
forecast (2,918 ± 904 against 2,518 ± 771): there the forecast is 14 % low, so it is not an upper estimate. At level 10
(finished at 19:46) the real run keeps 130 live states and the forecast 105; 91 are in both, 39 only in the real run, 14
only in the forecast (3,059 ± 1,367 against 2,471 ± 942): the forecast is 19 % low. (iii) *The samples of 7.6* (θ = 1/5) gave 1,680 ± 310, 3,240 ± 730 and 2,630 ± 1,000 states
at 8, 9 and 10 points; the forecast gives 1,471 ± 113, 2,518 ± 771 and 2,471 ± 942. (iv) *Pattern by pattern* (`fcheck.py
margin`; the patterns of the real run at θ = 1/5 that have a solve of both degrees, by the bound of degree 4 minus `E*`;
in each cell: patterns, and how many of them degree 6 excludes):

| labelled points | −0.04 to −0.035 | −0.035 to −0.03 | −0.03 to −0.025 | −0.025 to −0.02 | −0.02 to −0.015 | above −0.015 |
|---|---|---|---|---|---|---|
| 8 | 27, 0 | 22, 0 | 22, 10 | 29, 25 | 25, 25 | 44, 43 |
| 9 | 28, 1 | 31, 10 | 34, 12 | 31, 25 | 32, 32 | 68, 68 |
| 10 | 24, 3 | 40, 7 | 52, 26 | 58, 46 | 77, 76 | 141, 141 |

With 9 and 10 labelled points the two outcomes are equally frequent between −0.03 and −0.025, so the margin −0.03 of the
forecast is on the low side: it counts as excluded 28 patterns that degree 6 keeps and keeps 11 that degree 6 excludes
(9 points), 39 against 10 (10 points). With −0.025 the errors would be 6 against 23 and 13 against 36: as far off on
the other side. **The forecasts from 9 points on are therefore low at θ = 1/5: by 14 % at 9 points and by 19 % at 10,
on the same random part.** Above 10 points there is the check with 13 points at θ = 3/10 ((vi) below).
(The solver ended 119 of the 392 solves of degree 6 with 10
points with a status other than "Solved"; the corrected bound is used as it is, and 31 of these patterns are kept.)

(v) *θ = 3/10, 8 labelled points* (the first level of `thinT30`, 21:07; 117 patterns with a solve of both degrees): the
outcomes of degree 6 are even only between −0.025 and −0.02 (6 excluded, 9 kept; between −0.03 and −0.025: 5 and 11;
between −0.02 and −0.015: 13 and 3). The margin −0.025 of the forecast counts 14 patterns as excluded that degree 6
keeps, and keeps 6 that degree 6 excludes; at θ = 1/5 the same margin erred by 5 and 10. **So degree 6 gains less over
degree 4 at θ = 3/10 than at 1/5, and the forecast, which uses the same margins at every threshold, is lower against
the truth at 3/10 than at 1/5.** With 9 labelled points (level 9 of `thinT30`, 22:18; 180 patterns with both
degrees) the outcomes are even at about −0.0235 (between −0.03 and −0.025: 9 excluded, 21 kept; between −0.025 and
−0.02: 31 and 14; between −0.02 and −0.015: 26 and 1): the margin −0.03 counts 36 patterns as excluded that degree 6
keeps and keeps 2 that it excludes. On the same random part the real run keeps 113 live states at 8 points and 109 at
9 (1,614 ± 169 and 3,114 ± 607 kept states), the forecast 109 and 75; at 9 points 73 are in both, 36 only in the real
run, 2 only in the forecast: **the forecast is 31 % low at 9 points at θ = 3/10** (14 % at θ = 1/5). The forecast does
not rank the thresholds; on real solves the families at θ = 1/5 and 3/10 are the same at 8 and 9 points within their
errors (1,412 ± 74 and 2,918 ± 904 against 1,614 ± 169 and 3,114 ± 607). With 10 labelled points (level 10 of
`thinT30`, 02:03 on 30 November; 308 patterns with both degrees) the outcomes are even between −0.03 and −0.025 (19
excluded, 26 kept; between −0.035 and −0.03: 8 and 25; between −0.025 and −0.02: 33 and 14; between −0.02 and −0.015:
42 and 3; above −0.015: 110 and 0). The real run keeps 128 live states there (3,657 ± 799 kept states) and the
forecast 94; 85 are in both, 43 only in the real run, 9 only in the forecast: **the forecast is 27 % low at 10 points
at θ = 3/10.** With 11 labelled points (level 11 of `thinT30`, 06:59 on 30 November; 372 patterns with both degrees)
the outcomes are even at about −0.034 (between −0.04 and −0.035: 6 excluded, 27 kept; between −0.035 and −0.03: 20
and 15; between −0.03 and −0.025: 42 and 16; between −0.025 and −0.02: 51 and 6; above −0.02: 174 and 0; below −0.04:
0 and 15). The real run keeps 81 live states (2,314 ± 944 kept states), the forecast 88; 59 are in both, 22 only in
the real run, 29 only in the forecast: **at 11 points the forecast is no longer low**; it errs by a quarter to a third
in each direction, and the two errors cancel. The bound at which degree 6 excludes half of the patterns has moved
from about −0.018 at 7 and 8 points to −0.024, −0.027 and −0.034 at 9, 10 and 11, and it is below −0.035 at 13 ((vi)).

(vi) *θ = 3/10, 13 labelled points* (`side13.sh`: real solves of degree 6 on patterns of level 13 of the forecast that
degree 4 does not exclude; 47 minutes with two threads on the busy machine and 7.0 GB each; state of 22:20, 15
solves). All 15 are excluded, and the bound of degree 6 lies 0.036 to 0.076 above that of degree 4:

| bound of degree 4 minus `E*` | −0.0303 | −0.0255 | −0.0244 | −0.0221 | −0.0210 | −0.0196 | −0.0172 | −0.0071 to −0.0010 (8 patterns) |
|---|---|---|---|---|---|---|---|---|
| bound of degree 6 minus `E*` | +0.0106 | +0.0187 | +0.0233 | +0.0209 | +0.0179 | +0.0320 | +0.0191 | +0.037 to +0.071 |

With 9 and 10 points the gain was 0.02 to 0.03. So above 12 points the margin −0.03 of the forecast is too cautious.
The 12 patterns that the forecast keeps at level 13 have bounds of degree 4 between `E* − 0.036` and `E* − 0.030`;
they were taken first from 22:21 on, and all 12 are solved (23:50):

| bound of degree 4 minus `E*` | −0.0362 | −0.0344 | −0.0343 | −0.0339 | −0.0334 | −0.0333 | −0.0327 | −0.0320 | −0.0312 | −0.0304 | −0.0303 | −0.0300 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| bound of degree 6 minus `E*` | −0.0014 | +0.0026 | +0.0043 | −0.0040 | +0.0201 | −0.0025 | +0.0097 | +0.0245 | +0.0247 | +0.0269 | +0.0106 | +0.0278 |
| | kept | excluded | excluded | kept | excluded | kept | excluded | excluded | excluded | excluded | excluded | excluded |

**Nine of the twelve are excluded; three are kept, each with a bound within 0.004 of `E*`.** In the other direction,
of the 24 patterns solved that the forecast counts as excluded (10 of the 11 with a bound of degree 4 between −0.030
and −0.025, and 14 of the 63 above), degree 6 excludes 23 and keeps one (bound of degree 4 −0.0285, of degree 6
−0.0008); another is excluded by a hair (−0.0274 and +0.0003). The check ended at 01:10 on 30 November with 36 of the
86 patterns of that level that degree 4 does not exclude (248 have a solve of degree 4); the 50 that were left have
bounds of degree 4 above `E* − 0.026`, where all 18 that were solved are excluded with `E* + 0.009` to `E* + 0.071`.
On this evidence the real family of this random part at 13 points is about a third of what the forecast keeps there (4
live states against 12; of the order of 100 kept states), every one of them within 0.004 of exclusion, and none of the
four is a state of the candidate (8.1). (With four threads a solve with 13 points takes 20 minutes, against 38 with
two.)

(vii) *θ = 1/4, 8 labelled points* (the first level of `thinT25`, 23:35): 129 live states against 124 in the forecast
(1,518 ± 62 against 1,459 ± 58 kept states), 115 the same; the margin −0.025 errs by 14 and 7 patterns, as at θ = 3/10.
With real solves the families at 8 points are 1,412 ± 74, 1,518 ± 62 and 1,614 ± 169 for θ = 1/5, 1/4 and 3/10.
At 9 points (00:47 on 30 November) the real run keeps 123 live states (2,894 ± 699 kept states) against 96 in the
forecast; 94 are in both, 29 only in the real run, 2 only in the forecast (22 % low), and the outcomes of degree 6 are
even between −0.03 and −0.025 (12 excluded, 17 kept). With real solves the families at 9 points are 2,918 ± 904,
2,894 ± 699 and 3,114 ± 607 for the three thresholds.

**The forecast above level 7** (`thinP*`: a random part with known probabilities as in 7.2, base level 7).

| θ | level | live states | probability | kept states (forecast) | growth | solves of degree 4 | process-hours |
|---|---|---|---|---|---|---|---|
| 1/5 | 8 | 125 | 0.085 | 1,471 ± 113 | 2.5 | 8 (the others were on record) | 0.03 |
| | 9 | 107 | 0.0425 | 2,518 ± 771 | 1.7 | 189 | 1.3 |
| | 10 | 105 | 0.0425 | 2,471 ± 942 | 0.98 | 663 | 7.9 |
| | 11 | 93 | 0.0425 | 2,188 ± 1,352 | 0.89 | about 600 (interrupted once) | 14.6 |
| | 12 | 75 | 0.0425 | 1,765 ± 1,115 | 0.81 | 841 | 23.4 |
| 1/4 | 8 | 124 | 0.085 | 1,459 ± 58 | 2.4 | 302 | 1.1 |
| | 9 | 96 | 0.0425 | 2,259 ± 563 | 1.5 | 442 | 2.6 |
| | 10 | 81 | 0.0425 | 1,906 ± 697 | 0.84 | 892 | 11.3 |
| | 11 | 71 | 0.0425 | 1,671 ± 784 | 0.88 | 685 | 12.4 |
| | 12 | 35 | 0.0425 | 824 ± 444 | 0.49 | 604 | 16.0 |
| | 13 | 4 | 0.0425 | 94 ± 38 | 0.11 | 827 | 33.2 |
| | 14 | 0 | 0.0425 | 0 | | 52 | 1.7 |
| 3/10 | 8 | 109 | 0.07 | 1,557 ± 184 | 2.3 | 238 | 0.8 |
| | 9 | 75 | 0.035 | 2,143 ± 405 | 1.4 | 356 | 2.1 |
| | 10 | 94 | 0.035 | 2,686 ± 674 | 1.25 | 375 | 4.8 |
| | 11 | 88 | 0.035 | 2,514 ± 1,157 | 0.94 | 979 | 18.0 |
| | 12 | 46 | 0.035 | 1,314 ± 760 | 0.52 | 742 | 20.4 |
| | 13 | 12 | 0.035 | 343 ± 343 | 0.26 | 858 | 33.9 |
| | 14 | 2 | 0.035 | 57 ± 57 | 0.17 | 600 | 28.8 |
| | 15 | 0 | 0.035 | 0 | | 113 | 6.5 |
| 7/20 | 8 | 105 | 0.06 | 1,750 ± 166 | 2.1 | 227 | 0.8 |
| | 9 | 75 | 0.03 | 2,500 ± 776 | 1.4 | 332 | 2.0 |
| | 10 | 119 | 0.03 | 3,967 ± 1,295 | 1.59 | 593 | 7.2 |
| | 11 | 223 | 0.03 | 7,433 ± 3,431 | 1.87 | about 1,350 (interrupted once) | 26.8 |
| 3/10, second sample | 8 | 268 | 0.2 | 1,340 ± 127 | 1.9 | 551 | 2.1 |
| | 9 | 249 | 0.1 | 2,490 ± 319 | 1.9 | 716 | 5.4 |
| | 10 | 244 | 0.06 | 4,067 ± 638 | 1.6 | 952 | 14.0 |
| | 11 | 236 | 0.036 | 6,556 ± 1,730 | 1.6 | 566 | 14.8 |
| 3/20 | 8 | 146 | 0.08 | 1,825 ± 233 | 2.9 | 455 | 1.6 |

(Standard errors from the four groups of seeds as in 7.2; the live states of a level descend from few states of level 8
— at level 12 one of the four groups has no live state left and another has two to four — so the errors are large, and two
thresholds whose families differ by less than a factor 2 are not told apart. θ = 3/20 was stopped at level 9: the largest
family at level 8, twice the candidates per state, and no advantage at the top level. Process-hours: time of the solves
on the machine with about 40 processes; an idle core is 1.6 times faster. A solve of degree 4 with 12 labelled points
takes 136 s (median) and 1.1 GB.) The forecast of the levels 8 to 12 at one threshold cost 46 to 60 process-hours.

A second, independent random part at θ = 3/10 (`thinP30b`: other random numbers, three times as many states of level 8
and thinning also at the levels 10 and 11, so that the live states of the upper levels descend from more ancestors) was
started at 18:20 to bring these errors down; its levels 8 and 9 agree with the first (rows "second sample"). At 10
points it has 4,067 ± 638 against 2,686 ± 674 of the first: the two together give 3,400 ± 460, so the family at
θ = 3/10 still grows from 9 to 10 points, and the first random part alone was on the low side. At 11 points it has
6,556 ± 1,730 against 2,514 ± 1,157 (together, weighted by their errors: 3,800 ± 960); all four groups of seeds have
live states there (21, 75, 48 and 92), while in the first part one group has 49 of the 88. It ends with its level 12
(changed at 01:48 on 30 November): above that the forecast is known to be off (three times too high at 13 points,
(vi)).

*The levels 13 to 16 of the forecast* (rows above; ended at 01:33 on 30 November). At θ = 3/10: 12 live states at 13
points, 2 at 14 (one graph), none at 15; level 16 is empty. At θ = 1/4: 4 at 13 points, none at 14. No state with every
point closed occurs. The solves of degree 4 with 13 and 14 points take 1.6 and 2.1 GB, and the two levels cost 34 and 29
process-hours at θ = 3/10. The forecast cannot see the states of the candidate at these levels (their bounds of degree
4 are close to `E*`, which its margins count as excluded), so "none at 15 points" says that nothing else is left, not
that the true family is empty: that one contains the 3 and 7 states of `X*` at 15 and 16 points (8.1).

### 8.4 How the solves are run: what was measured, what was changed

The owner asked that the code be as efficient as it can be. What was measured, on worldstream (AMD EPYC 9355P: 32
cores, 64 hardware threads, 125 GiB), with one solve of the enumeration as the unit:

**How many processes.** N copies of the same solve at the same time on the otherwise idle machine (9 labelled points,
degree 4, 5,976 equations; `benchpar.sh`):

| N | 1 | 8 | 16 | 32 | 48 | 64 |
|---|---|---|---|---|---|---|
| time of a solve (s) | 12.7 | 13.0 | 14.5 | 20.6 | 28.7 | 43.0 |
| solves per hour | 283 | 2,222 | 3,978 | 5,603 | 6,021 | 5,358 |

The machine does the work of 20 to 21 idle cores, with 32 to 48 processes; 64 processes are slower than 32. **The runs
now use about 40 processes in all.** (The first runs of this day used 60, and the CPU-hours of Section 7 were measured
with 40 to 70 busy threads on the machine: a "CPU-hour" there is 0.5 to 0.9 of an hour of an idle core.) Consequence
for every estimate of duration: a day of the machine is 960 process-hours with 40 processes, in each of which a solve
takes about 1.6 times as long as on an idle core, and more processes do not give more. Below, a *process-hour* is an
hour of one such process.

**Threads within a solve** (10 labelled points, degree 6, 16,632 equations, 2.2 GB; `speed16.py`):

| threads | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| time (s) | 226 | 146 | 104 | 86 | 79 |
| speed-up | 1 | 1.55 | 2.2 | 2.6 | 2.9 |

A second thread costs more than it brings when all cores can be filled with solves. It pays only where memory limits
the number of solves: the solves of degree 6 with 15 and 16 labelled points take 11 to 13 GB, so eight or nine fit, and
each can have four threads.

*Added at 06:25 on 30 November: the table above was measured on a machine with free cores. On the full machine (44
processes) a solve of degree 6 with 8 points that had taken 77 s on one thread took 88 s with two threads and 81 s
with three, using 1.5 and 1.7 cores: no gain at all.* More threads help only as far as cores stand free, and with 12 and
more points they do, because memory then limits the number of solves (18 of 5.1 GB within 94 GB). So the rule is: as
many solves at a time as memory allows, and the cores that are left over as second and third threads; not few solves
with many threads. The driver now takes the threads by size of the solve (`--big-threads "3:2,6.5:3"`: two threads
from 3 GB, three from 6.5 GB); the setting of the night for 12 points (8 solves with four threads each) is replaced by
18 solves with two threads each (8.6). What two threads bring at 12 points on the full machine will be read from the
solves of level 12.

**Linear algebra.** The solver (Clarabel 0.11.1) factors its systems with `faer` by default; that is what all runs
used. The older method `qdldl`, set explicitly, had not finished the same solve after 20 minutes (226 s with the
default): never set it.

**Tolerance and early stopping.** The bound becomes usable only in the last iterations: at the tolerances 10⁻⁴, 10⁻⁵,
10⁻⁶, 10⁻⁸ a cell that is kept needs 20, 24, 28, 33 iterations and shows the values +0.086, +0.009, −0.0049, −0.0056
(corrected for the residuals: −0.98, −0.125, −0.013, −0.0057); an excluded cell 21, 27, 30, 35 iterations and corrected
values −1.49, −0.051, +0.030, +0.038. A looser tolerance saves at most 5 of 33 iterations and decides nothing within
0.01 of `E*`, where the decisions crowd (7.5). Unchanged: 10⁻⁸.

**Other settings of the solver** (iterative refinement off, or limited to 1 or 3 steps, or with tolerance 10⁻⁹;
equilibration off): solve times 486 to 528 s against 588 s on a machine that carried 55 processes, values equal to
1.2·10⁻⁵. The setting with 3 steps returned the identical value and still differed by 13 % in time, so these differences
are noise. Unchanged. **Huge pages** for the allocator (`GLIBC_TUNABLES=glibc.malloc.hugetlb=1`): 20.3 s against 20.5 s
with 32 processes. Not used.

**Where the time goes.** With 7 and more labelled points the solver takes 92 to 99 % of the time of a solve (building the
program: 0.5 to 2 s), and its 30 to 37 iterations do not depend on the outcome. So the levers are the number of solves and their size, not the
solve.

**What was changed in the driver** (`src/enum16run.py`; with combinatorial rules in place of the solver the mode with two
degrees keeps exactly the states of a direct search, up to 22,822 states at level 8, and so do its selective variants up
to level 7; the thinned estimates are unbiased in that mode: 26, 199 ± 9, 1,995 ± 89 as means of 200 runs against the
exact 26, 191, 1,979):

* *Two degrees* (`--D2 6`). A candidate that degree 4 keeps is solved with degree 6 at once, and only the states that
  degree 6 keeps are extended. Section 7 measured the family of degree 6 on samples of the family of degree 4, which is
  ten times larger at 10 and more points (7.6); a run of degree 4 spends most of its solves there on states that degree 6
  excludes.
* *Selective second degree* (`--tau-lo -0.04 --tau-hi -0.02`), from the observation of 8.3.
* *Forecast* (`--margins`), 8.3.
* *Memory* (`--mem-gb`): solves start only while the estimated memory of the running ones stays below a cap.
* *All 16 points labelled* (added at 18:25, before any run reached that level). The cell of a pattern with 16 labelled
  points does not depend on which points are closed, since there is no unlabelled point. The driver as it was would
  have solved the same cell once for every closing step, up to eight times for a graph that is kept, each time the
  largest solve there is. Such candidates are now decided by the pattern "graph, every point closed", and the closing
  steps of level 16 need no solve. Tested against a direct search on stand-ins with 6 and 7 points in all (`--npoints`),
  in every mode: the same states at every level, the last one included (902 states, 95 with every point closed, for 7
  points); the thinned estimates there: 942 ± 42 and 99 ± 6.
* *A sharper second degree on small patterns* (`--small2-D 8 --small2-n 7 [--small2-all]`, added at 18:30). Patterns
  with at most 7 labelled points get degree 8 as their second degree, the larger ones degree 6. Tested against a direct
  search like the other modes. Why: 7.6 measured at θ = 2/5 that degree 8 excludes 64 % and 79 % of the patterns of the
  levels 6 and 7 that degree 4 keeps, degree 6 40 %, at 3 and 5.5 minutes and 2.2 and 3.4 GB a solve. A small excluded
  pattern is stored and removes every later candidate that contains it, so a few hundred solves of degree 8 might shrink
  the families of the levels where a solve of degree 6 takes 10 to 40 minutes. **Measured the same evening: it does
  not** (next paragraph); the option stays in the driver and is not used.

**Degree 8 on small patterns does not reach the levels where the cost is** (`U30`: θ = 3/10, complete levels with degree
4 and then degree 8; `d8cover.py`). With degree 8 as the deciding bound 7, 23 and 97 states are kept at 4, 5 and 6
points, against 9, 36 and 162 with degree 6 (`T30`): of the patterns that degree 4 keeps, degree 8 excludes 2 of 9, 10
of 32 and 31 of 106 (97 and 171 s, 1.4 and 2.2 GB a solve with 5 and 6 points). But the 43 small patterns that it
excludes are sub-patterns of fewer and fewer kept states of the family of degree 6 as the levels go up:

| labelled points | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|
| kept states that were tested | 162 (all, `T30`) | 617 (all, `T30`) | 377 (two random parts of the forecast) | 324 | 94 | 88 | 46 |
| of them contain a pattern with at most 6 points that degree 8 excludes | 65 (40 %) | 138 (22 %) | 22 (6 %) | 1 (0.3 %) | 0 | 0 | 0 |

A state that contains such a pattern is excluded by degree 6 one to three levels later anyway; what survives to 10
points contains none. So `U30` was stopped before its level 7 (295 requests of 5 minutes and 3.4 GB each were open),
which would have reached one level further at best. The direct form of the question is being run: degree 8 on all 267
local patches with 5 to 7 points (the points nearest to each labelled point) of the 228 kept states of the levels 10
to 12 of the forecast at θ = 3/10 (`patches.py`, `patch8.sh`). All 20 patches with 5 points, all 60 with 6 points
and 29 of the 187 with 7 points were solved: **none is excluded**; the best bounds are `E* − 0.041` with 6 points and
`E* − 0.030` with 7. The test was ended there (21:06). What would shrink the upper families is a sharper bound on
patterns with 9 to 12 points, and degree 8 is out of reach there (3.4 GB and 5 minutes with 7 points already).

**From a solve of the enumeration to an exact certificate** (`certpipe.py`; the programs of `N16/exact` as they are; this
is the first time that the two sides were joined). With the environment variable `ENUM16_SOLDIR` set, `src/enum16solve.py`
now writes the solver's solution of every solve that excludes its pattern to a file (0.23 to 0.37 MB for the five
patterns below; without the variable nothing changes). From that file `exact/mkcert.py --sol` makes a certificate
without solving again, and `exact/check16.py` computes its bound `B` in exact arithmetic and compares it with the upper
bound `Ẽ = 92911655303/10⁹` of the least energy. Five patterns at θ = 3/10, chosen as the hard cases on record:

| pattern (labelled points, degree) | solver: status, corrected bound − `E*` | certificate without repair: `B − Ẽ ≥` | with repair (3 or 4 Newton steps) |
|---|---|---|---|
| 9, degree 4 (a median exclusion) | Solved, 0.025854 | 0.025847 | 0.025881 |
| 9, degree 4 (the smallest margin on record) | Solved, 0.000138 | 0.000125 | 0.000184 |
| 7, degree 6 (the smallest margin on record) | Solved, 0.000169 | 0.000163 | 0.000255 |
| 7, degree 6 | NumericalError, 0.042549 | 0.042520 | 0.042857 |
| 10, degree 4 (the relaxation is unbounded) | NumericalError, 25.5 | 24.6 | 29.98 |

All ten certificates are accepted with `B > Ẽ` ("PROVED" in the words of the checker). Making one from the kept
solution takes 2 s and 0.13 GB without the repair and 11 to 25 s and 1.1 to 1.8 GB with it; the check takes 0.3 to 0.5 s;
a certificate is 0.42 to 0.67 MB. The repair gives back more than the correction for the residuals had taken away, so
an exclusion that the driver decides (corrected bound above `E* + 10⁻⁴`) kept its margin in every case, and without the
repair lost about 10⁻⁵ of it. What this is not: the checker and its statement are those of `N16/exact`, which by their
own account nobody has reviewed; five patterns are not the enumeration; and patterns with 11 to 13 points, where a
solution has several MB and the repair needs three times the memory of the solve, were not tried.

**What the enumeration with real solves will cost** (reckoned from the records, not measured as a whole; revised at
22:20). A solve of degree 6 takes 89, 190, 291, 633 and 1,170 s (medians) and 0.9, 1.4, 2.2, 3.2 and 4.9 GB with 8, 9,
10, 11 and 12 labelled points, and with 13 points 47 minutes with two threads on the busy machine (about 1.2
process-hours) and 7.2 GB. Per kept state of a level, the next level costs (measured on the random parts at θ = 1/5 and 3/10 for
the levels 9 and 10 and at θ = 3/10 for level 11; reckoned from the solves of degree 4 of the forecast and the times
above for the levels 12 and 13, which are being measured on 30 November):

| level that is decided | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|
| solves of degree 6 per kept state of the level below | 1.6 to 1.9 | 2.8 to 3.2 | 3.3 (measured) | 2.1 | 1.9 |
| process-hours per kept state of the level below | 0.10 to 0.11 | 0.35 to 0.36 | 0.87 (measured) | about 0.9 | about 3.0 |
| kept states of the level below (real where known, else forecast times 1.2 to 1.5) | 1,809 (exact) | 3,000 | 3,000 to 5,000 | 3,000 to 4,000 | 1,300 to 2,000 |
| process-hours for the complete level | 180 to 200 | 1,100 | 2,600 to 4,400 | 2,800 to 3,700 | 3,900 to 6,000 |

**So the levels 8 to 13 come to 10,000 to 15,000 process-hours: eleven to sixteen days of the whole machine**, three
quarters of it in solves of degree 6, most of them with 11 to 13 labelled points. My figures of the afternoon (3,000 to 4,000 for the
levels 8 to 12) and of 20:00 (9,000 for the levels 8 to 13) were too low: the forecast families were taken at face
value, and a solve with 13 points takes twice the time that I had assumed. From 12 points on memory, not cores, limits
the number of solves (23 of 4.9 GB, 16 of 7.2 GB within 115 GB), and two to four threads per solve make up for it. The
levels 14 to 16 are small if the family ends at 13 points as 8.3 (vi) suggests. The largest unknowns are the real
families at 10, 11 and 12 points; `thinT30` is being continued through the level 13 on its random part to measure them
(about 450 process-hours).

*Added at 02:05 on 30 November.* Level 10 of `thinT30` is measured: 552 solves and 37.8 process-hours for the
candidates of 109 live states (308 solves of degree 6, median 388 s on the busy machine, 34.1 process-hours), that is
2.8 solves of degree 6 and 0.35 process-hours per kept state of level 9, as at θ = 1/5. Two things can move the total,
in opposite directions.

* *The families at 10 to 12 points may be larger than the first random part says.* The second part has 1.5 times as
  many states at 10 points and 2.6 times as many at 11 (8.3), and the cost of the levels 11 to 13 goes with the
  families of the levels 10 to 12. If the second part is right, these levels cost up to twice the figures of the
  table, and the whole comes to about 25,000 process-hours (four weeks of the whole machine). `thinT30` follows the
  first part, so its levels 11 to 13 will give the cost per state and not the size of the families.
* *A complete level costs somewhat less per state than a random part of it.* In the complete level 7 at θ = 3/10, 150
  of the 564 kept patterns have no solve of either degree, and 46 more have none of degree 4: they were kept because
  the same graph with more closed points has a solve that does not exclude. In the random parts no pattern is kept
  that way (each of the 112, 108 and 128 kept patterns of the levels 8, 9 and 10 has its own solve of degree 4),
  because the relatives of a live state are mostly not live. Kept patterns take a third of the solves of degree 6 of a
  level (95 of 308 at level 10), so this is a saving of the order of a tenth; exclusion by a stored pattern is as rare
  in the complete level (18 of 212 excluded patterns) as in the random parts. The complete level 8 at θ = 3/10 (about
  45 process-hours by the random parts; the table begins with level 9) will give the figure.

*Added at 07:05 on 30 November: the complete level 8, and level 11 of the random part.*

* *The complete level 8 at θ = 3/10* (run `T30`, 02:55 to 06:47, 12 processes; `levelcost.py`). The 617 states of
  level 7 have 12,928 extensions, of which 9,393 contain a stored pattern; that leaves 2,042 candidate states (1,873
  patterns), and with the 1,022 states that arise by closing a point 2,756 patterns were decided. **Kept: 1,809 states,
  1,614 patterns, 635 graphs**; no state has every point closed. 3,136 solves in 46.0 process-hours: 1,616 of degree 4
  on the patterns themselves (326 exclude; 11 s), 1,479 of degree 6 (674 exclude; median 99 s; 40.7 process-hours) and
  41 small ones. Per kept state of level 7 that is 2.4 solves of degree 6 and 0.075 process-hours; the random parts
  had said "about 45 process-hours". Of the 1,614 kept patterns 878 have their own solve of degree 6, 526 were kept
  without it (bound of degree 4 below `E* − 0.04`), and 210 (13 %) were kept because the same graph with more closed
  points has a solve of degree 6 that does not exclude: that is the saving of a complete level over a random part, as
  expected. Excluded: 329 patterns by their solve of degree 4, 688 by degree 6, 125 by a stored pattern, 612 by the
  rule of the first point. The five states of the candidate with 8 labelled points are among the 1,809 (`starhit.py`).
* *Level 11 of the random part* (`thinT30`, 02:03 to 06:59). The candidates of the 128 live states of level 10 took
  785 solves and 111 process-hours: 368 solves of degree 4 (12.7 process-hours; of the 312 on patterns with 11 points
  221 exclude) and 417 of degree 6 (98.4 process-hours): 372 with 11 points, of which 293 exclude, and 45 on chain
  members with 7 and 8 points, of which 39 exclude. That is **0.87 process-hours and 3.3 solves of degree 6 per kept
  state of level 10**, what the table had reckoned (0.8 and 3.3). A solve with 11 points took 926 s (median) and not
  the 633 s of the list above, because 24 of them ran at a time next to 20 other processes; with 3.2 GB each they
  press on the memory of the machine more than small solves do.
* *The complete level 9, counted without solving* (a dry run of the driver, 25 s): the 1,809 states of level 8 have
  58,792 extensions, 48,920 contain a stored pattern, and 6,224 candidate states (5,635 patterns) remain. At 0.10 to
  0.11 process-hours per state of level 8 that is 180 to 200 process-hours.

The total is unchanged: 10,000 to 15,000 process-hours for the levels 9 to 13 by the first random part.

What could bring the cost down: (a) a smaller family, which a sharper degree on small patterns does not give (above);
(b) deciding a candidate by the sub-pattern on its nearest n − 1 or n − 2 points first: tested with degree 6 at 9
and at 10 points, and no gain there (below); (c) a threshold with smaller families: there is none among 1/5, 1/4 and
3/10 (8.1); (d) the limit below which a candidate is kept without its solve of degree 6, set level by level: a few per
cent (below).

**Sub-patterns first, with degree 6: no gain at 9 and at 10 points** (`gaptest6.py`, 01:47 to 02:00 and 02:10 to
03:10 on 30 November; levels 9 and 10 of `thinT30`). Of 40 candidates that their own solve of degree 6 excludes, degree 6 excludes none on the 7 points nearest
to the new point and 4 on the nearest 8; 36 need all 9 points. The bound of degree 4 of the sub-pattern tells which (of
the 7 sub-patterns with 8 points above `E* − 0.03`, 4 are excluded by degree 6; of the 33 below, none), but a rule
that solves the sub-patterns first takes 5 to 9 % more time than the driver as it is for a trigger between
`E* − 0.035` and `E* − 0.02` (20 % more at `E* − 0.045`): the solves of degree 4 on the sub-patterns of all candidates
cost more than the few solves of degree 6 that are saved. At
9 points the driver has tried the sub-patterns up to 7 points already; from 10 points on it leaves out the two
largest (`--gap-big 3`). *The same experiment at 10 points* (40 candidates that their own solve of degree 6 excludes
and 40 that a solve keeps; 234 solves on the sub-patterns): degree 6 excludes none of the 40 on the nearest 8 points
and 6 on the nearest 9; 34 need all 10. Of the 9 sub-patterns with 9 points whose bound of degree 4 is above
`E* − 0.035`, 6 are excluded by degree 6, of the 31 below none. The rule takes 7 % more time than the driver as it is
with a trigger at `E* − 0.03` or `E* − 0.025` (33.4 and 33.5 process-hours against 31.3 for the level), 13 % more at
`E* − 0.035` and 29 % more at `E* − 0.045`. So leaving out the two largest sub-patterns costs nothing, the idea is
dropped, and no experiment with 13 points is made. My figure of "a third of level 13" in the version of 22:20 had no
solve of degree 6 behind it.

**The limit below which a candidate is kept without its solve of degree 6** (`--tau-lo`; `skip6test.sh`,
`skipdist.py`, `fcheck.py margin`; 30 November, 01:59 to 07:00). A run with `--tau-lo -0.04` keeps a candidate without
a solve of degree 6 when its bound of degree 4 is below `E* − 0.04`. *It never kept a state for nothing:* all such
candidates of the random part at θ = 3/10 were solved with degree 6 afterwards, 41 of the 112 kept candidate patterns
of level 8, 39 of the 108 of level 9, 33 of the 128 of level 10 and 15 of the 81 of level 11, and **degree 6 excludes
none of the 128** (at 8 and 9 points its bounds lie 0.002 to 0.019 and 0.008 to 0.029 above those of degree 4; the
highest are `E* − 0.027` and `E* − 0.011`).

*But the limit was too cautious at the lower levels.* The complete level 8 has enough patterns to see it. Patterns
with a solve of both degrees at θ = 3/10, by their bound of degree 4 minus `E*` (in each cell: patterns, and how many
of them degree 6 excludes):

| labelled points | below −0.04 | −0.04 to −0.035 | −0.035 to −0.03 | −0.03 to −0.025 | −0.025 to −0.02 | −0.02 to −0.015 | above −0.015 |
|---|---|---|---|---|---|---|---|
| 7 (complete level) | 101, 0 | 37, 0 | 39, 0 | 60, 9 | 70, 14 | 75, 31 | 114, 92 |
| 8 (complete level) | 41, 0 | 132, 1 | 154, 3 | 196, 25 | 220, 71 | 248, 146 | 491, 441 |
| 9 (random part) | 39, 0 | 19, 0 | 16, 2 | 30, 9 | 45, 31 | 27, 26 | 43, 43 |
| 10 (random part) | 33, 0 | 28, 1 | 33, 8 | 45, 19 | 47, 33 | 45, 42 | 110, 110 |
| 11 (random part) | 15, 0 | 33, 6 | 35, 20 | 58, 42 | 57, 51 | 58, 58 | 116, 116 |
| 13 (the check of 8.3 (vi)) | none solved | 1, 0 | 11, 9 | 10, 9 | 4, 4 | 2, 2 | 8, 8 |

A candidate that is kept although degree 6 would exclude it costs the solves of its extensions at the next level and
nothing after that: degree 6 excludes every one of them, because their cells lie inside its cell. I take that cost to
be what a kept state costs on average at the next level (0.10, 0.35 and 0.87 process-hours at the levels 9, 10 and
11; not measured separately for such states). The solve that would have told costs 0.028, 0.067, 0.11 and 0.26
process-hours with 8, 9, 10 and 11 points. So a solve of degree 6 pays where it excludes more than about 26 % of the
candidates at 8 points, 19 % at 9, 13 % at 10, and 17 to 29 % at 11 (for 1.5 down to 0.9 process-hours per state at
level 12, which is not measured yet). By the table the limit should have been about −0.025 at 8 points, −0.03 at 9,
−0.035 at 10, and −0.04 or −0.035 at 11. At 8 points the limit −0.04 spent 482 solves of degree 6 (13 of the 46
process-hours of the level) on candidates between −0.04 and −0.025, of which it excluded 29; with the limit −0.025
these 29 states would have cost about 3 process-hours at level 9. So a fifth of level 8 was spent for nothing, and
the same count gives about a tenth of level 9 and a twentieth of level 10: **of the order of 100 process-hours in more
than 10,000.** The driver now takes the limit by number of points (`--tau-lo "8:-0.025,9:-0.03,10:-0.035,11:-0.04"`,
since 06:16), and the complete levels 9 and 10 will be run that way; it is a gain, but it is not where the cost is.

*Above 11 points the limit has to go the other way,* because the gain of degree 6 over degree 4 grows with the number
of points: with 13 points degree 6 excludes 9 of 11 candidates between −0.035 and −0.03. `thinT30` runs its levels 12
and 13 with the limit −0.05; they will show the frequencies there.

*What is not worth trying:* shrinking excluded patterns before they are stored (`--mincap`, switched off above 7
points in these runs). The driver shrinks only patterns that degree 4 excludes, with solves of degree 4; a candidate
that contains such a pattern is excluded by its own solve of degree 4 or by a chain member anyway, so the store saves
solves of degree 4 only, a tenth of the cost of a level. For the patterns that degree 6 excludes, the experiment with
the sub-patterns above says that a smaller one is rarely excluded (0 of 40 with two points fewer, 4 to 6 of 40 with
one).

**Tried and dropped.** (a) *One certificate for all extensions of a state* (the new point in contact with the current
point, its other pairs left open; `relax16.py`): excludes 10 of 30 sampled states of level 10 and 3 of 28 of level 8 with
degree 4, but none of the 4 among them that degree 6 keeps, and only those have extensions in a run with two degrees.
(b) *Sub-patterns with one or two points fewer before the pattern itself* (`gaptest.py`, 40 candidates of level 12 that
their own solve excludes): 12 are excluded with 10 of their 12 points, 12 more with 11, 16 only with all 12; at 43, 90
and 130 s a solve that is a gain of 7 %. (c) A bound of *degree 2* as a first test: the model does not exist below degree
4. (d) A looser tolerance as a first pass: see above.

### 8.5 The top level at a lower threshold

By 4.3 the bound of degree 6 for the whole cell of Γ* falls from `E* − 0.006` at θ = 0.40 to `E* − 0.060` at 0.24. With
invariant cells `C(a, b, c)` (the 12 edges of Γ* at 0.4725 in `[a, 0.76]`, the 30 other edges in `[b, 0.76]`, the 78 other
pairs in `[−1, c]`; `mktop16.py`, `tbsym.py`, about two minutes each) one sees which intervals cost what (bound − `E*`):

| cell | c = 0.15 | 0.20 | 0.25 | 0.30 | 0.35 | 0.40 |
|---|---|---|---|---|---|---|
| whole cell at θ = c: `C(c, c, c)` | −0.0567 | −0.0628 | −0.0584 | −0.0420 (4.3) | −0.0212 | −0.0060 (4.3) |
| whole cell of the graph of `X_2` at θ = c | | | −0.023 (0.24, 4.3) | −0.0274 (4.3) | −0.0172 | +0.0007 (4.3) |
| all edges above 0.40: `C(0.40, 0.40, c)` | −0.0019 | −0.0027 | −0.0035 | −0.0043 | | −0.0060 |
| the 12 weak edges above 0.3525: `C(0.3525, 0.40, c)` | | −0.0054 | −0.0071 | −0.0089 | | −0.0124 |
| the 12 weak edges down to c: `C(c, 0.40, c)` | | −0.0218 | −0.0221 | −0.0171 | | |
| all edges above 0.30: `C(0.30, 0.30, 0.20)` | | −0.0233 | | | | |
| all edges above 0.44: `C(0.44, 0.44, 0.20)` | | −0.0003 | | | | |
| **a second threshold:** the 12 weak edges in `[c, 0.5255]`, the 30 other edges in `[0.5255, 0.76]`, the other pairs in `[−1, c]` | | −0.0038 | −0.0059 (4.3) | −0.0029 | −0.0002 | +0.00001 |

(4.3 has −0.0009 for all edges above 0.44 with the other pairs up to 0.44, and for the cell with a second threshold at
c = 0.33; the solves of the last row at 0.20 and 0.25 ended with the status NumericalError.) Between 0.35 and 0.40 the whole-cell bound of
Γ* is −0.0212, −0.0140, −0.0110, −0.0060 at θ = 0.35, 0.37, 0.38, 0.40, and
that of the graph of `X_2` −0.0172, −0.0101, −0.0063, +0.0007 (`rec/graph-*-k16-th03*-D6.sym.json`).

Reading. The loss at a low threshold comes from the long intervals of the edges; the tighter intervals of the other
pairs gain something: with all edges above 0.40 the bound is `E* − 0.0027` when the other pairs end at 0.20, against
`E* − 0.0060` when they end at 0.40. So a contact cell of an enumeration at θ = 1/5 can be divided into the part with all
edges above 0.40, where the bound is twice as sharp as in 3.4, and the parts with an edge between 0.20 and 0.40. These
parts are the regions that 3.4 (items 3 and 4) meets as cells of neighbour graphs; they are neither easier nor harder at
a lower threshold. **The second threshold removes the loss:** when the edges of a graph on 16 vertices are divided into weak ones (below
0.5255) and the others, the cell of Γ* with its own division has a bound within 0.006 of `E*` at every contact threshold
from 0.20 to 0.40, and within 0.003 from 0.30 on (last row). So the gap of the whole cell with one threshold is no
argument against a low threshold; the price is one more step at the top, in which the other divisions of the edges of
each remaining graph have to be excluded or led into the cells around `X*` (not designed, not measured).
What a lower threshold does change is the list of graphs on 16 vertices that the enumeration leaves:
all whose cell has a configuration within the gap of the whole-cell bound, 0.06 instead of 0.006. The walks of 4.3 meet
29 to 51 contact graphs at θ = 0.20 between the levels 0.05 and 0.08, against 2 at θ = 0.40 and the level 0.005, and
walks undercount (7.4). The cover of these cells is not designed; each needs solves of degree 6 with 16 labelled points
(two hours and 12 GB each on one thread).

### 8.6 What follows

1. **Running at 07:05 on 30 November** (up to 50 threads; the caps of all jobs add up to 102 GB):
   * `thinT30`, the random part at θ = 3/10 with real solves of degree 6: level 12 since 07:00 (81 states of level
     11; 7,648 extensions, 287 candidate patterns), then level 13. Since 06:47 with 42 cores and a cap of 94 GB, two
     threads for a solve of 3 GB and more and three for 6.5 GB and more: 18 solves of degree 6 with 12 points at a
     time, 13 with 13 points (the setting of 03:05 would have run 8 at a time with four threads each; 8.4). The limit
     for keeping a candidate without its solve of degree 6 is −0.05 from 12 points on. It keeps the solutions of its
     excluding solves (2,742 files, 1.5 GB in `sol/` at 06:58, all runs together);
   * the second random part of the forecast at θ = 3/10 (`thinP30b`) in level 12, where it ends (8 processes, 8 GB;
     736 solves with 12 points open at 06:47, about six hours).
   Ended: **the complete level 8 at θ = 3/10** (`T30`, 06:47; 8.4), level 11 of `thinT30` (06:46, and a second pass
   until 06:59 that solved the 15 candidates kept without a solve of degree 6; the files of the first pass are in
   `rec/enum16/thinT30/pass1-L11/`, the kept states are the same 81), the experiment with the sub-patterns at level
   10 (03:10) and the test of the states kept without a solve at level 10 (04:54); before: the forecast at θ = 3/10
   (levels up to 16), the check with 13 points. Paused since 02:49 in level 10 with 171 solves of degree 6 open:
   `thinT25` (θ = 1/4; the threshold was chosen without that level). Paused before: θ = 7/20 in level 12 (`thinP35`,
   1,095 requests open) and `U30` in level 7; `STATE.md` has the commands.
2. **The threshold: 3/10.** With real solves of degree 6 the families at 8, 9 and 10 points are the same within their
   errors at θ = 1/5, 1/4 and 3/10 (8.1); 7/20 is larger in the forecast at 10 and 11 points; in the forecast the
   random parts have no state left at 14 points at θ = 1/4 and at 15 at 3/10. So the cost of the enumeration does not decide between 1/5,
   1/4 and 3/10, and the top level does: 3/10 is the highest of the three, and the cell of Γ* with a second threshold
   is within 0.003 of `E*` there (8.5). This is a choice on the evidence of random parts, with errors of 5 to 45 %; a
   difference of less than a factor 1.5 between the thresholds would not have been seen.
3. **The enumeration with real solves at θ = 3/10** (10,000 to 15,000 process-hours as it stands, up to about 25,000
   if the second random part is right; 8.4). In place: the solutions of the solves that exclude are kept (built and
   tested on 29 November, 8.4; 0.55 MB a solution so far); **its first level, the complete level 8, is done** (1,809
   states, 46 process-hours, 8.4). Open: *the owner's word* for a run of two to four weeks of the whole machine and
   for the disk it fills (of the order of 100 GB). The next step is the complete level 9 (5,635 candidate patterns;
   180 to 200 process-hours, half a day on 16 cores), with the limits by level of 8.4; the command is in `STATE.md`.
   It is not started: I told the owner that nothing beyond level 8 starts without their word, and the machine is
   full with the levels 12 and 13 of the random part until the evening of 30 November, which give the cost per state
   where the cost is.
4. **Independent of the threshold:** exact certificates. A second session has written a format, an exact checker and
   certificates for four cells in `N16/exact` (its own account: `exact/README.md`; not Lean, and by its own statement
   read by nobody). Not started: the design of the cover of the top cells at a lower threshold (8.5).

### 8.7 Limits, and slips

*Limits.*

* Floating point throughout, as in Section 7; and a forecast run does not compute the bound of degree 6 at all. Its
  margins were calibrated on cells with 5 to 12 labelled points; above 12 they are an extrapolation. Against real solves
  of degree 6 on the same random part the forecast is 14 % low at 9 points and 19 % low at 10 (θ = 1/5; 8.3); it is not
  an upper estimate at any level.
* The cost of the enumeration in 8.4 is reckoned from the solves on record and from the forecast, level by level; no
  level above 11 has been run with real solves of degree 6, and levels 9 to 11 only on a random part. The level file of a run that was stopped and started again
  within a level counts only the solves of its last session (level 8 of `thinT30`: "2 solves"; level 10 of `thinT25`);
  the costs per level in 8.4 are from levels that ran in one session.
* The two random parts at θ = 3/10 differ by a factor 1.5 at 10 points and 2.6 at 11 (forecast), 1.9 standard errors
  apart at 11 points; which one is nearer to the truth is not known, and the real run follows the smaller one. At 8
  points, where the truth is now known (1,809), the first part was 11 % low with real solves and the second 26 % low
  in the forecast: both low, the second by more than two of its standard errors. The errors quoted with the random
  parts come from four groups of seeds and are themselves uncertain by a large factor.
* The limits by level for keeping a candidate without its solve of degree 6 (8.4) rest on 16 to 58 patterns per cell
  at 9 to 11 points, and on an assumed cost of a state that is kept for nothing.
* The families above level 7 are estimates from a random part (7.2), with the standard errors of four groups of seeds.
* The timings of 8.4 are single measurements; where the machine was busy this is said.
* The top level at a lower threshold (8.5) was probed with invariant cells of Γ* only.

*Slips.*

* The first four runs of the day were started with 60 processes in all, before the benchmark showed that 32 to 48 is
  the fastest; they lost perhaps a tenth of their speed.
* A loop of mine that waited for a process to end matched its own command line (the pattern `[s]peed16.py` occurred
  later in the same command) and never ended; for ten minutes nothing ran on the machine. It was the mistake of 7.10
  again, this time in a wait. Waits now test files, not process lists.
* During the timing tests up to 58 of my processes ran at once (the complete runs, the tests and two experiments),
  above the 48 that the benchmark gives as the limit of usefulness; the solves of the complete runs took twice their
  time for about twenty minutes.
* **The machine stood nearly idle for almost three hours in the afternoon.** The watcher that was to hand the cores of
  `thinP30` to `thinP35` (`rebalance.sh`) stopped `thinP35` at 15:25 and then failed to start it again: it called the
  launcher five seconds after the line "stopped" appeared in the log, while the old master process was still ending,
  and the launcher refuses to start a run whose process is alive. My wait for the end of the runs tested for
  "finished" in all four logs, which then never came, so I was not called. From 15:25 to 16:30 23 processes ran instead
  of 40, from 16:30 to 18:17 only 7. Found at 18:15; `thinP35` continued at 18:18 where it had stopped (nothing was
  lost but the time). The same watcher had worked an hour earlier for `thinP20`, by luck of timing. A hand-over must
  wait for the process to be gone, and a wait must have a way to end when a run stops without finishing.
* At 22:25, replacing a waiter on the server, I listed its process numbers with a pattern that also matched the
  command I was running (the name of the script occurred in the same command line), and the `kill` ended my own remote
  shell before it had put the corrected script in place. A waiter with the old settings (10 processes and 24 GB for
  `thinT25`, which together with the other jobs could have passed 115 GB) ran for twenty seconds; it started nothing.
  No process of anybody else was touched. Found from the missing log line, repaired by process number. Process numbers
  are to be listed by one command and ended by another that names the numbers only.
* My cost figures for the enumeration with real solves rose twice in one evening (3,000 to 4,000 process-hours for the
  levels 8 to 12, then 9,000 for the levels 8 to 13, now 10,000 to 15,000): each time a forecast number had been used as
  if it were measured. The table in 8.4 says which entries are measured. The same holds for my figure of "a third of
  level 13" for deciding a candidate by a sub-pattern first: the first measurement with degree 6 (9 points, 30
  November) shows no gain.
* At 02:10 on 30 November I gave the complete level 8 as 160 process-hours, and wrote that a complete level might be
  much cheaper than its random part because "255 of 564 kept patterns" of level 7 had needed no solve. Both were wrong:
  160 is the figure of level 9 (level 8 is about 45), and 255 counts the patterns whose bound of degree 4 was
  inferred; 150 had no solve at all, a saving of about a tenth. Found the same night by counting the solves on record
  per pattern; the text was corrected at 02:11 and 03:05.
* I read the test of the states kept without a solve of degree 6 ("none of 80 would be excluded", 02:47) as a
  confirmation of the limit −0.04. It showed only that the limit keeps no state for nothing; whether it spends solves
  for nothing was not asked. The complete level 8 answered that at 06:24: 482 of its 1,479 solves of degree 6, about
  10 process-hours net, a fifth of the level. Found by weighing the cost of a solve against the cost of a state kept
  for nothing, which I had not done before choosing the limit.
* At 03:05 I set four threads for every solve of 4.5 GB and more, which would have run 8 solves with 12 points at a
  time on 32 cores although memory allowed 18. Replaced at 06:47, before level 12 began; nothing was lost.
* **At 22:38 my processes held 114 to 118.8 GB for two to three minutes: above the 115 GB that the owner allowed.**
  The machine had 5 GB left; no swap was used and nothing failed. Cause: the check with 13 points held 57 GB, and the
  real run at θ = 3/10 reached its level 10 (ten solves of 2.2 GB) at the moment when the forecast run at θ = 3/10
  turned out to have 110 solves with 14 points at its level 14 (ten of 2.1 GB at a time) and the one at θ = 1/4 six
  more. I had added up the caps, seen that the worst case was 121 GB, and relied on a wait that only called me at 112
  GB. When it called I ended the first instance of the check with 13 points (four solves of 20 minutes lost) and paused
  `thinP30b`; 91 GB a minute later. Since then the sum of the caps of all jobs is kept below 115 GB (111 GB at 22:45),
  with the measured memory per solve: the caps are the only guard that acts by itself.

---

## 9. An attack on the computing time (30 November 2026)

*Same session as Sections 7 and 8, on the owner's request of 30 November for a mathematical attack that reduces the
computing time a lot, and for a new estimate afterwards. Programs, launchers and records: `red/` (`red/README.md`).
Everything is floating point [N]. The new bounds of this section have SAMPLED conditions: their values are those of
programs whose inequalities hold at sampled points, corrected by the violations found in random samples. That is weaker
evidence than a solve of the enumeration, and no number here is a certificate.*

### 9.1 Result

**No reduction was found, and the reasons are measured. The estimate of 8.4 stands: 10,000 to 15,000 process-hours for
the levels 9 to 13, about two weeks of the whole machine (up to four).** One new bound, a hybrid of the typed kernels
and kernels of high degree, is the first that moves above `E*` the cells which the enumeration keeps at 8 points
although they are far from the candidate. It does not shorten the enumeration: the states of the higher levels do not
descend from those cells (9.2), and a solve of it costs more than a state (9.4, 9.7). *(This paragraph and the bullets
on the hybrid were rewritten at 20:25, when the survey of 9.4 was stopped; at 16:10 the text held a saving of a factor
2 to 3 for possible.)*

* **What the time is spent on.** The states that the enumeration keeps at 8 and 10 labelled points are cells whose best
  configuration lies 0.1 to 0.3 above `E*` (median 0.16 and 0.14); one in ten is within 0.05 (9.2). **But the far cells
  die by themselves within one or two levels, and the next levels are born from the near ones:** the tenth of the
  states of level 8 within 0.05 of `E*` carries 45 % of level 10, 64 % of level 11 and 90 % of level 12 (9.2). Every
  near cell has, at each further point, children that are far (and are excluded one to three levels later) and
  children that are near again. More than four fifths of the time go into the levels 11 to 13.
* **Why they are not excluded earlier.** With the labelled points of such a cell confined to ±0.1 around its best
  configuration the bound of degree 6 is still 0.1 to 0.2 too low: the gap is in the free points (9.2). A new bound with
  kernels of degree 6 to 10 and sampled conditions (9.3) gains 0.1 to 0.25 on patterns with 5 points and brings cells
  near the candidate from 0.08 to 0.02 below `E*`, but on the kept cells with 8 points it stops just below `E*` like
  the typed bound (none of 4 excluded at degree 10).
* **The hybrid.** With the typed features and the features of degree 8 in one matrix the bound ends above `E*` on
  cells that are far (9.4): of 14 kept cells with 8 points, three ended with a corrected value of `E* + 0.02` to
  `+ 0.08` (least energies 0.20 to 0.34), nine were positive (`+ 0.005` to `+ 0.085`) when the solver broke off or was
  stopped, and the two cells within 0.035 of `E*` were kept. A solve takes three to four hours and more on one thread
  as the solver stands, and its conditions are sampled (9.6).
* **Why it does not pay** (9.7). A filter at 8 points that excluded every cell 0.14 or more above `E*` would remove
  61 % of the states of level 8 but 39, 25, 17 and 0 % of the levels 9, 10, 11 and 12: about a fifth of the time, for
  about 1,000 solves of three to four hours, which is more. As the deciding bound at every level it would cut the
  families to about 40 %, at several times the cost of the solves it replaces.
* **Measured and of no use** (9.5): cheaper solves of degree 6 by lowering the degree on a part of the pairs (27 to
  89 % of the gain is lost); lean variants of the new bound; splitting the intervals of a cell; a lemma on the least
  number of contact neighbours (four neighbours are real at this threshold); choosing the next point of the chain per
  state (a factor 1.2 to 1.3 per step for nearly twice the solves).

### 9.2 Where the time goes, and what a reduction would have to do

Three quarters of the 10,000 to 15,000 process-hours of 8.4 are solves of degree 6 on candidate patterns with 10 to 13
labelled points, two to three per kept state of the level below. A solve is about as fast as dense linear algebra
allows (the Schur complement of the program is dense: 26,775 equations and 5 GB at 12 points). So the cost is, up to a
factor, the number of kept states at 9 to 12 points, and a reduction has to do one of four things: exclude those states
earlier, make their solves cheaper, give a state fewer children, or remove whole branches by a lemma.

**The kept states are not real.** For the kept states of the random part at θ = 3/10 (the family of degree 6) the
least energy in the cell was searched by constrained minimisation (`src/enum16orc.py`, 40 starts; for four cells 720
starts gave the same values to ten digits). Least energy minus `E*`:

| level (patterns) | median | within 0.03 | within 0.05 | within 0.10 | within 0.17 | within 0.35 |
|---|---|---|---|---|---|---|
| 8 (112) | 0.164 | 5 % | 10 % | 25 % | 56 % | 98 % |
| 10 (128) | 0.142 | 2 % | 9 % | 29 % | 63 % | 93 % |

So nine tenths of the kept states at 8 and at 10 points are cells whose best configuration is more than 0.05 above
`E*`, and the bound of degree 6 is 0.1 to 0.3 below the least energy there (it is 0.075 below on a cell that contains
the candidate, 3.2). A bound that came within 0.05 of the least energy of a cell, used as the deciding bound at every
level, would cut the families by ten. That is the lever this section went after. Used at one low level only it would
do far less:

**Where the states of the higher levels come from** (added at 20:25; `red/proxylin.py`). Every live kept state of the
levels 9 to 12 of the random part was traced back to the kept state of level 8 from which it descends (there is one per
state), and the least energy of that state's cell was looked up. Live kept descendants per pattern of level 8:

| least energy of the pattern of level 8, minus `E*` | patterns | level 9 | level 10 | level 11 | level 12 |
|---|---|---|---|---|---|
| below 0.05 | 11 | 2.27 | 5.18 | 4.73 | 1.64 |
| 0.05 to 0.10 | 17 | 1.71 | 1.65 | 0.88 | 0.12 |
| 0.10 to 0.14 | 16 | 0.75 | 0.69 | 0 | 0 |
| 0.14 to 0.17 | 19 | 1.11 | 1.11 | 0.68 | 0 |
| 0.17 to 0.25 | 33 | 0.67 | 0.24 | 0 | 0 |
| 0.25 and more | 16 | 0.12 | 0.19 | 0.06 | 0 |
| all: live kept states of the level | 112 | 109 | 128 | 81 | 20 |

The 11 patterns within 0.05 of `E*`, a tenth of level 8, carry 25 of the 109 states of level 9, 57 of the 128 of level
10, 52 of the 81 of level 11 and 18 of the 20 of level 12. Share of a level that falls if every pattern of level 8 with
a least energy of `T` or more is excluded:

| `T` | patterns of level 8 | level 9 | level 10 | level 11 | level 12 |
|---|---|---|---|---|---|
| 0.05 | 90 % | 77 % | 55 % | 36 % | 10 % |
| 0.10 | 75 % | 50 % | 34 % | 17 % | 0 % |
| 0.14 | 61 % | 39 % | 25 % | 17 % | 0 % |
| 0.17 | 44 % | 20 % | 9 % | 1 % | 0 % |

The same from level 10 (127 patterns with a least energy; a state of level 11 or 12 has 1.6 to 1.8 recorded ancestors
there; share that falls if one of them / if all of them are excluded): `T = 0.14`, 56 % of the patterns of level 10:
37 / 33 % of level 11 and 10 / 0 % of level 12; `T = 0.05`, 92 % of the patterns: 85 / 73 % and 35 / 25 %.

So the far cells are not what the higher levels are made of. They are leaves: kept at one level for want of a better
bound and gone one or two levels later (the cell of a descendant is smaller, so its least energy is at least that of
its ancestor, and the typed bound reaches it sooner). The time goes into the descendants of the near cells, and these
descendants are in their majority far cells again: at level 10 nine tenths of the states are more than 0.05 above `E*`,
while 45 % of them come from a state of level 8 within 0.05. A reduction therefore needs a bound that excludes the far
children of near cells at the level where they appear, with 10 to 12 labelled points, at no more than the cost of the
solves of degree 6 there. A filter at a low level cannot do it, whatever its quality.

**Where the gap sits.** Three kept cells with 8 labelled points were cut down to the box of half-width 0.1 around their
best configuration in all 28 labelled pairs (the pairs with free points kept their intervals; `red/boxtest.py`). The
bound of degree 6 on these boxes is −0.027, −0.029 and +0.038 for least energies of 0.170, 0.084 and 0.142: with the
labelled geometry known to ±0.1 the bound is still 0.10 to 0.20 below. The gap is in the free points, not in the
unknown positions of the labelled ones; splitting the intervals of a cell instead of labelling more points is
therefore no way out.

### 9.3 Bounds of high degree with sampled conditions

*Why the typed bound is weak on free points.* The typed bound of the enumeration proves every triple type by a
polynomial identity; that limits it to degree 4 to 6, where the three-point part does nothing for free points (Section
1: one class of 16 points has the value of the linear-programming bound, `E* − 0.0885`, up to degree 10 of the typed
model). The untyped three-point bound with sampled conditions reaches `E* − 0.021` at degree K = 10 and `E* − 0.016`
at K = 14.

*The root-typed bound* (`red/tq.py`; statement and proof sketch at its head). Classes and intervals as in the
enumeration. For every class `a` of roots and `j = 0..K` a PSD matrix `F[a][j]` of order `K − j + 1`;
`S_a(u, v, t) = Σ_j Σ F[a][j][i, i'] T_i(u) T_i'(v) Q_j(u, v, t)` with the kernels `Q_j` of the circle; for a root `x`
of class `a`, `Σ_{y, z} S_a(x·y, x·z, y·z) ≥ 0` over all points `y, z` (the positivity of Bachoc and Vallentin, the one
that `src/tp.py` uses, with a kernel per class of the root). Two-point terms with class matrices (Lemma 8), shares
`h[p, T]` of every pair type in every triple type and a constant `c_T`. If for every triple type and all `(u, v, t)` in
its box with a PSD Gram matrix
`h[p₁, T](u) + h[p₂, T](v) + h[p₃, T](t) − 2 [S_{a₁}(u, v, t) + S_{a₂}(u, t, v) + S_{a₃}(v, t, u)] ≥ c_T`,
then `E ≥ Σ_T n_T c_T − Σ_x S_{a(x)}(1, 1, 1) − Σ_n trace C̃^(n)` on the cell. The conditions are imposed at sampled
points of the boxes (so the Gram determinant restricts them exactly) and completed by cutting planes.

*The hybrid* (`red/tq3.py`). The same with the features of the typed model in the same PSD matrices: for a root of
class `a` and the harmonic `k` the features are `[class of y = b] T_i(x·y)` for every class `b` and `i ≤ d − k` (the
features of the typed bound of degree `2d`), and `T_i(x·y)` without regard to the class for `d − k < i ≤ K − k`.

*Solver* (`red/tqb.py`). These programs have thousands of unknowns, tens of thousands of sampled rows that touch a few
hundred unknowns each, and small PSD blocks. A primal-dual interior-point method written for them (Newton matrix
assembled per triple type with dense products, predictor and corrector, the standard direction for the PSD blocks,
restart after cuts, a decision as soon as the value is clear) is 10 to 30 times faster than Clarabel on them: 9 to 16 s
against 200 to 270 s for a pattern with 5 points, 1 to 2.5 minutes against 8 to 15 for a cell with 8 labelled points
(K = 6).

*Checks.* One class of 16 points, K = 8: −0.0384 (Section 1: −0.0386 with `t ≤ 0.80`). The bookkeeping identity
`E = bound + Σ slacks + kernel sums + two-point sums` holds to `10⁻⁹` on `X*` and on a random configuration for all three
programs. A share polynomial that vanishes on the sampling nodes of its interval is a null direction of the sampled
program; without a small quadratic penalty on the shares the solver followed it and the value between the samples was
off by tens.

### 9.4 What these bounds do

Values are bound minus `E*`; "typed" is the bound of the enumeration (`src/tby.py`).

**Small patterns: a large gain.** Pattern A (`5.00011.2ce2ce`: 5 points, two of them closed) has −0.021 at typed degree
4 and 6. Root-typed: +0.113 (K = 6), +0.147 (K = 7), +0.17 (K = 8). Hybrid K = 6, d = 2: +0.231. One kernel for all
roots does not exclude it (below 0 at K = 8), two kernels (labelled, free) give +0.02: the kernel per labelled root is
what counts.

**Cells near the candidate: a slow gain.** Pattern B (`5.00001.168c60f`; typed degree 4: −0.079): −0.047, −0.034,
about −0.02 at K = 6, 8, 10. The cell of the first 8 points of a chain of `X*`: hybrid K = 8: −0.007, −0.027 and
−0.087 in three rounds, the third not converged (typed degree 6: about −0.075).

**The families of the low levels shrink little.** With the root-typed bound as the second bound (complete levels,
`red/runtq.sh`): level 4: 7 states for K = 6, 8, 10 against 9; level 5: 29, 26 and at least 23 against 36; level 6:
about 150 (K = 6) and 140 to 145 (K = 8) against 162. The patterns of these levels are mostly real (2.4, 7.5: a single
closing costs 0.002 to 0.05).

**The kept states with 8 points.** Root-typed: K = 6 excludes 2 of 7 sampled states (the others −0.027 to −0.044),
K = 8 one of 5 (the others −0.0007 to −0.014), K = 10 none of 4 (−0.0026 to −0.0076). Four cells in detail:

| cell | least energy | typed degree 6 | root-typed K = 10 | hybrid K = 6, d = 2 | hybrid K = 8, d = 2, by round |
|---|---|---|---|---|---|
| `8.00000001.a0918978cc0a078` | 0.170 | −0.065 at degree 4 (kept without a solve of degree 6); −0.027 on the box of 9.2 | −0.0026 | −0.001 | +0.029, +0.021, +0.017, +0.014, +0.012, +0.011 (2nd to 7th); after the cuts still −0.046; stopped by me after 6 hours |
| `8.00000001.281c1aa7c6899078` | 0.142 | −0.035 at degree 4, −0.007 at degree 6 | | | +0.059, +0.050, +0.045, +0.041 (2nd to 5th); the solver broke off in the 6th at +0.039 |
| `8.00000111.2448a16280cdaa74` | 0.084 | −0.065 at degree 4; −0.029 on the box of 9.2 | −0.0031 | | +0.033, +0.024, +0.020, +0.017 (2nd to 5th); broke off in the 6th at +0.015 |
| `8.00000011.44cc342a0d0ae74` | 0.025 | −0.078 at degree 4 | −0.0076 | | +0.007, −0.001 (2nd, 3rd): kept |

All bounds but the last stop within 0.03 of `E*` whatever the least energy of the cell: they see the floor of their
relaxation plus a small part of the excess. The hybrid of degree 8 is the first bound that moves these cells above
`E*`.

**The survey of the hybrid** (K = 8, d = 2; `red/tq3batch.py`; output `red/out/H8-K8d2.jsonl`). 44 kept patterns of
level 8 of the random part were drawn (24 and 20) and started at 15:13 (14 processes of one thread) and at 15:59 (10
processes of three threads). I stopped it at 20:16 with 10 verdicts, 24 solves running (14 of them for 4.3 to 5.1
hours) and 10 patterns not started, when the measurement of 9.2 had shown that none of its outcomes changes the
estimate (9.7). How to read the table: the value of a round is that of a point which satisfies every sampled
condition; after a round the constants are lowered by 1.5 times the worst violation found at 3,000 random points per
triple type ("after the cuts"), and at the end the violations at a fresh sample are subtracted once more ("after the
last check"). The survey counts a pattern as excluded if that last number is positive, which is a statement about
samples and not a proof (9.6).

| pattern | least energy | value at the end of the rounds, from the 2nd (rounds stopped at their target left out) | end |
|---|---|---|---|
| `8.00000111.18242261c1ceb870` | 0.336 | +0.186, +0.175, +0.171 | above: +0.090 after the cuts, **+0.083** after the last check |
| `8.00000111.4281286420dca962` | 0.324 | +0.097, +0.089 | the solver broke off in the 4th round at +0.085 |
| `8.00000111.6656380a0d6a678` | 0.240 | +0.115, +0.104, +0.100, +0.096 | above: +0.050, **+0.041** after the last check |
| `8.00000011.80c5ac744809c68` | 0.197 | +0.094, +0.085, +0.081, +0.078, +0.076 | above: +0.026, **+0.021** after the last check |
| `8.00000011.605c35048809c64` | 0.176 | +0.072 | broke off in the 3rd round at +0.063 |
| `8.00000011.104c4a4681808e70` | 0.167 | +0.073, +0.065 | broke off in the 4th round at +0.061 |
| `8.00000111.82a1686440cebc63` | 0.143 | +0.078, +0.068, +0.065, +0.061, +0.059, +0.058 | broke off in the 8th round at +0.057 (after the cuts of the 7th: +0.001) |
| `8.00000111.2448a1e2c0cdba7c` | 0.056 | +0.035, +0.025 | broke off in the 4th round at +0.021 |
| `8.00000011.64d8414282c1af72` | 0.050 | +0.021, +0.013, +0.010, +0.006, +0.005 | broke off in the 7th round at +0.005 |
| `8.00000001.e1d9ba7c688907c` | 0.034 | +0.015, +0.007, +0.003 | **kept**: −0.001 in the 6th round |

With the four cells above that makes 14: three excluded in the sense of the survey (least energies 0.20, 0.24 and
0.34), two kept (0.025 and 0.034), and nine without an end, all with positive values: eight because the solver broke
off (`red/tqb.py` returns "fail" when a slack or a block is no longer strictly positive or the Newton matrix cannot be
factorised; which of these it was is not recorded, and there is no recovery), one stopped by me. Where the least energy is 0.14 or more the rounds converge at `+ 0.04` to `+ 0.17`, with
one exception (`a09…`: +0.011 at 0.170); between 0.05 and 0.09 at `+ 0.005` to `+ 0.025`; below 0.035 not above `E*`.
The value after the cuts lags 0.03 to 0.1 behind the value of the round and closes slowly, which is why a solve takes
five to eight rounds of 20 to 70 minutes: 1.1 to 3.9 hours for the ten that ended (median 3.1), more for those that
did not. So the hybrid sees most cells that are 0.14 or more above `E*`, at three to four hours and more per cell, and
only if the solver is made to finish.

### 9.5 What was measured and does not reduce the time

| Idea | Measurement | Verdict |
|---|---|---|
| Cheaper solves of degree 6: the features of degree 6 only on the contact pairs, degree 4 elsewhere (a degree per triple type would then save 40 % of the equations, a factor 4 in time) | eight patterns with 10 points (`red/mixtest.py`): 27 to 44 % of the gain of degree 6 over degree 4 is left | no |
| The same with degree 4 on the pairs with a free point only | 46 to 89 % of the gain is left, for 12 % fewer equations | no |
| A lean bound of high degree: shares per group of the third point; labelled roots of degree 4 and the free root of degree 10; blocks cut to harmonics `j ≤ 6` | A: +0.044 instead of +0.115; −0.001; untyped K = 10: −0.027 instead of −0.021 | every part of the bound is needed |
| Root-typed bound as a filter at 8 points | K = 10 keeps 4 of 4, at 20 to 45 minutes a solve | no |
| The hybrid as a filter at 8 points | 9.4: it sees most cells 0.14 or more above `E*`, at three to four hours and more a solve; 9.2: these cells carry 39, 25, 17 and 0 % of the levels 9 to 12 | no: it would save about a fifth of the time and cost more than that (9.7) |
| The hybrid as a further deciding bound at every level | 9.2: at 8 and 10 points 39 and 44 % of the kept states are within 0.14 of `E*`, so the families would shrink to about 40 %; a solve with 8 labelled points costs three to four hours where the whole step from a kept state of the levels 8 to 11 to its children costs 0.1 to 1.4 process-hours, and the programs grow with the labelled points (not measured above 8) | no, by a factor of several |
| Splitting the intervals of a kept cell | 9.2: the gap is in the free points | no |
| A lemma "every point has at least five contact neighbours" | states by the degree of the first point at θ = 3/10: 3 / 4 / 5 or more neighbours: 23 / 50 / 26 % at level 8, 5 / 66 / 28 % at level 10; but four neighbours are real: `X_2` (`E* + 0.0087`) has such points for θ between 0.2312 and 0.4536, and one costs 0.008 near `X*`. At θ = 1/5 the first point has four neighbours in 41 / 31 / 21 % of the states at 8 / 9 / 10 points and the closing costs 0.01 to 0.02 (7.6), below the gap of every bound here | no lemma within reach; at best a third of the family at θ = 1/5 |
| Choosing the current point per state (any rule gives a valid chain) | 24 states of level 8, every open point as current point, children decided with degree 4 and 6 (`red/sbtest.py`): 3.46 kept children with the driver's point, 2.67 with the best point (in 13 of 24 states the driver's point is the best), 2.79 with the point that degree 4 alone would pick; the solves for all points are 10 times those for one | a factor 1.2 to 1.3 per step for nearly twice the solves per step: break-even after three levels; not pursued |
| The lemmas of Section 2 (potentials, holes, removal of points) | 2.6, 7.6: no effect on cells of this size | no |

### 9.6 What a proof would need for a bound with sampled conditions

The certificate of 9.3 is a list of PSD matrices, share polynomials and constants; what has to be proved for it is one
inequality of polynomials of degree at most K in each of three variables (plus the convex function `f` of one
variable) on a box cut by the Gram determinant, for every triple type: 93 inequalities for a cell with 8 labelled
points. Sampling does not prove them. They can be proved by subdivision with Bernstein coefficients: a certified lower
bound `m_T` of the slack of every type lowers the constant `c_T` by `max(0, −m_T)` and the bound by
`Σ_T n_T max(0, −m_T)`; the violations seen in random samples after the last round (10⁻⁴ per triple and less) say that
this costs of the order of 0.01 to 0.03, which an exclusion with a margin of 0.02 to 0.05 can pay only in part. Such a
checker does not exist (the checker of `exact/` verifies identities), nor a statement for the hybrid kernels; both
are work of days, not hours, and the margins above are too thin to promise that it ends well.

### 9.7 The new estimate

**As the route stands, the estimate of 8.4 holds: 10,000 to 15,000 process-hours for the levels 9 to 13 (up to about
25,000 if the second random part is right), about two weeks of the whole machine (up to four); after that the levels 14
to 16 (500 to 2,000, not measured) and the top of the proof (not designed at this threshold).** Two numbers are new
since 8.4 and cancel in the total: level 12 on the random part kept 20 live states (571 ± 224; the forecast had 1,300)
and cost 1.4 process-hours per kept state of level 11 (8.4 assumed 0.9).

**What the hybrid changes: nothing.** *(Rewritten at 20:25. At 16:10 this paragraph held a factor 2 to 3 for possible,
on the assumption that a state of level 8 that falls takes a proportional part of the higher levels with it. 9.2 shows
that it does not.)* Take the hybrid at its best: a filter at 8 points that excludes every cell whose least energy is
0.14 or more above `E*`. With the costs per level of 8.4 at the central family sizes (190, 1,090, 3,180 and 3,240
process-hours for the levels 9 to 12) and the shares of 9.2 (61, 39, 25 and 17 % of the states of the levels 8 to 11
fall, none of level 12) it saves 115 + 425 + 795 + 550 ≈ 1,900 of the 7,700 process-hours of the levels 9 to 12 and
nothing of level 13: about a fifth of the whole, and less if the states that fall are cheaper than the average, which
is likely since they have few children.
It costs one solve for each of the about 985 patterns of level 8 that the minimiser puts at 0.14 or more (61 % of
1,614; the minimiser takes seconds): 3,000 to 4,000 process-hours at three to four hours a solve. A filter that
excluded every cell 0.05 or more above `E*`, which the hybrid does not do, would save 3,900 of the 7,700 and a tenth
of level 13, for 1,450 solves or 4,400 to 5,800 process-hours. To break even a solve would have to take under two
hours and end every time, and even at no cost at all the gain would be that fifth. Every excluded pattern would in
addition need a certificate of a kind for which no checker exists (9.6).

**What would reduce the time** is named by 9.2: a bound that excludes the far children of the near cells where they
appear, with 10 to 12 labelled points, at about the cost of a solve of degree 6 there (a quarter of an hour). No bound
of this section is near that. The hybrid is the only one that sees such cells, it was run at 8 points only, and it is
ten times too slow there. A factor of ten in the families is not in sight either: the patterns within 0.05 of `E*`
are a tenth of the present families, and no bound here comes that close on a cell with free points.

### 9.8 Limits, and slips

*Limits.*

* The values of 9.4 are those of sampled programs after one to four rounds of cutting planes; the value falls from
  round to round (A: 0.148, 0.124, 0.120, 0.118, …, 0.113 after ten). Where a round is named, later rounds would be
  lower.
* The exclusion rates of 9.4 rest on 4 to 7 states per bound. The survey of the hybrid has 10 verdicts of 44, of which
  6 are breaks of the solver, and no pattern was solved twice. No hybrid solve was run on a state with more than 8
  labelled points: its values and its cost there are not known.
* The least energies of 9.2 are upper estimates (a local minimiser with 40 starts); where it missed the best
  configuration a pattern belongs in a lower row of the first table of descent.
* The descent of 9.2 is read off one random part with 109, 128, 81 and 20 live states at the levels 9 to 12. The random
  part thins every level, so its states come in few lineages (the 20 states of level 12 descend from few states of
  level 8), and the small entries of the first table carry errors of the order of their size. What is used is the
  trend over its rows, which is monotone but for one row, and it is the same from level 10.
* The strong-branching count is one step deep on 24 states; what a rule does to a whole tree was not run.
* The solver of `red/tqb.py` was written and tuned in an afternoon; it has no test suite beyond the checks of 9.3.

*Slips.*

* **At 16:10 I named a saving of a factor 2 to 3 as possible and asked the owner to wait for the survey of the hybrid.**
  The assumption behind it, that the higher levels descend evenly from the states of level 8, could have been tested
  in a minute from records that existed since 14:00 (the least energies and the random part). I tested it at 20:13,
  after the survey had used about 220 thread-hours of a machine that others share, and it is false (9.2). The
  measurement of where the states come from belongs before any filter is proposed.
* I started that survey, 44 solves of hours each, before one solve of the same kind had run to its end. Eight of the
  14 long solves then broke off inside the solver. A break at a restart had shown itself in the afternoon; I had added
  a floor for it and gone on.
* At 10:41 my processes held 113.8 GB (the limit is 115): three of my first tests ran while the random part reached
  its solves with 13 points. Seen at the next look; two tests ended, 105.6 GB a minute later. At 09:41 I had already
  found that the caps do not count the idle workers of a pool (10 to 12 GB).
* Between 12:40 and 13:45 and again from 14:40 the load of the machine was 50 to 69 with my processes (surveys,
  enumerations and tests at once), above the 48 that 8.4 gives as the limit of usefulness, while other users were
  logged in. Everything of mine ran at nice 19, but every solve of that time took about twice as long.
* At 12:22 I ended test processes with a command that listed them by a pattern which the same command line contained,
  and it ended my own remote shell first: the mistake of 8.7 a third time. No process of anybody else was touched.
  Since then process numbers are listed by one command and ended by another.
* My first version of the tailored solver (a plain barrier method, then a primal-dual one with a primal barrier for
  the PSD blocks) converged to wrong values; found by comparison with Clarabel on the same program before any number
  was used.
* I stopped the random part of the enumeration (`thinT30`) in its level 13 at 11:09 to free memory for this attack; its
  18 open solves are not done.

---

## 10. The top of the proof at the contact threshold 3/10 (1 December 2026)

*Same session as Sections 7 to 9, on the owner's question of 30 November, 23:40: "can we design the top of the proof at
theta = 3/10 ? do it if it yields additional completion confidence". Programs, records and the measurements as they
came: `top30/` (`top30/README.md`). Written while the enumeration runs on the same machine (`STATE.md`). [N] throughout:
floating point; least energies come from a local minimiser and are upper estimates of minima; lists of graphs come
from sampling and are lower estimates. Nothing here is a certificate. Interim: written at 00:45 before any pilot had
ended; 10.1, 10.5 (b), 10.6 and 10.8 were revised at 04:55 after the first three.*

### 10.1 Result

*State of 1 December, 04:55, after the first three pilots (10.6); the third to fifth point brought up to 08:40,
after thirteen cells and the first exact certificates.
The text of 00:45 claimed "about 190 cells" with the
torn part of the candidate's cell taken in the whole cell; that part did not hold and is replaced (10.5 (b)).*

* **The top at θ = 3/10 is designed as a list of cells, and it is small: about 215 cells with 16 labelled points**
  (10.5): about 120 for the 24 graphs other than the candidate's that the enumeration is expected to leave, 66 slabs
  and 29 torn cells for the candidate's own cell (23 until 1 December, 09:00: nine classes of torn cells were
  missing, 10.5 (b)), and the three inner certificates that exist (`exact/`). **That the 95 cells and the inner
  cell cover the candidate's cell is verified in exact arithmetic** (10.10). About half
  of the cells have a symmetry (smaller solves); the others take 14 GB and about four hours on one thread: 500 to
  700 process-hours if every cell closes at the first try, a few days of the machine,
  against the two weeks of the enumeration. Before this section the top at this threshold was "not designed, not
  measured" (8.5).
* **Two measurements carry it.** (1) The numbers of 8.5 were too pessimistic by a factor two: its cells had been solved
  without the two-point terms that every solve of the enumeration has. With them the bound on the whole contact cell
  of the candidate's graph is `E* − 0.021`, not `E* − 0.042`, and on the cells of nine other graphs it is 0.007 to
  0.016 below the least energy. So the enumeration will leave the graphs whose cells come within about 0.012 to
  0.016 of `E*`: 18 to 25 of the graphs that sampling finds, not hundreds (10.3). (2) Close to the two copies the
  bound is sharp on cells that hold neither: the softest slab next to the inner hull is excluded with the bound at
  its least energy (10.6).
* **What the first pilots say** (cells without symmetry, 10.6). *For the other graphs:* the cell where the hardest
  of them is lowest is excluded with a margin of 0.0037 (least energy 0.0067, gap 0.0030); the model had allowed
  for a gap of 0.005. One cell of 120. *For the candidate's cell:* the slab next to the inner hull closes (sharp);
  the torn cell taken in all of the wide cell does **not** (bound 0.0146 below `E*`), so the torn cells are kept
  inside the inner hull, where they are sharp, and everything outside it is covered by slabs without a cut at the
  saddle (66 in five shells). Of those, ten are measured and all ten are excluded (state of 09:30): the softest
  slab of the first, second and fourth shell (a swapped pair pushed up; the bound is sharp or nearly so, margins
  0.0033, 0.0045, 0.0107); a weak edge pushed down in the second shell (sharp, margin 0.0056); the slab of the
  pair at −0.445 pushed down, which holds parts on both sides of the saddle, in all five shells (margins 0.0026,
  0.0011, 0.0026, 0.0090, 0.0156); and the same pair pushed up in the second shell, **by 0.0002 only**. That
  slab was split at the radius 0.17, and its two halves close with margins of 0.0027 and 0.0023 (10.6): a slab
  that is too thin costs one more cell, not a new shell (10.5 (b)). The slabs have to be solved one by one; the
  whole cover of the candidate's cell is queued.
* **Exact certificates exist for the first cells of the top** (10.9): for all seven cells without symmetry that
  were excluded by 09:30 (four slabs of the cover and one cell of a neighbour graph among them) and for the two
  halves of the thinnest slab, which have a symmetry, the rational checker of `exact/` confirms `B > Ẽ`. A sample
  of 106 excluding solves of the enumeration went through the same programs: 106 accepted. The certificate is made from the solver's solution in one minute and loses
  `1·10⁻⁵` to `6·10⁻⁵`. For cells with a symmetry the certificate maker was extended to the two-point terms and
  tested; such cells now get their certificate in the run that solves them.
* **What it does to the confidence.** On 30 November I put the chance of a complete proof by this route at about one
  in two and named the top at this threshold as the largest risk, because nothing of it was designed. Now the part
  that I had called the thinnest, the cells of the neighbour graphs, has passed its hardest test with room; the
  cover of the candidate's own cell lost one of its three parts to a pilot and has a replacement of which the inner
  shell is measured and the outer shells are not. I left the figure at about one in two until the outer slabs
  were in, and wrote that I would put it at about three in five if they closed or closed after one more
  subdivision. *08:40:* they closed (every shell on the pair at −0.445, the softest slab of three shells), one
  slab of the second shell so thinly that it is being split, and the exact step, which I had listed as a risk of
  its own, works on cells of the top with 16 labelled points. **I now put it at about three in five.** What it
  still rests on: the enumeration itself (families above level 12 larger than the random part said; this is the
  largest risk and nothing here touches it), the 57 slabs and 29 torn cells not yet solved, the cells of the other
  graphs (one of about 120 measured), and the written lemmas.

### 10.2 What the top has to prove

Let `θ = 3/10`. The enumeration ends with a list `F₁₆` of graphs on 16 vertices: a minimizer can be labelled so that
its contact graph at θ is one of them (ENUM of 3.1). The cell `W(Γ)` of a graph: edges in `[θ, 19/25]`, other pairs in
`[−1, θ]`. To prove:

> (CELL₃₀) For every `Γ ∈ F₁₆`: a configuration of `W(Γ)` with `E ≤ Ẽ` can be relabelled so that its Gram matrix lies in
> `N⁺`, the near-side cell around `G*` of 3.4 (inside the hull of radius 0.12).

(IN) and (LOC) of 3.1 are unchanged; `N⁺` does not depend on the threshold. A copy of `X*` in any labelling has a
contact graph isomorphic to the candidate's graph `Γ*`, since the pairs of `X*` are at most 0.0019 or at least 0.4725.
So for `Γ ≠ Γ*` the statement is that `W(Γ)` holds no configuration with `E ≤ Ẽ` at all, and for `Γ*` it is the cover
of `W = W(Γ*)`, which holds the two copies `G*` and `G′` (3.4) and the saddle between them.

### 10.3 The graphs that the enumeration will leave

*[Corrected on 1 December after the review `REVIEW-enum.md`, note N3: `F₁₆` is by definition the set of graphs of the
states that the enumeration keeps at level 16 with every point closed, and it has to be read from them. The
sentence that follows is how it is forecast; it presupposes that the numerical bound is monotone under
sub-patterns, which soundness does not need and nothing proves.]*
`F₁₆` is exactly the set of graphs whose whole cell the bound of degree 6 does not exclude (a state with all 16 points
labelled is decided by its graph; a graph whose cell is not excluded has all its chain states kept, because their
cells contain it). A graph can be in it only if its cell holds a configuration within the gap of the bound.

*Sampling* (`samp30.py`: hard-wall walks in the sublevel sets from the known stationary points, the contact graph of
every sample, then the least energy of the cell of every graph met). Number of graphs whose cell has a least energy
within `g` of `E*`:

| `g` | 0.005 | 0.01 | 0.02 | 0.03 | 0.04 | 0.05 | 0.06 |
|---|---|---|---|---|---|---|---|
| levels up to 0.12, 96,000 samples a level (130 graphs) | 1 | 8 | 29 | 72 | 112 | 127 | 130 |
| levels up to 0.16, 480,000 samples a level (422 graphs) | 1 | 8 | 29 | 73 | 146 | 249 | 333 |

Below 0.02 five times the sampling found no further graph; above 0.03 the list is far from complete. The lowest
cells: 0 (`Γ*`, 42 edges); 0.0067, 0.0070, 0.0071 (`Γ*` without one, two and three of its 12 weak edges: the minimizer
has those pairs at the wall 0.30); 0.0087 (the graph of the second minimum `X_2`, 40 edges, minimizer in the interior);
0.0092, 0.0094, 0.0100, 0.0107, 0.0111 (three graphs), 0.0113 (three), 0.0116, 0.0117 (two), 0.0137, 0.0141, 0.0143,
0.0144, 0.0145, 0.0153, 0.0160; then 0.0190.

*The level-16 test on sampled graphs* (the whole cell at degree 6 with two-point terms of degree 12, as
`enum16solve.py` will solve it; graphs with 4 or more automorphisms, so that `tbsym.py` solves them in 2 to 18
minutes and 1.3 to 5.4 GB):

| rank in the order of least energy | automorphisms | least energy − `E*` | bound − `E*` | gap | |
|---|---|---|---|---|---|
| 0 (`Γ*`) | 24 | 0 | −0.021037 | 0.0210 | kept |
| 3 (`Γ*` without three weak edges) | 6 | 0.0071 | −0.002579 | 0.0097 | kept |
| 4 (graph of `X_2`) | 16 | 0.0087 | −0.007411 | 0.0161 | kept |
| 7 | 4 | 0.0100 | −0.003785 | 0.0138 | kept |
| 12 | 4 | 0.0113 | −0.000338 | 0.0116 | kept, barely |
| 56 | 4 | 0.0266 | +0.012416 | 0.0142 | excluded |
| 70 | 8 | 0.0292 | +0.014945 | 0.0143 | excluded |
| 87 | 8 | 0.0335 | +0.023544 | 0.0100 | excluded |
| 91 | 4 | 0.0343 | +0.026930 | 0.0074 | excluded |
| 117 | 4 | 0.0439 | +0.035936 | 0.0080 | excluded |

The gap is 0.007 to 0.016 on these cells. So the test keeps a graph whose cell is within about 0.012 of `E*` (18 of
the sampled graphs), excludes one beyond about 0.016 (25 sampled graphs lie below), and decides in between case by
case. **Forecast: `F₁₆` has 18 to 25 graphs, a few more if sampling missed some.** (At the gap 0.042 that 8.5
suggested it would have had 150 or more.) No graph between 0.012 and 0.026 was solved; of the graphs without
symmetry none was.

### 10.4 The gap of the bound on wide cells

All cells: the candidate's graph at θ = 3/10, degree 6, invariant solves of one to three minutes.

*The two-point terms matter, the degree and the multipliers do not.*

| whole cell `W` | bound − `E*` |
|---|---|
| degree 6 without two-point terms (the cells of 8.5) | −0.042013 |
| the same with the products of interval constraints: per variable; of two variables; all of these and of three | −0.040353; −0.040293; −0.039859 |
| degree 4 with two-point terms of degree 12 | −0.044323 |
| **degree 6 with two-point terms of degree 12 (the enumeration's solve)** | **−0.021042** |
| degree 6 with two-point terms of degree 24 | −0.021034 |

*The gap sits in the edges that are cheap to move.* Second threshold `s` = 0.40; classes of edges by their value in
`X*`: A 0.4725 (12 edges), B 0.5785 (12; they are the weak edges of the mirror copy, which lies in the same cell),
R₁ 0.6081 (12), R₂ 0.6569 (6). "High": in `[0.40, 0.76]`; "untyped": anywhere in `[0.30, 0.76]`.

| high | untyped | bound − `E*` |
|---|---|---|
| none | all | −0.021037 |
| A (or B) | the rest | −0.014057 |
| R₁ / R₂ | the rest | −0.019758 / −0.020836 |
| all but A (or all but B) | A (or B) | −0.012372 |
| all but R₁ / all but R₂ | R₁ / R₂ | −0.003859 / −0.003295 |
| all | none | −0.003192 |
| all, with `s` = 0.44 | none | −0.000435 |

About 0.0008 of gap for each soft edge left untyped, about 0.0001 for each stiff one. A whole class in the twilight
`[0.30, 0.40]` with the rest untyped: +0.0396 (A or B), +1.0 and +0.66 (R₁, R₂).

*Hulls around both copies, and their near sides.* `ℋ_b`: the smallest box that holds `B(G*, b)` and `B(G′, b)`, cut to
`W`; near side: every swapped pair (3.4) at least `r₁` beyond its saddle value towards `G*`.

| box | `ℋ_0.12` | `ℋ_0.15` | `ℋ_0.20` | `ℋ_0.25` | `W` |
|---|---|---|---|---|---|
| whole box (both copies and the saddle inside) | −0.000958 | −0.003213 | −0.007824 | −0.011187 | −0.021042 |
| near side, `r₁ = −0.03` (the cut of `N⁺`) | (`N⁺`: 4.1) | +0.000018 | −0.000924 | −0.002243 | **−0.007182** |
| near side, `r₁ = 0` (cut at the saddle) | | +0.000021 | −0.000421 | −0.001504 | −0.005802 |

The whole box at further radii (added at 06:27 on 1 December, to place the shells of 10.5 (b)):

| `b` | 0.12 | 0.15 | 0.16 | 0.17 | 0.18 | 0.19 | 0.20 | 0.25 | 0.30 | `W` |
|---|---|---|---|---|---|---|---|---|---|---|
| bound − `E*` on `ℋ_b` | −0.00096 | −0.00321 | −0.00431 | −0.00559 | −0.00646 | −0.00715 | −0.00782 | −0.01119 | −0.01476 | −0.02104 |

The loss grows fastest between 0.15 and 0.17 (0.0012 for every 0.01 of radius; the weak edges reach the wall 0.30
at 0.1725) and by 0.0007 for every 0.01 beyond 0.20.

So two thirds of the gap of the wide cell come from having both copies in it; on the near side the bound is exact up
to the radius 0.15 and loses 0.007 on the whole cell.

### 10.5 The cover

**(a) A graph `Γ` of `F₁₆` other than `Γ*`.** `twil.py` computes, for every edge `e` (one of each orbit of the
automorphisms), the least energy `w_e` of the part of `W(Γ)` with `e` in the twilight `[θ, s]`, `s` = 0.40. Call an
edge *soft* if `w_e < E* + 0.02`, order the soft edges by decreasing `w_e`: `e_1, …, e_m`. The cover:

* `H′(Γ)`: every soft edge in `[s, 0.76]`, the stiff edges untyped;
* `Q_i(Γ)`, `i = 1, …, m`: `e_1, …, e_{i−1}` in `[s, 0.76]`, `e_i` in `[θ, s]`, the later soft edges and the stiff edges
  untyped. (With automorphisms: the orbits of `e_1, …, e_{i−1}` high, `e_i` itself low, the rest of its orbit untyped;
  the other cells of the orbit are images.)

These `1 + m` boxes cover `W(Γ)`, and each has to be excluded. By the table of 10.4 the gap of such a box should be
about 0.003 (every edge typed) plus 0.001 to 0.002 for the stiff edges left untyped plus 0.0008 for every soft
edge still untyped, and its least energy is at least `w_{e_i}`; the softest edges come last, when few are untyped.
**The predicted margins are positive but thin.** For `Γ*` without one weak edge (the lowest graph: 11 soft edges with
`w` = 0.0193, 0.0147, 0.0119, 0.0114, 0.0102, 0.0090, 0.0077, 0.0077, 0.0069, 0.0067, 0.0067, and `H′` at 0.0079)
they come out between 0.0002 and 0.006, below 0.0015 for six of the twelve cells. A model with three numbers
read off the candidate's graph cannot carry margins of 0.001: this part stands or falls with the pilots. For the
24 sampled graphs below 0.016:

| | graphs | soft orbits per graph | cells |
|---|---|---|---|
| without symmetry | 11 | 2 to 11 (median 5) | 71 |
| with 2 to 16 automorphisms | 13 | 1 to 5 (median 3) | 49 |
| in all | 24 | | **120** |

For 7 of the 24 graphs the cell with every edge above `s` is far above `E*` (0.030 to 0.059): their minimizers
have edges at the wall θ, and the low part of `W(Γ)` is in the cells `Q_i` of those edges. If a `Q_i` is not excluded,
the next refinement is to type the stiff edges of that one cell as well (it takes 0.001 to 0.002 off its gap and
costs one more box for every stiff edge that is typed, the edges with `w` just above 0.02 first), or to split the
twilight of its soft edges once more. A cell that needs this turns into two to five cells.

**(b) The candidate's cell `W`.** It holds `G*`, `G′` and the saddle. *Revised on 1 December, 04:40, after the first
pilots (10.6): the torn cell taken in all of `W` is not excluded, and a slab without any cut at the saddle is sharp.
What was written at 00:45 is kept below the revision.*

`W = ℋ_0.12 ∪ (slabs of the shells outside it)`, and `ℋ_0.12` = near side of `G*` ∪ near side of `G′` ∪ torn part, with
the cut `r₁ = −0.03` (torn: one swapped pair at least 0.03 on the side of `G*` and another at least 0.03 on the side
of `G′`).

1. *Near side of `G*` inside `ℋ_0.12`:* this is `N⁺`, covered by the inner certificates (IN), which exist exactly
   (`exact/`). *Near side of `G′`:* its image under σ.
2. *Torn part inside `ℋ_0.12`: 29 cells* `T(p, q)` = (the swapped pair `p` at least 0.03 beyond its saddle value
   towards `G*`, the swapped pair `q` at least 0.03 towards `G′`); `ℋ_0.12` lies inside `W` for every threshold up
   to 0.3525, so these cells do not depend on θ. **Corrected on 1 December, 09:00: 3.4 and this section until then
   had 23 cells, and nine classes of cells were missing.** An automorphism that fixes `G*` maps `T(p, q)` to
   `T(gp, gq)`; one that exchanges `G*` and `G′` exchanges the two sides and maps it to `T(gq, gp)`. The count "24 · 23
   cells, 23 up to automorphisms" took the action on the ordered pairs to be free and took `T(p₀, q)`, `q ≠ p₀`, for
   one fixed `p₀` as the list. It is not free: a reflection `g` maps `T(p, gp)` to itself. Computed
   (`onion.py`, `torn_reps`): **29 orbits**, 17 of 24 cells and 12 of 12 cells. With `P⁺` the 12 swapped pairs
   that are higher in `G*` than at the saddle and `P⁻` the other 12: 11 orbits have both pairs in the same class,
   9 have `p ∈ P⁺, q ∈ P⁻`, 9 have `p ∈ P⁻, q ∈ P⁺`. The old list (`p₀ ∈ P⁺`) hit the first two kinds (three orbits
   twice) and none of the last nine, in which two swapped pairs stand *below* their saddle value. Their least
   energies are 0.0033 to 0.0045, like those of the others (0.0032 to 0.0046), so they are no harder; they were
   simply not in the cover. The 12 cells with an orbit of 12 are mapped to themselves by a reflection and are
   solved by the reduced program. Inside `ℋ_0.12` the bound was exact on the one torn cell that was solved (first
   addendum, without two-point terms); with the present bound none is solved yet (two are queued first, 10.6).
3. *Outside `ℋ_0.12`: slabs of shells, without a cut at the saddle* (`onion.py table shells=0.12,0.15,0.20,0.25,0.30`).
   A slab: one pair between its interval of the inner hull and its interval of the outer one, on one side; every
   other pair anywhere in the outer hull. One pair for each of the 9 orbits of the 24 automorphisms, both
   directions. With the shells 0.12, 0.15, 0.20, 0.25, 0.30, `W`:

   | shell | slabs (with a configuration) | least energies − `E*`: smallest, median, largest | of them without symmetry |
   |---|---|---|---|
   | `ℋ_0.12` → `ℋ_0.15` | 16 (15) | 0.0033, 0.0080, 0.0423 | 4 |
   | `ℋ_0.15` → `ℋ_0.20` | 15 (15) | 0.0047, 0.0108, 0.0728 | 4 |
   | `ℋ_0.20` → `ℋ_0.25` | 12 (12) | 0.0069, 0.0179, 0.0653 | 2 |
   | `ℋ_0.25` → `ℋ_0.30` | 12 (12) | 0.0116, 0.0356, 0.0915 | 2 |
   | `ℋ_0.30` → `W` | 11 (11) | 0.0299, 0.0527, 0.1164 | 1 |

   66 slabs. The softest slab of each of the first four shells is a swapped pair pushed beyond its value in `G*`
   (0.0033, 0.0047, 0.0069, 0.0116); its minimizer lies on the side of `G*` with all swapped pairs. The next are the
   pair at −0.445 pushed down (0.0039, 0.0058, 0.0093, 0.0171, and 0.0299 beyond 0.30; a pair that has the same value
   in both copies, so the slab holds parts on both sides of the saddle) and a weak edge pushed below 0.3525 (0.0042,
   0.0056). **Beyond the radius 0.30 every slab is at least 0.030 above `E*`**, more than the whole wide cell loses
   (0.021): that is why the last shell is taken to be all the rest of `W`. (This is an expectation, not a
   consequence: a part of a cell can lose more than the cell. The softest slab of the last shell is queued. With
   thinner shells further out the least energies are 0.047 beyond 0.35, 0.089 beyond 0.45, 0.16 beyond 0.60.) A slab of a pair with the same value in
   both copies, or of a pair that a symmetry of `G*` fixes, is mapped to itself by an automorphism: 53 of the 66
   slabs can be solved with `tbsym.py` (the first one took 12.4 GB, not much less than the 13.9 GB of a cell without
   symmetry); the 13 slabs of the two orbits of 24 pairs (the swapped pairs and the weak edges) have no symmetry.

   *Measured:* the softest slab of the first shell is excluded with the bound at its least energy (+0.003340 against
   0.003338; the hull around it, which holds both copies, loses 0.0032); the next softest, the pair at −0.445 pushed
   down, which holds parts on both sides of the saddle, is excluded with +0.002614 against 0.003931 (it loses
   0.0013), in the second shell with +0.001096 against 0.005785 (it loses 0.0047: thin), in the third with
   +0.002585 against 0.009260 (it loses 0.0067) and in the fourth with +0.008999 against 0.017109 (it loses
   0.0081). The softest slab of the fourth shell, a swapped pair pushed up like the softest of the first, is
   excluded with +0.010661 against 0.011610: it loses 0.0009 where the hull around it loses 0.0148. So the two
   kinds differ: a slab of a swapped pair pushed beyond its value in `G*` holds one side of the saddle only and
   is nearly sharp at every radius measured; a slab of a pair with the same value in both copies holds both sides
   and loses 41 to 60 per cent of what its hull loses. *Not measured yet (07:40):* the last shell (running), the
   softest slab of the second and third shell, a weak-edge slab (the third kind: its pair has different values in
   the two copies, 0.4725 and 0.5785, but the slab is not on the far side of either), and every slab that is not
   among the softest of its shell. **If a slab is not excluded, or too thinly: that slab alone is split.** Let
   the shell lie between `ℋ_a` and `ℋ_b` and take a radius `c` between. In place of `S` = (the pair `p` beyond its
   interval of `ℋ_a` on one side, everything in `ℋ_b`) take the two cells `S_in` = (`p` between its intervals of
   `ℋ_a` and `ℋ_c`, everything in `ℋ_c`) and `S_out` = (`p` beyond its interval of `ℋ_c`, everything in `ℋ_b`): the
   slabs of `p` in the shells `a → c` and `c → b`. Whatever the choice for each pair and side (the same along an
   orbit), the chosen cells cover `ℋ_b ∖ ℋ_a`: a point with some pair `q` beyond its interval of `ℋ_c` lies in
   `S_out(q)` and in `S(q)`; a point with no such pair lies in `ℋ_c` and has a pair `p` beyond its interval of
   `ℋ_a`, so it lies in `S_in(p)` and in `S(p)`. (The intervals of the hulls are nested.) So a split costs one more
   cell for each slab that is split, not a new shell of 12 to 16 slabs, and a slab of a thick shell that is
   excluded stays. For the thin slab of the second shell, `c` = 0.17: `S_in` has the same least energy 0.0058 in
   a hull that loses 0.0056 in place of 0.0078, `S_out` has the least energy 0.0070 in the same hull as `S`
   (`top30/logs/onion-th30-shells17.txt`); either should have about twice the margin of `S` (not measured). The other refinement, a
   slab cut along the swapped pairs (its part on the near side of `G*`, 10.4, and one cell for every swapped pair
   that stands on the other side: up to 25 cells for one slab), is the last resort.

*The cover of 00:45, replaced.* It took the near sides and the torn part in all of `W`: 45 slabs cut to the near side
of `G*` in the shells 0.12 → 0.20 → 0.25 → `W` (least energies of the softest 0.0033, 0.0069, 0.0116; predicted margins
0.0024, 0.0047, 0.0044 from the gap of the near side of the outer box, 10.4) and the 23 torn cells taken in all of `W`.
The torn cell in all of `W` is not excluded (bound −0.0146 at a least energy of 0.0032: it restricts two pairs and
leaves all 24 soft edges wide). With the torn cells kept inside `ℋ_0.12`, the torn part outside it would need one cell
for every slab and every pair of swapped pairs, thousands; the slabs without a cut need no torn cells outside
`ℋ_0.12` at all. The slabs cut to the near side remain what a slab is cut into if it fails (two of them are pilots, 10.6).

**Count.** 120 + 66 + 29 = 215 cells (209 before the correction of the torn cells) and the three inner
certificates, if every cell closes at the first try and
`F₁₆` is the sampled list. Of them 53 slabs and the cells of the 13 graphs with a symmetry are solved with `tbsym.py`
(1.3 to 12.4 GB; a slab with a symmetry takes 41 to 58 minutes on one to three threads); the others, about 107, have 51,000 equations and take
13.9 GB and 3.6 to 4.1 hours on one thread next to the full enumeration (measured on the first three pilots; less on
a machine with free cores). That is 500 to 700 process-hours. A realistic allowance for cells that need a second refinement, for
outer slabs that need thinner shells and for graphs that sampling missed is a factor two: **200 to 400 solves, 600
to 1,300 process-hours.** (The sketch for θ = 2/5 in 3.4 had "about 200 solves (100 to 1,000)" for a list `F₁₆` of four
graphs; the slabs in large hulls and the caterpillar for the other graphs were not in it.)

### 10.6 Pilots (cells without symmetry)

Started on 1 December from 00:21 on next to the enumeration, one thread each, by a queue (`top30/queue.sh`) that
looks at the memory first. **Three had ended at 04:30:**

| cell (`top30/cfg/`) | kind | least energy − `E*` | bound − `E*` (with the correction for the residual) | |
|---|---|---|---|---|
| `onion-th3_10-k1-p0_1-hi` | (b) 3: the softest slab between `ℋ_0.12` and `ℋ_0.15`, no cut at the saddle | 0.003338 | +0.003340 (+0.003329) | **excluded; the bound is sharp** |
| `g001-q_2_5_10_8_u` | (a): `Γ*` without one weak edge (the lowest graph), the cell `Q_i` that holds the minimizer of `W(Γ)`; two soft edges and all stiff edges untyped | 0.006650 | +0.003669 (+0.003618) | **excluded**; gap 0.0030, margin 0.0037 |
| `onion-th3_10-torn4-q5_11-r0.03` | the lowest torn cell, taken in all of `W` | 0.003212 | −0.014613 (−0.014648) | **not excluded**; gap 0.0178 |
| `onion-th3_10-b12_15-p0_8-lo` (ended 05:30; solved with `tbsym.py`) | (b) 3: the slab of the pair at −0.445 pushed down, first shell: parts on both sides of the saddle | 0.003931 | +0.002614 | **excluded**; gap 0.0013, margin 0.0026 |
| `onion-th3_10-b25_30-p0_8-lo` (ended 06:08; `tbsym.py`) | (b) 3: the same pair in the fourth shell (0.25 → 0.30) | 0.017109 | +0.008999 | **excluded**; gap 0.0081, margin 0.0090 |
| `onion-th3_10-b15_20-p0_8-lo` (ended 06:19; `tbsym.py`) | (b) 3: the same pair in the second shell (0.15 → 0.20) | 0.005785 | +0.001096 | **excluded, thinly**; gap 0.0047, margin 0.0011 |
| `onion-th3_10-b20_25-p0_8-lo` (ended 07:04; `tbsym.py`) | (b) 3: the same pair in the third shell (0.20 → 0.25) | 0.009260 | +0.002585 | **excluded**; gap 0.0067, margin 0.0026 |
| `onion-th3_10-b25_30-p0_1-hi` (ended 07:32; no symmetry) | (b) 3: the softest slab of the fourth shell, a swapped pair pushed up | 0.011610 | +0.010661 (+0.010624) | **excluded; nearly sharp**: gap 0.0009, margin 0.0107 |
| `onion-th3_10-b30_W-p0_8-lo` (ended 07:53; `tbsym.py`, 49 minutes) | (b) 3: the softest slab of the last shell (0.30 → `W`), the pair at −0.445 pushed down | 0.029946 | +0.015649 | **excluded**; gap 0.0143, margin 0.0156 |
| `onion-th3_10-b15_20-p0_1-hi` (ended 08:28; no symmetry) | (b) 3: the softest slab of the second shell, a swapped pair pushed up | 0.004732 | +0.004589 (+0.004545) | **excluded; nearly sharp**: gap 0.0001, margin 0.0045 |
| `onion-th3_10-b15_20-p0_8-hi` (ended 08:37; `tbsym.py`, 44 minutes) | (b) 3: second shell, the pair at −0.445 pushed **up** | 0.0071 | +0.000207 | **excluded, by 0.0002 only**; gap 0.0069 |
| `onion-th3_10-b15_20-p0_4-lo` (ended 09:20; no symmetry, 1 h 42 on four threads) | (b) 3: second shell, a weak edge pushed below its interval of the hull: the third kind of slab | 0.005642 | +0.005602 (+0.005588) | **excluded; nearly sharp**: gap 0.00004, margin 0.0056 |
| `onion-th3_10-b15_17-p0_8-hi` (ended 09:20; reduced program with certificate, 41 minutes) | (b) 3: the inner half (0.15 → 0.17) of the thinnest slab | 0.0071 | +0.002701 | **excluded**; margin 0.0027 (the unsplit slab: 0.0002) |
| `onion-th3_10-b17_20-p0_8-hi` (ended 09:24; the same, 45 minutes) | (b) 3: its outer half (0.17 → 0.20) | 0.0085 | +0.002324 | **excluded**; margin 0.0023 |
| `onion-th3_10-b15_20-p0_5-hi` (ended 09:55; reduced program with certificate, 31 minutes) | (b) 3: second shell, the pair at −0.775 (−0.882 in the mirror copy) pushed up | 0.0077 | +0.007181 | **excluded**; gap 0.0005, margin 0.0072; certified 0.007171 |
| `g001-q_2_5_10_5_u` (ended 10:08; no symmetry, 1 h 39 on four threads) | (a): the lowest neighbour graph, a middle `Q_i` (four soft edges untyped): the cell for which the model of 10.5 (a) gave the thinnest margin, about zero | 0.0077 | +0.004363 (+0.004327) | **excluded**; gap 0.0034, margin 0.0043; certified 0.004326 |
| `onion-th3_10-b12_20-p0_1-hi-near-0.03` (ended 08:26; no symmetry, 4 hours on one thread) | not a cell of the cover: the softest slab of a shell 0.12 → 0.20, cut to the near side of `G*` | 0.003338 | +0.003346 (+0.003317) | excluded; sharp |
| `onion-th3_10-b25_W-p0_1-hi-near-0.03` (ended 08:18; no symmetry, 4 hours on one thread) | not a cell of the cover: a slab from 0.25 to all of `W`, cut to the near side of `G*` | 0.011610 | +0.011138 (+0.011084) | excluded; gap 0.0005 |
| `g004-q_2_5_1_0_u` (ended 13:09; reduced program with certificate, 31 minutes, 5.9 GB; solver status "NumericalError") | (a): the graph of rank 4 (16 automorphisms; one soft orbit, a perfect matching of 8 edges at 0.454 in the minimizer), its `Q` cell: the edge 0–1 in `[3/10, 2/5]`, the other 39 edges untyped | 0.0094 (`W_e` of `twil.py`) | −0.001399; certified −0.001483 (`check16.py`: NOT PROVED) | **not excluded**; gap 0.0108. Split at 13:24 (first cut, `HANDOVER.md` Section 5) along the soft edge 10–15 at 2/5: of the seven untyped soft edges the only one that the cell's symmetry fixes, so both halves keep a symmetry |
| `g004-q_2_5_1_0_u-c10_15a` (ended 13:38; 9 minutes, 3.2 GB) | the lower half: the soft edges 0–1 and 10–15 both in `[3/10, 2/5]`; four automorphisms | — | +0.005639 certified | **excluded** |
| `g004-q_2_5_1_0_u-c10_15b` (ended 17:27; 32 minutes, 5.9 GB; "NumericalError") | the upper half: 0–1 low, 10–15 in `[2/5, 19/25]`, 38 edges untyped; two automorphisms | ≥ 0.0094 | −0.000440; certified −0.000518 (NOT PROVED) | **not excluded**; the cut gained 0.0010. Second and third cut at 17:50, together: the six untyped soft edges are swapped in pairs by the symmetry, so one cut would leave both halves without one. The pair 2–6, 3–7 (the soft edges next to 0–1) was cut at 2/5. Three of the four pieces are needed, since (high, low) is the image of (low, high): both high and both low (two automorphisms each), and (low, high) (none). Cover verified by `covercheck.py` |
| `g004-q_2_5_1_0_u-c10_15b-c2_6b-c3_7b` (ended 18:37; 35 minutes, 5.9 GB) | the decisive piece: 0–1 low; 10–15, 2–6 and 3–7 in `[2/5, 19/25]`; 36 edges untyped | ≥ 0.0094 | +0.003701; certified +0.003671 | **excluded**: the third cut closes the cell. Each soft edge put into `[2/5, 19/25]` raised the bound by about 0.001 to 0.002 |
| `g004-q_2_5_1_0_u-c10_15b-c2_6a-c3_7a` (ended 18:43; 33 minutes) | 0–1, 2–6 and 3–7 low, 10–15 high | — | +0.007484; certified +0.007441 | **excluded** |

The first three: 51,000 equations, 13.3 to 13.9 GB, 3.6 to 4.1 hours on one thread next to 46 solves of the
enumeration; the solver ended as "Solved" at `10⁻⁸` on all three. The fourth has an automorphism of order two:
26,058 equations after the reduction, 12.4 GB, 58 minutes on one thread, status "AlmostSolved" (residuals `4·10⁻¹⁰`
and `9·10⁻⁹`). The fifth is of the same kind: 12.3 GB, 41 minutes on three threads, status "NumericalError" with
residuals `9·10⁻¹⁰` and `1·10⁻⁸` and the same value from both sides. The seventh (third shell): 45 minutes on two
threads. The eighth has no symmetry: 51,000 equations, 13.4 GB, 2 hours 9 minutes on three threads next to the
enumeration in its phase of degree 4, "Solved" at `10⁻⁸`. The two cells cut to the near side ran on one thread for four hours
each (13.3 GB); the slab of the last shell took 49 minutes on two threads, the two slabs of the second shell that
ended after 08:00 took 2 hours 9 minutes (no symmetry, three threads) and 44 minutes (symmetry, three threads).

What they say. (1) A cell without symmetry of the kind (a) closes where the hardest graph is lowest, with a gap of
0.0030, smaller than the 0.005 that the model of 10.5 gave. (2) A slab is far sharper than the hull around it. (3) A
cell that restricts two pairs and leaves the rest of `W` wide is as weak as `W` itself; the count of 10.5 (a), 0.0008
of gap for every soft edge left untyped, would have said so (24 untyped: 0.019). That removed the torn cells in all
of `W` from the cover; 10.5 (b) is revised accordingly. (4) A slab that holds parts on both sides of the saddle is
excluded in the first shell, but not sharply: it loses 0.0013 where the hull around it loses 0.0032. Whether that
share stays the same further out is what the slabs of the same pair in the other shells measure. (5) In the
fourth shell the slab of that pair loses 0.0081 and is still excluded with a margin of 0.0090, because its least
energy is 0.0171: the loss grows outwards, but more slowly than the least energy.
(6) **The second shell is the thin place:** there the same slab loses 0.0047 and its least energy is only 0.0058,
margin 0.0011. On this pair the slab loses 41, 60 and 55 per cent of what the hull around it loses (10.4) in the
shells one, two and four. The softest slab of the second shell (a swapped pair pushed up, least energy 0.0047) is
not measured yet; if it lost as much, it would not be excluded. It was started at 06:19.
(7) **The softest slab of a shell is the easy one.** In the fourth shell it loses 0.0009 where the slab of the pair
at −0.445 loses 0.0081: a swapped pair pushed beyond its value in `G*` leaves one side of the saddle in the slab,
and there the bound is nearly sharp, as in the first shell. So the softest slab of the second shell should close
as well (expected: bound near +0.004; it is due about 08:30), and what decides a shell is its softest slab of the
other kinds: the pair at −0.445 (measured in four shells: 0.0026, 0.0011, 0.0026, 0.0090) and the weak edge
(started at 07:37 in the second shell). (8) In the third shell the two-sided slab has the same margin as in the
first: the thin margin is a matter of the second shell alone, where the hull loses fastest (10.4).
(9) The softest slab of the second shell closes as expected (it loses 0.0001), and the softest slab of the last
shell closes with a margin of 0.0156 although it reaches to the walls of `W`: the rest of `W` beyond the radius 0.30
can be one shell, as far as its softest slab shows. (10) **The thinnest cell so far is the pair at −0.445 pushed
up in the second shell: excluded by 0.0002.** It loses 0.0069, nearly nine tenths of what the hull around it loses
(0.0078), where the same pair pushed down loses six tenths. So the two-sided slabs do not all lose the same share,
and the slabs that are not the softest of their shell have to be solved one by one; nothing can be read off the
softest. A margin of 0.0002 is four to twenty times what an exact certificate loses (10.9), but too thin to leave:
this slab is split at the radius 0.17 as described in 10.5 (b), and its two halves were started at 08:39. (11) Where
a comparison is possible the bound printed by the solver lies a few `10⁻⁶` above the least energy found (first row,
tenth row); the corrected value in brackets and the certified values of 10.9 lie below it, as they must.
(12) **The third kind of slab is sharp too:** a weak edge pushed below its interval of the hull, in the thin second
shell, loses 0.00004. So of the three kinds of soft slabs, the two that leave one side of the saddle in the slab
(a swapped pair pushed up, a weak edge pushed down) are sharp at every radius measured, and the thin cells are the
slabs of pairs with the same value in both copies. (13) **Splitting works as reckoned:** the two halves of the
thinnest slab close with margins of 0.0027 and 0.0023 where the whole slab had 0.0002 (10.5 (b) expected "about
twice the margin" of a slab with 0.0011; here it is more than ten times). Both halves have exact certificates
(10.9), and the cover with the two halves in place of the slab passes the exact cover check (10.10).
(14) **The cells of the neighbour graphs close with more room than the model said.** The second such cell, chosen
because the model of 10.5 (a) gave it a margin of about zero (least energy 0.0077, four soft edges untyped: predicted
gap 0.0077), has a gap of 0.0034 and a margin of 0.0043, like the first (0.0030 and 0.0037). The model's "0.0008
for every soft edge left untyped" was read off the candidate's graph, whose cell holds two copies of `X*`; on a
graph without symmetry the cost per untyped soft edge is smaller. Two cells of 119; 20 more are in the queue.

**Running or queued at 08:40** (results: `python top30/summ.py` on the server; the cells marked *sym* are solved
by the reduced program and, from 08:39 on, get their exact certificate in the same run, 10.9):

| cell | started by | kind | least energy − `E*` | what it decides |
|---|---|---|---|---|
| `onion-th3_10-b15_20-p0_4-lo` | window, 07:37, four threads | (b) 3: a weak edge pushed below its interval of the hull, second shell | 0.005642 | **the third kind of slab in the thin shell** |
| `onion-th3_10-b15_17-p0_8-hi`, `onion-th3_10-b17_20-p0_8-hi` (*sym*) | two chains in the window (`top30/wchain.sh`), 08:39, three threads | (b) 3: the two halves of the thinnest slab, split at the radius 0.17 | 0.0071, 0.0085 | **whether a split rescues a thin slab** (expected margins about 0.002) |
| `onion-th3_10-b15_20-p0_5-hi` (*sym*), `g019-whole` (*sym*) | the same chains, if their first cells end before 09:25 | the next slab of the second shell; the whole cell of the sampled graph of rank 19 | 0.0077; 0.0141 | cells of the cover; where the level-16 test stops keeping a graph |
| `g001-q_2_5_10_5_u` | queue, 08:29, four threads | (a): a middle `Q_i` of the lowest graph; by the model of 10.5 (a) the cell with the thinnest margin | 0.0077 | the model of (a) where it is thinnest |
| `g001-q_2_5_10_0_u` | queue, 08:37, four threads | (a): its widest `Q_i` (nine soft edges untyped) | 0.0147 | the gap per untyped soft edge on a graph without symmetry |
| `onion-th3_10-b12_15-p0_4-lo` | queue | (b) 3: the weak-edge slab of the first shell | 0.004151 | |
| `g001-hs_2_5_10_u` | queue | (a): `H′` of the lowest graph | 0.0079 | |
| `g010-q_2_5_7_6_u` | queue | (a): a graph with 42 edges whose minimizer has four edges at the wall | 0.0111 | |
| `onion-th3_10-b20_25-p0_1-hi` | queue, last | (b) 3: the softest slab of the third shell | 0.006912 | (expected to close: point 7) |

Not started, their configuration files exist: the other slabs of the second shell with a symmetry (`…-p2_3-lo`,
`-p0_2-hi`, `-p0_2-lo`, `-p2_3-hi`, `-p0_10-lo`, `-p0_3-hi`, `-p0_13-lo`, `-p0_10-hi`), the two halves of the slab of
the pair at −0.445 pushed down (`onion-th3_10-b15_17-p0_8-lo`, `-b17_20-`), and the whole cells `g025-whole`,
`g016-whole`.

The queue (`top30/queue.sh`, restarted at 08:37; four threads a cell) starts a cell only when fewer than three
cells of the top run, whoever started them, because it reckons with what level 10 may hold in its phase of degree 6.
Until that phase begins (about 10:00) more memory is free: the cells marked "window" or "chain" were started by
`top30/window.sh`, which ends them if the account reaches 104 GiB; `top30/wchain.sh` feeds that window with cells
that take 40 to 60 minutes, one at a time.

Three cells of the top run at a time (42 GB). Level 10 of the enumeration, which started at 05:13, has therefore
a cap of 62 GB (27 solves of degree 6 at a time in place of 43; `MEM[10]` in `enum/campaign-T30/levels.conf`); this
is undone (`MEM[10]=100`, `touch RECONF`) when the pilots have ended. What it costs the enumeration is about a
fifth of its speed while its solves of degree 6 and the pilots run together; the cells are needed anyway (a pilot
that closes is a cell of the cover). *The window:* in its first four hours level 10 solves at degree 4 and holds
about 22 GB; the two cells of the fourth shell were started in that window at 05:23 and 05:27 with three threads
each, under a guard that ends them if the account reaches 104 GiB (`top30/window.sh`).

### 10.7 What follows for the run

* *The threshold stays 3/10.* The top at this threshold is of the size of the sketch for 2/5, and the enumeration at
  2/5 is out of reach (Section 7).
* *From 14 labelled points on every candidate gets its solve of degree 6* (`--tau-lo …,14:none` in
  `enum/campaign-T30/levels.conf`, changed on 1 December before any such level): a graph kept at level 16 without
  that solve would cost its whole cover at the top.
* *The solutions of the excluding solves are kept* by the enumeration already; the pilots keep theirs in `top30/sol`.
* *The top is run after the enumeration* (it needs `F₁₆`), except the candidate's cell, whose 95 cells do not depend
  on it and can be run whenever memory is free.
* *What the enumeration costs is unchanged* (8.4, 9.7).

### 10.8 Limits, and slips

*Limits.*

* The forecast of `F₁₆` rests on sampling (complete below 0.02 as far as five times the sampling shows) and on ten
  solves of whole cells, all of graphs with symmetry; the cut-off between 0.012 and 0.026 was not probed.
* The margins of 10.5 are predictions from invariant cells. Whether a cell without symmetry of each kind is as
  sharp is what the pilots measure; three earlier solves of that kind were sharp, all inside `ℋ_0.12`.
* The cover (a) was worked out for the second threshold 0.40 and the limit 0.02 for "soft" only; neither was tuned.
* Least energies are minima found by a local method from 6 to 9 starts; a lower configuration in a cell would make
  that cell harder than stated.
* Status of the solver: most invariant solves here end as "NumericalError" or "AlmostSolved" at an accuracy of
  about `10⁻⁵` (as in 4.1); the values are good to the digits that the conclusions use. (Until 1 December, 07:54,
  no exact certificate of a top cell existed; since then there are four of cells of the cover, 10.9.)
* Nothing of this is the list `F₁₆`: that comes from the enumeration.

*Slips.*

* **The list of torn cells was incomplete from 28 November until 1 December, 09:00** (3.4, and 10.5 (b) as first
  written): 23 cells where 29 are needed. The count "23 up to automorphisms" assumed a free action of the 24
  automorphisms on the ordered pairs of swapped pairs; the automorphisms that exchange the two copies exchange the
  two sides of a torn cell as well. Nine classes of cells, with least energies 0.0033 to 0.0045, were covered by
  nothing. I found it when I listed the cells for the queue and the orbit count did not come out; a proof written
  from the old list would have had a hole. `top30/covercheck.py` (10.10) now tests the cover exactly, and reports
  144 uncovered boxes for the old list.
* 8.5 and my answer of 30 November to the owner gave the gap of the whole cell as 0.042 at this threshold and built
  the warning "not designed, more graphs" on it. The cells had been solved without two-point terms; I did not check
  that against the solve that the enumeration makes. Found on 1 December, 00:05, by solving the same cell as
  `enum16solve.py` does.
* Between 00:10 and 00:20 a helper of mine (`twil.py`) ran without the limit of one thread for the linear algebra
  and occupied every core; with a batch of invariant solves the load was 90 to 110 and the enumeration ran about a
  quarter slower for ten minutes. All helpers of `top30/` set the limit now.
* At 00:09 my test solves and the enumeration together held 97.7 GiB (the supervisor ends the enumeration at 114):
  invariant solves of graphs with few automorphisms need 3.5 to 5.4 GB, not the 1.3 GB that I had assumed, and two
  solves of degree 8 were growing. I ended those two and stopped the batch from starting more. Pilots are started
  by a queue that looks at the memory first and ends its own last pilot at 110 GiB.
* At 00:40 and again at 00:46 the account stood at 106 and 109 GiB, 8 and 5 below the point where the supervisor
  ends the enumeration: first a third pilot started by hand, then a solve of 6 GB started next to three pilots.
  Both were ended by me within minutes; nothing was lost but their time. With three pilots running nothing else
  of size is started.
* At 04:36 the queue started a pilot while level 9 still ran. I had given the queue the limits meant for level 10
  (whose cap I had lowered to 56 GB) half an hour before level 9, which holds 64 GB, ended; and the queue's test
  looked at the memory in use, which had dipped by a few GiB at that moment. At 04:38 the account stood at 109 GiB,
  5 below the point where the supervisor ends the enumeration. I ended the pilot two minutes after its start; the
  enumeration was not touched. The queue no longer looks at the memory in use for this: it reckons with what the
  running level may hold at its peak (read from the command line of its master) and starts nothing between two
  levels (`top30/queue.sh`). Four times in one night my own jobs came within 5 to 8 GiB of ending the enumeration;
  each time the cause was a judgement by eye of a quantity that moves.

### 10.9 Exact certificates of cells of the top (1 December, from 07:54)

*What was open.* The programs of `exact/` (first addendum; `exact/README.md`) had made certificates for one cell with
9 labelled points and for the three inner cells, which are invariant under the group of order 12 and have no
two-point terms. No cell with 16 labelled points and no symmetry had been tried, and none with two-point terms under
a symmetry; the repair of `exact/refine.py` would need about 60 GB at 51,000 equations. 10.8 listed "an exact
certificate for a top cell has still to be made".

*Cells without symmetry.* `runcell.py` keeps the solver's solution of every cell that it excludes (`top30/sol`).
`top30/runcert.sh NAME` runs `exact/mkcert.py … --sol … --refine 0` on it (no new solve and no repair: the PSD blocks
are factored and everything is rounded to multiples of `2⁻⁶⁰`) and then the checker `exact/check16.py` with the
target `Ẽ = 92911655303/10⁹`. For all six cells without symmetry that had been excluded by 08:30 the checker ends
with "`B > target: PROVED`":

| cell | bound of the solver − `E*` | certified: `B − Ẽ ≥` | lost |
|---|---|---|---|
| `onion-th3_10-k1-p0_1-hi` (the softest slab of the first shell) | +0.003340370 | 0.003328552 | `1.2·10⁻⁵` |
| `onion-th3_10-b15_20-p0_1-hi` (the softest slab of the second shell) | +0.004588650 | 0.004543448 | `4.5·10⁻⁵` |
| `onion-th3_10-b25_30-p0_1-hi` (the softest slab of the fourth shell) | +0.010660523 | 0.010622845 | `3.8·10⁻⁵` |
| `g001-q_2_5_10_8_u` (a cell of the lowest neighbour graph, 10.5 (a)) | +0.003668598 | 0.003615762 | `5.3·10⁻⁵` |
| `onion-th3_10-b15_20-p0_4-lo` (the weak-edge slab of the second shell; 09:30) | +0.005602238 | 0.005587663 | `1.5·10⁻⁵` |
| `onion-th3_10-b15_17-p0_8-hi` (inner half of the thinnest slab; **with a symmetry**, 09:20) | +0.002700688 | 0.002637516 | `6.3·10⁻⁵` |
| `onion-th3_10-b17_20-p0_8-hi` (its outer half; **with a symmetry**, 09:24) | +0.002323861 | 0.002277470 | `4.6·10⁻⁵` |
| `onion-th3_10-b12_20-p0_1-hi-near-0.03` (not a cell of the cover) | +0.003345602 | 0.003315854 | `3.0·10⁻⁵` |
| `onion-th3_10-b25_W-p0_1-hi-near-0.03` (not a cell of the cover) | +0.011137603 | 0.011081928 | `5.6·10⁻⁵` |

Each certificate has 708,608 integers and 5.4 to 5.6 MB (gzip). Creation: 51 to 62 seconds and 0.7 GB (the
floating-point model of the cell and nothing else). Check: 2.1 to 2.2 seconds and 90 MB (gmpy2). The largest
residual of the solver's solutions was `0.9·10⁻⁸` to `3.9·10⁻⁸`; what a certificate loses is what the solver's own
corrected value loses (the values in brackets of 10.6). **For a cell without symmetry the exact step costs one
minute and needs a margin of `10⁻⁴`.**

*Cells with a symmetry.* `exact/symcert.py` did not know the two-point terms. `top30/symcert2.py` is that program
with the blocks `Z_n` added: they are kept whole in the reduced program, as `tbsym.py` does, and in the expansion
they are transported by the permutation of the classes and averaged over the group like every block with a
stabilizer; `exact/` is unchanged. Test on the hull `ℋ_0.16` (group of order 24, 10.4): certificate side of the
solver −0.004310, certified `Ẽ − B ≤ 0.004339787`, lost `3·10⁻⁵`; 1.3 GB and two minutes, as with `tbsym.py`. A wrong
expansion would show as a large loss, since the checker tests every identity. From 08:39 on `top30/runsym.sh` calls
this program, so a cell with a symmetry gets its certificate in the run that solves it. The six slabs with a
symmetry that were solved before that have none and have to be solved again for one (45 minutes each). The
first two such cells, the halves of the thinnest slab (group of order two, 26,058 of 51,000 equations), are in
the table above: reduction 13 minutes, solve 28 and 32 minutes on three threads, the certificate 1.3 seconds;
the largest resident size is 10.9 GB during the reduction and 6.0 to 6.4 GB during the solve.

*The enumeration's own solves* (09:00, `top30/certsample.py`). The enumeration counts a pattern as excluded when
the solver's corrected bound exceeds `E*` by more than `10⁻⁴`, and keeps the solution (`sol/`, 9,477 excluding solves
at this threshold so far, with 6 to 13 labelled points). A random sample of 106 of them, four from each group of
(degree 4 or 6) × (labelled points) × (solver ended normally or early), went through the same two programs:
**106 of 106 accepted by the checker.** The certified margin is `2.5·10⁻⁶` to `3.8·10⁻⁵` below the corrected bound
(the smallest certified margins in the sample: 0.00028 and 0.00049); creation 1 to 29 seconds and 0.1 to 0.5 GB,
growing with the number of labelled points. So the rule of the enumeration leaves room for the exact step on
every solve of the sample. Not tested: the levels 14 to 16 (no solve of the enumeration exists there yet; the
cells of the top above are of that size), and the 3,735 older excluding solves whose solution was not kept.

*What this is and what it is not.* What the checker verified is the inequality of Theorem 1 of `exact/STATEMENT.md`
for these cells: every configuration of the cell has energy at least `B`, and `B > Ẽ`. The limits of
`exact/README.md` stand: the proof of Theorem 1 and the checker were written by one session and read by nobody
else, nothing is formalized, and that these are the right cells rests on 10.5. The certificates lie on the server
only (`top30/cert/`, with the checker's reports).

### 10.10 The cover of the candidate's cell, checked exactly (1 December, 09:10)

`top30/covercheck.py` (standard library only; two seconds) reads the configuration files of the cells, whose
intervals are fractions with denominator 10,000, and verifies in exact arithmetic that `W` is contained in the
union of the images, under the 24 automorphisms of the graph, of the inner cell `N⁺` and of the cells of a list.
What it checks, from the files alone (its head has the full statement):

1. the last of a chain of nested boxes is `W` (every pair `[3/10, 19/25]` or `[−1, 3/10]`); the graph of the edges
   has 42 edges and 24 automorphisms, found by backtracking; every box of the chain is mapped to itself by them;
2. *layers:* for consecutive boxes `Q ⊂ Q′` of the chain, every pair `p` and each side on which `Q′` reaches beyond
   `Q`: the box "`p` between the end of `Q` and the end of `Q′`, everything else in `Q′`" lies in an image of a cell
   of the list (858 such boxes for the chain 0.12, 0.15, 0.20, 0.25, 0.30, `W`);
3. *the core:* the images of `N⁺` are two boxes `N⁺`, `N⁻`; each cuts 24 pairs of the first box of the chain from one
   side; no pair can be beyond both cuts at once; and for all 552 ordered pairs `p ≠ q` of them the box "`p` beyond
   the cut of `N⁺`, `q` beyond the cut of `N⁻`" lies in an image of a cell of the list.

The boxes of the chain are only a hint: any nested boxes for which the checks pass prove the same.

| list | result |
|---|---|
| the 66 slabs and the torn cells with first pair `P⁺[0]` (the list before 09:00) | **not verified**: 144 boxes of 3 without a cell |
| the 66 slabs and the 29 torn cells | **verified**; all 95 cells are needed |
| the same with the slab `onion-th3_10-b15_20-p0_8-hi` replaced by its halves at 0.17 (chain with 0.17) | **verified** (96 cells): the argument of 10.5 (b) for splitting one slab |
| the same with one half left out | not verified: 12 boxes of 2 without a cell |

So, with a certificate `E > Ẽ` for each of the 95 cells and the inner certificate on `N⁺`, (CELL₃₀) holds for `Γ*`: a
configuration of `W` with `E ≤ Ẽ` lies in an image of `N⁺`. The files tested are the files that the checker of the
certificates compares each certificate with (`check16.py --cfg`).

*The other graphs* (09:40; second form of the program, `--graph`). For a graph that is not the candidate's the
whole cell has to be excluded, by the cells of 10.5 (a). The ends of the intervals of all images of the cells cut
each pair into pieces; the check is that every product of pieces lies in an image of a cell (2 to 1,024
products for these graphs). The configuration files of all cells of the 24 sampled graphs were written
(`top30/try/acells.txt`: 119 cells, 26 of them with a symmetry; the lowest graph with its ten softest edges, as
in the pilots, the others with the soft edges of 10.5 (a)): **the cover is verified for each of the 24 graphs**, and
every cell is needed.

Not covered by these checks: that the list `F₁₆` is right (it comes from the enumeration), that the cells are
excluded (the certificates), and the program itself, which nobody else has read (it is 300 lines).

    cd top30; python3 covercheck.py --near ../cfg/near-r-30-d120-b120-D6-c0030.json \
        --boxes cfg/onion-th3_10-hull{0.12,0.15,0.20,0.25,0.30,W}.json \
        --cells $(awk '{print "cfg/" $1 ".json"}' try/slabnames.txt | grep onion) cfg/onion-th3_10-torn0-p*.json

### 10.11 The rigidity lemma for (LOC), written (1 December, 09:10)

3.1 left one written statement open: a bound for the distance of a configuration from `X*` by the distance of
their Gram matrices ("rigidity lemma, to be written; constant 0.433 to first order"). Here it is, with a larger
constant, no restriction on the size, and a complete proof.

**Lemma 13 (rigidity) [P].** Let `P` be the 16 × 3 matrix whose rows are the points of `X*`, and `Y` the matrix of any
16 unit vectors, with inner products `t_ij`. Then there is an orthogonal 3 × 3 matrix `Q` with

    Σ_i |Q y_i − x*_i|²  ≤  κ² Σ_{i<j} (t_ij − t*_ij)²,      κ² = 3 / (16 (√2 − 1)),   κ = 0.67281.

*Proof.* (a) *A general inequality.* Let `U, V` be real `n × r` matrices such that `VᵀU` is symmetric and positive
semidefinite, and `Δ = U − V`. Put `A = ΔᵀV`, `B = ΔᵀΔ`, `C = VᵀV`; `A = UᵀV − C` is symmetric and `A + C = UᵀV ⪰ 0`.
Expanding `UUᵀ − VVᵀ = VΔᵀ + ΔVᵀ + ΔΔᵀ` and using the cyclicity of the trace,

    |UUᵀ − VVᵀ|_F² = 2 tr A² + 4 tr AB + tr B² + 2 tr BC
                   = tr (B + √2 A)² + tr B((4 − 2√2) A + 2C).

The first term is the trace of the square of a symmetric matrix, so it is nonnegative. In the second, `A ⪰ −C` gives
`(4 − 2√2) A + 2C ⪰ (2√2 − 2) C ⪰ 2(√2 − 1) λ`, with `λ` the smallest eigenvalue of `C`; and `tr BM ≥ μ tr B` for `B ⪰ 0`
and a symmetric `M ⪰ μ`. Hence `|UUᵀ − VVᵀ|_F² ≥ 2(√2 − 1) λ |U − V|_F²`. (This is the inequality of Tu, Boczar,
Simchowitz, Soltanolkotabi and Recht, 2016, Lemma 5.4; the proof is theirs.)
(b) *Alignment.* For any `Y` let `PᵀY = W₁ Σ W₂ᵀ` be a singular value decomposition and `Q₀ = W₂ W₁ᵀ`. Then
`Pᵀ(YQ₀) = W₁ Σ W₁ᵀ` is symmetric and positive semidefinite, and `YQ₀` has the same Gram matrix as `Y`.
(c) *The constant.* `PᵀP = Σ_i x*_i x*_iᵀ` commutes with the rotations of the group T, which fix `X*` as a set; T acts
irreducibly on `ℝ³`, so `PᵀP` is a multiple of the identity, and its trace is 16: `PᵀP = 16/3`, `λ = 16/3`.
(d) (a) with `U = YQ₀`, `V = P`: `|YQ₀ − P|_F² ≤ |YYᵀ − PPᵀ|_F² / (2(√2 − 1) · 16/3)`. The two Gram matrices have ones on
the diagonal, so `|YYᵀ − PPᵀ|_F² = 2 Σ_{i<j} (t_ij − t*_ij)²`. With `Q = Q₀ᵀ` acting on the rows this is the claim. ∎

*Remarks.* `Q` may be a reflection: a Gram matrix determines a configuration up to the orthogonal group only, and
the theorem is a statement up to congruence. The left side is the squared Euclidean distance in `ℝ⁴⁸`; every
single point is then within the same bound, and angles and tangent coordinates differ from chords by a factor
`1 + O(d²)`. To first order the best constant is 0.433 (Section 1); 0.673 is what this proof gives without any
smallness. Numerical test (`top30/try/rigid.py` on the server): `PᵀP` equals 16/3 to `10⁻¹²`; on 200,000 random
configurations at distances from `10⁻⁶` to 2 the ratio of the two sides is at most 0.73; for small perturbations
`dist/|G − G*|₂` reaches 0.4327.

*What it gives with the certificates that exist.* The exact inner certificate on `N⁺` (`exact/README.md`) is
`E − (3/1000) Σ (t − τ)² ≥ B` with `Ẽ − B ≤ 4.5522·10⁻¹⁰`. A configuration of `N⁺` with `E ≤ Ẽ` therefore has
`Σ (t − τ)² ≤ 1.5174·10⁻⁷`, that is `|G − τ|₂ ≤ 3.90·10⁻⁴`, and by the lemma it is within `2.63·10⁻⁴` of `X*` after an
orthogonal map (plus κ times the distance of `τ` from `G*`, below), against the 1/250 = `4·10⁻³` of Lemma 6: **a
factor 15 to spare, from the first inner certificate alone.** The two further inner certificates (boxes 0.12 and
0.06) are then not needed for the chain of 3.1; they exist and can stay as a second line.

*What is still to be linked* (both are the owner's, [V]): (1) the norm in which Lemma 6 measures "within 1/250"; the
lemma gives the Euclidean distance in `ℝ⁴⁸`, the distance of every single point and, by the Cauchy–Schwarz
inequality, the sum of the 16 distances (at most `1.05·10⁻³`), so any of the usual norms is met, but the statement
has to be read against the owner's. **I could not read it:** the playbook
(`refdocs/Thomson-Strategies/strategy/lessons-and-pitfalls.md`, Section 4) cites "local uniqueness and minimality
within distance 1/250, with Hessian ≥ 0.32 modulo rotations" as proved in `~/Desktop/N16/README.md`, a folder that is
neither on this machine nor on the server; the pinned copy of the master project on the server
(`~/Lean4CAP-data/sources/thomson/cases/N16/local-minimum.tex`) has the existence of `X*` and its strict local
minimality (Krawczyk on the two parameters, interval `LDLᵀ` of the 29 × 29 Hessian minor, 768 and 1024 bits), but
no radius of uniqueness. The corresponding statement for 11 points is "`X*` is the only stationary configuration
with `Σ |x_i − c_i|² ≤ d₀²`" (`refdocs/project-notes/n11-lean-feasibility.md`), which is the norm of Lemma 13. For the
final assembly the owner's file for 16 points is needed; a radius of `3·10⁻⁴` would now be enough. (2) `τ`, the centre written into the certificate (the Gram matrix of the
floating-point `X*`, rounded to `2⁻⁴⁰`), against the Gram matrix of the true stationary configuration of the
owner's Krawczyk enclosure: a difference of `10⁻⁶` in every entry would still leave a factor 14.

### 10.12 Independent reviews (1 December; fresh agents of this session that had not seen its conclusions)

**The logic of the enumeration** (`REVIEW-enum.md`, 09:55; 500,000 tokens of work, scripts and a data snapshot in
`review-enum/`). Question: if every exclusion is true, does (ENUM) follow from what the program does? **Verdict: no
hole found.** What the reviewer did beyond reading: with code of their own, all 80,765 chain steps from the 6,446
kept states of the levels 1 to 9 end in a kept state, in a pattern that contains a recorded exclusion (a witness
found and checked for each of 68,759), or in a closing that the rule of the first point forbids; none is
unaccounted for. The driver's counts at the start of the levels 8, 9 and 10 (extensions, covered by a stored
pattern, candidates) are reproduced exactly. Canonical keys and the sub-pattern test agree with brute force. Every
state of `X*` up to level 9 is kept; no sampled configuration lies in an excluded cell below the recorded bound.
The unmodified driver with combinatorial stand-in rules on 6 and 7 points returns exactly the set of non-excluded
graphs. Answers: the chain is complete (disconnected graphs and running out of neighbours included); `make_cfg`
is the right cell; the sub-pattern test is exactly cell inclusion; `--tau-lo`, `--tau-hi`, `--mincap`, `--postcap`
never discard a state; the relabelling and mirror arguments are valid.

Findings, none of which has had an effect, and what was done:

| | finding | done on 1 December |
|---|---|---|
| M1 | the solver's programs are not pinned: every solve from level 10 on imports them from the disk as they are at that moment | hashes of all 43 files of `src/` recorded (`enum/campaign-T30/src.sha256`; none had changed since before the run); `src/` and its files made read-only; `run/enum16-side/srccheck.sh` compares and writes `ALARM-SRC` |
| M2 | finished levels are trusted because their files exist; settings and counts are not re-verified | the reviewer's closure check (`review-enum/t1_closure.py`) is to be run after every level; `COMMON` of `levels.conf` is not to be edited |
| L1 | a solver status with "PrimalInfeasible" excludes without a bound | no such record at 3/10 among 37,229; left as it is (the program is pinned); the certificates below would catch one |
| L2 | 18 % of the exclusions rest on solves that ended early (2,436 of 13,417; 47 with a margin below `10⁻³`); an exclusion of a low level that failed its certificate later would re-open everything dropped through it | **all excluding solves with a kept solution are being certified now** (`top30/certall.py`, one process, since 09:56: 10,335 solves, certificates in `cert/`); the 3,735 older ones without a kept solution have to be solved again first |
| L3 | the supervisor's check after a level alarms only if no state of `X*` is kept | the reviewer's `t2_chains.py` (every state of `X*`, independent code) goes into the check after every level |
| L4, N3 | two sentences (3.3 on Lemma 11; 10.3 on `F₁₆`) | corrected in place |

Not covered by this review: whether the exclusions are true (the certificates), the levels 10 to 16 beyond the
start of level 10, the top.

**The exact checker and its theorem** (`exact/REVIEW.md`, 10:20; scripts in `exact/review/`). **Verdict: no soundness
error; no gap in the proof of Theorem 1.** What the reviewer did: a second exact implementation written from
`STATEMENT.md` alone gives the same bound and the same five partial sums, as rational numbers, on all 17
certificates at hand and on 215 random ones; the identity of the proof holds at random configurations on 13 real
and 320 random certificates; tiny certificates of their own for 3 to 6 points reach the exact minimum to `10⁻¹⁷`;
2,377 damaged certificates: none certified more than a reference configuration allows; a search in each cell found
no configuration below its certified bound. Findings and what was done:

| | finding | done |
|---|---|---|
| 1 (major) | a certificate may state polynomials added to the potential (the penalty of the inner cells); its bound is then one for the sum, not for `E`, and neither `--cfg` nor the exit status showed it. No existing certificate is affected | `check16.py` has a new option `--plain` that refuses any added polynomial (in the certificate or in the cell file); every pipeline for exclusions passes it (`runcert.sh`, `runsym.sh`, `certall.py`, `resolve.py`). The reviewer's hostile certificate is refused |
| 2, 3 (minor) | some malformed files crash instead of being refused; lenient reading of numbers | left as they are (no wrong bound results); known |
| 4 (minor) | the report does not identify the cell file | the report now holds `cfg_sha256`; `top30/topstatus.py` counts a cell as certified only if it matches the file that the cover check reads |

Observations: the floating-point bounds of the solver are not lower bounds (in two of six cells they lie a few
`10⁻⁶` above the energy of a configuration of the cell; the exact bounds lie below in all six); the test cell
`ext8-002` seems to be empty. The checker is now 15 lines longer than the version that was reviewed (the option
`--plain` and the checksum).

**The cover check, the splitting argument, the torn cells and Lemma 13** (`REVIEW-cover.md`, 10:30; scripts in
`review-cover/`). **Verdict: no hole in the cover; `covercheck.py` is sound in both forms; the slab argument, the
split of a slab, the 29 orbits, the 29 files and the final inference are correct; Lemma 13 is correct**, statement,
every line of the proof and the numbers. What backs it: a decision procedure of the reviewer's own, by subdivision,
that uses neither the nested boxes nor the layer and core argument, confirms that `W` is covered by `N⁺` and the 95
cells and each of the 24 graphs by its list; 4.8 million sampled points of `W` and 4.8 million across the graphs,
none uncovered; 371 trials with changed copies of the files: never "verified" when not covered (101 times "not
verified" although covered: the program is conservative). Findings: one wrong figure in 10.10 (corrected); nothing
tied the files of the cover check to the certified cells (now the checksum above, and the first slab was
certified again under its name in the cover); the program changed while it was being reviewed (the extension to
subdivided cells, below), so the reviewer's test of changed files was run again on the final version (10:57,
`review-cover/out/mutate-final-version.txt`: 120 trials, 39 verified and covered, 74 not verified and not covered,
7 not verified although covered, none verified when not covered).

*After the reviews* `covercheck.py` was extended once more: a box that no single cell contains is tested against
the union of the cells by taking away one overlapping cell at a time, so that a cell can be replaced by any
subdivision of it (tested: one torn cell and one slab cut in two along another pair: verified; a half left out: not
verified; the old list of torn cells: not verified, 144 boxes). The reviewer read this part and found it sound.
