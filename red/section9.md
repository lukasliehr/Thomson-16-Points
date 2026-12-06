<!-- Copy of Section 9 of ../STRATEGY.md as it stood on 30 November 2026, 20:25. The text in STRATEGY.md is the one that counts. -->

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
