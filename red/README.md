# N16/red: an attack on the computing time of the enumeration (30 November 2026)

*Same session as the enumeration (Sections 7 and 8 of `../STRATEGY.md`). The owner asked for a mathematical attack that
reduces the computing time a lot, and for a new estimate afterwards. Account with the conclusions: Section 9 of
`../STRATEGY.md`. This file says what is in the folder and records the measurements as they came.*

**Everything here is floating point, and the new bounds use SAMPLED conditions.** A value of `tq*.py` is the value of a
program in which the conditions of every triple type hold at sampled points only, corrected by the violations found in
random samples. That is weaker evidence than a solve of the enumeration (`src/tby.py`), whose identities hold exactly up
to rounding. Nothing here is a certificate. Server twin: `worldstream:~/Extrapolation/N16/red`. The production records
(`../rec/enum16`) are read and never written.

## Programs

| File | What it does |
|---|---|
| `tq.py` | the three-point bound of HIGH degree (K = 6 to 12) on a cell of the enumeration with sampled conditions: the kernels of the untyped bound (`src/tp.py`), one kernel per class of the root ("root-typed"), two-point terms with class matrices (Lemma 8), shares and a constant per triple type. Head of the file: statement and proof sketch. `check_identity` verifies the bookkeeping on a configuration |
| `tq2.py` | the same with a degree per root group and with share classes (`share="grp"`); used to test leaner variants |
| `tq3.py` | the HYBRID: the features of the typed bound of the enumeration (per class of the endpoint, degree `d` = 2 or 3) and the features without classes of high degree `K` in one PSD matrix per root and harmonic |
| `tqb.py` | a primal-dual interior-point solver made for these programs (dense Newton matrix assembled per triple type, predictor and corrector, HKM direction for the PSD blocks), cutting planes with restart, early decisions (excluded / kept) |
| `tqtest.py`, `tqbtest.py`, `tq2test.py`, `tq3test.py` | single solves (Clarabel; barrier; lean variants; hybrid). `star:<k>` builds a cell from the candidate and checks the bookkeeping identity |
| `tqbatch.py`, `tq3batch.py` | the bound of `tq.py` / of `tq3.py` on many patterns (a states file of a run) |
| `enum16solve.py`, `enum16run.py`, `runtq.sh` | copies of the driver of the enumeration in which a degree `100 + K` means the bound of `tq.py` with the solver of `tqb.py`; `runtq.sh NAME THREADS MAXLEVEL ...` starts a run (work folder `enum/NAME`, records `rec/NAME`, own solves `rec/solves-tq.jsonl`) |
| `lineage.py` | what a filter at one level does to the levels above, read off the thinned run `thinT30` |
| `proxylin.py` | the same without verdicts: what a filter would do if it excluded every cell whose least energy is `T` or more above `E*`; descendants per pattern by the least energy of its cell. **Run this before proposing a filter** |
| `rootdeg.py` | kept states by the number of contact neighbours of the first point |
| `orcsum.py` | kept states by the least energy found in their cells (`src/enum16orc.py`), next to the verdicts of a bound |
| `mixtest.py` | the typed bound of `src/` with the features of some pairs cut to degree 4 (what would a degree per triple type lose?) |
| `boxtest.py`, `boxtq.py` | a kept cell with its labelled geometry confined to a box around its best configuration: typed bound of `src/`, bound of `tq.py` |
| `sbtest.py` | strong branching: kept children of a state for every choice of its current point |
| `listpat.py`, `pick12.py` | lists of patterns with the bounds on record |
| `go.sh`, `gob.sh`, `gob3.sh`, `gok.sh`, `gok2.sh`, `gok3.sh`, `gom.sh` | launchers (detached, nice 19) for the tests above; `stage/`: copies under test |

## Measurements (θ = 3/10; values are bound minus `E*`)

**Validation.** One class of 16 points, K = 8, two-point degree 16, `t ≤ 0.76`: −0.0384 (the untyped bound of Section 1:
−0.0386 at `t ≤ 0.80`). The identity `E = bound + slacks + kernel sums + two-point sums` holds to `10⁻⁹` on `X*` and on a
random configuration for `tq.py`, `tq2.py`, `tq3.py`.

**Small patterns.** Pattern A = `5.00011.2ce2ce` (5 points, two closed; degree 4 and 6 of the enumeration: −0.021):
one kernel for all roots, K = 8: below 0; two kernels (labelled, free), K = 8: about +0.02 and falling; a kernel per
class: +0.113 (K = 6), +0.147 (K = 7), +0.17 (K = 8); hybrid K = 6, d = 2: +0.231. Pattern B = `5.00001.168c60f`
(degree 4: −0.079; a pattern near the candidate): −0.047 (K = 6), −0.034 (K = 8), about −0.02 (K = 10).

**Families with the root-typed bound as second bound** (`runtq.sh`, complete levels): level 4: 7 states for K = 6, 8, 10
(enumeration: 9); level 5: 29, 26, at least 23 (36); level 6: about 150 (K = 6), 140 to 145 (K = 8) (162).

**States that the enumeration keeps at 8 points** (sample of the complete level and of `thinT30`): root-typed K = 6
excludes 2 of 7 (the others −0.027 to −0.044); K = 8 excludes 1 of 5 (the others −0.0007 to −0.014); K = 10 excludes
none of 4 (−0.0026 to −0.0076).

**Least energy in the kept cells** (`src/enum16orc.py`, 40 starts; the four cells below were repeated with 720 starts:
the same values to ten digits). Level 8 (112 patterns of `thinT30`): median 0.164; within 0.03 of `E*`: 5 %; within
0.05: 10 %; within 0.10: 25 %; within 0.17: 56 %. Level 10 (128 patterns): median 0.142; 2 %, 9 %, 29 %, 63 %.

**Four kept cells with 8 points** (least energy; typed degree 6 on a box of half-width 0.1 around the best
configuration in the labelled pairs; root-typed K = 10 on the cell; hybrid d = 2 on the cell):

| cell | least energy | degree 6, labelled geometry confined | root-typed K = 10 | hybrid K = 6 | hybrid K = 8, value at the end of the rounds from the 2nd |
|---|---|---|---|---|---|
| `8.00000001.a0918978cc0a078` | 0.170 | −0.027 | −0.0026 | −0.001 | +0.029, +0.021, +0.017, +0.014, +0.012, +0.011; after the cuts −0.046; stopped by me after 6 hours |
| `8.00000001.281c1aa7c6899078` | 0.142 | +0.038 | | | +0.059, +0.050, +0.045, +0.041; solver broke off in the 6th round at +0.039 |
| `8.00000111.2448a16280cdaa74` | 0.084 | −0.029 | −0.0031 | | +0.033, +0.024, +0.020, +0.017; broke off in the 6th round at +0.015 |
| `8.00000011.44cc342a0d0ae74` | 0.025 | | −0.0076 | | +0.007, −0.001: kept |

The cell of the first 8 points of a chain of `X*` (`8.00000025.4649d1e2a4988f7c`), hybrid K = 8, three rounds without
early decisions: −0.007, −0.027, −0.087 (the third at the step limit).

**Variants that lose the gain.** Shares per group of the third point instead of per triple type: A at K = 6: +0.044
instead of +0.115. Labelled roots of degree 4 with the free root of degree 10: −0.001. Blocks of the untyped bound cut
to harmonics `j ≤ 6` / `j ≤ 4` (K = 10): −0.027 / −0.061 instead of −0.021. The typed bound of degree 6 with the features
of degree 4 on all pairs that are not contacts keeps 27 to 44 % of what degree 6 gains over degree 4 (eight patterns
with 10 points); with the features of degree 4 on the pairs with a free point only, 46 to 89 %.

**First point of the chain.** Kept states by the degree of the first point at θ = 3/10: 3 / 4 / 5 and more neighbours:
23 / 50 / 26 % at level 8, 5 / 66 / 28 % at level 10, 1 / 72 / 27 % at level 11. At θ = 1/5: 1 / 41 / 57 % at level 8,
0 / 21 / 80 % at level 10. A lemma "at least five contact neighbours" is false as a statement about low energies at
θ = 3/10: the second minimum `X_2` (`E* + 0.0087`) has points with four neighbours for θ between 0.2312 and 0.4536.

**Cost of a solve** (one thread, the machine busy): root-typed, cell with 8 labelled points: 1 to 2.5 minutes (K = 6),
9 to 27 (K = 8), 20 to 45 (K = 10); hybrid K = 8, d = 2 (8,526 unknowns, 2.3 GB): 20 to 70 minutes per round, five to
eight rounds: 1.1 to 3.9 hours for the ten solves of the survey that ended (median 3.1), and 14 others were stopped
after 4.3 to 5.1 hours. Three threads per solve were not faster than one on the busy machine. Clarabel on the same
programs is 10 to 30 times slower than `tqb.py`.

**Choice of the current point** (`sbtest.py`, 24 states of level 8, every open point as current point; children decided
by cover, degree 4 and degree 6): kept children per state 3.46 with the driver's point, 2.67 with the best point, 3.25
with the point that has the fewest children not covered by stored patterns, 2.79 with the point that degree 4 would
pick. Solves for the driver's point: 141 of degree 4 and 123 of degree 6; for all points: 1,398 and 942.

**Hybrid survey** (`tq3batch.py`, K = 8, d = 2, on 44 patterns of level 8 of `thinT30`; output `out/H8-K8d2.jsonl`,
logs `logs/h8s-K8.log`, `logs/h8s-K8b.log`): started 15:13 (14 processes of one thread, 24 patterns) and 15:59 (10
processes of three threads, 20 patterns); **stopped by me at 20:16 with 10 verdicts**, 24 solves running and 10
patterns not started. In the output `hist` holds per round `[how it ended, value, value after the cuts, steps]`; `b`
is the value after the cuts of the last round and `safe` that value minus the violations at a fresh sample (−9: no
such value, the run ended by "low" or "fail").

| pattern | least energy | value at the end of the rounds, from the 2nd | end |
|---|---|---|---|
| `8.00000111.18242261c1ceb870` | 0.336 | +0.186, +0.175, +0.171 | above: `b` +0.090, `safe` +0.083 |
| `8.00000111.4281286420dca962` | 0.324 | +0.097, +0.089 | fail in the 4th round at +0.085 |
| `8.00000111.6656380a0d6a678` | 0.240 | +0.115, +0.104, +0.100, +0.096 | above: +0.050, `safe` +0.041 |
| `8.00000011.80c5ac744809c68` | 0.197 | +0.094, +0.085, +0.081, +0.078, +0.076 | above: +0.026, `safe` +0.021 |
| `8.00000011.605c35048809c64` | 0.176 | +0.072 | fail in the 3rd round at +0.063 |
| `8.00000011.104c4a4681808e70` | 0.167 | +0.073, +0.065 | fail in the 4th round at +0.061 |
| `8.00000111.82a1686440cebc63` | 0.143 | +0.078, +0.068, +0.065, +0.061, +0.059, +0.058 | fail in the 8th round at +0.057 (after the cuts of the 7th: +0.001) |
| `8.00000111.2448a1e2c0cdba7c` | 0.056 | +0.035, +0.025 | fail in the 4th round at +0.021 |
| `8.00000011.64d8414282c1af72` | 0.050 | +0.021, +0.013, +0.010, +0.006, +0.005 | fail in the 7th round at +0.005 |
| `8.00000001.e1d9ba7c688907c` | 0.034 | +0.015, +0.007, +0.003 | low: −0.001 in the 6th round (kept) |

With the four single cells: 14 cells, 3 excluded in the sense of the sampled program (least energies 0.20 to 0.34),
2 kept (0.025, 0.034), 9 without an end and positive (8 by "fail" of `tqb.py`, 1 stopped). "fail" is returned by
`pd_solve` when a slack or a block is no longer strictly positive or the Newton matrix cannot be factorised; `run`
then ends the solve. A repair would treat such a round like one that ended at the step limit (take the last strictly
feasible point, check, cut, restart with the floor); not done, because the survey no longer matters:

**Where the states of the higher levels come from** (`proxylin.py`; `thinT30`, 112 patterns of level 8 with their least
energies, 109 / 128 / 81 / 20 live kept states at the levels 9 to 12). Live kept descendants per pattern of level 8, by
the least energy of its cell: below 0.05 (11 patterns): 2.27 / 5.18 / 4.73 / 1.64; 0.05 to 0.10 (17): 1.71 / 1.65 /
0.88 / 0.12; 0.10 to 0.14 (16): 0.75 / 0.69 / 0 / 0; 0.14 to 0.17 (19): 1.11 / 1.11 / 0.68 / 0; 0.17 to 0.25 (33):
0.67 / 0.24 / 0 / 0; 0.25 and more (16): 0.12 / 0.19 / 0.06 / 0. Share of the levels 9 / 10 / 11 / 12 that falls if
every pattern of level 8 with a least energy of `T` or more is excluded: `T` = 0.05 (90 % of the patterns): 77 / 55 /
36 / 10 %; 0.10 (75 %): 50 / 34 / 17 / 0 %; 0.14 (61 %): 39 / 25 / 17 / 0 %; 0.17 (44 %): 20 / 9 / 1 / 0 %. From level
10 (`out/orc-L10.jsonl`; 1.6 to 1.8 recorded ancestors per state; one of them / all of them excluded): `T` = 0.14
(56 %): 37 / 33 % of level 11, 10 / 0 % of level 12; `T` = 0.05 (92 %): 85 / 73 % and 35 / 25 %. **So a filter at 8
points saves a fifth of the time at best (about 1,900 of the 7,700 process-hours of the levels 9 to 12, nothing of
level 13) and its about 985 solves cost 3,000 to 4,000: the hybrid does not shorten the enumeration.** Of the 10
patterns with a verdict the three excluded ones have no live descendant at all; the two with least energies of 0.056
and 0.050 have 4 / 4 / 2 / 0 and 3 / 8 / 7 / 2.
