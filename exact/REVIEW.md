# Review of `N16/exact`: `STATEMENT.md`, `check16.py`, `README.md`

*1 December 2026. Written by an independent reviewing session (a second Claude session, not a person). No existing
file was changed; everything of mine is under `exact/review/` (scripts `rv_*.py`, outputs in `review/out/`). All
runs were on this machine, Python 3.13.5, standard library only, pure Python (no gmpy2), at most 4 processes.*

## Verdict

* **Soundness error: no.** I found no certificate — existing, damaged, or built on purpose — for which `check16.py`
  prints a bound that is false for the cell and the inequality that the certificate states, and no gap in the proof of
  Theorem 1.
* **Findings: 0 critical, 1 major, 3 minor.** Three further observations are not errors of the reviewed files.
* The major finding is about what gets *accepted*, not about Theorem 1: `--cfg` fixes class sizes and intervals but
  **not the added polynomials** (`extra`), and the exit status ignores them. A certificate built for the purpose gets
  `B > target: PROVED` and exit status 0 from the documented command line for a cell that contains a configuration
  below the target. Shown on the top30 cell `onion-th3_10-k1-p0_1-hi` ("certified" 109.71; the cell contains a
  configuration with energy 92.914992) and on the inner cell `box-star-d060-D6-c0150` (`B > Ẽ: PROVED`, although the
  cell contains the best known configuration). `check_all.sh` and `top30/runcert.sh` look at the exit status only.
  The ten existing certificates are not affected (seven print "no added polynomials", three print the intended `c`).

## Findings

### 1. (major) `--cfg` does not bind the added polynomials; exit status and "PROVED" do not depend on them

* **Where.** `check16.py`, `compare_cfg`, lines 745–762: the `pair_extra` of the configuration file and the `extra` of
  the certificate are compared as floating-point numbers and only the largest difference is returned; line 818 prints
  it. `penalty_form` (729–742) is used for printing only (810–816). The exit status (824, 837–843) is `B > target`,
  nothing else. `STATEMENT.md` 5.4 and the docstring say that the difference "is printed"; they do not say that
  acceptance is independent of it.
* **What is wrong.** With the class sizes and intervals of the configuration file, a certificate may state any
  `extra`. What is proved is `Σ (f + extra) ≥ B`, a true statement — but with a positive `extra` it says nothing about
  `E`, and `B` can be made as large as one likes: add `δ` to every share and put `extra_ab = (N − 2)·δ`; then `K_ab`,
  all minorant conditions and all remainders are unchanged and `B` grows by `1680·δ` (16 points). In the other
  direction, a certificate *without* `extra` (or with a smaller `c`, or another `τ`) is accepted against a
  configuration file that has `pair_extra`; for the inner cells that is a weaker inequality than the one the route
  needs (`E − c Σ(t − τ)² ≥ B` with `c = 3/1000`, `3/200`).
* **Why it matters.** `check_all.sh` ("exit status 0 and RESULT: ALL TARGETS PROVED mean that … its bound exceeds its
  target") and `top30/runcert.sh` ("0: the certified bound exceeds E~") decide by the exit status. The report cannot
  repair this afterwards: `penalty_c` is `null` both for "no added polynomials" and for "arbitrary added
  polynomials"; only the text line and, with `--cfg`, `cfg_extra_difference` tell them apart. The checker exists so
  that the producer of a certificate need not be trusted; here it trusts it.
* **Reproduction** (from `N16/exact`; `rv_hostile_extra.py CERT OUT δ` makes the certificate described above):

      python3 review/rv_hostile_extra.py ../top30/cert/onion-th3_10-k1-p0_1-hi.cert.json.gz review/out/hostile/k1-extra.cert.json.gz 1/100
      python3 check16.py review/out/hostile/k1-extra.cert.json.gz --target 100 --cfg ../top30/cfg/onion-th3_10-k1-p0_1-hi.json; echo $?
        some pair types have an added polynomial: the bound is a bound for the sum of f + extra
        cell compared with … class sizes and intervals equal; added polynomials differ by at most 1.400e-01 in a coefficient
        CERTIFIED LOWER BOUND  B >= 109.714983854650550
        target 100:  B - target >= 9.714983854650550926  …  B > target: PROVED            exit status 0
      python3 review/rv_verify_config.py ../top30/cert/onion-th3_10-k1-p0_1-hi.cert.json.gz review/out/search-onion-th3_10-k1-p0_1-hi.json
        configuration of the cell (exact test): True; … energy 92.91499217301…

  With `δ = 10⁻⁸` the same cell passes `--target 92915/1000` (`B >= 92.915000654650550`, PROVED, exit 0; the undamaged
  certificate: NOT PROVED), the only traces being "some pair types have an added polynomial" and "differ by at most
  1.400e-07" (`review/out/hostile/k1-extra-small.check.txt`). On a penalized cell, with `δ = 10⁻¹²`:

      python3 review/rv_hostile_extra.py certs/box-star-d060-D6-c0150.cert.json.gz review/out/hostile/d060-extra-tiny.cert.json.gz 1/1000000000000
      python3 check16.py review/out/hostile/d060-extra-tiny.cert.json.gz --upper 92911655303/1000000000 --target 92911655303/1000000000 --cfg ../cfg/box-star-d060-D6-c0150.json; echo $?
        some pair types have an added polynomial: the bound is a bound for the sum of f + extra
        cell compared with … added polynomials differ by at most 1.401e-11 in a coefficient      (the genuine file: 1.283e-14)
        CERTIFIED LOWER BOUND  B >= 92.911655304224846
        upper …:  upper - B <= -0.000000001224846287
        target …:  B - target >= 0.000000001224846287  …  B > target: PROVED            exit status 0

  that is "`B > Ẽ`" on a cell that contains the best known configuration (the genuine certificate: NOT PROVED, exit
  1). Smallest case, 3 points, true minimum `√3`: `review/out/malformed/extra-that-the-cfg-lacks.json` with
  `--cfg review/out/malformed/_cfg-good.json --target 2` gives `B >= 4.732050807568877`, PROVED, exit 0. Other
  direction: `review/out/malformed/cfg-with-extra-that-the-certificate-lacks.json` with
  `--cfg review/out/malformed/_cfg-with-extra.json`: exit 0. (All of these are in `review/out/malformed.txt`,
  `review/out/hostile/*.check.txt`.)
* **Not affected:** every existing certificate. `ext8-002` and the six of `top30/cert` print "no added polynomials: the
  bound is a bound for the energy E"; the three inner ones (and their `.plain` twins) print `c = 3/1000`, `3/1000`,
  `3/200` and differences of at most `1.3·10⁻¹⁴`. A certificate whose added polynomials have the penalty form with
  `c > 0` can never give a bound for `E` that is too high, because the penalty is `≤ 0`.
* **Repair (suggestion).** With `--cfg`: refuse (REJECTED) unless the added polynomials are exactly what the
  configuration file prescribes — none if it has no `pair_extra`; otherwise the penalty form with the intended
  rational `c` and `τ_ab` equal to the documented rounding of the file's centre. Without `--cfg`: exit status 0 only
  if there are no added polynomials, unless an option names the expected `c`. Put a field such as
  `added_polynomials: none | penalty | other` into the report.

### 2. (minor) Some files that are not of the format crash the checker instead of being refused

README: "A file that is not of the format is refused with REJECTED and exit status 2." Not in these cases (exit status
1 and a traceback; no bound is certified wrongly, so this is robustness, not soundness):

| Input | Where | Reproduction (`python3 check16.py review/out/malformed/NAME`) |
|---|---|---|
| share key `"²"` or `"①"` (`str.isdigit` is true, `int` fails) | line 339 | `share-key-superscript-two.json`, `share-key-circled-digit.json` → `ValueError` |
| gzip file with a damaged stream | lines 789–792 catch `ValueError, OSError, EOFError`, not `zlib.error` | `raw-gzip-damaged-stream.json` → `zlib.error` |
| deeply nested JSON | same place, `RecursionError` | `raw-deeply-nested-comment.json` |
| a certificate with an entry of 6000 digits (a valid, useless certificate) | `sci()`, lines 725–726, used at 819–822, 835, 840: `float()` of a huge fraction | `raw-huge-integer.json` → `OverflowError` after the computation, before the bound is printed |
| malformed `--upper` / `--target` | lines 834, 838: `rat` outside the `try` | `valid.json --target abc` → traceback *after* the line `CERTIFIED LOWER BOUND` |
| missing or unusual `--cfg` file | lines 746–748 | `valid.json --cfg review/out/malformed/no-such-file.json` → `FileNotFoundError` |

Exit status 1 therefore means "target not reached" or "the program crashed". Of the 93 cases of
`review/rv_malformed.py` (`review/out/malformed.txt`) these are 7; 65 files are refused with status 2 as documented
(every wrong shape, type, sign, exponent, interval, `s0`/`s1`, repeated block and unknown key that I tried); 10
degenerate but valid files give a bound (the empty certificate gives `B = 0`; blocks without columns; `N = 3`); 8 are
the lenient cases of finding 3; 2 belong to finding 1.

### 3. (minor) Lenient reading of numbers and of JSON

* `rat` (lines 70–85) passes strings to Python's `int`, which accepts `" -1 "`, `"3 / 4"`, `"1_0/2_0"`, `"+3/+4"`,
  full-width and Arabic-Indic digits (`"９/１０"`, `"٣/٤"`). `"N": 3.0` passes line 290.
* JSON objects with a repeated key are accepted and the last value wins (`raw-duplicate-key-lo.json`); UTF-16 input
  and gzip files with several members are accepted.
* An interval may reach below `−1` (harmless: a larger cell).

None of this changes what a printed bound means: the checker computes with the values it has read, and `--cfg`
compares those values. But two files that differ for a reader, or for a second implementation (Lean), can be the same
certificate for `check16.py`. A format that is meant to be checked twice should be strict (ASCII `-?[0-9]+(/[0-9]+)?`,
no repeated keys).

### 4. (minor) Output and report do not identify the proved statement completely

* The intervals of the cell are neither printed nor written to the report. Without `--cfg` nothing links `B` to a
  cell (`STATEMENT.md` 5.4 says so). With `--cfg` the report records the *path* of the configuration file
  (line 832), not a checksum, although it has checksums of the certificate and of the checker.
* `penalty_c: null` is ambiguous (see finding 1). `τ_ab` is in the report only, not in the printed text.
* `STATEMENT.md`, Section 2: "There is nothing in a certificate that could be false." True for the factors; but the
  cell and `extra` *are* the statement, and they come from the certificate.

### Observations (not errors of the reviewed files)

* **A. The cell of `ext8-002` appears to be empty, so its certificate states nothing.** Minimizing the violation of
  the intervals for the nine labelled points alone, 460 random starts (two seeds; the recorded run
  `review/out/feas-ext8-002.txt` has 200) never got below a largest violation of `9.0·10⁻³`, always at the same
  configuration, with the conflict among the points 1, 3, 7, 8. Reason: the points 0, 7, 8 must each have inner
  product in `[2/5, 19/25]` with both 1 and 3 and be pairwise `≤ 2/5`; the region that the pair 1, 3 allows has two
  components, and two points of one component have inner product at least `0.46` (`review/rv_lens.py`,
  `review/out/lens.txt`: a grid computation, not a proof), so three such points do not fit. The statement
  "`E ≥ 92.9549` on the cell" is true and vacuous. (For `work/ext8-010` the certificate itself proves emptiness:
  `B = 436.50` exceeds `Σ f(hi) = 163.13`, the largest energy that the intervals allow; my search finds no
  configuration there either: `review/out/feas-ext8-010.txt`.) Consequence for this review: the only certificates
  with a class of several points live on empty cells, so no comparison with a ground truth was possible for them;
  the counting of such classes was tested by other means (below, items 1 to 4).
* **B. The floating-point bounds of the solver are not lower bounds.** In two of the six top30 cells the value
  recorded as `float_bound` in `….mk.json` lies *above* the energy of an explicit configuration of the cell:
  `onion-th3_10-k1-p0_1-hi`: 92.914995673 against 92.914992173 (`+3.5·10⁻⁶`);
  `onion-th3_10-b12_20-p0_1-hi-near-0.03`: 92.915000905 against 92.914992173 (`+8.7·10⁻⁶`)
  (`review/out/verify-configs.txt`; membership in the cell tested in exact arithmetic). The exact `B` is below the
  configuration in all six cells. Nothing in the exact layer is wrong here, but any statement of the project that
  rests on a floating-point value with a margin below about `10⁻⁵` is not supported by it.
* **C. The six top30 certificates are close to the truth**, which makes them good test objects: the least energy I
  found in each cell exceeds the certified `B` by `8.3·10⁻⁶` (k1), `2.1·10⁻⁵`, `1.9·10⁻⁴`, `9.8·10⁻⁴`, `5.3·10⁻⁴`
  and `3.0·10⁻³` (g001-q).

## What I verified, and how

Outputs are in `review/out/`. "Exact" means rational arithmetic or `decimal` with 50–60 digits; everything else is
floating point and says so.

**The proof of Theorem 1 (by hand).** I went through every step and found it correct:
the tangent-plane numbers `ζ_y`, `|ζ_y|² = 1 − ⟨x,y⟩²`, `Re(ζ_y ζ̄_z) = ⟨y,z⟩ − ⟨x,y⟩⟨x,z⟩`, the recursion for `Q_k`
(also at antipodal points, where `ζ_y = 0`, and for `k = 0`); the expansion (1) including the terms of `ρ` (the root
counted in the feature `g`); for each of the four shapes of a triple type (`abc`, `aab`, `abb`, `aaa`) which share
and which rooted form belongs to which variable, and that one naming of the three points suffices; the counts `m_c`,
`N_T`, `N_ab`, `n_a r_a`, `R_aa = 2 r_{a→a}`; the two-point terms with the diagonal `z_n`; the minorant step
(`s ∈ [s0, s1]` from the two tested inequalities, `ε ≥ 0`, division by `s0`, not `s1`); the two Chebyshev remainder
bounds; signs throughout; `hi < 1` for `f`. Dimension 3 is used twice (the tangent plane is a complex line; `P_n` is
positive definite on `S²`) and is assumed in Section 1.

**Programs.**

1. **A second exact implementation** (`rv_exact.py`, written from `STATEMENT.md`, not from the checker; it works in
   the Chebyshev bases throughout and never expands in monomials). Its `B` and the five partial sums (constants of
   the triple types, absorbed remainders, rooted diagonal, two-point trace, minorant corrections) are **equal as
   rational numbers** to those of `check16.py` for all 17 certificates on this machine — the ten of the task, the
   three `.plain`, and `work/ext8-010`, `ext8-010.norepair`, `ext8-002.D6`, `ext8-002.norepair` — and for 200 random
   certificates of every shape plus 15 with extreme shapes (orders up to 9, degrees up to 12, two-point degree 40,
   exponents up to 1000). `exact-real.txt`, `exact-ext8-002.txt`, `exact-random*.txt`.
2. **The algebra of the proof at random configurations** (`rv_identity.py`, `rv_random.py`, floating point). For a
   certificate and a configuration (in the cell or not) the identity
   `Σ_pairs (K + extra) = Σ_triples (P_T + Σ wσ) + Σ_x Σ_k W_k(x) − Σ n_a r_a + [Σ_n Σ_{x,y} C P_n − Σ z_n]`
   is evaluated with `W_k` from tangent planes and complex numbers and the double sum from the Legendre recurrence,
   once with my formulas for `K`, `P_T` and once with the checker's polynomials. It holds to `3·10⁻¹⁵` (relative)
   for the 13 certificates of `certs/` and `top30/cert` and to `2·10⁻¹³` for 300 + 20 random certificates (20 class
   structures with classes of 1 to 6 points; features of the root's own class; `g` together with `[b, 0]`; orders to
   9; blocks without columns; missing blocks; all eight weights; added polynomials; intervals below −1; generous
   `[s0, s1]`). Also: `B` recomputed in floating point by Chebyshev interpolation agrees with the checker to
   `2·10⁻¹²` on the real certificates. `identity-*.txt`, `random-300.txt`, `random-extreme-20.txt`.
3. **Classes of several points against classes of one point, exact** (`rv_expand.py`). A certificate is rewritten
   with every point as its own class; the checker then never uses a multiplicity other than 0 or 1 and must return
   the same number. Exactly equal (bound and partial sums) for `ext8-002`, `ext8-010`, `ext8-002.norepair` and 90
   random certificates. `expand-*.txt`.
4. **Certificates of my own for cells with a known minimum, exact** (`rv_tiny.py`). For `N` points and the cell
   "all inner products in `[−1, 9/10]`" I wrote by hand the certificate of the two-point bound with a tangent line
   (constant shares, one two-point block, an explicit sum-of-squares identity for the minorant), for all 60 ways of
   grouping `N = 3, 4, 5, 6` points into classes. Every grouping gives the same rational number; for `N = 3, 4` it is
   below the true minimum (`√3`, `√(27/2)`) by `4·10⁻¹⁸` and `8·10⁻¹⁸` (compared through squares); for `N = 5, 6` it
   is the two-point value, below the true minimum. 3000 perturbations of these certificates (shares and factor moved
   by `10⁻¹⁵ … 10⁻¹`, minorant blocks removed) never reach the true minimum (least distance `2.9·10⁻¹⁵`). The same
   certificates read with *wrong* class sizes (2876 combinations, 3 to 8 points): 2611 refused, 265 accepted, none
   above the true minimum for the new number of points. `tiny-build.txt`, `tiny-perturb.txt`, `tiny-resize.txt`.
5. **Sharp test on the three penalized cells, exact** (`rv_star.py`, independent of `spot16.py` and of numpy). A
   configuration built from `τ` and moved to the minimum; value of `E − c Σ(t − τ)²` with 60 digits minus the exact
   `B`: `+9.81·10⁻¹⁴`, `+1.41·10⁻¹³`, `+1.63·10⁻¹³`. `star-spot.txt`. Minimizing the penalized value over each of the
   three cells from 8 perturbed starts returns to that configuration (`search-box-*.txt`, `search-near-*.txt`).
6. **Ground truth in the cells** (`rv_opt.py`, `rv_search.py`: augmented Lagrangian with L-BFGS, pure Python;
   `rv_verify_config.py`: membership in the cell in exact arithmetic). Five onion cells: 10 starts near the best
   known configuration (all end inside the cell) and 8 random starts (4 to 8 end inside); every start that ends
   inside reaches the same energy to `10⁻¹⁰`. `g001-q`: 14 random starts, 13 end inside, at 92.918305793 or (once)
   at 92.950912392. In all six cells the least energy found is above `B` (observation C). `rv_labelfit.py`:
   exhaustive search over all labellings — neither known local minimum of the 16-point problem (92.911655302545,
   92.920353962) lies in any of the six cells or in `ext8-002`, `ext8-010`; the first lies in the three inner cells,
   as it must. `search-*.txt`, `verify-configs.txt`, `labelfit.txt`.
7. **Damaged certificates** (`rv_fuzz.py`, 25 kinds of damage: signs, scalings, swapped entries, rows, blocks,
   shares, weights, degrees, orders, features, exponents, removed and doubled blocks, added or removed columns and
   rows, class sizes, `s0`/`s1`, moved interval ends, changed `extra`). 2377 damaged files of `ext8-002`,
   `box-star-d060` and `onion-k1`: 1863 gave a bound, 514 were refused, none crashed. For the two certificates with
   a reference configuration (582 judged cases; the reference lies `9.8·10⁻¹⁴` and `8.3·10⁻⁶` above the genuine `B`)
   no bound exceeded the value at the reference, computed with the cell and `extra` that the damaged file states.
   The largest gain over the undamaged file that did not come from a changed `extra` was `1.1·10⁻¹²`. The damage
   was applied in memory and checked through `check16.Cert` and `check16.verify`, not through the command line.
   `fuzz-*.txt`, `fuzz-*.log`.
8. **Tests of my tests** (`rv_mutants.py`): 24 copies of `check16.py` with one planted error each (multiplicities,
   counts, factors 2, signs, swapped variables, missing `(1 − t²)^k`, missing remainder, `s1` for `s0`, …). Test 2
   detects 23, test 1 detects the same 23; the 24th is a change without effect. Test 3 detects the five counting
   errors it is meant for. `mutants.txt`, `exact-mutants.txt`, `expand-mutants.txt`.
9. **Small functions, exact** (`rv_units.py`, `rv_minorant.py`): rounding direction of `dec_floor`/`dec_ceil` on
   20000 rationals; the Chebyshev tables to degree 69; `lower_bound_box` on 300 random polynomials; `circle_kernels`
   against `Re((ζ_y ζ̄_z)^k)`; `K − ε ≤ f` at 401 points of the interval for 400 random `K`, and at 257 points of every
   pair type of four real certificates (for `onion-k1` and `g001-q` this fails without `ε` by up to `4·10⁻⁸` and
   holds with it). `units.txt`, `minorant.txt`.
10. **The stored results.** The exact fractions in `reports/` and in `top30/cert/*.report.json` (the latter computed
    with gmpy2 on the server) equal those of my pure-Python runs for all ten certificates; so do the printed lines of
    the README table.

The adversary of `rv_tiny.py climb` (random changes kept when `B` grows) found nothing, but it is weak: it notices
only 6 of the 24 planted errors (`tiny-mutants.txt`). I do not count it as evidence.

## Not done (the review was asked to end)

* The last two runs of item 7 (columns, rows and class sizes on the two certificates with a reference) were ended at
  43 and 45 of 50 trials; their per-trial lines are in `fuzz-sharp-s23.log`, `fuzz-k1-s33.log` and are counted above.
* No fuzzing through the command line (only the 93 cases of `rv_malformed.py` go through it), and no second seed for
  most runs.
* Ground-truth searches used at most 18 starts per cell; no systematic search for further local minima.
* `check_all.sh` was not run (it rewrites `reports/`); I ran its commands one by one with reports in `review/out/`.
* Nothing was done about the repairs suggested in findings 1 to 4; no file of the author was touched.

## What I could not check

* **gmpy2.** Not installed here. The gmpy2 path was not run; I only compared its stored results (item 10).
* **The author's tests** `selftest16.py`, `spot16.py` (need numpy and the solver): not run; items 2, 5, 7 replace
  them independently.
* **Three-point terms with classes of several points on a non-empty cell**: no such certificate exists (observation
  A) and I cannot make one without a solver. Covered only by items 1–3 (exact agreement of two implementations, the
  identity, the expansion), not by a ground truth.
* **Global minima.** My searches are local optimizations from at most 18 starts per cell. A configuration they find
  is a valid upper bound for the minimum of the cell; that they found nothing below `B` is evidence, not proof.
* **Emptiness of the `ext8-002` cell** is numerical evidence with an argument sketched, not a proof.
* **Anything outside Theorem 1**: that the cells are the right ones, the upper bound `Ẽ`, the link between `τ` and
  the local theorem, the floating-point side (`mkcert.py`, `symcert.py`, `refine.py`, `certlib.py`), `check_all.sh`
  and the top30 scripts beyond how they use the exit status. I did not run `check_all.sh` (it rewrites `reports/`).
* **Other Python versions**, very large degrees or sizes (running time, memory), and a formal proof: none.

## Files

`review/rv_lib.py` (independent floating-point library), `rv_identity.py`, `rv_random.py`, `rv_exact.py`,
`rv_exact_random.py`, `rv_expand.py`, `rv_tiny.py`, `rv_star.py`, `rv_opt.py`, `rv_search.py`, `rv_verify_config.py`,
`rv_labelfit.py`, `rv_feas.py`, `rv_lens.py`, `rv_fuzz.py`, `rv_malformed.py`, `rv_units.py`, `rv_minorant.py`,
`rv_mutants.py`, `rv_hostile_extra.py`; drivers `run_*.sh`. Each has its usage in the first lines. Examples (from `N16/exact/review`):

    python3 -B rv_exact.py ../certs/ext8-002.cert.json                      # 2 s; a 16-class certificate: 15 s
    python3 -B rv_random.py 300; python3 -B rv_expand.py random 100; python3 -B rv_tiny.py build
    python3 -B rv_star.py ../certs/box-star-d060-D6-c0150.cert.json.gz
    python3 -B rv_search.py ../../top30/cert/onion-th3_10-k1-p0_1-hi.cert.json.gz --cfg ../../top30/cfg/onion-th3_10-k1-p0_1-hi.json --starts 8 --feas
    python3 -B rv_malformed.py; python3 -B rv_mutants.py
