# N16/exact: exact certificates for the typed three-point bound with two-point terms

*Built on 29 November 2026 by a side session (steps 1 and 2 of Section 6 of `../STRATEGY.md`). Server twin:
`worldstream:~/Extrapolation/N16/exact`.*

**Status.** There is a certificate format for the bound of `../src/tby.py`, a checker in exact rational arithmetic
(`check16.py`, standard library only) and a statement of what it proves (`STATEMENT.md`, Theorem 1). Four cells have
certificates that the checker accepts with the numbers below: the exclusion cell `ext8-002` and the three invariant
inner cells. `./check_all.sh` ends with `RESULT: ALL TARGETS PROVED` on the server (with gmpy2) and on this machine
(pure Python, another Python version), with identical bounds.

**What this is not.** Nothing here is formalized (no Lean). The proof of Theorem 1 and the checker were written and
tested by one session in one afternoon; no person and no second session has read them. What the checker verified is
the inequality of Theorem 1 for the four cells, nothing else of the route of `STRATEGY.md`: not that the cells are the
right ones, not the upper bound `Ẽ`, not the local theorem, not the rigidity lemma.

## Results (run of 29 November 2026, 18:02 to 18:04 CET, `make_all.sh`, then `check_all.sh`)

`Ẽ = 92911655303/10⁹` (statement (U) of the strategy), `E* = 92.91165530254494` (floating point, `Ẽ − E* = 4.55·10⁻¹⁰`).
"Floor" is the bound rounded down to 15 places; the exact fraction is in `reports/NAME.report.json`.

| Certificate (`certs/`) | Cell and inequality | Certified `B` (floor) | Against the need |
|---|---|---|---|
| `ext8-002.cert.json` | `../cfg/ext8-002.json` with `D = 4`, two-point degree 12: 9 labelled points, 7 free. `E ≥ B` on the cell | 92.954906798733222 | `B − Ẽ ≥ 0.04325149`: the cell is excluded. (Floating-point value of the solver: `E* + 0.0432855`; its own corrected value: `E* + 0.0432248`) |
| `near-r-30-d120-b120-D6-c0030.cert.json.gz` | the near-side cell `N⁺` of `../cfg/near-r-30-d120-b120-D6-c0030.json`; `E − (3/1000) Σ (t − τ)² ≥ B` | 92.911655302544781 | `Ẽ − B ≤ 4.5522·10⁻¹⁰`; needed: below `4.3·10⁻⁵` |
| `box-star-d120-D6-c0030.cert.json.gz` | the box of `../cfg/box-star-d120-D6-c0030.json` (half-width 0.12 around `G*`, ends rounded outwards to `10⁻⁴` and cut at 19/25); `E − (3/1000) Σ (t − τ)² ≥ B` | 92.911655302544802 | `Ẽ − B ≤ 4.5520·10⁻¹⁰`; needed: below `1.08·10⁻⁵` |
| `box-star-d060-D6-c0150.cert.json.gz` | the box of `../cfg/box-star-d060-D6-c0150.json` (half-width 0.06); `E − (3/200) Σ (t − τ)² ≥ B` | 92.911655302544845 | `Ẽ − B ≤ 4.5516·10⁻¹⁰`; needed: below `1.2·10⁻⁶` |

The three inner certificates were made with the option `--sharp` (below). For comparison, `NAME.plain.cert.json.gz`
is the same solver solution repaired without it; these are valid certificates too and also meet the needs:

| Cell | Solver (Clarabel, reduced program), certificate side minus `E*` | `Ẽ − B`, plain repair | `Ẽ − B`, sharp |
|---|---|---|---|
| near-side cell | `+2.23·10⁻⁵`, status NumericalError | `4.429·10⁻⁶` | `4.552·10⁻¹⁰` |
| box 0.12 | `+9.14·10⁻⁶`, AlmostSolved | `2.043·10⁻⁶` | `4.552·10⁻¹⁰` |
| box 0.06 | `+2.55·10⁻⁶`, AlmostSolved | `4.565·10⁻⁷` | `4.552·10⁻¹⁰` |

So the accuracy of Clarabel was enough even for the last cell, and SDPA and the fallbacks of Section 5, risk 2, were
not needed and not tried. With `--sharp` the bound equals the value at the centre up to `2·10⁻¹³`
(`spot16.py`), and the whole offset is `Ẽ − E*`.

**Time and memory** (worldstream, one thread per job, three jobs at a time at nice 19):

| Certificate | Size | Creation: model, solve, repair, expansion + rounding + writing | Creation: wall, peak memory | Check with gmpy2 | Check in pure Python |
|---|---|---|---|---|---|
| `ext8-002` | 52,088 integers, 0.90 MB (not compressed) | 0.7 s, 10.9 s, 4.1 s (3 Newton steps), 0.02 s | 15.9 s, 1.15 GB | 0.17 s, 33 MB | 0.6 s, 25 MB |
| inner cells, sharp | 675,000 integers, 4.9 to 5.0 MB (gzip) | 15.7 to 18.0 s, 23.6 to 26.8 s, 5.4 to 5.5 s (6 steps), 0.8 s | 48 to 49 s, 1.98 GB | 1.4 s (1.1 s without reading), 88 MB | 3.8 s, 82 MB |
| inner cells, plain (from the saved solver solution) | 677,000 integers, 4.9 to 5.0 MB | 15.5 to 18.0 s, none, 3.5 s (4 steps), 0.8 s | 20 to 23 s, 1.98 GB | 1.4 s, 89 MB | not timed on the server; 3.6 s, 81 MB on this machine |

The peak memory of a creation is that of the floating-point model of the cell; rounding itself needs nothing beyond
it. Records: `certs/NAME….mk.json`, `work/NAME.mk.log`, `work/NAME.check.log`, `work/NAME.check-pure.log`.

## Layout

| Path | Content | Trusted? |
|---|---|---|
| `STATEMENT.md` | the cells, the certificate format, what the checker computes, Theorem 1 with proof, what has to be trusted | the argument |
| `check16.py` | the checker: 858 lines, standard library only (gmpy2 is used if present; `--pure` forbids it) | yes |
| `check_all.sh` | runs the checker on all certificates with their targets, writes `reports/` | |
| `certs/` | the certificates and one record `….mk.json` of each creation | data |
| `reports/` | `NAME.report.json` (exact bound as a fraction, checksums of the certificate and of the checker, `c` and `τ` of the penalty), `check_all.log`; `check_all.worldstream.log`: the run on the server | |
| `certlib.py`, `refine.py`, `mkcert.py`, `symcert.py` | the floating-point side: conversion of a solver solution, repair, the reduced program of an invariant cell and its expansion | no |
| `make_all.sh` | creates all certificates and measures time and memory (server only: needs the solver) | no |
| `selftest16.py`, `spot16.py`, `tests/` | tests of the checker and their outputs | no |
| `tb2.py`, `tbx.py`, `tby.py`, `tp.py` | unchanged copies of `../src/` (the model); nothing under `../src/` was changed | no |
| `work/` | logs of the creation and of the timed checks, saved solver solutions (`*.npz`), side measurements | no |

## Commands

Check (any machine with Python 3; from this folder):

    ./check_all.sh                         # PYTHON=… chooses the interpreter, PURE=1 forbids gmpy2
    python3 check16.py certs/box-star-d060-D6-c0150.cert.json.gz --upper 92911655303/1000000000 \
            --target 92911654103/1000000000 --cfg ../cfg/box-star-d060-D6-c0150.json

`--upper P/Q` prints `P/Q − B`, `--target P/Q` gives exit status 0 only if `B > P/Q`, `--cfg` compares the cell of the
certificate with a configuration file, `--types` prints one line per triple type and pair type, `--report FILE`
writes the numbers as JSON. A file that is not of the format is refused with `REJECTED` and exit status 2.

Create (worldstream, `cd ~/Extrapolation/N16/exact`; `P=~/N16/env/py/bin/python`; one thread:
`export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1`):

    ./make_all.sh                          # all of certs/, about two minutes, three processes of 2 GB
    $P -B mkcert.py ../cfg/ext8-002.json certs/ext8-002.cert.json --over D=4 --over zonal=12 --over minor_deg=12
    $P -B symcert.py ../cfg/box-star-d060-D6-c0150.json certs/box-star-d060-D6-c0150.cert.json.gz --sharp --refine 6

`mkcert.py` is for any cell of `tby.py` (classes, free points, two-point terms); `symcert.py` for cells in which every
point is a class of its own and which are invariant under relabellings. Options: `--refine N` (Newton steps of the
repair, 0 = none), `--bits` (binary places of the rounding, default 60), `--sol`/`--save`, `--load-red`/`--save-red`
(saved solver solutions).

Tests (server; outputs in `tests/` and `work/*.spot.log`):

    $P -B selftest16.py identity 12        # 12 of 12: checker's polynomials against the geometry, relative difference < 6e-16
    $P -B selftest16.py soundness 10       # 10 of 10: small solved cells, sampled configurations lie above the bound
    $P -B selftest16.py fuzz 5             # 5 of 5: damaged certificates never exceed the value at the centre; 12 of 12 malformed files refused
    $P -B spot16.py certs/box-star-d060-D6-c0150.cert.json.gz      # value at the centre minus B = +9.8e-14 (60 digits)

## How a certificate is made

1. **Solve** the program of `tby.py` in floating point (Clarabel). For an invariant cell: the reduced program of
   `../src/tbsym.py` (group T: 4,182 equations in place of 49,560).
2. **Repair** (`refine.py`). The solver satisfies the coefficient equations of the identities only up to its
   tolerance. Every PSD block is written as `Y Yᵀ`, and the equations are solved again by Newton's method in the
   factors `Y` and the free coefficients, each step being the correction of least norm. Two to three steps bring the
   residuals from `10⁻⁷` to `10⁻¹⁴`. The blocks stay PSD by their form.
3. **Sharp repair** (`symcert.py --sharp`, penalized cells only). If the bound equals the value at the centre `X₀` of
   the penalty, every nonnegative term of the proof vanishes at `X₀`, so every PSD block is zero on known vectors (the
   moments of `X₀`). The repair keeps all blocks zero on these vectors. Then every solution of the identities has the
   value at `X₀` as its bound, and the solver's solution is only a starting point. For the three inner cells Newton's
   method converged (residuals `10⁻¹⁴` after three steps), also from the solution with the status NumericalError.
   This shows in passing that the relaxation of degree 6 is exact on these three cells to the accuracy of the
   arithmetic, which the solver could show only to `10⁻⁵`.
4. **Expansion** (invariant cells). The checker is not aware of the group. `symcert.py` writes the average of the
   transports of the reduced solution over the group as a certificate with all 560 triple types, 120 pair types and
   16 rooted classes. *This is the choice asked for in the task: expansion, not a group-aware checker.* It costs
   5 MB per certificate and 1.4 s of checking, and the soundness statement stays the general one.
5. **Rounding** (`certlib.py`). Factors and shares are rounded to multiples of `2⁻⁶⁰`. The pair polynomials `H`, the
   constants of the triple types and the link equations of the program are not stored: the checker derives them, and
   what the identities miss after rounding (`3·10⁻¹⁴` to `2·10⁻¹³` in all) is subtracted from the bound by the checker.

Differences to the normal form of the proof for 11 points (`~/Lean4CAP/N11/ParallelResearch1/cert/nf.py`), for
whoever writes the Lean side: same principles (factors in place of matrices, a certificate that cannot be wrong, the
remainder of every triple identity bounded by the sum of its Chebyshev coefficients). Different: the bases are
Chebyshev polynomials of the box coordinates, not monomials of dyadic boxes; numbers are plain integers with an
exponent, not packed digits; the minorant condition is one polynomial identity in `s = √(2 − 2t)` with two sums of
squares on a rational interval that contains the true one, not a list of tested pieces; the two-point matrices of
Lemma 8 are new; the repair is new (the 11-point certificates lost `4·10⁻⁷` to `7·10⁻⁷`).

## Side measurements (not certificates of the route; files in `work/`)

* `ext8-002` without the repair (`--refine 0`): `B = Ẽ + 0.0432149` in place of `Ẽ + 0.0432515`. For an exclusion with
  a margin of `10⁻³` and more the repair can be skipped.
* `ext8-010`, a cell on which the bound is unbounded (solver: NumericalError at the value 437, numbers up to `5·10⁷`):
  the same commands give a certificate with `B ≥ 436.50` (411.64 without the repair). On this one example an exact
  certificate needed no cap on the objective (risk 7 of the strategy expected one).
* `ext8-002` at degree 6 (`--over D=6`, two-point degree 12; 12,438 equations): `B − Ẽ ≥ 0.14844893` (solver:
  `E* + 0.148479`). Creation 126 s (model and solve 101 s, repair 24 s, writing 0.2 s) and 4.4 GB; the certificate has
  171,104 integers and 1.3 MB (gzip); the check takes 0.4 s and 42 MB. So the bound that decides in the enumeration
  (degree 6 with free points) goes through the same programs.

## Limits

* `refine.py` builds dense matrices of the order of the number of equations (the matrix, a copy with the
  regularization and its Cholesky factor). Measured peaks of the whole creation: 1.15 GB at 5,976 equations (degree 4,
  9 labelled points), 4.4 GB at 12,438 (degree 6, 9 labelled points). By the square of the number of equations that
  is about 14 GB at 23,320 (degree 4 with 15 or 16 labelled points) and about 60 GB at 49,560 (degree 6 with 16
  labelled points and no symmetry). The two copies can be saved with little work; beyond that such cells need a
  matrix-free repair, or none: without the repair `ext8-002` loses `3.7·10⁻⁵`, and the strategy expects margins of
  `10⁻³` and more for them.
* `--sharp` needs a cell whose minimum is known and attained by the relaxation: the penalized cells around `X*`.
* The penalty of a certificate is `−c (t − τ_ab)²` with `c = 3/1000` or `3/200` and `τ_ab` the centre of the
  configuration file rounded to a multiple of `2⁻⁴⁰`. The link from `τ` to the configuration of the local theorem is
  not made here.
* Two-point terms under a symmetry group, multipliers (`stat`, `ubar`, `lin_cuts`), `box_products` and extra cuts of
  `tbx.py` are not part of the format.

Leftovers of trial runs on the server that can be deleted: `~/Extrapolation/N16/exact/try/` and
`~/Extrapolation/N16/exact/run1.sh` (a removal command of mine was refused by a safety check of the tool, so I left
them).
