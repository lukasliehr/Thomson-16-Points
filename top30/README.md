# top30 — the top of the proof at the contact threshold 3/10: programs and measurements as they came

Started on 30 November 2026, 23:40, in the session that runs the enumeration, on the owner's question "can we design
the top of the proof at theta = 3/10 ? do it if it yields additional completion confidence". The account is Section 10
of `../STRATEGY.md`; this file is the log. **Everything here is floating point, least energies come from a local
minimiser (upper estimates), graph lists come from sampling (lower estimates): nothing is a certificate.**

The enumeration (`../STATE.md`) runs on the same machine. What is run here is kept to a few processes and to the
memory that the enumeration leaves; see "Slips" at the end for what went wrong with that on the first night.

## Programs (run them from `../src/` on the server; interpreter `~/N16/env/py/bin/python -B`)

| file | what it does |
|---|---|
| `samp30.py` | samples the sublevel sets by walks, lists the contact graphs at θ that occur, and minimises the energy on the cell of each: a forecast of the list `F₁₆` that the enumeration will leave |
| `sampsum.py` | the table of a sample: least energy, edges, automorphisms, key (the pattern key that `enum16solve.py` takes) |
| `gcell.py` | configuration files of cells of the sampled graphs: `whole` (the level-16 test of the enumeration), `high:S`, `own:M`, `box:R`, class-wise typings, and the cells `hs`, `q` of the cover of a graph that is not the candidate's |
| `twil.py` | least energies of the "twilight" cells of a graph (an edge between θ and a second threshold `s`), and the order of the edges for `gcell.py` |
| `onion.py` | the shells around the two copies of the candidate in its own contact cell: slabs, least energies, configuration files |
| `addcuts.py` | adds products of interval constraints to a cell (a test: they do not help) |
| `runsym.sh`, `runover.sh`, `batch.sh` | cells with a symmetry, solved with `../src/tbsym.py` |
| `runcell.py`, `runu.sh` | cells without symmetry (16 labelled points, degree 6: 12.7 GB and hours) |
| `queue.sh` | starts the named cells one by one under a rule on the memory that reckons with the peak of the running level of the enumeration (three cells of the top at a time at level 10) |
| `window.sh`, `wchain.sh` | cells for the first hours of a level, when the enumeration holds little memory: started at once (`window.sh`) or one after the other until a given time (`wchain.sh`), and ended by a guard when the account reaches the given number of GiB |
| `guard1.sh`, `watchc.sh`, `watchp.sh` | a guard for one process; waiting (from the local machine) for new records |
| `runcert.sh` | exact certificate of an excluded cell without symmetry from its kept solution (`exact/mkcert.py --sol … --refine 0`), then the rational checker `exact/check16.py` against `Ẽ`; one minute, 0.7 GB |
| `symcert2.py`, `runsym.sh` | cells with a symmetry: the reduced program of `tbsym.py` solved and expanded to an exact certificate in one run (`exact/symcert.py` with the two-point terms added), then the checker; `runsym_tb.sh` is the runner used before 1 December, 08:39 (`tbsym.py`, no certificate) |
| `covercheck.py` | exact check (standard library) that cells cover: the candidate's cell by the inner cell, torn cells and slabs (`--near --boxes --cells`), or the cell of another graph by its cells (`--graph --cells`); 10.10 of `STRATEGY.md` |
| `certsample.py` | sample test of the exact step on excluding solves of the enumeration (10.9) |
| `summ.py` | the table of the records in `rec/` |

Records: `rec/` (`*.sym.json` invariant solves, `*.json` solves without symmetry, `samp30*.json` samples,
`twil-g*.json` edge orders); configuration files: `cfg/`; logs with time and memory: `logs/`. On the server only,
except the programs.

## Measurements

### 1. Products of interval constraints do not close the gap of the wide cell (00:00)

Contact cell of the candidate's graph at θ = 3/10 (42 edges in `[0.30, 0.76]`, 78 other pairs in `[−1, 0.30]`), degree
6 without two-point terms, invariant solves:

| multipliers | bound − `E*` |
|---|---|
| as in `tb2.py` (one interval constraint at a time, Gram determinant) | −0.042013 |
| + `(u − lo)(hi − u)` per variable (`box_products`) | −0.040353 |
| + the 12 products of constraints of two variables | −0.040293 |
| + all of these and the 8 products of three | −0.039859 |

The same for the cell with the 30 strong edges above 0.40: −0.0171 → −0.0161. So the loss on wide cells is not a
matter of the multipliers.

### 2. The two-point terms halve the gap of the wide cell; the degree does not matter there (00:05)

The cells of 8.5 of `STRATEGY.md` were solved without two-point terms. The enumeration's solves have them (`zonal` 12).

| cell of the candidate's graph, θ = 3/10 | degree 4 + two-point 12 | degree 6, none | degree 6 + two-point 12 | degree 6 + two-point 24 |
|---|---|---|---|---|
| whole cell (what the enumeration tests at level 16) | −0.044323 | −0.042013 | **−0.021042** | −0.021034 |
| every edge above 0.40 | | −0.004336 | **−0.003192** | |

Degree 8 was started and stopped unfinished (it needed the memory).

### 3. Which graphs will the enumeration leave? (00:05 to 00:25)

`samp30.py`, walks in the sublevel sets up to `E* + 0.12` (96,000 samples a level) and up to `E* + 0.16` (480,000 a
level): 130 and 422 graphs; number of graphs whose cell has a least energy within `g` of `E*`:

| `g` | 0.005 | 0.01 | 0.02 | 0.03 | 0.04 | 0.05 | 0.06 |
|---|---|---|---|---|---|---|---|
| first sample | 1 | 8 | 29 | 72 | 112 | 127 | 130 |
| second sample (five times the walks, one more level) | 1 | 8 | 29 | 73 | 146 | 249 | 333 |

The list below 0.02 did not change with five times the sampling. The lowest: 0 (the candidate's graph, 42 edges),
0.0067, 0.0070, 0.0071 (it without one, two, three of its weak edges: the minimiser has those pairs at the wall
0.30), 0.0087 (the graph of the second minimum, 40 edges), 0.0092, 0.0094, 0.0100, 0.0107, 0.0111 (three graphs), …

Whole cells as the enumeration will test them at level 16 (degree 6, two-point terms 12; graphs with a symmetry, so
that `tbsym.py` can solve them in minutes; rank = position in the order of least energy):

| rank | automorphisms | least energy − `E*` | bound − `E*` | gap | |
|---|---|---|---|---|---|
| 0 (candidate) | 24 | 0 | −0.021037 | 0.0210 | kept |
| 3 | 6 | 0.0071 | −0.002579 | 0.0097 | kept |
| 4 (second minimum) | 16 | 0.0087 | −0.007411 | 0.0161 | kept |
| 12 | 4 | 0.0113 | −0.000338 | 0.0116 | kept |
| 70 | 8 | 0.0292 | +0.014945 | 0.0143 | excluded |
| 87 | 8 | 0.0335 | +0.023544 | 0.0100 | excluded |
| 117 | 4 | 0.0439 | +0.035936 | 0.0080 | excluded |

So the level-16 test excludes a graph whose cell is about 0.012 to 0.016 or more above `E*`: of the sampled graphs
18 lie below 0.012 and 25 below 0.016.

### 4. Where the gap of the wide cell sits: the 24 soft edges (00:15)

Candidate's graph, θ = 3/10, second threshold `s` = 0.40; edge classes by value in `X*`: A 0.4725 (12), B 0.5785 (12),
R₁ 0.6081 (12), R₂ 0.6569 (6). "Typed high": in `[0.40, 0.76]`; "untyped": in `[0.30, 0.76]`. Degree 6, two-point 12.

| typed high | untyped | bound − `E*` |
|---|---|---|
| none | all | −0.021037 |
| A | B, R₁, R₂ | −0.014057 |
| B | A, R₁, R₂ | −0.014057 |
| R₁ | A, B, R₂ | −0.019758 |
| R₂ | A, B, R₁ | −0.020836 |
| B, R₁, R₂ | A | −0.012372 |
| A, R₁, R₂ | B | −0.012372 |
| A, B, R₂ | R₁ | −0.003859 |
| A, B, R₁ | R₂ | −0.003295 |
| all | none | −0.003192 |
| all, with `s` = 0.44 | none | **−0.000435** |
| A in `[0.30, 0.525]`, the others in `[0.525, 0.76]` | | −0.002720 |

A whole class in the twilight `[0.30, 0.40]`, the rest untyped: A or B +0.0396, R₁ +1.01, R₂ +0.66 (excluded).
Reading: the gap of the wide cell comes from the edges that are cheap to move (A, and B because the mirror copy lies
in the same cell): about 0.0008 per untyped soft edge, about 0.0001 per untyped stiff edge.

### 5. Twilight cells of two graphs that are not the candidate's (`twil.py`, `s` = 0.40; 00:20)

Second minimum's graph (rank 4, 16 automorphisms, 4 edge orbits): every edge above `s`: 0.0087; one edge of an
orbit in `[0.30, 0.40]`, the rest untyped: 0.0898, 0.0679, 0.0307 (stiff orbits), 0.0094 (the 8 edges at 0.4536).

Candidate's graph without one weak edge (rank 1, no symmetry, 41 edges): every edge above `s`: 0.0079; one edge in
the twilight: 0.1125 down to 0.0193 for the 31 stiffest edges, then 0.0147, 0.0119, 0.0114, 0.0102, 0.0090, 0.0077,
0.0077, 0.0069, 0.0067, 0.0067 (the minimiser of the whole cell has two edges at 0.34).

### 6. The candidate's own cell: shells around its two copies (`onion.py`; 00:22)

Shells 0.12, 0.15, 0.20, 0.25 and the whole cell `W` at θ = 3/10: 9 orbits of pairs under the 24 automorphisms; 16, 15,
12 and 12 slabs with a configuration. Least energies of the slabs of each shell, smallest first:

| shell | least energies − `E*` |
|---|---|
| 0.12 → 0.15 | 0.0033, 0.0039, 0.0042, 0.0046, 0.0058, 0.0068, 0.0079, 0.0080, 0.0093, 0.0106, 0.0173, 0.0214, 0.0254, 0.0313, 0.0423 |
| 0.15 → 0.20 | 0.0047, 0.0056, 0.0058, 0.0071, 0.0077, 0.0089, 0.0102, 0.0108, 0.0141, 0.0152, 0.0222, 0.0288, 0.0423, 0.0456, 0.0728 |
| 0.20 → 0.25 | 0.0069, 0.0093, 0.0107, 0.0114, 0.0167, 0.0172, 0.0179, 0.0230, 0.0262, 0.0346, 0.0461, 0.0653 |
| 0.25 → `W` | 0.0116, 0.0171, 0.0179, 0.0196, 0.0282, 0.0283, 0.0356, 0.0376, 0.0413, 0.0491, 0.0687, 0.0915 |

The softest slab of every shell is a pair at 0.0019 in `X*` pushed up (the full table: `logs/onion-th30.txt`).

### 7. Pilot solves of cells without symmetry (ended by 04:30 on 1 December)

16 labelled points, degree 6, two-point terms 12: 51,000 equations, 13.3 to 13.9 GB, 3.6 to 4.1 hours on one thread
next to 46 solves of the enumeration; all "Solved" at `10⁻⁸`.

| cell | least energy − `E*` | bound − `E*` (corrected) | |
|---|---|---|---|
| `onion-th3_10-k1-p0_1-hi`: softest slab between `ℋ_0.12` and `ℋ_0.15`, no cut at the saddle | 0.003338 | +0.003340 (+0.003329) | excluded, sharp |
| `g001-q_2_5_10_8_u`: lowest neighbour graph, the cell `Q_i` with its minimiser | 0.006650 | +0.003669 (+0.003618) | excluded, gap 0.0030 |
| `onion-th3_10-torn4-q5_11-r0.03`: lowest torn cell in all of `W` | 0.003212 | −0.014613 (−0.014648) | **not excluded**, gap 0.0178 |

The torn cell in all of `W` restricts two pairs and leaves the 24 soft edges wide: as weak as `W` itself (0.0008 per
untyped soft edge gives 0.019). Consequence: the torn cells stay inside `ℋ_0.12` (where they are sharp), and outside
`ℋ_0.12` the cover is by slabs without any cut at the saddle (the cover of Section 6 above), not by near-side slabs
plus torn cells. 43 of the 55 slabs are mapped to themselves by an automorphism and are solved with `tbsym.py`
(6.5 GB on the first). `onion.py least` gives the least energy of one cell to six digits (`logs/onion-least-th30.txt`).

### 8. Slabs without a cut at the saddle (from 04:32 on)

Shells 0.12, 0.15, 0.20, 0.25, 0.30, `W`: 16, 15, 12, 12, 11 slabs (66); beyond 0.30 every slab is at least 0.030 above
`E*` (`logs/onion-th30-shells30.txt`; eight shells: `logs/onion-th30-8shells.txt`).

| slab | least energy − `E*` | bound − `E*` | |
|---|---|---|---|
| first shell, swapped pair pushed up (`onion-th3_10-k1-p0_1-hi`, no symmetry) | 0.003338 | +0.003340 | sharp |
| first shell, pair at −0.445 pushed down (`onion-th3_10-b12_15-p0_8-lo`; `tbsym.py`, group of order 2: 26,058 of 51,000 equations, 12.4 GB, 58 min on one thread) | 0.003931 | +0.002614 | excluded, gap 0.0013 |
| fourth shell (0.25 → 0.30), the same pair (`onion-th3_10-b25_30-p0_8-lo`; 12.3 GB, 41 min on three threads) | 0.017109 | +0.008999 | excluded, gap 0.0081 |
| second shell (0.15 → 0.20), the same pair (`onion-th3_10-b15_20-p0_8-lo`; 48 min on two threads) | 0.005785 | +0.001096 | excluded thinly, gap 0.0047 |
| third shell (0.20 → 0.25), the same pair (`onion-th3_10-b20_25-p0_8-lo`; 45 min on two threads; ended 07:04) | 0.009260 | +0.002585 | excluded, gap 0.0067 |
| fourth shell, swapped pair pushed up, the softest slab of that shell (`onion-th3_10-b25_30-p0_1-hi`, no symmetry; 13.4 GB, 2 h 09 on three threads; ended 07:32) | 0.011610 | +0.010661 (+0.010624) | excluded, nearly sharp: gap 0.0009 |

Whole hull boxes at further radii (`onion-th3_10-hull<b>`, 1.3 GB and two minutes each), bound − `E*`: 0.12 −0.00096,
0.15 −0.00321, 0.16 −0.00431, 0.17 −0.00559, 0.18 −0.00646, 0.19 −0.00715, 0.20 −0.00782, 0.25 −0.01119, 0.30 −0.01476,
`W` −0.02104. The slab of the pair at −0.445 loses 41, 60, 60, 55 per cent of the loss of its outer hull in the shells
one to four; the slab of a swapped pair pushed up loses nothing in the first and 6 per cent in the fourth (it holds
one side of the saddle only). Slabs with a boundary at 0.17: `logs/onion-th30-shells17.txt`. A slab can be split at
such a boundary by itself, the other slabs of its shell staying as they are (argument in 10.5 (b) of `STRATEGY.md`).

07:37 to 07:41: started in the window of level 10 (its phase of degree 4, until about 10:00): the weak-edge slab of
the second shell (`onion-th3_10-b15_20-p0_4-lo`, four threads) and a chain of the symmetric slabs of the second shell
in the order of their least energies (`wchain.sh 104 3 0741 0920 sym:onion-th3_10-b15_20-p0_8-hi …-p0_5-hi …-p2_3-lo
…-p0_2-hi`); the configuration files of all ten remaining symmetric slabs of that shell are in `cfg/`. The queue was
restarted with four threads a cell and the cells of the other graphs first.

08:30: four more cells. Softest slab of the second shell (`onion-th3_10-b15_20-p0_1-hi`): least 0.004732, bound
+0.004589 (+0.004545): nearly sharp. Softest slab of the last shell (`onion-th3_10-b30_W-p0_8-lo`, 49 min): least
0.029946, bound +0.015649. The two cells cut to the near side (`…-b12_20-p0_1-hi-near-0.03`, `…-b25_W-p0_1-hi-near-0.03`,
four hours on one thread each): +0.003346 (+0.003317) against 0.003338, +0.011138 (+0.011084) against 0.011610.

08:37: `onion-th3_10-b15_20-p0_8-hi` (second shell, the pair at −0.445 pushed up; 44 min): least 0.0071, bound
**+0.000207**: excluded by 0.0002 only; it loses 0.0069 of the 0.0078 that its hull loses. Its two halves at the
radius 0.17 (`onion-th3_10-b15_17-p0_8-hi`, `onion-th3_10-b17_20-p0_8-hi`) were started at 08:39 in two chains; the
chains of 07:40 and 07:47 were ended by hand while idle to make room for them.

(the other cells are being measured; table in 10.6 of `STRATEGY.md`)

### 9. Exact certificates (from 07:54 on 1 December; account: 10.9 of `STRATEGY.md`)

`runcert.sh` on the six excluded cells without symmetry: the checker prints `B > target: PROVED` for each; certified
`B − Ẽ ≥` 0.003328552 (`onion-th3_10-k1-p0_1-hi`), 0.003615762 (`g001-q_2_5_10_8_u`), 0.004543448
(`onion-th3_10-b15_20-p0_1-hi`), 0.010622845 (`onion-th3_10-b25_30-p0_1-hi`), 0.003315854
(`…-b12_20-p0_1-hi-near-0.03`), 0.011081928 (`…-b25_W-p0_1-hi-near-0.03`); `1.2·10⁻⁵` to `5.6·10⁻⁵` below the solver's
bound. 708,608 integers and 5.5 MB each; creation 51 to 62 s and 0.7 GB, check 2.2 s and 90 MB. Files: `cert/`,
`logs/NAME.mkcert.log`, `logs/NAME.check.log`; lines `cert:` in `logs/queue.log`.

`symcert2.py` (two-point terms under a symmetry) on the hull `onion-th3_10-hull0.16` (group of order 24): solver
−0.004310, certified `Ẽ − B ≤ 0.004339787`; 1.3 GB, two minutes (`try/`). From 08:39 `runsym.sh` uses it.

## Slips

* 00:10 to 00:20 on 1 December: my helper `twil.py` ran without `OPENBLAS_NUM_THREADS=1` and its linear algebra spun
  on every core; with the batch of invariant solves the load was 90 to 110 for about ten minutes and the enumeration
  ran about a quarter slower in that time. All helpers set the variable now.
* 00:09: the invariant solves of graphs with 2 to 6 automorphisms need 3.5 to 5.5 GB each, not the 1.3 GB of the
  candidate's cells; with eight of them and two solves of degree 8 my processes reached 97.7 GiB together with the
  enumeration (the supervisor ends the enumeration at 114). I ended the two solves of degree 8 and stopped the batch
  from starting more. Pilots are now started one by one after adding up the memory.
* 00:40 and 00:46: 106 and 109 GiB in all (a third pilot started by hand; a solve of 6 GB started next to three
  pilots). Ended by me within minutes.
* 04:36: the queue, restarted with the limits meant for level 10 while level 9 still ran, started a pilot in a dip
  of the enumeration's memory: 109 GiB at 04:38. Ended by me after two minutes. `queue.sh` now reckons with the peak
  of the running level (cap or pool times solve size, from the master's command line) plus 14 GB for every
  `runcell.py` and 7 GB for every `tbsym.py` of this folder, and starts nothing while there is no master.

### 10. After the owner's word of 08:55 ("Do everything so that the confidence is rising as much as possible")

Account: 10.5 (b), 10.9, 10.10, 10.11 of `../STRATEGY.md` and `../PROOF-STATUS.md`. In short: torn cells corrected
from 23 to 29 (`onion.py` `torn_reps`, `make … tornall`; files `cfg/onion-th3_10-torn0-p*-q*-r0.03.json`); all 66
slabs written (`try/slabnames.txt`); hull boxes by radius (`make … hull`); exact cover checks; the cells of the 24
sampled neighbour graphs written (`try/mka.sh`, `try/acells.txt`); certificate sample of the enumeration
(`certsample/run1.log`: 106 of 106); production list `try/prodlist2.txt` (137 cells).

Sizes measured on 1 December for a slab with a symmetry of order two (26,058 reduced equations): `tbsym.py` 12.4 GB;
`symcert2.py` as first written 10.9 GB for 13 minutes (the reduction) and 6.0 to 6.4 GB during the solve (28 to
32 minutes on three threads); `symcert2.py` since 09:41 (equal rows found on the sparse matrix, pivoted QR for `R`
only, two BLAS threads): reduction 303 s and 1.9 GB. Checked on the hull 0.16 (group of order 24): both paths keep
the same 578 free columns and give identical reduced matrices (`try/redtest.py`). `SYMCERT2_DENSE=1` selects the
old path.

09:22: a list-building helper of mine (`try/prodlist2.py`, first version) had a loop that did not end; it ran for
two minutes on one core at normal priority before I ended it (two process numbers). Nothing else was affected.
