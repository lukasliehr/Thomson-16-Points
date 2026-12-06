> **Continuing this project? Start with [`HANDOFF.md`](HANDOFF.md)** (6 December 2026): the state, how to set up a
> server, restore the data and resume. An agent needs only that file and a description of the server (its Section 0).
> This README describes the programs as of 1 December 2026.

# N = 16 on S² (Thomson problem): strategy study of 27 and 28 November 2026, and the enumeration measured on 28 and 29 November

Everything computed here is floating point. Nothing in this folder is a certificate or a proof.

* **State of 1 December, 05:30: level 9 of the enumeration is complete** (3,809 kept states, the seven states of
  the candidate among them; 282 process-hours; the sample had said 3,114 ± 607), and level 10 runs since 05:13 (12,315
  candidate patterns; about a day).
* **State of 1 December, 04:55: the top of the proof at the threshold 3/10 is designed, and its first pilots are in**
  (Section 10 of `STRATEGY.md`; folder `top30/`). About 210 cells with 16 labelled points: for the candidate's own
  cell the inner certificates, 29 torn cells inside the hull 0.12 and 66 slabs in five shells outside it; for each
  of the about 24 other graphs that the enumeration should leave, one cell with its soft edges above 0.40 and one
  for each soft edge between 0.30 and 0.40. Three pilots of cells without symmetry have ended: the hardest cell of
  the lowest neighbour graph is excluded with a margin of 0.0037, the softest slab next to the inner hull is
  excluded with a sharp bound, and the torn cell taken in the whole wide cell is **not** excluded, which changed
  the cover of the candidate's cell to slabs without a cut at the saddle. The slabs of the outer shells are not
  measured yet; eleven cells are queued next to the enumeration (`top30/queue.sh`). Floating point; nothing is a
  certificate.
* **State of 30 November, 23:35: the enumeration is running.** On the owner's word the complete levels 9 to 16 at the
  contact threshold 3/10 were started on worldstream at 23:01 (run `T30`; about two weeks of the whole machine, up to
  four). A supervisor (`run/enum16-side/campaign.sh`) carries it from level to level and guards memory and disk.
  What runs, how to look, how to stop and continue: the first update of `STATE.md`. It delivers the kept states per
  level in floating point: not a proof, and the top of the proof at this threshold is not designed.
* **State of 30 November, 20:25: Section 9 of `STRATEGY.md`** — an attack on the computing time (folder `red/`), closed:
  no reduction was found and the estimate of Section 8 stands (10,000 to 15,000 process-hours for the levels 9 to 13).
  One new bound (a hybrid of high degree with sampled conditions) moves cells above `E*` that the enumeration keeps at
  8 points although they are far from the candidate, but the higher levels do not descend from those cells (a tenth
  of level 8, the cells within 0.05 of `E*`, carries 45, 64 and 90 % of the levels 10, 11, 12), and a solve of it
  costs more than it saves. The enumeration was complete to level 8 then; it was started beyond it at 23:01 (bullet above).
* `STRATEGY.md` — the result: candidate and landscape, analytic reductions as lemmas, the recommended CAP route with
  measured margins, counts and cost, pilot evidence, risks, first steps. **Section 7 (29 November): the enumeration up to
  12 labelled points with real solves; its gate is not met, and the counts and costs of Section 3.5 for the enumeration
  do not hold.** One changed enumeration (threshold 1/5, a first point of least degree, degree 6 as the deciding bound)
  has families in the thousands on the evidence of samples; its levels 13 to 16 were not run and the top of the proof is
  not available at that threshold (7.6, 7.7, 7.9). **Section 8 (29 November): the contact threshold was scanned between
  3/20 and 2/5, the driver got a mode with two degrees, a forecast mode and a memory cap, and the throughput of the
  machine was measured (about 40 processes are the fastest). State of 30 November, 07:05: real
  solves of degree 6 on random parts give about 1,500, 3,000 and 3,000 to 4,500 kept states at 8, 9 and 10 points, the
  same at θ = 1/5, 1/4 and 3/10 within the errors, and 2,300 ± 950 at 11 points at θ = 3/10; the forecast from solves of
  degree 4 is 14 to 31 % low at 9 and 10 points and does not rank the thresholds; with 13 points the family all but
  ends; the threshold chosen by the session is 3/10; the first complete level at that threshold, level 8, is done
  (1,809 kept states, among them the five of the candidate; 46 process-hours); the enumeration with real solves is
  reckoned at 10,000 to 15,000 process-hours for the levels 9 to 13 (up to about 25,000 if a second random part is
  right), and neither degree 8 on small patterns nor sub-patterns first lowers that. Nothing beyond level 8 is
  started: that waits for the owner's word.**
* `STATE.md` — what was run, what is still running on the server and how to stop it.
* `src/` — programs (below). `run/` — launchers used on the server (`tb.sh` one solve, `tbq.sh`/`tyq.sh` queues of
  `tbx.py`/`tby.py` solves, `symq.sh` queue of invariant solves, `enum16.sh`/`enum16x.sh` the enumeration of 28 November). `rec/` — records of all solves (one JSON file each;
  `*.sym.json`: invariant solves; a file of zero bytes was started and not finished). `logs/` — logs of the samplers and
  of the other programs. `rec/enum16/` — the enumeration: `solves.jsonl` (one line per solve of all its runs), the complete
  levels 1 to 7 (`level-L<k>.json`, `states-L<k>.jsonl`, `cands-L<k>.jsonl`), one sub-folder per other run (`thinA`: levels 8
  to 12 as specified, a random part; `B5`, `B6`, `M`, `C20`, `MC20`, `thinMC20`: the variants of Section 7.6), `side/`: samples
  of kept states, their solves at other degrees, least energies, the sampler's keys. `logs/enum16/` — its logs.
  `run/enum16-side/` — the small scripts of its side checks. `runs/` — small result files. `cfg/` — the configuration files of all cells.

Server twin: `worldstream:~/Extrapolation/N16` (same layout). Its `src/` also holds copies of programs of the feasibility
study that nothing here imports (`conf.py`, `emin_m.py`, `graphs.py`, `los.py`, `minclass.py`, `mk13.py`, `typed/`), and
`runs/chk/` holds two configuration files written to check `mkinv16.py` against the files in `cfg/`.
Interpreter: `~/N16/env/py/bin/python -B` (read only). Programs are started from `~/Extrapolation/N16/src`.

## Programs

| Program | Purpose |
|---|---|
| `geo16.py` | geometry: energy, gradient, Hessian modulo rotations, potentials, hole potential, contact graphs, automorphisms, matching of two configurations up to relabelling and reflection, least energy in a product cell (SLSQP) |
| `basics16.py` | Section 1 of the strategy: candidate, saddle, second minimum, the 43 stationary points of the earlier attack |
| `local16.py`, `pen16.py`, `orb16.py`, `side16.py` | local data at X*: rigidity constant, penalty threshold, Taylor coefficients, least energy on faces of boxes; for which (δ, c) the penalized energy has its minimum at X*; orbits of the symmetry group; least energies on the cells between the two copies |
| `tb2.py`, `tbx.py` | typed three-point bound on product cells of the Route G study (copies of `~/Extrapolation/ref/n11`). `tb2.py` has one change: key `minor_deg` (degree of the minorant identities) |
| `tby.py` | **new**: `tbx.py` plus (i) two-point (Delsarte) terms with PSD class matrices, keys `zonal`, `minor_deg`; (ii) variance blocks for classes of several points, key `var_blocks` (no gain, kept as a negative result). `tby.py selftest` checks the identities |
| `tbsym.py` | **new**: the same bound on a cell that is invariant under relabellings, restricted to invariant multipliers (50 orbits of triples instead of 560 for the group T); validated on the N = 11 box |
| `mk16.py` | configuration files of cells: boxes (also penalized), contact-graph cells with k labelled points, cells with a symmetric set of free points, slabs, two or three states per pair, two-point terms |
| `mkinv16.py`, `probe16.py` | **the cover between and around the two copies of G\*** (Section 3.4): configuration files of the hull, the middle cell, the near-side cells (penalized) and the torn cells; least energies on near-side cells, torn cells, slabs outside the hull and neighbour cells; `probe16.py` describes the configuration of least energy on a slab (how the relabelled copy of X\* was found) |
| `tp.py`, `tp16.py`, `lam16.py` | `tp.py`: copy of the untyped bound of the feasibility study (also supplies Legendre polynomials to `tby.py`); `tp16.py`: the same with the solution saved; `lam16.py`: slack budget of that solution on sample configurations |
| `graphs16.py`, `thscan16.py`, `bfs16.py` | contact graphs in sublevel sets: the sampler of FINDINGS, several thresholds at once, and the patterns of breadth-first chains |
| `bfskeys16.py`, `calib16.py` | the sampler of `bfs16.py` with the patterns saved; test whether the patterns that the extension pilots leave alive were met by the sampler (calibration of the count in Section 3.5) |
| `apriori16.py` | how much the a priori tests (LP slack, potentials, hole, slack budget) shrink the region |
| `oracle16.py`, `junk16.py` | least energy found in a cell; configurations of the bulk as sources of patterns to exclude |
| `ext16.py`, `minpat16.py` | one step of the breadth-first enumeration for a parent pattern of X* (all extensions: cells, least energies, table of the bounds); the minimal excluded pattern inside an excluded extension |
| `summ16.py`, `summsym.py` | tables of the records |
| `enum16.py` | **the enumeration (28 Nov)**: patterns (graph, closed points), sub-patterns, states of a breadth-first chain, the rule for the current point, canonical forms, backward steps; `python enum16.py` tests itself |
| `enum16nb.py` | the same sub-pattern test for a store of excluded patterns (numba); tests itself against `enum16.py` |
| `enum16solve.py` | one solve of the enumeration: the bound of `tby.py` on the cell of a pattern given by its key; with `ENUM16_SOLDIR=<folder>` in the environment the solver's solution of every excluding solve is kept there (what an exact certificate is made from) |
| `enum16run.py` | the driver: levels, decisions (solve / cover / infer), chains of sub-patterns, minimization of excluded patterns, the thinned continuation above the last complete level; `--stub` replaces the solver by a combinatorial rule (test of the machinery) |
| `enum16orc.py` | least energy found in the cell of a pattern (which kept patterns contain a configuration of low energy) |
| `enum16deg.py` | the cells of a list of patterns at another degree |
| `enum16samp.py` | the sampler of `bfs16.py` with the chain rule of `enum16.py` (the estimate of Section 3.5 for the families that are enumerated) |
| `enum16est.py` | estimates from a thinned run: kept states and kept patterns per level with the spread over four groups of seeds |
| `enum16sum.py` | tables: levels, solves by size, solver statuses, kept keys against the sampler, uniform samples of kept states, their comparison at other degrees and by least energy, bounds against least energies |
| `enum16run.py`, options of 29 November (Section 8) | `--D2 6`: a candidate that degree 4 keeps is solved with degree 6, which decides; `--tau-lo`, `--tau-hi`, `--trig-from`: where the second degree is spent; `--margins N:M,...`: a **forecast** run (degree 4 with negative margins imitates the family of degree 6; its exclusions are not bounds above E*); `--mem-gb`: cap for the memory of the running solves; `--big-threads`, `--big-gb`: threads for the large solves; since 30 November `--tau-lo` also takes a limit per number of labelled points (`"8:-0.025,9:-0.03,11:none"`) and `--big-threads` a number of threads per size of the solve (`"4.5:2,6.5:3"`: two threads from 4.5 GB, three from 6.5 GB); `--solves-read`: further files of solves; `--small2-D 8 --small2-n 7 [--small2-all]`: a sharper second degree on the small patterns; `--npoints`: a stand-in with fewer points for the tests (with `--stub` only). Since the evening of 29 November a pattern with all 16 points labelled is decided as "graph, every point closed" (the head of the file) |
| `run/enum16-side/stubtest3.py`, `thintest3.py` | tests of the driver with combinatorial rules in place of the solver on a stand-in with 6 or 7 points, where the last level (every point labelled) is reached: kept states against a direct search; thinned estimates against the complete run |
| `run/enum16-side/rebalance.sh` | hands the processes of a forecast run that has ended to another one (corrected on 29 November, 18:40: it waits until the old process is gone) |
| `run/enum16-side/restart.sh`, `after.sh` | `restart.sh RUN [COMMAND]`: stops a run gently, waits until its master process is gone, then runs COMMAND (the start with other numbers of processes); `after.sh RUN COMMAND`: runs COMMAND when the run has finished by itself (a higher last level, or a queued run) |
| `run/enum16-side/fcheck.py`, `side13.sh` | check of the forecast against real solves of degree 6: `fcheck.py states` compares the live kept states of two runs on the same random part, `fcheck.py margin` tabulates the outcome of degree 6 against the bound of degree 4 pattern by pattern; `side13.sh` solves the patterns of a level of a forecast run with degree 6 (files `enum/cal-*`) |
| `run/enum16-side/certpipe.py` | end-to-end test: a pattern of the enumeration → solve with the solution kept (`ENUM16_SOLDIR`) → certificate from the kept solution (`exact/mkcert.py --sol`) → exact check (`exact/check16.py`); on the server: `cd ~/Extrapolation/N16; ENUM16_THETA=3/10 ~/N16/env/py/bin/python -B run/enum16-side/certpipe.py enum/certtest/out KEY D [REFINE]` (REFINE: Newton steps of the repair, 0 = none) |
| `run/enum16-side/cal13-split.sh`, `queue-t25.sh` | one-offs of 29 November: the split of the check with 13 points into two instances, and the queued start of the real run at θ = 1/4 |
| `run/enum16-side/starchain.py`, `starhit.py` | the chain states that the candidate `X*` itself realizes, by level (combinatorics only, 2 minutes): the least size of any kept family; `starchain.py --dump FILE` writes their keys (on the server: `rec/enum16/starchain.json`), and `starhit.py FILE STATES...` counts the kept states of a run that are states of `X*` |
| `run/enum16-side/gaptest6.py`, `gap6.sh` | experiment of 30 November: are the candidates that their own solve of degree 6 excludes already excluded, by degree 6, on the sub-pattern with one or two points fewer (`gaptest6.py run`), and what would a rule "sub-patterns first" cost (`gaptest6.py table`); `gap6.sh` runs it on the server (files `enum/gap6-*`) |
| `run/enum16-side/skip6test.sh` | experiment of 30 November: the candidates that a run with `--tau-lo` kept without a solve of degree 6 are solved with degree 6 (files `enum/skip6-*`; table with `fcheck.py margin`) |
| `run/enum16-side/skipdist.py`, `levelcost.py` | tables from the records (30 November): `skipdist.py THETA RUNREC LEVEL...` the bounds of degree 4 of the candidates that a run kept, with what degree 6 says about them (from this the limit `--tau-lo` of a level is chosen); `levelcost.py SOLVES THETA LEVEL [FROM [TO]]` the solves of a level by kind, size, degree and threads with their core-hours (the level file of a run that was restarted within a level counts only its last session) |
| `run/enum16-side/seq-0250.sh`, `seq-0650.sh` | one-off hand-overs of 30 November on the server (logs `enum/seq-*.log`): 02:50 `thinT25` paused, the complete level 8 started, `thinT30` given 80 GB; 06:47 `thinT30` started again for the levels 12 and 13 with 42 cores, 94 GB, threads by size and the limit by level, after a second pass of its level 11 |
| `red/` (own `README.md`) | the attack on the computing time of 30 November (Section 9 of `STRATEGY.md`): a three-point bound of high degree with sampled conditions on the cells of the enumeration (`tq.py`: a kernel per class of the root; `tq3.py`: the hybrid with the typed features), a solver made for these programs (`tqb.py`), copies of the driver that take the bound as a degree `100 + K` (`runtq.sh`), and the tests of the ideas that did not work (`mixtest.py`, `boxtest.py`, `sbtest.py`, `rootdeg.py`), `lineage.py`, `orcsum.py`. Sampled conditions: weaker evidence than a solve of the enumeration; its own records, the production records are only read |
| `run/enum16-side/seq-1000.sh` | one-off memory guard of 30 November, 10:00 (log `enum/seq-1000.log`): stopped `thinP30b` when level 12 of `thinT30` was done; ended |
| `run/enum16-side/d8cover.py`, `patches.py`, `patch8.sh` | test of a sharper degree on small patterns: `d8cover.py` counts the kept states of a run that contain a small pattern excluded with degree 8; `patches.py` lists the local patches (the points nearest to each labelled point) of kept states, `patch8.sh` solves them with degree 8 (files `enum/patch-*`); `u30-then-patch.sh`: the one-off of 29 November that stopped `U30` after its level 6 |
| `run/enum16-side/speed16.py`, `benchpar.sh` | time of one solve with another linear solver, other settings or several threads; throughput of the machine with N copies of a solve at once |
| `run/enum16-side/mktop16.py`, `side12.sh` | invariant cells `C(a, b, c)` of the contact graph of X* for the top level at a lower threshold (solved with `tbsym.py`) |
| `run/enum16-side/scan2.sh`, `scan3.sh`, `scantable.py`, `side11.sh` | the threshold scan: thinned continuation with two degrees, thinned forecast run, the table of all runs, degree 6 on a sample of a level |
| `run/enum16-side/relax16.py`, `gaptest.py` | two experiments of 8.4 whose ideas were dropped (one certificate for all extensions of a state; smaller sub-patterns first) |

## Reproduce a number

    ssh worldstream
    cd ~/Extrapolation/N16/src
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
    P=~/N16/env/py/bin/python
    $P -B basics16.py                                   # landscape (1 min)
    $P -B mk16.py ../cfg box --centre star --delta 0.06 --pen 0.015     # writes ../cfg/box-star-d060-D6-c0150.json
    $P -B tbsym.py ../cfg/box-star-d060-D6-c0150.json > ../rec/box-star-d060-D6-c0150.sym.json   # 80 s, 1.9 GB
    $P -B summsym.py ../rec c0150
    $P -B tby.py ../cfg/graph-star-k08-bfs-D6.json --over D=4 --over zonal=12 --over minor_deg=12    # 12 s
    $P -B tby.py selftest
    $P -B mkinv16.py make ../cfg near -0.03 0.12 0.12 0.003          # the near-side cell N+ of Section 3.4
    $P -B tbsym.py ../cfg/near-r-30-d120-b120-D6-c0030.json > ../rec/near-r-30-d120-b120-D6-c0030.sym.json   # 70 s
    $P -B summsym.py ../rec near
    $P -B mkinv16.py torn 0.03 -0.03 0.12                            # least energies of the 23 torn cells (2 min)

## Reproduce a table of Section 7

    cd ~/Extrapolation/N16/src; P=~/N16/env/py/bin/python
    $P -B enum16.py; $P -B enum16nb.py                               # self tests
    $P -B enum16sum.py levels ../rec/enum16 ../rec/enum16/thinA       # the level tables of 7.3
    $P -B enum16est.py ../rec/enum16 7 ../rec/enum16/thinA            # estimates of states and patterns (some minutes)
    $P -B enum16est.py ../rec/enum16/MC20 7 ../rec/enum16/thinMC20 --root-mindeg
    $P -B enum16sum.py solves ../rec/enum16/solves.jsonl 2/5          # solves by size; `status` for the solver statuses
    S=../rec/enum16/side
    $P -B enum16sum.py compare $S/smp-A-L12.txt $S/deg-A-L12.jsonl $S/orc-A-L12.jsonl     # degree 6 on the sample of level 12
    $P -B enum16sum.py least $S/all-A-L12.txt $S/orc-A-L12.jsonl 1070370                  # least energies in the kept cells
    $P -B enum16sum.py sampler ../rec/enum16 $S/samp16.json           # kept keys against the keys the sampler met
    export ENUM16_THETA=1/5                                          # the files `*-V-*` belong to the run with the threshold 1/5
    $P -B enum16sum.py levels ../rec/enum16/MC20 ../rec/enum16/thinMC20
    $P -B enum16sum.py compare $S/smp-V-L12.txt $S/deg-V-L12.jsonl $S/orc-V-L12.jsonl     # degree 6 on its sample of level 12
    $P -B enum16sum.py cross $S/smp-V-L12.txt $S/deg-V-L12.jsonl $S/orc-V-L12.jsonl 6     # the same by least energy
    $P -B enum16sum.py least $S/all-V-L12.txt $S/orc-V-L12.jsonl 28307
    $P -B enum16sum.py check $S/deg-V-L12.jsonl 1/5 $S/orc-V-L12.jsonl                    # no bound above a least energy
    unset ENUM16_THETA
    cd ../run/enum16-side; R=../../rec/enum16                         # small scripts of the side checks
    $P -B cpuh.py                                                    # recorded CPU-hours by kind of solve
    $P -B degmargins.py $R/side/deg-V-L12.jsonl                      # margins of the solves of degree 6 on a sample
    $P -B anc.py $R/MC20 7 $R/thinMC20 --root-mindeg $R/side/smp-V-L12.txt:$R/side/deg-V-L12.jsonl   # descent of the live and of the sampled states (2 min)
    $P -B anc.py $R 7 $R/thinA $R/side/smp-A-L12.txt:$R/side/deg-A-L12.jsonl

## Reproduce a table of Section 8

    cd ~/Extrapolation/N16; P=~/N16/env/py/bin/python
    python3 run/enum16-side/scantable.py rec/enum16 "degree 4, 1/4:MC25" "two degrees, 1/5:T20:thinT20" "forecast, 1/5:P20:thinP20" "forecast, 3/10:P30:thinP30"
                                                                     # levels of a complete run and estimates of its thinned continuation
    (cd src; $P -B summsym.py ../rec top-; $P -B summsym.py ../rec th03)   # the top-level cells of 8.5
    for k in 08 09 10; do python3 run/enum16-side/fcheck.py states rec/enum16/thinT20/states-L$k.jsonl rec/enum16/thinP20/states-L$k.jsonl; done
                                                                     # real run against forecast on the same random part (8.3)
    python3 run/enum16-side/fcheck.py margin rec/enum16/solves.jsonl 1/5 10 -0.03    # degree 6 against the bound of degree 4, pattern by pattern (8.3)
    python3 run/enum16-side/starchain.py                             # the chain states of X* by level (8.1)
    $P -B run/enum16-side/starhit.py rec/enum16/starchain.json rec/enum16/T30/states-L0[4567].jsonl rec/enum16/thinT30/states-L*.jsonl enum/cal-P30-L13*.jsonl   # which kept states are states of X* (8.1)
    (cd src; ENUM16_THETA=3/10 $P -B ../run/enum16-side/gaptest6.py table ../rec/enum16/thinT30 9 ../enum/gap6-T30-L09.jsonl)   # sub-patterns first, with degree 6 (8.4)
    python3 run/enum16-side/fcheck.py margin rec/enum16/solves.jsonl,enum/skip6-thinT30.jsonl 3/10 9 -0.04   # the states kept without a solve of degree 6 (8.4)
    python3 run/enum16-side/d8cover.py rec/enum16/solves.jsonl 3/10 8 6 rec/enum16/T30/states-L0[67].jsonl rec/enum16/thinP30/states-L*.jsonl rec/enum16/thinP30b/states-L0[89].jsonl   # degree 8 on small patterns (8.4)
    cut -c1-300 rec/enum16/side/speed/par-9-D4-auto-t1-n*.jsonl       # the solves of the throughput benchmark (t10-*, tol-*, set-*: threads, tolerances, settings)
    run/enum16-side/benchpar.sh 9.000001111.292a8880c0c3662e8e2 4 auto "1 8 16 32 48 64" 1/5 1    # repeats it: fills the machine for 3 minutes
    cd run/enum16-side; ENUM16_THETA=1/5 $P -B speed16.py 10.0000000001.3839326778aa1aa3344a01f8 6 faer 4   # one solve with 4 threads

A forecast run: `run/enum16-side/scan3.sh P20 1/5 6 12 7:1.0,8:0.085,9:0.5` (thinned, above the complete forecast levels in
`rec/enum16/P20`); a run with two degrees: `run/enum16x.sh T20 7 7 --theta 1/5 --root-mindeg --D2 6`; with degree 8 as
the second degree up to 7 points: `run/enum16x.sh U30 16 7 --theta 3/10 --root-mindeg --D2 8 --mem-gb 30 --big-threads 2 --big-gb 3`;
real solves of degree 6 on the patterns with 13 points of a forecast run: `bash run/enum16-side/side13.sh 3/10 P30 13 4 2`.

The tests of the driver (no solver, any machine with Python 3; a few seconds to minutes each):

    cd run/enum16-side
    python3 -B stubtest3.py ../../src /tmp/t3 7 --root-mindeg --D2 6 --small2-D 8 --small2-n 6 --small2-all --tau-lo -0.04 --tau-hi -0.02
    python3 -B thintest3.py ../../src 7 4 4:1.0,5:0.5,6:0.5 40 --root-mindeg     # writes its work folders into the current directory

A run is started with `run/enum16.sh THREADS MAXLEVEL` (complete levels) or `run/enum16x.sh NAME THREADS MAXLEVEL [options]`
(a variant or a thinned continuation; `--thin 7:1.0,8:0.05,...` gives the probabilities per level); it stops gently when a
file `STOP` appears in its work folder `enum/NAME`. `--stub` replaces the solver by a combinatorial rule.
