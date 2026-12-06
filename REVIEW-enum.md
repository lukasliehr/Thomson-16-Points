# Review of the enumeration (ENUM): does it follow from the exclusions?

*1 December 2026. Independent reviewer session; I wrote none of the files under review. Scope as asked: assume that every
recorded exclusion is a true statement about its cell, and examine the logic around it. Reviewed: `STRATEGY.md` (2.1,
2.4, 3.1, 3.3, 7.2, 7.6, 8.4, 10.2, 10.3, 10.7), `src/enum16.py`, `src/enum16run.py`, `src/enum16solve.py`,
`src/enum16nb.py`, `run/enum16x.sh`, `run/enum16-side/campaign.sh` and its `levels.conf`, and the records of the run
`T30` as they stood on the server at 09:08 (levels 1 to 9 complete, level 10 running). The programs on the server are
byte-identical to the local ones (md5). Nothing was run on the server; I only listed and copied files from it.*

## Verdict

**Hole in the logic: no.** I found none, and the logic was not only read: the complete levels on record were checked
step by step with code of my own, and the whole scheme was checked against brute-force ground truth on small stand-ins.

Findings: **0 critical** (a hole), **2 medium** (ways in which the run could acquire a hole later without anybody
noticing; neither has happened), **4 low**, **3 notes**.

What "no" rests on, in one paragraph. If every exclusion is true, then for every minimizer with all inner products
below 19/25 a chain exists whose states are all kept (proof in "Answers", question 1); the cells are those the chain
argument needs; the test "contains a stored excluded pattern" is exactly cell inclusion; nothing but an excluding solve,
such an inclusion, or the rule of the first point ever drops a state; `--tau-lo`, `--tau-hi`, `--mincap`, `--postcap`
never drop anything. On the records: all 80,765 chain steps from the 6,446 kept states of levels 1 to 9 lead to a kept
state (9,770), or to a pattern that contains a pattern with an excluding solve on record, with a witness map found and
checked by my code (68,759), or are closings forbidden by the rule of the first point (2,236). Zero steps are
unaccounted for. The start of level 10 agrees too (below).

## Findings, most severe first

### M1 (medium, no effect so far). The programs that define a solve are not pinned, and a record does not say which code made it

* *Where.* `src/enum16run.py:507` (pool with the start method "spawn" and `maxtasksperchild`), `levels.conf`
  (`TPC[10..16]=1`), `src/enum16solve.py:66-91`, `enum16run.py:619-638` (`load_solves`).
* *What.* From level 10 on every solve runs in a fresh process that imports `enum16solve.py`, `enum16.py`, `tby.py`,
  `tbx.py`, `tb2.py` from `src/` as they are on the disk at that moment. `STATE.md` says so, but names only a
  half-written file as the danger. The danger for the proof is a *complete* file with another meaning: a change to
  `make_cfg`, `TOP`, `MARGIN`, `classify` or to the model changes what "excluded" means for all later solves of the run.
  A record in `solves.jsonl` carries key, degree, zonal, theta, tol, status and values, nothing that identifies the
  code, and `load_solves` mixes records made before and after.
* *Why it is not hypothetical.* Other sessions work in this tree while the run goes on: `top30/runcell.py:20-24` and
  `top30/certsample.py:29-30` import `enum16solve`, `tby`, `tb2` from the same `src/`, and files in `top30/` were
  being changed this morning (the latest at 09:33). One convenience edit in `src/` for the top would silently enter the
  enumeration. The run lasts weeks.
* *State now.* Nothing has happened: on the server `tby.py`, `tbx.py`, `tb2.py` date from 28 Nov, `enum16.py` from
  28 Nov, `enum16solve.py` from 29 Nov 20:38, `enum16run.py` from 30 Nov 06:12. The records at θ = 3/10 begin on 29 Nov
  09:06, before the last change of `enum16solve.py`; 14 patterns were solved both before and after that change and
  their corrected bounds agree to the last digit, so that change did not alter cell or model.
* *Repair.* Run from a copy of `src/` that belongs to the run and is read-only (workers import from the folder of the
  main script), or write the sha256 of the five files into every record and into `run.log` at each start and refuse
  to absorb records with another hash. Either can be done at the next start of a level.

### M2 (medium, no effect so far). Finished levels are trusted because their files exist; the settings they were made with are neither recorded nor checked

* *Where.* `enum16run.py:986-1002` (`load_level`), `971-979` (the files are written in place, no temporary file, no
  fsync), `1083-1104` (`main`), `campaign.sh` (`read_conf`, `start_level`).
* *What.* `load_level` needs only that `states-L<k>.jsonl` and `level-L<k>.json` exist. It does not compare the number
  of lines with `kept_states`, and the level file does not record `theta`, `root_mindeg`, `D`, `D2`, `zonal`. So:
  1. *Settings.* `COMMON` in `levels.conf` holds `--theta 3/10 --root-mindeg` and is read anew before every start; the
     file is edited by hand during the run (it was, on 1 Dec, for `MEM[10]` and `--tau-lo`). A slip in `--theta` makes
     the next level continue from the states of 3/10 with the solves of another threshold. Nothing notices: the
     supervisor's check after a level looks for states of `X*`, whose graph is the same at every threshold between
     0.0019 and 0.4725.
  2. *Truncation.* After a crash of the machine within seconds of the end of a level the states file can be shorter
     than it was written while the level file exists. The next start continues from the truncated level.
* *Repair.* Write `theta`, `root_mindeg`, `D`, `D2`, `zonal` and the number (or a hash) of the kept states into
  `level-L<k>.json` and verify them in `load_level`; write through a temporary file and `os.replace`. Independently:
  run `review-enum/t1_closure.py` after every level (below). It detects both cases, because steps from the level
  before would end in states that are neither kept nor excluded.

### L1 (low). A solver status alone can exclude, with no bound: "PrimalInfeasible", which also matches "AlmostPrimalInfeasible"

`enum16solve.py:55-56`: any status that contains `PrimalInfeasible` is an exclusion whatever the corrected bound.
Clarabel's `AlmostPrimalInfeasible` (infeasibility detected at reduced tolerances only) matches. The only such record
in `solves.jsonl` is of this kind: θ = 2/5, key `7.0000000.102040810203f`, 28 Nov, corrected bound `E* − 91.9`, counted
as excluded. At θ = 3/10 there is none among 37,229 records, so the run is not affected yet. (The direction is right:
the program handed to the solver is the moment side, `tb2.py:554-556`, so primal infeasible means an empty
relaxation.) *Repair:* count `Almost…` as not excluded, or accept such a solve only when a bound computed from the
returned ray exceeds `E*`; list the records with note `inf` for the certificate step.

### L2 (low; outside the assumption, stated because question 4 asks). 18 % of the exclusions rest on solves that did not converge

At θ = 3/10, degrees 4 and 6: 13,417 excluding solves, 10,981 with status Solved, 2,434 NumericalError, 2
InsufficientProgress; none at the time limit, none after an error. `classify` excludes on the corrected bound whatever
the status (`enum16solve.py:61-62`). Of these 2,436 solves, 2,400 have a bounded value: their primal value lies
3·10⁻⁵ to 6·10⁻⁴ above the corrected bound and above `E* + 10⁻⁴` in every case, so they are near-converged, not
garbage; 47 have a margin below 10⁻³ (the smallest margin of any exclusion is 1.1·10⁻⁴). The other 36 have corrected
bounds above `E* + 10` (unbounded relaxations). Of the 5,454 excluded patterns that my witness search used for the
68,759 dropped steps of levels 1 to 9, 670 have such a status. What follows for the run: an exclusion of a low level
that fails its exact certificate later re-opens every step that was dropped through it. The certificates of the
excluding solves of the finished levels cost seconds each and can be made while the run goes on; that is the only
protection against learning this after weeks. (By `STATE.md`, 3,735 of the excluding solves that were on record on
30 Nov have no kept solution and would have to be solved again first.)

### L3 (low). The supervisor's check of the candidate fires only when *no* state of `X*` is kept

`campaign.sh:134-147` (`after_level`): alarm iff the count is zero. Level 9 holds seven states of `X*` (six for a first
point of least degree); the loss of six would pass. *Repair:* require every state of `starchain.json` of that level
for a first point of least degree, or run `review-enum/t2_chains.py` (it does that with code independent of
`enum16.py`, and also for the second minimum).

### L4 (low, text only). Lemma 11 (b), (c) and the sentence of 3.3 that uses them are for θ = 2/5

`STRATEGY.md:519`: "Graphs with a vertex of degree 9 or with ten independent vertices need no certificate (Lemma 11)."
At θ = 3/10 contact neighbours lie up to 72.54° away, not 66.42°. The computation of (b) then gives
`cos φ < (0.76 − 0.76·0.3)/(sin 40.54° sin 72.54°) = 0.858`, `φ > 30.9°`: at most 11 neighbours, not 8. (c) becomes
"at most 8 points pairwise not in contact" (nine points have two within 70.53°). **The program uses neither** (no such
rule in `ext_sets`, `ext_uncovered`, `may_close`; every set `S` is generated), so the run is not affected; the written
proof must not quote the lemma at 3/10 as it stands.

### Notes

* **N1. `--mincap 7` and `--postcap 8` rest on no lemma.** They are size limits of two optional searches for *smaller*
  excluded patterns (`maybe_min`, `enum16run.py:601`; `PostJob.advance`, `:367`). Each pattern they add to the store
  has its own excluding solve; they cannot drop a state.
* **N2. The driver does not record the witness of an extension that "contains a stored pattern"** (only the count
  `table_cover`; `cands-L<k>.jsonl` has `by` for candidates only). The table of 3.3 "with one witness per entry" can be
  regenerated: `t1_closure.py` finds and checks one for each dropped step of levels 1 to 9 in a few minutes.
* **N3. "`F₁₆` is exactly the set of graphs whose whole cell the bound does not exclude" (10.3)** and "a state is kept
  iff its own pattern is not excluded" (head of the driver) presuppose that the numerical bound is monotone under
  sub-patterns. Soundness uses only the other direction. `F₁₆` has to be read from the kept states of level 16 with
  every point closed, not predicted.

## Answers to the six questions

**1. Completeness of the chain: holds.** Let `X` be a minimizer with all inner products below 19/25, `G` its contact
graph, `r` a vertex of least degree. Claim: at every moment `X` realizes a kept state `(H, c, v, r)`: points labelled
with contact pattern `H`, the points of `c` have no unlabelled contact neighbour, `v` is labelled and not in `c` (or
`v = −1` and all are in `c`). Start: one point, kept at level 1. Step, from a realized kept state:
(i) `v ≥ 0` and `v` has an unlabelled contact neighbour `w`: label it; its labelled contact neighbours form a set
`S ∋ v` without closed points; the driver generates the extension for *every* such `S` (`ext_sets`, `enum16.py:296`;
`ext_uncovered`, `enum16nb.py:107`), with the same `v`.
(ii) `v ≥ 0` without one: `v` is truly closed; the driver generates exactly one closing, with a next current point of
its choosing (`close_state`); any choice is realized by `X`. With `--root-mindeg` the closing is dropped iff `v ≠ r`,
`r` is closed and `deg_H(v) < deg_H(r)` (`may_close`, `enum16run.py:790`); for closed points the degree in `H` is the
degree in `G`, so this cannot happen when `r` has least degree. **That is the only consequence the program draws from
the choice of the first point**; nothing is assumed of other labelled or of unlabelled points, and the cells do not
know the first point.
(iii) `v = −1`, fewer than 16 labelled: the labelled points are a union of components; any unlabelled point has
`S = ∅`; the driver generates that extension and makes the new point current.
In each case `X` lies in the cell of the new pattern, so the pattern is not excluded, and the driver keeps a candidate
unless its pattern has an excluding solve, contains a pattern that has one, or (ii). After at most 31 steps `X`
realizes a kept state of level 16 with every point closed. Disconnected graphs are covered by (iii); there is no
separate treatment and none is needed. No use is made of Lemma 11.

**2. The cell (`make_cfg`, `enum16solve.py:35`): correct.** Labelled pairs `[θ, 19/25]` or `[−1, θ]`, unlabelled to
closed `[−1, θ]`, unlabelled to open and unlabelled to unlabelled `[−1, 19/25]`; I printed it for sample keys,
including 15 and 16 labelled points. Closed flags arise in three places, each justified: the closing step; `sub`
(`enum16.py:156`: a closed point stays closed in a sub-pattern only if all its neighbours are in it); and "every point
closed" when all 16 are labelled. The minimization only opens closed points.

**3. Pruning by stored patterns: valid, and the code tests exactly the valid condition.** `M` is used against `P` iff
there is an injective map that preserves edges and non-edges and sends each closed point of `M` to a closed point of
`P` of the same degree (`enum16.py:215`, `enum16nb.py:23`). That is cell inclusion: the points of `P` outside the
image, labelled or not, play the unlabelled class of `M`, and a closed point of `M` must have none of them in contact.
The restriction to maps through the new or the newly closed point (`mode`, `f`, `bchk`) only makes the test find
less; it cannot make it find a wrong inclusion. *Keys:* a key spells out `n`, the colours and all adjacency bits, so two
different patterns cannot share one. Two keys for one pattern would only cost a second solve (every look-up by key is
a keep-or-solve decision), also where the first point is coloured; and it does not happen (test T0, and no two kept
states of a level are isomorphic).

**4. What is kept, what is excluded.** Excluded: status Solved with corrected bound above `E* + 10⁻⁴`; any other status
with the corrected bound above it (L2); a status containing `PrimalInfeasible` (L1). Kept: everything else. A solver
error (an exception) always keeps; a solve stopped by the time limit of three hours is treated like any other status
that is not Solved. `--tau-lo` keeps a candidate without its solve of
degree 6 (`skip2`, `:549`); `--tau-hi` asks for a solve of degree 6 on a sub-pattern (`trig2`, `:561`); neither can
discard. "infer" and "infer6" keep. The counter `close|X|wlog` is a counter only: the pattern is not marked excluded
and nothing is stored (`:842-844`). In the records every candidate pattern of levels 1 to 9 has a decision, the kept
patterns are exactly those decided "A", all 5,012 candidates excluded "by solve" have an excluding record, and all 442
witnesses the driver wrote down are valid (T6).

**5. Symmetry and relabelling: valid.** Isomorphic patterns have the same cell up to names; the unlabelled points are
exchangeable; a mirror image has the same Gram matrix, hence the same graph and the same chains (checked literally on
334 configurations); the first point of least degree is a choice among the points of one configuration; the tie-break
for the next current point is a choice among admissible ones.

**6. Anything else.** M1, M2. And: the argument is for minimizers with all inner products below 19/25 (Lemma 2 (ii),
not reviewed), and "excluded" must mean energy above an upper bound of the minimum (it does: `E* + 10⁻⁴`).

## What I verified, and how

All scripts are in `review-enum/` (standard library only). `rv.py` is my own code: it parses keys as text, decides
isomorphism by an invariant plus an explicit bijection, and sub-patterns by an explicit map that a separate function
checks. It imports nothing from `src/`. Outputs: `review-enum/RESULTS.txt`. Data: `review-enum/data/` (copy of the
server files of 09:08: `solves.jsonl` with 85,266 lines, `T30/`, `run.log`).

| Test | What | Result |
|---|---|---|
| T1 `t1_closure.py data T30 3/10 9` | every chain step from every kept state of levels 1 to 9: kept, or contains a pattern with an excluding solve (witness found and checked), or forbidden by the rule of the first point | 6,446 states; closings 2,460 kept / 1,750 excluded / 2,236 rule; extensions 7,310 kept / 67,009 excluded; **0 unaccounted**; every witness is a solve recorded before the level ended; no kept state contains a pattern excluded before its level ended |
| T5 `t5_extcover.py`, `t5b_candidates.py` | the driver's counts at the start of levels 8, 9 and **10** against my own count on the same extensions | extensions 12,928 / 58,792 / 183,048; containing a stored pattern 9,393 / 48,969 / 163,399; candidate states 2,042 / 6,179 / 13,525; candidate patterns 1,873 / 5,591 / 12,315: **all equal**. So the compiled test neither missed nor invented a sub-pattern on 254,768 real cases |
| T6 `t6_witnesses.py` | the witnesses and exclusions the driver recorded for candidates | 442 witnesses valid, each with its own excluding solve; 5,012 of 5,012 have a record |
| T0 `t0_canon.py` | `enum16.canon` and `enum16.embeds` against my isomorphism test and brute force, on random graphs, graphs with many twins, disjoint copies, circulants, Petersen, icosahedron, up to 16 vertices and 8 colours | 279,000 relabellings: keys invariant; 93,000 pairs: equal keys ⇔ isomorphic; 93,000 sub-pattern pairs agree, rooted variants included |
| T2 `t2_chains.py` | chains on configurations, followed with my code: `X*` and the second minimum (found by my own minimization), 332 snapshots of descents (334 configurations with 107 different contact graphs, `E − E*` up to 0.99), each in two numberings; mirror images | **every state of `X*` up to level 9 is kept** (1, 1, 2, 2, 1, 2, 2, 4, 6 states per level for a first point of least degree); no state anywhere that is neither kept nor excluded; 1,586 random perturbations of `X*` within `E* + 10⁻⁴` all have the graph of `X*` |
| T4 (`--probe`) | every excluding solve at 3/10 (13,416 patterns) against each of the 334 configurations as a whole: a configuration inside the cell with energy below the recorded bound would refute the exclusion | 0 violations; no excluded pattern contains `X*` |
| T3 `t3_stub.py`, `t3b_bruteforce.py`, `t3c_custom.py` | the unmodified driver with combinatorial rules in place of the solver on 6, 7, 8 points, last level included; final list against **all labelled graphs** on 6 and 7 vertices (2 million), with the driver's rules and with two rule sets of mine under which disconnected graphs and graphs with unequal degrees survive; with and without `--root-mindeg`, `--D2`, `--tau-*`, other `--gap`, `--mincap`, `--postcap` | final list = ground truth in every run (3, 20, 9, 39, 39, 63 graphs; 7, 7 and 10 of them disconnected in the last three runs); closure holes 0 |
| provenance `solves_stats.py` | which records the run absorbs | at 3/10: all 37,229 records were written by the driver itself (tags full, full6, chain, chain6, trial, post), tol 10⁻⁸, zonal 12; no stub record; verdict of every record equals `classify(status, bound)`; 33 patterns solved twice, verdicts and bounds identical; none excluded at degree 4 and kept at degree 6 |
| run log | settings of all four sessions of `T30` | θ = 3/10, `--root-mindeg`, D 4, D2 6, no sampling, no thinning, in each; level files: `sample_fraction` 1.0 |

T1 is in effect a checker of the table of 3.3. It takes a few minutes for levels 1 to 9 and can be repeated after
each level (level `L`: copy `rec/enum16/T30/*`, `solves.jsonl`, `enum/T30/run.log` into `review-enum/data/`, then
`python3 t1_closure.py data T30 3/10 L L-1 L`).

## What I could not check

* **Whether the exclusions are true**: the solver, the corrected bound, the exact certificates, `exact/`. Assumed, as
  asked. T2 and T4 are weak probes of it, nothing more: only 4 of the 334 configurations met an excluded pattern on
  their chains up to nine points, and low-energy configurations in unusual cells are what would test an exclusion; I
  have none beyond descents towards the two minima.
* **Lemma 2 (ii)** (inner products below 19/25) and the value of `E*`: taken as given.
* **Levels 10 to 16.** Level 10 was running; only its start could be checked. The code path for 16 labelled points has
  never run on real data; I checked it by reading and on stand-ins with 6 to 8 points.
* **The compiled sub-pattern test above 10 points.** It agrees exactly on all real cases with 8, 9 and 10 points and
  the code does not depend on the size, but I ran nothing on the server, so nothing larger was compared.
* **The versions of the driver that computed levels 1 to 8** (the file was changed on 30 Nov 06:12). Their output was
  checked instead (T1).
* **The thinning code** (`--thin`, `valid`, `canon_pred`, `predecessors`): not used by this run, not reviewed.
* **The top of the proof** (CELL, IN, LOC) and whether `F₁₆` will be small.
