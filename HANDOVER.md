# N = 16 on S²: handover of 1 December 2026 — how to direct the rest

*Written by the session that designed the route and started the runs (model Fable 5.2), at the owner's wish that the
remaining work, which is mainly computing, can be directed by another model. Read this file first, then
`PROOF-STATUS.md` (one line per statement of the proof). The long account is `STRATEGY.md` (Section 10 for the top of
the proof); the history of the runs is `STATE.md`. Everything computed is floating point except what the exact
checker prints; nothing has been read by a person; nothing is formalized.*

## 1. Where the project stands

Goal: a computer-assisted proof that the tetrahedral configuration `X*` is the only minimizer of the Coulomb energy
of 16 points on the sphere. The proof has four machine parts and a few written ones:

1. **The enumeration** (statement ENUM): running on the server `worldstream` since 30 November, levels 9 to 16 at the
   contact threshold 3/10, under a supervisor that needs no session. Levels 1 to 9 are complete; level 10 runs and
   should end in the evening of 2 December; the whole run is expected to take two to four weeks. **This is the long
   pole and the largest risk** (the sizes of the levels 11 to 13 are forecasts). It ends with a list `F₁₆` of graphs.
2. **The top** (statement CELL): the cell of every graph of `F₁₆` has to be covered by cells that are excluded, each
   with an exact certificate. The covers are designed and checked exactly: 96 cells for the candidate's own graph,
   119 cells for the 24 other graphs that sampling expects in `F₁₆`. About 20 cells are solved; the rest is queued or
   waits for free memory. Every cell solved so far is excluded.
3. **Exact certificates** of all exclusions: a program turns a solver solution into a certificate and a checker in
   rational arithmetic accepts it. This runs now for the 14,000 excluding solves of the finished levels.
4. **Inner certificates** around `X*`: done, exact.

Three independent reviews on 1 December found no hole in the enumeration's logic, no soundness error in the exact
checker, and no hole in the covers (`REVIEW-enum.md`, `exact/REVIEW.md`, `REVIEW-cover.md`; summary in 10.12 of
`STRATEGY.md`).

**What is left is mostly: keep the three jobs running, read their results, split a cell when one fails, and do a
fixed check after every level.** Section 7 lists what is not routine.

## 2. Rules that must not be broken

* **Memory.** The server has 125 GiB; the owner allows this project all cores and up to 115 GB. The supervisor ends
  the enumeration's master if the account's processes reach 114 GiB. Several times a job started by hand came within
  a few GiB of that. **Start cells of the top only through `requeue.sh`, `winfill.py`, `window.sh`/`wchain.sh` or
  `queue.sh`**, which look at the memory first; never start a solve by hand next to them. Small helpers (under 1 GB,
  one thread, `nice -n 19`) are fine.
* **`src/` on the server is read-only on purpose** (every solve of the enumeration imports its programs from there
  when it starts). Do not change it while the enumeration runs. `bash ~/Extrapolation/N16/run/enum16-side/srccheck.sh`
  must say "src unchanged".
* **Do not edit the line `COMMON` of `enum/campaign-T30/levels.conf`.** The lines `MEM[...]` may be changed (then
  `touch enum/campaign-T30/RECONF`), but there is no need to.
* **Stop processes by their process number only** (list them with one command, end them with another that names the
  numbers). Never `pkill` by a pattern: other users and other projects run on the machine.
* **Server access:** `ssh -o BatchMode=yes worldstream '<command>'`; detached jobs with `ssh -n -f worldstream
  '... setsid nohup ... > /dev/null 2>&1 < /dev/null &'`. Never type a password; if the host key has changed, stop
  and tell the owner. Work only under `~/Extrapolation/N16`; other folders belong to other projects.
* **No subagents and no new sessions** (the owner's word of 1 December): do the work in the session itself.
* **Say only what was checked.** A number from the solver is evidence; "certified" means that `check16.py` printed
  `B > target: PROVED` with the option `--plain`. Report failures as failures.

## 3. The routine

One command shows everything (run it from `N16/` on the local machine):

    ssh -o BatchMode=yes worldstream 'cd ~/Extrapolation/N16 && date && ls enum/campaign-T30/ALARM* 2>/dev/null; cut -c1-260 enum/campaign-T30/status; tail -n 3 enum/campaign-T30/campaign.log | cut -c1-200; echo; tail -n 5 top30/logs/queue.log | cut -c1-200; echo; tail -n 1 cert/certall.log; tail -n 1 cert/resolve.log; cat cert/FAILED.txt 2>/dev/null | head; echo; cd top30 && bash capcheck.sh; python3 topstatus.py | tail -n 28; ps -u lukas -o rss= | awk "{s += \$1} END {printf \"account %.1f GiB\n\", s / 1048576}"'

What "normal" looks like: no file `ALARM`, `ALARM-SRC` or `cert/FAILED.txt`; the status line of the enumeration is
less than a few minutes old and its counts move; the account holds 85 to 108 GiB; `topstatus.py` says every cover is
VERIFIED and the number of CERTIFIED cells grows. To wait for news without polling, `bash top30/watchc.sh N [HOURS]`
(local, in the background) returns when N more cells have a record, or an alarm file or a failed certificate
appears, or after HOURS (default 4).

After reading results, write them down: a line in the list at the end of `PROOF-STATUS.md`, and the table of 10.6
in `STRATEGY.md` if a cell behaved unexpectedly. Keep `STATE.md`'s first block current (what runs, process numbers).

## 4. Events and what to do

| Event | What to do |
|---|---|
| **A level of the enumeration has ended** (`campaign.log`: "level L ... kept ..."; the supervisor starts the next one by itself) | (1) On the local machine: `bash run/enum16-side/audit-level.sh L`. Expected: `HOLES: 0`, `PROBLEMS: 0`, no `FALSE-EXCLUSION`, "src unchanged", the `COMMON` line unchanged. Anything else: `touch ~/Extrapolation/N16/enum/campaign-T30/HOLD` on the server (no further level starts) and tell the owner. (2) Start the certification again for the new solves (command in Section 6). (3) Twenty minutes after the next level has started: `cd ~/Extrapolation/N16/top30 && python3 winfill.py`, read what it would do, then `python3 winfill.py go` (Section 5). (4) **The cap of the new level.** When a level starts while cells of the top hold memory, the supervisor gives the master a smaller memory cap for as long as that master runs (it logs "only … GiB are available … cap … in place of …"). That does not matter in the first phase (degree 4), but it would slow the whole second phase. So: when the phase of degree 4 is nearly over (some hours after the start; `bash ~/Extrapolation/N16/top30/capcheck.sh` says how many such requests are queued), run `capcheck.sh`, and if it prints ADVICE, `touch ~/Extrapolation/N16/enum/campaign-T30/RECONF` once: the level stops gently and starts again within minutes with the cap of `levels.conf`. Check with `capcheck.sh` afterwards. (5) Note the level's numbers (kept states, patterns, graphs, process-hours, hours) in `PROOF-STATUS.md` and compare with Section 6. |
| **File `enum/campaign-T30/ALARM`** | Read it and the end of `campaign.log`. *Memory guard* ("the memory guard has ended the master"): the supervisor has lowered the cap and started the level again by itself; find out which job of yours took the memory and do not repeat it; after three such events it gives up. *Stall or unexpected end:* it restarts up to three times by itself. *"the supervisor ends and nothing runs":* find the cause in `enum/T30/run.log`, then start the supervisor again (Section 6). *The candidate is missing after a level:* do not continue; tell the owner. Rename the file `ALARM` to `ALARM.seen-<date>` when it is dealt with, or the waiter returns at once. |
| **File `enum/campaign-T30/ALARM-SRC`** | A program of `src/` has changed. Find out which and when (`ls -l`), put the pinned version back if you can prove which it was, and tell the owner: solves made in between may have to be repeated. |
| **`cert/FAILED.txt` has a line** | An exclusion of the enumeration did not become a certificate. Do not delete the line. Solve that pattern again with more accuracy: on the server, in `src/`, `ENUM16_THETA=3/10 ~/N16/env/py/bin/python -B enum16solve.py KEY D 12 1e-10` (prints the record; under 2 GB up to 10 points). If its corrected bound (`safe`) is clearly above `1e-4`, the certificate from that solution should pass; if the pattern is in truth not excluded, the enumeration has dropped states it should have kept: `touch enum/campaign-T30/HOLD` and tell the owner. |
| **`topstatus.py`: a cell is NOT EXCLUDED** | Split it (Section 5), check the cover, `bash requeue.sh`. |
| **A whole cell `gNNN-whole` of `cover/extra.txt` is certified** (check log: PROVED; added 1 Dec 13:45, owner's word "do the most efficient thing") | In `try/acells.txt` replace all lines `gNNN-…` by one line `gNNN-whole GROUP EPS EPS` (back the file up first). `python3 topstatus.py` must show `graph gNNN: cover VERIFIED; 1 cells: 1 CERTIFIED`. Then `bash requeue.sh`, and copy `try/acells.txt` to the local folder. A whole cell that fails needs nothing: the graph's own cells follow it in the queue. |
| **`topstatus.py`: a cell is "solved" but not CERTIFIED** | `bash certtop.sh` on the server (in `top30/`); a cell with a symmetry that was solved before 1 December 08:39 is solved again by `requeue.sh`. |
| **A cell's process has gone and left no record** (`logs/NAME.err` ends with a signal or an error) | Usually a guard ended it for memory (`logs/queue.log` says so): `bash requeue.sh` starts it again. If it failed twice by itself (time limit of six hours, solver error): split the cell. |
| **`logs/queue.log`: "queue done"**, or nothing is left in the queue | `bash requeue.sh` (it lists what is left from the cover files). If `topstatus.py` says "THE TOP IS DONE", nothing is left for these graphs. |
| **Level 10 has ended and the queue is still long** | Nothing to change: from level 11 on the queue starts a cell only when the enumeration's cap leaves room (one cell with a symmetry at a time); the cells without symmetry go into the windows with `winfill.py`. |
| **The machine was rebooted** | Nothing restarts by itself. Start the supervisor (Section 6), then `bash requeue.sh`, then the certification. Lost: the solves that were running. |
| **Level 16 has ended** | Section 8. |

## 5. The top: cells, splitting, windows

**Files** (server, `~/Extrapolation/N16/top30/`; the local folder has copies of the programs and of `cfg/`):
`cfg/NAME.json` the cell; `rec/NAME.json` or `rec/NAME.sym.json` the solver's record; `sol/NAME.npz` the kept solution
(cells without symmetry); `cert/NAME.cert.json.gz` and `cert/NAME.report.json` the certificate and the checker's
report; `logs/NAME.err` time and memory; `logs/queue.log` everything the queue, the windows and the certificate
scripts did. `cover/candidate.txt`, `cover/boxes.txt`: the cover of the candidate's cell; `try/acells.txt`: the cells
of the 24 other graphs (first column).

**Definition of done:** `python3 topstatus.py` prints "THE TOP IS DONE": every cover VERIFIED (exact check by
`covercheck.py`) and every cell CERTIFIED (report made with `--plain`, proved, and bound to the very cell file that
the cover check reads). `python3 topstatus.py -v` lists every cell.

**How cells are solved.** `queue.sh` takes a list of names and starts the first one that fits: a cell without
symmetry (`runu.sh`, 14 GB, four threads, about two hours; its certificate is made right after from the kept
solution) or a cell with a symmetry (`sym:NAME`, `runsym.sh`, 6 to 8 GB, two threads, 25 to 45 minutes; solve and
certificate in one program). It reckons the enumeration at its memory cap plus 3 GB, so during level 10 (cap 62) it
runs two cells without symmetry and up to three with one; from level 11 on (cap 103) one cell with a symmetry.
**`bash requeue.sh` is the one command to (re)start it**: it stops the queue gently, refreshes certificates, lists
what is left and starts the queue with the settings in use.

**Windows.** In the first hours of every level the enumeration holds little memory. `python3 winfill.py` (then
`python3 winfill.py go`) estimates how long that phase lasts and starts up to four chains of cells without symmetry
that end in time; their guard ends them if the memory rises early. Run it once per level, twenty minutes after the
level has started. This is how the 90 cells without symmetry of the other graphs get solved during the weeks of
the enumeration; what is left at the end is solved after level 16, when all memory is free: then
`RESERVED_GB=0 BUDGET_GIB=100 MAXPAR=8 bash requeue.sh` (without `RESERVED_GB` the queue starts nothing while no
enumeration runs).

**A cell that is not excluded (or fails twice).** Replace it by two smaller cells and let the exact check confirm
that the cover still holds. Which cut:

* *A slab of the candidate's cell* (name `onion-th3_10-bAA_BB-pI_J-SIDE`, between the hull radii 0.AA and 0.BB): cut it
  at the middle radius `c`. Example for `onion-th3_10-b20_25-p0_2-hi`, `c` = 0.225: on the server in `src/`,
  `P=~/N16/env/py/bin/python; $P -B ../top30/onion.py make ../top30/cfg hull 0.225`, then
  `$P -B ../top30/onion.py make ../top30/cfg 3 0 2 hi shells=0.12,0.15,0.20,0.225,0.25,0.30` and the same with `4` in
  place of `3` (the number is the position of the shell in the list: here the third shell is 0.20 → 0.225 and the
  fourth 0.225 → 0.25; the program prints the two names). In `cover/candidate.txt` replace the slab's line by the
  two names; in `cover/boxes.txt` insert `onion-th3_10-hull0.225` between the lines of 0.20 and 0.25. (Done once on
  1 December: the slab `…b15_20-p0_8-hi` closed by 0.0002, its halves at 0.17 by 0.0027 and 0.0023.)
* *A torn cell* (`onion-th3_10-torn0-pA_B-qC_D-r0.03`) or *any other cell*: `python3 splitcell.py NAME I,J VALUE` cuts
  the interval of one pair in two and prints the two names; replace the cell's line in its list by them
  (`cover/candidate.txt`, or `try/acells.txt` for a cell `gNNN-...` of another graph). Which pair: for a torn cell a
  swapped pair other than its own two (the 24 swapped pairs are those whose interval in the file is about
  `[−0.285, 0.122]`), cut at −0.0838 (the value at the saddle); for a cell of another graph an edge whose interval is
  still the whole `[3/10, 19/25]`, cut at `2/5`, the edge with the lowest value in the minimiser first (`rec/twil-gNNN.json`
  lists the edges in the order of their cost `W`; the last ones are the softest); if every edge is already cut, cut
  the interval `[3/10, 2/5]` of the cell's own low edge at `7/20`.
* Then, in `top30/` on the server: `python3 topstatus.py` (the cover must be VERIFIED; if it is not, the edit of the
  list is wrong: undo it) and `bash requeue.sh`. If a half fails again, cut that half again. If a cell resists three
  cuts, stop and tell the owner (Section 7).

A margin is enough when the checker accepts the certificate; do not split a cell that is CERTIFIED.

## 6. The enumeration and its certificates

* **Supervisor** (start it again only if it has ended; check first with `ps -u lukas -o pid,etime,args | grep "[c]ampaign.sh"`):
  `ssh -n -f worldstream 'cd ~/Extrapolation/N16 && setsid nohup nice -n 19 bash run/enum16-side/campaign.sh T30 9 16 > /dev/null 2>&1 < /dev/null &'`.
  Files in `enum/campaign-T30/`: `status` (one line, current), `campaign.log`, `levels.conf`, `ALARM`; create `HOLD` to
  stop new levels from starting, `RECONF` to restart the running level with changed `MEM[...]`. Gentle stop of
  everything: `touch ~/Extrapolation/N16/enum/T30/STOP`.
* **Forecast, to judge whether a level is normal** (process-hours; real values so far in brackets): level 9: 190
  (282; 3,809 kept states); level 10: 1,090 (about 1,150 expected; ends about 2 December, 20:00); level 11: 3,180;
  level 12: 3,240; level 13: 2,300 to 7,300; levels 14 to 16: 500 to 2,000 together. The machine delivers about 700
  to 800 process-hours a day. **Tell the owner** if a level keeps more than 15,000 states, or looks like taking more
  than ten days, or if the levels 14 to 16 do not shrink quickly. Do not change the method by yourself.
* **Memory of the levels:** caps in `levels.conf` (levels 11 to 13: 103 GB, 14 to 16: 90 GB, the sizes of the solves
  of 14 to 16 are interpolated). If the memory guard fires at such a level the supervisor lowers the cap by itself.
  `MEM[10]=62` is deliberate (the top runs beside level 10) and ends with level 10.
* **Certificates of the enumeration's exclusions** (folder `cert/` on the server): two jobs, one process each.
  `certall.py` certifies every excluding solve that has a kept solution (it ends when it is through; **start it
  again after every level** and whenever it has ended):
  `ssh -n -f worldstream 'cd ~/Extrapolation/N16/src && ENUM16_THETA=3/10 PYTHONDONTWRITEBYTECODE=1 setsid nohup nice -n 19 ~/N16/env/py/bin/python -B ../top30/certall.py ~/Extrapolation/N16/cert 16 112 >> ~/Extrapolation/N16/cert/certall.log 2>&1 < /dev/null &'`
  `resolve.py` solves again the 3,734 older exclusions whose solution was not kept and certifies them (started
  10:15 on 1 December, one to two days; if it has ended before "done" is in `cert/resolve.log`, start it again):
  `ssh -n -f worldstream 'cd ~/Extrapolation/N16/src && export ENUM16_THETA=3/10 ENUM16_SOLDIR=$HOME/Extrapolation/N16/sol PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 && setsid nohup bash -c "while :; do nice -n 19 ~/N16/env/py/bin/python -B ../top30/resolve.py ~/Extrapolation/N16/cert 16 110; [ \$? = 3 ] || break; done" >> ~/Extrapolation/N16/cert/resolve.log 2>&1 < /dev/null &'`
  Both write every solve that is not certified to `cert/FAILED.txt` (Section 4). At the very end, one pass with
  `RECHECK=1` in front of the `certall.py` command checks every certificate again with the final checker.
* **Do not let two copies of the same job run** (check with `ps -u lukas -o pid,etime,args | grep "[c]ertall\|[r]esolve"`).

## 7. What is not routine (ask the owner, or use a stronger model)

1. **The enumeration grows beyond the forecast** (Section 6), or an audit after a level shows a hole. This would
   need a change of method; Sections 7 to 9 of `STRATEGY.md` record what was tried.
2. **A cell that resists splitting**, or many cells of one graph failing: the cover design of 10.5 (a) may need a
   second threshold other than 2/5 for that graph.
3. **After level 16: graphs in `F₁₆` that are not among the 24 sampled ones** (Section 8): their covers have to be
   designed with the same recipe; the programs exist but the step from a graph key to its cells was only run for
   sampled graphs.
4. **The owner's local-uniqueness theorem.** The chain ends with it; its file (cited as `~/Desktop/N16/README.md`) is
   on neither machine. With the exact inner certificate and Lemma 13 (10.11) a radius of `3·10⁻⁴` is enough. The owner
   was asked on 1 December to copy that folder.
5. **The final text:** one document that states the theorem and assembles the parts with their files (the pieces are
   in 3.1, 10.2, 10.5, 10.9 to 10.12 of `STRATEGY.md`; the proofs for 6, 7 and 10 points on S³ in `../N6S3`, `../N7S3`,
   `../N10S3` show the form), a list of all certificates with checksums, and a final run of every checker. Then a
   person's reading, and the formal side (nothing is in Lean).
6. *(Settled at 10:57 on 1 December.)* The reviewer's test of changed cell files was run again on the final version of
   `covercheck.py` (`review-cover/out/mutate-final-version.txt`): 120 trials; 39 times verified and in truth covered,
   74 times not verified and in truth not covered, 7 times not verified although covered (the program is
   conservative), **never verified when not covered**. After any further change of `covercheck.py` run it again:
   `cd review-cover && python3 mutate_test.py SEED 120` (local machine, 25 minutes).
7. **Known small items, not urgent:** the checker crashes on some malformed files instead of refusing them and
   reads numbers leniently (`exact/REVIEW.md`, findings 2 and 3); Lemma 11 (b), (c) of `STRATEGY.md` is stated for the
   threshold 2/5 and is not used by the program; the certificate format has no entry for a status "primal
   infeasible" (no such solve exists at this threshold; `audit-level.sh` would not show one, so look for
   `"note": "inf"` in `rec/enum16/solves.jsonl` after each level: `grep -c "\\"note\\": \\"inf\\"" ...` must stay 0 for
   records with `"theta": "3/10"`).

## 8. After level 16

1. `audit-level.sh 16`; certification as after every level.
2. `F₁₆` is the set of graphs of the kept states of level 16 (`rec/enum16/T30/states-L16.jsonl`, the key `k1` of each
   line is the pattern; with 16 labelled points it is the graph). Compare with the 25 graphs of `top30/try/acells.txt`
   and the candidate's: `top30/rec/twil-gNNN.json` holds the key of each sampled graph (`key`).
3. For a sampled graph that is **not** in `F₁₆`: its cells are not needed (remove its lines from `try/acells.txt`).
4. For a graph of `F₁₆` that was **not** sampled: it needs a least-energy configuration of its cell, the order of
   its edges (`twil.py`), its cells (`gcell.py ... hs:2/5:M:u q:2/5:M:i:u`, as `try/mka.sh` does for the sampled
   ones) and the exact cover check (`covercheck.py --graph`). `twil.py` and `gcell.py` read graphs from a sample
   file of `samp30.py`; a new graph has to be added to such a file first. This step was not needed yet and is not
   scripted: see item 3 of Section 7.
5. All memory is free then: solve what is left (Section 5), `certtop.sh`, `topstatus.py` until "THE TOP IS DONE".
6. The final pass of all checkers (Section 6, `RECHECK=1`; `exact/check_all.sh` for the inner certificates) and
   the final text (Section 7, item 5).

## 9. Where things are written

| File | What |
|---|---|
| `PROOF-STATUS.md` | every statement of the proof, what backs it, its status; a dated list of changes. **Keep it current.** |
| `STRATEGY.md`, Section 10 | the top: 10.5 the covers, 10.6 results of cells, 10.9 certificates, 10.10 cover check, 10.11 Lemma 13, 10.12 the reviews |
| `STATE.md` | what runs, with process numbers and commands; the history of the runs |
| `top30/README.md` | the programs of the top and measurements as they came |
| `exact/README.md`, `exact/STATEMENT.md` | the certificate format, the checker, Theorem 1 |
| `REVIEW-enum.md`, `exact/REVIEW.md`, `REVIEW-cover.md` | the three reviews, with their own test programs in `review-enum/`, `exact/review/`, `review-cover/` |
