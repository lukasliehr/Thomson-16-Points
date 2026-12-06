# HANDOFF — N = 16 on S²: continuing the computer-assisted proof on another server

*Written on 6 December 2026 by the session that directed the computation since 1 December (Claude Opus 5.5), when the
owner of this repository handed the project to a colleague. It describes the snapshot of **5 December 2026,
11:03 CET**, when the run on the original server was paused cleanly (every running solve finished first, none was lost),
and how to continue it on another server. All times are CET.*

**Read in this order:**
1. This file.
2. `HANDOVER.md`, the runbook since 1 December. It has the rules, the routine, what to do at each event, how to split
   a cell, and what is not routine.
3. `PROOF-STATUS.md`, the ledger. It has one line per statement of the proof, then a dated list of changes, newest
   first.
4. The first block of `STATE.md` ("Now").

The long account is `STRATEGY.md`; its Section 10 covers the top of the proof. Where those files say `worldstream`,
they mean the original server: Section 5 maps that name to yours. Where they say "the owner", read "the person
directing the work now" (Section 9).

## 0. For the agent that takes over

The person who gives you this file (or a link to it) also tells you about their server. Nothing more is needed: this
file says the rest, and you ask that person about anything it leaves open. The work needs an agent that can run shell
commands, on the server itself or by ssh (for example Claude Code).

**Your task:** set the server up, resume the computation, and direct it until the computer-assisted proof is complete,
keeping the records as you go.

- **The repository** is `https://github.com/lukasliehr/Thomson-16-Points` (private). Its release
  `n16-data-2026-12-05` holds the large data. `gh` must be logged in with an account that may read it: on the server
  for Section 5, and also on your own machine if you work from there.
- **The person who gave you this file directs the work now.** Where the documents say "the owner", ask this person.
  Only (LOC) must come from the repository's owner (Section 9).
- **The server.** Find out for yourself what you can:
  - cores (`nproc`), memory (`free -g`) and free disk in the home directory (`df -h ~`);
  - the software of Section 4;
  - what else runs on the machine (`ps aux`, `uptime`);
  - whether `gh` is logged in (`gh auth status`).

  Two things only the person can tell you. If they did not, ask before you start anything heavy:
  1. how you reach the server: by ssh (host and account), or you run on it;
  2. how much of it this project may use (memory and cores), and whether other work runs on the same account.

**The order of work:**
1. Read this file completely, then the documents listed above, in that order.
2. Set the server up by Section 5.
3. Choose the memory and core settings by Section 6. Record each change in `PROOF-STATUS.md`.
4. **Report, then wait.** Before the first heavy start, tell the person:
   - what `make-env.sh` and `restore-data.sh` printed;
   - what `srccheck.sh` and `topstatus.py` printed;
   - the settings you chose.

   Then wait for their go-ahead, unless they told you to go ahead right away.
5. Resume by Section 7. From then on, direct the work by Section 8 until the proof is complete:
   - the enumeration through level 16, with an audit after every level;
   - the exact certificates of every exclusion (`certall.py`, `resolve.py`);
   - the 12 open cells of the top, and any cells that level 16 adds;
   - the final pass of every checker.

   Wait for events with the watchers of Section 7 in the background; do not poll.

**Rules** (Sections 9 and 10 give the reasons):
- Stop and ask in the cases of Section 9. Never edit `src/` or the `COMMON` line of `levels.conf`.
- "Certified" means only what Section 1 says. Say only what was checked, and report failures as failures.
- Start heavy work only through the project's scripts. Stop processes by their numbers, never by a pattern.
- Never type a password or a token. If a login is needed (`gh auth login`, an ssh key), ask the person to do it.
- Keep the records by Section 11: a dated line in `PROOF-STATUS.md` for every action, and the "Now" block of
  `STATE.md`. Commit and push them regularly.

## 1. The goal and the parts of the proof

The goal is a computer-assisted proof that the tetrahedral configuration `X*` is the only minimizer of the Coulomb
energy of 16 points on the sphere. The table at the top of `PROOF-STATUS.md` lists every statement with its status.
The parts:

1. **The enumeration** (statement ENUM). It is a complete enumeration of labelled contact patterns at the contact
   threshold 3/10, level by level up to 16 points. Each candidate pattern is kept, or excluded by an SDP bound of
   degree 4 or 6 (solver Clarabel). It ends with the list `F₁₆` of graphs whose cells the top must cover. A supervisor
   (`run/enum16-side/campaign.sh`) runs it without a session: it starts the levels, guards memory and disk, and
   restarts after a stall.
2. **Exact certificates of the enumeration's exclusions.** The solution of each excluding solve becomes a
   certificate, which an exact rational checker (`exact/check16.py`) must accept. Two jobs do this:
   - `top30/certall.py` handles every solve whose solution was kept;
   - `top30/resolve.py` handles the 3,734 older solves without a kept solution: it solves each again, then makes the
     certificate.
3. **The top** (statement CELL). The cell of every graph of `F₁₆` must be covered by smaller cells, each excluded with
   an exact certificate. The covers are checked exactly (`top30/covercheck.py`), and `top30/topstatus.py` shows the
   state of every cell.
4. **The inner certificates** around `X*` (statement IN): done and exact (`exact/certs/`).
5. **The written parts:** Lemma 13 and the assembly (`STRATEGY.md`), and three results of the owner's master project,
   (U), (SEP) and (LOC) (Section 3).

**"Certified" means one thing only.** `check16.py` printed `B > target: PROVED` with the option `--plain`, and the
report is bound to the very cell file by its checksum. Everything else (solver values, margins) is floating-point
evidence. Nothing has been read by a person, and nothing is formalized (no Lean).

## 2. The state at the snapshot (5 Dec 2026, 11:03)

### The enumeration
- **Levels 1 to 10 are complete:** level 9 kept 3,809 states and level 10 kept 5,064 (done 2 Dec 22:14). Both levels
  passed `audit-level.sh`: `HOLES: 0`, `PROBLEMS: 0`, no `FALSE-EXCLUSION`.
- **Level 11 is stopped in its degree-6 phase.** 8,738 requests are queued; 8,732 of them are degree-6 solves of 11
  points, about 3.3 GB each.
- *Totals so far:* level 11 has kept 2,268 states; the run has stored 29,127 excluded patterns and used 3,069
  process-hours.
- *Speed on the original machine:* 64 threads, 125 GiB, cap 103 GB, about 30 solves at a time, 2.3 requests a
  minute. At that rate the rest of level 11 takes about 2.5 days.

### The exclusion certificates
- **`certall.py`:** its last run ended on 5 Dec at 08:17, after certifying every excluding solve on record at its start:
  **25,022 exact, none failed**.
  - Solves stored after 08:17 are not certified yet; certall takes them up when it is started again.
- **`resolve.py`:** of its 3,734 older exclusions, **125 are left**. Every one done so far was certified; none failed.
- `cert/FAILED.txt` does not exist.

### The top
- **148 of 160 cells are CERTIFIED**, and every cover is VERIFIED (exact). The candidate's own cell is complete, 96 of
  96.
- **12 cells are not started:**
  - `g002-q_2_5_8_7_u`
  - `g004-q_2_5_1_0_u-c10_15b-c2_6a-c3_7b`
  - `g005-q_2_5_4_0_u`, `g005-q_2_5_4_1_u`, `g005-q_2_5_4_2_u`, `g005-q_2_5_4_3_u`
  - `g007-q_2_5_4_1_u`
  - `g011-q_2_5_5_0_u`, `g011-q_2_5_5_2_u`, `g011-q_2_5_5_4_u`
  - `g012-q_2_5_3_0_u`, `g012-q_2_5_3_1_u`
- All 12 are cells without symmetry. `runu.sh` solves each with about 14 GB and four threads in about two hours, then
  makes its certificate.

### The rest
- **Inner certificates:** done, exact.
- **Alarms:** none. There is no `ALARM`, no `ALARM-SRC` and no `memcut-L11`.
- **Stop files:** these are in the repository on purpose, so that nothing starts by accident:
  - `enum/campaign-T30/HOLD`
  - `enum/T30/STOP`
  - `cert/STOP.resolve`
  - `top30/QSTOP`

  Section 7 removes them in order.

### Forecast
The levels done so far came in close to the forecast of `HANDOVER.md`, Section 6 (in process-hours). What is left:

| Part | Process-hours |
|---|---|
| Rest of level 11 | about 1,900 |
| Level 12 | about 3,240 |
| Level 13 | 2,300 to 7,300 |
| Levels 14 to 16 together | 500 to 2,000 |
| **Total** | **about 8,000 to 14,500** |

On a machine like the original (700 to 800 process-hours a day) that is two to three weeks. The sizes of levels 12
and 13 are forecasts, and **they are the largest risk of the project**. After that come:
- the 12 cells of the top, and the cells of any graph of `F₁₆` that was not sampled;
- the final pass of every checker;
- the written text.

### The original server
The original server keeps its copy frozen at this snapshot; it will not be resumed there. From now on, new results
exist only on your server, so back them up (Section 11).

## 3. What is where

| Path | What |
|---|---|
| `src/` | The programs of the enumeration and of the solvers. **Read-only on purpose:** they are pinned by the hashes in `enum/campaign-T30/src.sha256` (checked by `run/enum16-side/srccheck.sh`), because every solve imports them from disk. |
| `run/enum16-side/` | The supervisor `campaign.sh`, plus `audit-level.sh`, `srccheck.sh`, `restart.sh` and older helpers. |
| `enum/campaign-T30/` | The run's settings (`levels.conf`), its status line, `campaign.log` and the stop file `HOLD`. |
| `enum/T30/` | The master's `run.log` and the stop file `STOP`. |
| `rec/enum16/` | `solves.jsonl` (one line per solve of every run, 53 MB) and the levels (`T30/states-L*.jsonl`, `cands-L*.jsonl`, `level-L*.json`). The master rebuilds its state from these when it starts. |
| `cert/` | The logs and records of certall and resolve (`certall.jsonl`, `resolve.jsonl`). The certificates themselves are in the release. |
| `top30/` | The top: cells (`cfg/`), covers (`cover/candidate.txt`, `cover/boxes.txt`, `try/acells.txt`), solver records (`rec/`), logs, and the queue scripts (README in the folder). Certificates and kept solutions are in the release. |
| `exact/` | The certificate format, the checker `check16.py`, `mkcert.py`, the inner certificates (`certs/`) and their reports. Also `STATEMENT.md` (Theorem 1: what a certificate proves) and `REVIEW.md`. |
| `review-enum/`, `review-cover/`, `exact/review/` | Test programs and outputs of the three independent reviews (`REVIEW-enum.md`, `REVIEW-cover.md`, `exact/REVIEW.md`). |
| `red/`, `runs/`, `logs/`, `cfg/`, other parts of `enum/` and `rec/` | Earlier experiments and measurements, kept for the record. |
| `owner-inputs/Thomson-Problem/cases/N16/` | The N = 16 folder of the owner's master project: repository `lukasliehr/Thomson-Problem`, commit `510f134` of 4 Oct 2026, identical to the copy the project used. It backs (U), the exact evaluation of the rational configuration with energy at most `Ẽ = 92911655303/10⁹`, and (SEP), `proofs/pair_stability_localization.report.json`. For (LOC), see Section 9. |
| `setup/` | `make-env.sh`, `restore-data.sh`, the exact package list (`env/`), two SDPA wheels, two reference configurations (`external/`), and `pack-data.sh` (how the data parts were made). |
| `data/` | `SHA256SUMS` (one line per data part) and `data-files.sha256` (one line per data file, 87,065 in all). |
| **Release `n16-data-2026-12-05`** | **The large data, 44 GiB in 26 tar parts:** `sol/theta-3_10/` (29,271 kept solutions), `cert/theta-3_10/` (57,262 files of certificates and checker reports), `top30/sol/` (61) and `top30/cert/` (471). |

Two things were left out. `sol/theta-1_4/` (326 MB) is an earlier run at threshold 1/4 that the proof does not use.
The `ship/` folder holds the packing's own output.

## 4. What the server needs

- **Software:**
  - Linux x86-64 with bash and coreutils (`sha256sum`);
  - procps (`ps`, `free`), `setsid`, `nohup` and `nice`;
  - **GNU time at `/usr/bin/time`**: the cell scripts call `/usr/bin/time -v` (Debian/Ubuntu package `time`);
  - `rsync`, `curl` and `git`;
  - the system's `python3`, which some helpers use (`topstatus.py`, `winfill.py`, `capcheck.sh`; the original had
    3.12);
  - `gh`, logged in with an account that may read this repository.
- **Memory:** the settings assume the original's 125 GiB, of which this project could use 115.
  - Any size works after the changes of Section 6.
  - A solve of levels 14 to 16 needs 9 to 13 GB, and a cell of the top without symmetry needs 14 GB. Below about
    64 GiB the run becomes slow.
- **Cores:** the original had 32 physical cores (64 threads) and ran up to 46 solves at a time. More cores help only
  as long as memory allows more solves.
- **Disk:**
  - about 100 GB during the restore (the parts plus the unpacked data);
  - room to grow afterwards: the data grows by tens of GB per level. Plan for 300 GB or more.
- **Fixed paths.** The scripts expect these paths in the home directory of the account that runs them (symbolic links
  are fine):
  - the repository at `~/Extrapolation/N16`;
  - the interpreter at `~/N16/env/py/bin/python`;
  - two reference files in `~/N16/runs/`.

  Do not edit `src/` to change these paths: its files are pinned.

## 5. Setting up

Do all of this on the server, as the account that will run the jobs.

1. **Get the repository.** `gh auth status` must show a login with an account that may read this repository. If it
   does not, the person runs `gh auth login` on the server; an agent does not handle the token. Then:

       git clone https://github.com/lukasliehr/Thomson-16-Points.git ~/Extrapolation/N16 && cd ~/Extrapolation/N16

2. **Build the environment:** `bash setup/make-env.sh`.
   - It builds `~/N16/env/py` with micromamba from the exact list of conda-forge packages (Python 3.12.16, numpy
     2.5.5, scipy 1.18.1, clarabel 0.11.1, python-flint 0.8.0, gmpy2 2.3.2, numba 0.68.1, …), then installs the two
     SDPA wheels.
   - It also copies the reference files into `~/N16/runs/`.
   - It prints the versions it got next to the expected ones; they must agree.
3. **Restore the data:** `bash setup/restore-data.sh`.
   - It downloads the 26 parts and checks each one against `data/SHA256SUMS`.
   - It unpacks them and checks every file against `data/data-files.sha256`.
   - It must end with `all 87065 files are intact`.
4. **Pin the programs.** Make `src/` read-only, as on the original server, and check it:

       chmod a-w src src/*.py && bash run/enum16-side/srccheck.sh

   Expect `src unchanged (43 files)`.
5. **Check the state** against Section 2:
   - `cd top30 && python3 topstatus.py | tail -n 2` must print `in all: 12 -, 148 CERTIFIED; every cover verified:
     True` and `the top is not done`;
   - `tail -n 1 cert/certall.log` must print `… 24126 had a report already; of 25022`.
6. **Decide how commands reach the server.** The documents and four helper scripts were written for an agent on
   another machine, which reaches the server as `ssh -o BatchMode=yes worldstream '<command>'`. The four scripts are
   `run/enum16-side/audit-level.sh`, `top30/watchc.sh`, `top30/watchp.sh` and `run/enum16-side/watch.sh`. There are
   two ways:
   - **Recommended:** on the machine where your agent runs, give your server the SSH host alias `worldstream` in
     `~/.ssh/config`. Every command in the documents then works as written. If the agent runs on the server itself,
     the alias can point to `localhost`, with a key.
   - Or run the quoted part of each documented command directly on the server, and replace `worldstream` in those
     four scripts by your host.

   Notes on two of the scripts:
   - `audit-level.sh` copies the level files from the server, then runs standard-library Python on the machine where
     it is started, in `review-enum/` of a clone of this repository.
   - `watchc.sh` waits over one ssh connection. That remote loop survives when the local side is stopped, so end it on
     the server by its process number.

## 6. Adapting memory and cores to your machine

The memory guards add up the resident memory of **every process of the account** (`ps -u $(id -un)`), not only of
this project. Here is how to set the thresholds below:
- **R below 125 GiB** (the project may use the whole machine): lower every threshold by D = 125 − R. This keeps the
  original headroom.
- **R above 125 GiB:** the original numbers are safe as they are. You may raise them by the same D to go faster.
- **Other work on the same account:** lower everything further by that work's peak.

`HANDOVER.md` allows changes to the `MEM[...]` lines. Record every change you make in `PROOF-STATUS.md`.

| Setting | Where | Original | What it does |
|---|---|---|---|
| `HARD_GIB` | an environment variable of `campaign.sh`, set in the start command | 114 | When the account reaches this, the supervisor ends the master (its running solves are lost), lowers the level's cap by `MEMSTEP` = 8 and starts the level again. After more than 3 such events in one level it gives up. `AVAIL_GIB` (4) and `DISK_GIB` (40) work the same way. |
| `MEM[11..13]`, `MEM[14..16]` | `enum/campaign-T30/levels.conf` | 103, 90 GB | Cap on the estimated memory of the running solves. The cap used is never more than the available memory minus 17 (`campaign.sh`, line 96). To change it for a level that is running, edit the file, then `touch enum/campaign-T30/RECONF`. That is cheapest while the master is still reading its states. |
| `PROCS[L]` | `levels.conf` | 46 | Size of the solver pool, and the number of cores the running solves may use together. The original measured the most throughput at 32 to 48 single-thread solves on 32 physical cores. |
| last argument of certall / resolve | their start commands (`HANDOVER.md`, Section 6) | 112 / 110 | They wait while the account holds more than this. |
| `START_GIB`, `KILL_GIB`, `LIMIT_GIB`, `BUDGET_GIB` | environment variables of `top30/requeue.sh`, passed on to `queue.sh` | 108, 110, 115, 56 | When the queue of the top starts a cell, and when its guard ends one. |
| `certtop.sh 112`, `runcert.sh … 112`, `guard1.sh` 109 | `top30/requeue.sh`, `top30/runu.sh`, `top30/guard1.sh` | 112, 109 | Memory limits of the certificate steps of cells. |
| `104` and `K = min(4, (104 − 12 − account) / 14)` | `top30/winfill.py`, lines 53 and 74 | 104 | The "windows". While a level is in its light degree-4 phase, up to four chains of cells without symmetry run beside it, and each chain's guard closes at 104 GiB. |

**Never change the `COMMON` line of `levels.conf`:** it is the method.

## 7. Resuming

Before you start, make sure no other big job of the account is running: the guards count the whole account. Then, on
the server, in `~/Extrapolation/N16`:

1. `rm enum/campaign-T30/HOLD`.
2. `bash run/enum16-side/srccheck.sh` must print `src unchanged (43 files)`.
3. **Start the supervisor.** First check that none is running:
   `ps -u $(id -un) -o pid,etime,args | grep "[c]ampaign.sh"`. Then:

       cd ~/Extrapolation/N16 && HARD_GIB=<yours> setsid nohup nice -n 19 bash run/enum16-side/campaign.sh T30 9 16 > /dev/null 2>&1 < /dev/null &

   It continues level 11 at once; the launcher removes `enum/T30/STOP`. The master first reads the states (about 9
   minutes on the original), then solves. Follow it in `enum/campaign-T30/status` and `campaign.log`.
4. `rm cert/STOP.resolve`, then start resolve and certall with the commands of `HANDOVER.md`, Section 6. Run the
   quoted part on the server, with your memory limits as the last argument.
5. `cd top30 && bash requeue.sh`. It removes `QSTOP`, refreshes the certificates of cells and starts the queue.
   - While level 11 is in its degree-6 phase, the queue usually starts nothing, for lack of memory.
   - The 12 cells are meant for the windows of level 12: run `python3 winfill.py`, then `python3 winfill.py go`,
     twenty minutes after level 12 starts solving.
   - Otherwise they run at the end, when all memory is free:
     `RESERVED_GB=0 BUDGET_GIB=… MAXPAR=… bash requeue.sh` (`HANDOVER.md`, Section 5).
   - On a machine with much more memory than the original, the queue can run them beside the enumeration.
6. Once the master solves, run `bash top30/capcheck.sh`. It says whether the master got the cap of `levels.conf`.
7. **Wait without polling:** `bash top30/watchc.sh N HOURS`, from the agent's machine, in the background. It returns
   when N more cells have a record, when an alarm or a failed certificate appears, or after HOURS.

Then add a dated line to `PROOF-STATUS.md` and update the "Now" block of `STATE.md`.

**The status, in one command on the server:**

    cd ~/Extrapolation/N16 && date && ls enum/campaign-T30/ALARM enum/campaign-T30/ALARM-SRC 2>/dev/null; cut -c1-260 enum/campaign-T30/status; tail -n 3 enum/campaign-T30/campaign.log | cut -c1-200; tail -n 5 top30/logs/queue.log | cut -c1-200; tail -n 1 cert/certall.log; tail -n 1 cert/resolve.log; cat cert/FAILED.txt 2>/dev/null | head; (cd top30 && bash capcheck.sh; python3 topstatus.py | tail -n 28); ps -u $(id -un) -o rss= | awk '{s += $1} END {printf "account %.1f GiB\n", s / 1048576}'

**Checking that a cell of the top is certified** (with `c` set to the cell's name, in `top30/`). The second command
must print `True True` and a positive margin:

    grep "PROVED" logs/$c.check.log
    python3 -c "import json, hashlib; from fractions import Fraction as F; c='$c'; r=json.load(open('cert/'+c+'.report.json')); cfg=hashlib.sha256(open('cfg/'+c+'.json','rb').read()).hexdigest(); print(r.get('plain'), r.get('cfg_sha256')==cfg, float(F(r['bound'])-F(r['target'])))"

## 8. The routine afterwards

`HANDOVER.md`, Sections 3 to 8, applies as written, with three substitutions:
- `worldstream` is your server (Section 5 above);
- "the owner" is the person directing the work now (Section 9);
- the memory numbers are your values from Section 6.

In short:

- **After every level:**
  - run `bash run/enum16-side/audit-level.sh L`. Expect `HOLES: 0`, `PROBLEMS: 0`, no `FALSE-EXCLUSION`,
    `src unchanged`, and an unchanged `COMMON` line. Anything else: `touch enum/campaign-T30/HOLD`, then stop and
    report;
  - check that `grep -c '"note": "inf"'` over the new solves stays 0 (`HANDOVER.md`, Section 7, item 7);
  - start certall again;
  - twenty minutes after the next level starts solving, run `winfill.py` for the windows;
  - near the end of the degree-4 phase, run `capcheck.sh`;
  - record the level's numbers in `PROOF-STATUS.md`.
- **A line in `cert/FAILED.txt`:** solve that pattern again with more accuracy (`HANDOVER.md`, Section 4), and never
  delete the line.
- **A cell NOT EXCLUDED:** split it (`HANDOVER.md`, Section 5), check the cover with `topstatus.py`, then
  `bash requeue.sh`.
- **After level 16:** follow `HANDOVER.md`, Section 8:
  - compare `F₁₆` with the 24 sampled graphs;
  - design covers for any new graph;
  - solve what is left of the top;
  - run the final pass of every checker (`RECHECK=1` certall, `exact/check_all.sh`).

## 9. What is not routine: stop and ask

The original owner's rule was to stop and ask instead of deciding. That applies in these cases (`HANDOVER.md`,
Section 7); the person to ask is the one directing the work now:

1. **The enumeration grows beyond the forecast:** a level keeps more than 15,000 states, or looks like taking more
   than ten days, or levels 14 to 16 do not shrink quickly. Or an audit shows a hole.
2. **A cell resists three splits, or many cells of one graph fail.** Note that `g004-q_2_5_1_0_u-c10_15b-c2_6a-c3_7b`
   is the last piece of a cell that has been cut three times already. If it is not excluded, this case applies.
3. **After level 16, `F₁₆` contains graphs that were not among the 24 sampled ones.** Their covers must be designed;
   this step is not scripted.
4. **Anything that would change the method:** the `COMMON` line, a program of `src/`, or the checker.

**Open items of the written proof:**
- **(LOC)**, the owner's local-uniqueness theorem. It is cited as proved in a README of the owner that is not in this
  repository, and was not available to the sessions that did the computing. With the exact inner certificate and
  Lemma 13, a radius of `3·10⁻⁴` is enough (`STRATEGY.md` 10.11). Ask the repository owner for it.
  - `owner-inputs/Thomson-Problem/cases/N16/` contains `local-minimum.tex` and `proofs/local_stationary.report.json`.
    They may be relevant, but nobody has checked that here.
- **The final text.** It states the theorem and assembles the parts with their files, includes a list of all
  certificates with checksums and a final run of every checker (`HANDOVER.md`, Section 7, item 5). Then comes a
  person's reading, and the formal side.

## 10. Rules that protect the run, and lessons learned

**Memory**
- The supervisor ends the enumeration when the whole account reaches `HARD_GIB`.
- Start cells of the top only through `requeue.sh`, `winfill.py`, `window.sh`/`wchain.sh` or `queue.sh`. They reckon
  with the enumeration's cap, not with the memory in use at the moment.
- Never start a solve by hand next to the enumeration. Small helpers are fine: under 1 GB, one thread, `nice -n 19`.
- Every helper that imports numpy must set `OPENBLAS_NUM_THREADS=1` first. One that did not once spun on all 64
  threads and slowed the enumeration by a quarter.

**Pinned programs**
- `src/` stays read-only, and `srccheck.sh` must say `src unchanged`.
- The scripts of `top30/` and `run/` are not pinned. Replace them with a copy (`rsync`), never by editing in place
  while they run, and record the change.

**Stopping processes**
- Stop processes by their number only: list them with one command, end them with another that names the numbers.
- Never use `pkill` or `kill $(pgrep -f …)` with a pattern. A remote command line that contains the pattern matches
  itself (use `grep "[x]yz"`).
- Wait on files and log lines, not on process lists.

**Pausing cleanly** (this snapshot was made this way)
- `touch enum/campaign-T30/HOLD`: no new level starts.
- `touch enum/T30/STOP`: the master finishes its running solves and stops, then the supervisor ends.
- `touch cert/STOP.resolve`: resolve ends after its running solve.
- `touch cert/STOP`: certall ends.
- `touch top30/QSTOP`: the queue ends.

**Other jobs of the account**
- When another big job of the account fills the memory (Lean builds and the like did on the original), pause the
  enumeration rather than let the guard end masters. Every guard event loses the running solves, and after more than
  three events in one level the supervisor ends.

**Starting jobs**
- Start detached jobs as `setsid nohup … > log 2>&1 < /dev/null &`.
- After a reboot nothing restarts by itself: start the supervisor, then `requeue.sh`, then the certification.

**Reporting**
- Say only what was checked, and report failures as failures.

The original owner's working rules for the AI sessions (no subagents, no new sessions) were the owner's preference.
The person directing the work now sets their own.

## 11. Records, backups and git

- **Records.** Keep `PROOF-STATUS.md` (a dated line for every action, newest first, and the table) and the "Now"
  block of `STATE.md` current. Commit and push the documents and records regularly.
- **Data.** Never commit the data folders; they are in `.gitignore`. Back them up instead, for example at the end of
  every level, as a new release `n16-data-<date>` with fresh checksums. `setup/pack-data.sh` shows how the first set
  was made; it writes into `ship/`.
- **`rec/enum16/solves.jsonl`** grows by about 0.5 kB per solve, so it reaches GitHub's 100 MB limit for a file after
  about 90,000 more solves. From then on, keep it in a release or in Git LFS.

## 12. What this handoff added

No program and no setting of the computation was changed. Added:
- `HANDOFF.md`;
- `setup/`, `data/` and `owner-inputs/`;
- `.gitignore`;
- a pointer at the top of `README.md`;
- the handoff entries in `PROOF-STATUS.md` and `STATE.md`.

The documents come from the directing machine, which had the newest versions; the code and records come from the
server.
