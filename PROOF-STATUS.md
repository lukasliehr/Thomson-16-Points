# N = 16 on S²: what the proof consists of and where each part stands

*Started on 1 December 2026, 09:15, by the session that runs the enumeration, after the owner's word "Do everything
so that the confidence is rising as much as possible". One line per statement that the theorem needs. Updated when a
status changes; the accounts are in `STRATEGY.md` (sections named), the state of the runs in `STATE.md`.*

**Theorem to prove.** Every minimizer of `E = Σ_{i<j} 1/|x_i − x_j|` over 16 points of the unit sphere is congruent to
`X*` (the tetrahedral configuration with `E* = 92.911655302544943…`).

**The chain** (3.1 of `STRATEGY.md`, with the contact threshold θ = 3/10): (SEP) puts a minimizer into the domain of
all cells; (ENUM) into the contact cell of one graph of a list `F₁₆`; (CELL) excludes the cell of every graph but the
candidate's and puts the minimizer, after a relabelling, into the inner cell `N⁺`; (IN) with (U) confines its Gram
matrix; Lemma 13 turns that into a distance from `X*`; (LOC) finishes.

Marks: **exact** = checked in exact or interval arithmetic by a program; *float* = floating point only;
*unreviewed* = no person and no second session has read the argument or the program.

| | Statement | What backs it today | Status | Open |
|---|---|---|---|---|
| (U) | an explicit rational configuration has `E ≤ Ẽ = 92911655303/10⁹` | the owner's exact evaluation (master project, `cases/N16`) | **exact** (owner) | to be cited with its file |
| (SEP) | a minimizer has all inner products below 19/25 | the owner's pair-stability localization (`cases/N16/proofs/pair_stability_localization.report.json`) | **exact** (owner) | to be cited with its file |
| Thm 1 | what a certificate proves: `E ≥ B` on its cell | `exact/STATEMENT.md` (proof), `exact/check16.py` (checker) | **reviewed by a second agent: no soundness error, no gap in the proof**; a second exact implementation agrees on every certificate (`exact/REVIEW.md`, 10.12) | a person's reading; the formal side |
| (ENUM) | a minimizer can be labelled so that its contact graph is in `F₁₆` | the enumeration: levels 1 to 10 complete (3,809 states at level 9, 5,064 at level 10, done 2 Dec 22:14), level 11 running, 12 to 16 to come (`STATE.md`) | *float*, running; under the owner's 60 GB limit (since 2 Dec 09:32) about 3 to 6 weeks more, about 2 to 3 with the full memory (2 Dec 13:12); level 11 stood from 3 Dec 01:30 to 04:14 (other work of the account, Lean4CAP, swung between about 65 and 110 GiB; on HOLD 02:05 to 04:14); ran again from 04:14 to 07:50 with the cap 54 GB (156.6 of the forecast's 3,180 process-hours of level 11 done); paused from 3 Dec 07:50 to 4 Dec 09:21 at the owner's request (Lean4CAP); ran again from 4 Dec 09:21 with the whole server (the owner lifted the 60 GB limit: "for now" all cores, up to 115 GB; level 11's cap 103 GB); paused from 4 Dec 11:15 to 11:53 (HOLD and STOP) while the owner's GH_N13 Lean build filled the memory, after the memory guard ended the master at 11:08 (event 1 of level 11); **runs again since 4 Dec 11:53 with the cap 103 GB**; its degree-6 phase since about 20:50; memory guard event at 23:56 (the owner's Kepler build), full cap again since 5 Dec 00:18 (cap 102); 9,384 degree-6 requests at 5 Dec 06:33, about 2.3 a minute; **paused since 5 Dec 10:55 at the owner's request** (8,733 degree-6 requests left, about 2.5 days of running); **handed off on 6 Dec** (`HANDOFF.md` of the repository `lukasliehr/Thomson-16-Points`): it continues on another server | the largest risk: time and size of the levels 11 to 16 |
| | – its logic (chains, pruning by stored patterns, the cell of a pattern) | Sections 3.3, 7, 8; `src/enum16*.py` | **reviewed by a second agent, no hole found**; levels 1 to 9 re-checked step by step with independent code (`REVIEW-enum.md`, 10.12); level 10 by `audit-level.sh 10` (2 Dec 23:06): HOLES 0, PROBLEMS 0, no FALSE-EXCLUSION, src unchanged | the same check after every level; programs now pinned (hashes, read-only) |
| | – exact certificates of its exclusions | kept solutions (`sol/`); `exact/mkcert.py --sol`, `check16.py` | sample of 106 excluding solves: **106 exact** (10.9); **every one with a kept solution is certified** (`top30/certall.py`, results in `cert/`): 14,844 **exact** by 2 Dec 14:11, none failed (runs of 1 Dec 10:24, 20:37, 23:54 and 2 Dec 00:57, 02:10, 04:34, 07:05, 09:13, 09:56, 11:50, 13:10, 13:58, each through every one on record when it started: 10,551, then 1,563, 536, 152, 190, 427, 440, 335, 92, 254, 173 and 131 more); started again at 17:59 for the 15,498 now on record; that run went through at 19:03 (654 more, none failed: 15,498 **exact**); started again at 22:54 for the 16,503 then on record; that run went through at 3 Dec 00:37 (1,005 more, none failed: 16,503 **exact**); started again at 3 Dec 01:34 for the 17,388 then on record; that run went through at 02:05 (885 more, none failed: 17,388 **exact**); started again at 4 Dec 09:22 for the 19,055 then on record; the runs of 4 Dec went through at 10:59, 11:31, 12:37, 14:59, 16:38, 17:58 and 19:18, and on 5 Dec at 00:22 (none failed: **24,126 exact**); started again at 06:35 | 3,734 older solves have no kept solution and are being solved again (`resolve.py`; 521 left at 4 Dec 09:22, 401 at 16:55, 201 at 5 Dec 05:14, running); the levels to come |
| (CELL), candidate's graph | a configuration of its cell `W` with `E ≤ Ẽ` can be relabelled into `N⁺` | cover: `N⁺`, 29 torn cells, 66 slabs (10.5 (b)) | cover **exact** and **reviewed** (`top30/covercheck.py`, 10.10; `REVIEW-cover.md`), 96 cells with one slab split (list: `top30/cover/candidate.txt`; state of every cell: `top30/topstatus.py`); certificates: **all 96 exact** since 4 Dec 18:53 (the last five, `onion-th3_10-torn0-p0_1-q7_9-r0.03`, `…q8_9-r0.03`, `…p0_7-q0_6-r0.03`, `…p0_7-q1_6-r0.03` and `…p0_7-q5_15-r0.03`, in the windows of level 11); each checked by `check16.py` (PROVED), `plain`, cfg checksum matching | none left in the computation; a person's reading |
| (CELL), other graphs | their cells hold no configuration with `E ≤ Ẽ` | design 10.5 (a): one cell per soft edge and one more, about 120 cells for 24 graphs | cover **exact** for the 24 sampled graphs (`covercheck.py --graph`; 64 cells: sixteen graphs by their whole cells alone, g019 since 11:57, g009, g016, g006, g013, g020, g017, g022, g021, g010, g023, g015, g008, g014, g018 and g024 since 14:42 to 2 Dec 04:38; the cell `g004-q_2_5_1_0_u`, **not excluded**, cut three times by 17:50; the third cut closes it, one piece left, see the list below); at 2 Dec 09:56, 47 cells **exact** (g001: all 11, margins 0.0025 to 0.0088; g002: 3 of 9, 0.0086 to 0.0130; g003: all 3, 0.0021 to 0.0055; g004: 4 of 5, 0.0037 to 0.0074; g005: 1, 0.0089; g007: 4 of 5, 0.0037 to 0.0173; g011: 3 of 6, 0.0037 to 0.0133; g012: 2 of 4, 0.0105 and 0.0291; whole cells: g006 0.0013, g008 0.0021, g009 0.0049, g010 0.0055, g013 0.0023, g014 0.0055, g015 0.0059, g016 0.0021, g017 0.0060, g018 0.0093, g019 0.0110, g020 0.0086, g021 0.0124, g022 0.0116, g023 0.0107, g024 0.0135), so graphs g001, g003, g006, g008, g009, g010, g013, g014, g015, g016, g017, g018, g019, g020, g021, g022, g023 and g024 are done; 17 not started (the queue was paused from 2 Dec 09:33 to 4 Dec 09:22). Since 13:42 the whole cells of the other graphs are solved first (`cover/extra.txt`); a certified one replaces its graph's cells (failed: g011 −0.0014, g005 −0.0017, g002 −0.0020; none is left to try) | `F₁₆` itself (from the enumeration); the other cells |
| (IN) | `E − (3/1000) Σ (t − τ)² ≥ B` on `N⁺`, with `Ẽ − B ≤ 4.5522·10⁻¹⁰` | `exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz` | **exact** (checker *unreviewed*) | `τ` against the true `X*` (10.11) |
| Lemma 13 | `Σ_i |Q x_i − x*_i|² ≤ 0.4527 Σ_{i<j} (t_ij − t*_ij)²` for some orthogonal `Q` | proof in 10.11; numerical test | proved here; **reviewed by a second agent: correct** (`REVIEW-cover.md`) | |
| (LOC) | a stationary configuration within 1/250 of `X*` is congruent to it | the owner's local theorem (cited in the playbook as proved in `~/Desktop/N16/README.md`) | **exact** (owner), **file not at hand** | the owner's file and its norm; `3·10⁻⁴` would be enough (10.11) |
| | assembly | 3.1; Section 10 | written in pieces | one text; then the formal side (nothing is in Lean) |

## What changed, newest first

* 6 Dec, 11:35 — **HANDED OFF at the owner's request** ("I want to ship this project to a colleague of mine who will
  continue the certificate creation and the complete CAP of the N=16 Thomson case").
  - *Where it is now:* the private repository `lukasliehr/Thomson-16-Points` holds the code, documents and records as
    of the pause (5 Dec 11:03; documents from the local folder, code and records from the server). Its release
    `n16-data-2026-12-05` holds the large data: 26 tar parts, 44 GiB, 87,065 files, each with a checksum (`data/`). GitHub's SHA-256 of
    every part matches `data/SHA256SUMS`; the release was published at 11:35, and a fresh clone has all 43 pinned
    programs unchanged. The temporary parts on the server were deleted after that check.
  - *How to continue:* `HANDOFF.md` there says how to set up another server (`setup/make-env.sh`,
    `setup/restore-data.sh`), what to adapt to its memory and cores, and how to resume.
  - *Also copied:* the owner's `cases/N16` of `lukasliehr/Thomson-Problem` (commit `510f134`, for (U) and (SEP)), in
    `owner-inputs/`.
  - *Nothing of the computation was changed.* The copy on worldstream stays paused, with its stop files, and is not
    to be resumed there; from now on the computation continues on the colleague's server.

* 5 Dec, 10:55 — **PAUSED at the owner's request** (about 10:54: "Make a clean pause so that worldstream is idle. I
  need to use it for other things in the mean time").
  - *The gentle stop files, created at 10:55:21:* `enum/campaign-T30/HOLD`, `enum/T30/STOP`, `cert/STOP.resolve` and
    `top30/QSTOP`.
  - `certall.py` was not running: its run of 06:35 ended at 08:17:38 with "done: 896 certified in this run, 0 NOT
    certified, 24126 had a report already; of 25022". So all 25,022 are **exact**.
  - *At the pause:* level 11 kept 2,261, `D2:11` 8,733 queued (10:53:47), stored 29,107, 3,064.2 process-hours in all;
    `resolve.py` 161 left (08:12; 13 points D4: 48, 14: 99, 15: 14); the top 148 of 160 certified.
  - *To resume:* the steps in the "Now" block of `STATE.md`.
  - *How it ended:*
    - 10:55:25: "file QSTOP: the queue ends".
    - 10:56:13: "file STOP.resolve: ending" and "done: 36 solved again and certified, 0 NOT; of 161", so 125 are left.
    - 11:02:52: the master finished all its running solves, so **none was lost**: "stopped (file STOP) with 8738
      requests queued at level 11; start again to continue". It had kept 2,268 and stored 29,127, with 3,069.3
      process-hours in all.
    - 11:03:04: "supervisor 1892492 has ended".
    - At 11:15 no N = 16 process ran. The account's 14.7 GiB were the owner's Lean4CAP SDP jobs (`tbx.py`), started
      after the pause.
* 5 Dec, 06:35 — **A quiet night: level 11 solved its degree-6 requests without an event; nothing failed.**
  - *Level 11 (06:33:44):*
    - master 2187685, cap 102 GB; kept 2,194; running 30 (99 GB);
    - queued {'D2:11': 9384}, from 10,223 at 00:33, so 2.3 a minute (solves 2.9 a minute; some add a request);
    - stored 28,484; 2,933.1 process-hours in all.
    - At this rate the level ends in about 67 hours, near 01:30 on 8 Dec. Its share so far, about 907 process-hours,
      plus about 1,950 more stays below the forecast's 3,180.
  - *Memory:* the account held 92 to 99 GiB all night, with no `lean` and no Kepler build after 00:08.
  - *`certall.py`:* the run of 23:04 ended at 00:22:02 with "done: 1583 certified in this run, 0 NOT certified, 22543
    had a report already; of 24126". So all 24,126 are **exact**. It was started again at 06:35 (python 2276465, 25,022
    on record).
  - *`resolve.py`:* 201 left at 05:14 (13 points D4: 88, 14: 99, 15: 14; the 12-point ones are done).
  - No `ALARM`, no `memcut-L11`, no `cert/FAILED.txt`. The top is unchanged: 148 of 160.
* 5 Dec, 00:10 — **The Kepler build had already ended (about 12 minutes), so level 11's cap is back to 103 GB.**
  - The gentle stop for cap 79 went through: "level 11: file RECONF: stopping the run gently" at 23:59:25, then
    "stopped (file STOP) with 10253 requests queued at level 11" at 00:06:35 (no solve running). The level started
    again with cap 79 at 00:07:55 (master 2184372).
  - At 00:08:16 no `run16`, `build.py` or `lean` process ran. The build of 23:56:08 had ended.
  - At 00:09:10, with master 2184372 still reading the states, `memcut-L11` was removed and `RECONF` created.
  - The level started again at 00:18:36 as master 2187685, with "only 119 GiB are available on the machine: cap 102 GB
    in place of 103" (the launcher's rule: available − 17).
  - It solves since about 00:29: at 00:33:41 running 30 (99 GB), queued {'D2:11': 10223}; the account held 98.6 GiB.
  - The event and the two gentle restarts cost about 33 minutes of solving (23:56 to 00:29), on top of the 31 solves
    lost.
  - *Why the full cap:*
    - At cap 79 the degree-6 phase runs about a quarter slower, about 7.5 process-hours an hour less.
    - A guard event costs the running solves (about 3 process-hours) and about 9 minutes of reading.
    - The owner's account ran two full builds today (15:36 and 23:56) and short `lean` jobs in between; the short jobs
      fit beside cap 103. The full cap pays unless full builds come more often than about every 40 minutes.
  - *If a full build trips the guard again:* the supervisor lowers the cap by itself (95, then 87). Its event count
    stands at 1; a fourth event ends it, and the watcher wakes on its `ALARM`.
* 4 Dec, 23:59 — **The memory guard ended level 11's master at 23:56:13 (event 1 of this supervisor) when the owner's
  new Kepler build started. The cap of level 11 is set to 79 GB so that both fit.**
  - *What happened:*
    - The supervisor logged "level 11: MEMORY: the processes of this user hold 114 GiB, 21 GiB are available: ending
      the master 1892515 at once".
    - Its `ALARM`, "the memory guard has ended the master (event 1); the cap is lowered by 8 GB and the level starts
      again", was read and renamed `ALARM.seen-2026-12-04-2356`.
    - The 31 degree-6 solves then running were lost.
    - At the event: kept 2,025, queued {'D2:11': 10223}, stored 27,701, 2,752.7 process-hours in all.
  - *The cause:* the owner's build `cd ~/Kepler-Verification/Lean && KV_MEM=32G ../run16 python3 scripts/build.py -j 4
    --reserve 10 --jobmem 7 Kepler.Final` (pid 2179960), started at 23:56:08. It is not ours and was not touched.
    - `run16` runs it in a systemd scope with `MemoryMax=32G` on CPUs 16–31. Its comment cites the owner's limit of 3
      Dec for that work: at most 16 cores and 45 GB.
    - Its four `lean` processes come up within seconds. The RSS sum that the guard reads counts each one's mapped
      `.olean` files, so the build reads as up to about 28–32 GiB (28.6 GiB this afternoon).
  - *The supervisor's own restart:* at 23:57:15, with cap 95 GB (master 2180792).
    - Beside the build, 95 is not enough. The N = 16 processes hold about 0.93 × cap + 6 GiB, so about 94 GiB at cap 95.
      With up to about 30 GiB for the build, that is 124 GiB against the guard's 114.
    - The guard would therefore act twice more (events 2 and 3, each losing the running solves) before the cap reached
      79. A fourth event ends the supervisor.
  - *Done at 23:59:13:*
    - `memcut-L11` set from 8 to 24 (cap 103 − 24 = 79 GB; about 80 GiB for N = 16 and about 30 for the build, under
      114).
    - `RECONF` created, so the master, still reading the states with no solve running, is stopped gently and started
      again with cap 79.
    - Throughput at cap 79 is about three quarters of that at 103, while the cap stays lowered.
  - *To undo once the owner's Kepler builds have ended* (`kill -0 2179960` fails and no `run16` job runs): set
    `memcut-L11` to 0 and `touch RECONF`. That is a gentle restart: the running solves are finished first, then about 9
    minutes of reading. `memcut` is per level, so level 12 starts with its full cap in any case.
* 4 Dec, 23:05 — **Level 11 is in its degree-6 phase (since between 20:34 and 21:04); routine check, nothing failed.**
  - *Level 11 (23:02:12):*
    - kept 2,004; running 31 (102 GB);
    - queued {'D2:11': 10341}, falling by about 2.8 a minute (10,649 at 21:04);
    - stored 27,588; 2,726.2 process-hours in all.
    - At this rate the level ends in about 61 hours, near noon on 7 Dec. Its share so far, about 700 process-hours,
      plus about 1,900 more stays below the forecast's 3,180.
  - *Memory:*
    - The account held 97 to 107 GiB from 21:04 to 23:03; the memory guard acts at 114.
    - At 23:03:41: N = 16 processes 101.2 GiB, `lean` 6.5 GiB, the account 107.8 GiB.
    - The `lean` job of the owner's account was gone at 23:04:00. Such short jobs, together with the master's swings,
      can reach the guard. The supervisor then starts the level again with an 8 GB lower cap, and the watcher wakes on
      its `ALARM`.
  - *`certall.py`:* the run of 18:53 ended at 19:18:27 with "done: 435 certified in this run, 0 NOT certified, 22108
    had a report already; of 22543". So all 22,543 are **exact**. It was started again at 23:04 (python 2163155, 24,126
    on record).
  - *`resolve.py`:* 321 left at 21:52 (12 points D4: 46, 13: 162, 14: 99, 15: 14).
  - No `ALARM`, no `cert/FAILED.txt`. The top is unchanged: 148 of 160.
* 4 Dec, 19:05 — **Two more cells of g002 CERTIFIED in the windows of level 11 (148 of 160 cells of the top; g002 8
  of 9).**

  | cell | solve | check log (`top30/logs/<cell>.check.log`) | report |
  |---|---|---|---|
  | `g002-q_2_5_8_5_u` | Solved@1e-08, 41 iterations, safe-E\* +0.005344, wall 1 h 41 min (from 17:20:31); queue 19:02:08 "checker exit status 0" | "B - target >= 0.005341948202299619 … B > target: PROVED" | `plain` True, `cfg_sha256` matches |
  | `g002-q_2_5_8_6_u` | Solved@1e-08, 41 iterations, safe-E\* +0.004581, wall 1 h 40 min (from 17:20:56); queue 19:02:23 "checker exit status 0" | "B - target >= 0.004580276640694355 … B > target: PROVED" | `plain` True, `cfg_sha256` matches |

  - *`topstatus.py`:* "graph g002: cover VERIFIED; 9 cells: 1 -, 8 CERTIFIED"; "in all: 12 -, 148 CERTIFIED; every
    cover verified: True".
  - *The windows of level 11 are over.*
    - Since 12:24 they gained ten certified cells (138 to 148).
    - The window guard ended three cell runs: `g002-q_2_5_8_3_u` at 15:39 (solved later), `g002-q_2_5_8_7_u` at 17:50,
      and the morning's nine during the GH_N13 build.
  - *The 12 cells left, none with a symmetry:* `g002-q_2_5_8_7_u`, g004 1 (`g004-q_2_5_1_0_u-c10_15b-c2_6a-c3_7b`),
    g005 4, g007 1, g011 3, g012 2. They wait for the windows of level 12.
  - *Level 11 (19:00:10):*
    - kept 1,700;
    - queued {'11': 2512, 'D2:11': 9386, 'D2:8': 96};
    - stored 26,057; 2,574.8 process-hours in all.
* 4 Dec, 18:55 — **The candidate's cell is complete: all 96 of its cells are CERTIFIED.** The last one,
  `onion-th3_10-torn0-p0_7-q5_15-r0.03`, was certified in a window of level 11 (146 of 160 cells of the top).
  - *Solve:* Solved@1e-08, 37 iterations, safe-E\* +0.003128, solve 5,488 s, wall 1 h 32 min (from 17:20:06), 13.4 GB.
  - *Certificate:* the queue made it at 18:53:17 ("checker exit status 0"). The check log says "B - target >=
    0.003127011825518169 … B > target: PROVED"; the report has `plain` True and its `cfg_sha256` matches the cell file.
  - *`topstatus.py`:* "candidate's cell: cover VERIFIED; 96 cells: 96 CERTIFIED"; "graph g002: cover VERIFIED; 9 cells:
    1 -, 6 CERTIFIED, 2 running"; "in all: 12 -, 146 CERTIFIED, 2 running; every cover verified: True".
  - *The window guard at 17:50:30:* "MEMORY: 105 GiB in all: the window has closed; ending the 1 cells of this window
    that still run". It ended `g002-q_2_5_8_7_u` after 22 minutes (started 17:28:37).
    - The account held 88 GiB at 17:34 and 17:44 with four cells, and 77 GiB at 17:54.
    - No `lean` process ran at 18:53. What caused the spike was not seen.
    - The enumeration's guard (114 GiB) was not reached.
  - *No more windows at level 11:*
    - `winfill.py` at 18:54 gave "2684 requests of degree 4 queued, falling by 17.8 a minute: about 2.5 h left; the
      account holds 62 GiB" and "under 3 h 20 min left: no cell without symmetry would end in time; nothing to do".
    - `g002-q_2_5_8_5_u` and `…_6_u` (since 17:20) still run.
    - The 12 cells left wait for the windows of level 12: g002 1, g004 1, g005 4, g007 1, g011 3, g012 2.
  - *`certall.py`:* the run of 17:19 ended at 17:58:04 with "done: 593 certified in this run, 0 NOT certified, 21515
    had a report already; of 22108". So all 22,108 are **exact**. It was started again at 18:53 (python 2098901).
  - *Level 11 (18:52:10):*
    - kept 1,695; running 46 (37 GB);
    - queued {'11': 2684, 'D2:11': 9281, 'D2:8': 96};
    - stored 25,992; 311.8 process-hours in this master's run, 2,568.2 in all.
* 4 Dec, 17:30 — **`g002-q_2_5_8_3_u` CERTIFIED in a window of level 11, on its third try today (145 of 160 cells of
  the top). A further window chain was started.**
  - *Solve:* Solved@1e-08, 42 iterations, safe-E\* +0.009014, solve 5,872 s, wall 1 h 39 min (from 15:48:33), 13.4 GB.
  - *Certificate:* the queue made it at 17:28:24 ("checker exit status 0"). The check log says "B - target >=
    0.009012300899368998 … B > target: PROVED"; the report has `plain` True and its `cfg_sha256` matches the cell file.
  - *Earlier tries:* the window guard ended it twice. The first try started at 10:21:14, during the GH_N13 build. The
    second started at 14:04:52 and was ended at 15:39:00, when the Kepler build started.
  - *`topstatus.py`:* "graph g002: cover VERIFIED; 9 cells: 1 -, 6 CERTIFIED, 2 running"; "in all: 12 -, 145
    CERTIFIED, 3 running; every cover verified: True".
  - *Windows:*
    - The winfill dry run at 17:29 gave "4176 requests of degree 4 queued, falling by 20.4 a minute: about 3.4 h left;
      the account holds 76 GiB".
    - `winfill.py go` then started `wchain.sh 104 4 +0 +5 g002-q_2_5_8_7_u` (bash 2055583, 17:28:37, until 17:33).
    - Four cells run now: `onion-…p0_7-q5_15-r0.03`, `g002-q_2_5_8_5_u` and `…_6_u` since 17:20, and `…_7_u`.
* 4 Dec, 17:25 — **`onion-th3_10-torn0-p0_7-q1_6-r0.03` CERTIFIED in a window of level 11 (144 of 160 cells of the
  top; the candidate's cell 95 of 96). The owner's Kepler build has ended, and three more window chains run.**
  - *Solve:* Solved@1e-08, 37 iterations, safe-E\* +0.003347, solve 5,181 s, wall 1 h 27 min (from 15:51:21), 13.4 GB.
  - *Certificate:* the queue made it at 17:19:41 ("checker exit status 0"). The check log says "B - target >=
    0.003346225379722561 … B > target: PROVED"; the report has `plain` True and its `cfg_sha256` matches the cell file.
  - *`topstatus.py`:* "candidate's cell: cover VERIFIED; 96 cells: 1 -, 95 CERTIFIED"; "graph g002: cover VERIFIED; 9
    cells: 3 -, 5 CERTIFIED, 1 running"; "in all: 15 -, 144 CERTIFIED, 1 running; every cover verified: True".
  - *The Kepler builds* (pids 1999121 and 2003670) had ended by 17:19: `lean` held 0.0 GiB, and the account 48.4 GiB.
  - *Windows:*
    - The winfill dry run at 17:20 gave "4390 requests of degree 4 queued, falling by 19.9 a minute: about 3.7 h left;
      the account holds 49 GiB".
    - `winfill.py go` then started three chains `wchain.sh 104 4 +0 +20` (until 17:40, one cell each), at 17:20:06,
      17:20:31 and 17:20:56:
      - `onion-th3_10-torn0-p0_7-q5_15-r0.03` (bash 2050369), the last cell of the candidate's cell;
      - `g002-q_2_5_8_5_u` (2050555);
      - `g002-q_2_5_8_6_u` (2050790).
    - `g002-q_2_5_8_3_u` has run since 15:48:33 (2005893).
  - *`certall.py`:* the run of 15:47 ended at 16:38:20 with "done: 805 certified in this run, 0 NOT certified, 20710
    had a report already; of 21515". So all 21,515 are **exact**. It was started again at 17:19 (python 2050118).
  - *`resolve.py`:* 401 left at 16:55 (12 points D4: 126, 13: 162, 14: 99, 15: 14).
  - *Level 11 (17:18:10):*
    - kept 1,496; running 46 (37 GB);
    - queued {'11': 4390, 'D2:11': 8099, 'D2:8': 96};
    - stored 25,550; 240.2 process-hours in this level, 2,496.7 in all.
    - The degree-6 phase should start at about 21:00.
* 4 Dec, 15:55 — **Two more cells CERTIFIED in the windows of level 11 (143 of 160 cells of the top). The window
  guard ended `g002-q_2_5_8_3_u` after 94 minutes when the owner's Kepler build started; it runs again.**

  | cell | solve | check log (`top30/logs/<cell>.check.log`) | report |
  |---|---|---|---|
  | `g002-q_2_5_8_4_u` | Solved@1e-08, safe-E\* +0.006280, wall 1 h 40 min (from 14:05:22), 13.4 GB; queue 15:46:07 "checker exit status 0" | "B - target >= 0.006277641758266821 … B > target: PROVED" | `plain` True, `cfg_sha256` matches |
  | `onion-th3_10-torn0-p0_7-q0_6-r0.03` | Solved@1e-08, 38 iterations, safe +0.003624, solve 5,525 s, wall about 1 h 33 min (from 14:16:06); queue 15:50:09 "checker exit status 0" | "B - target >= 0.003622866982332099 … B > target: PROVED" | `plain` True, `cfg_sha256` matches |

  - *`topstatus.py` (15:50):* "candidate's cell: cover VERIFIED; 96 cells: 2 -, 94 CERTIFIED"; "in all: 16 -, 143
    CERTIFIED, 1 running; every cover verified: True"; g002 has 5 of 9 certified.
  - *The window guard at 15:39:00:* "MEMORY: 104 GiB in all: the window has closed; ending the 1 cells of this window
    that still run". It ended `g002-q_2_5_8_3_u`, which had run since 14:04:52.
    - The cause was the owner's Kepler-Verification build `scripts/build.py -j 4 -k --reserve 10 --jobmem 7 …` (pid
      1999121), started at about 15:36. Beside it runs `build.py -j 1 --reserve 9 --jobmem 5
      Kepler.Analytic.Local.QuadGProof` (pid 2003670).
    - Their `lean` processes held 28.6 GiB at 15:46, and between 14 and 29 GiB from 15:46 to 15:51. The three window
      cells held 40 GiB.
    - These builds are not ours and were not touched. The enumeration's guard (114 GiB) was not reached, and the master
      runs on.
  - *Windows started again:*
    - The winfill dry run at 15:48 gave "6080 requests of degree 4 queued, falling by 18.6 a minute: about 5.5 h left;
      the account holds 68 GiB". `winfill.py go` then started `wchain.sh 104 4 +0 +127 g002-q_2_5_8_3_u` (pid 2005893,
      15:48:33, until 17:55).
    - The dry run at 15:50 proposed two more chains (`…p0_7-q1_6-r0.03` and `…p0_7-q5_15-r0.03`; the account held
      59 GiB). Only the first was started: `wchain.sh 104 4 +0 +125 onion-th3_10-torn0-p0_7-q1_6-r0.03` (pid 2008325,
      15:51:21, until 17:56), started by hand with winfill's arguments.
    - *Why only one:* with three cells (40 GiB) and the enumeration (about 35 GiB), the Kepler build's usual 28 GiB
      reaches the window guard, as it did at 15:39. With two cells the build has about 42 GiB of room. The third chain
      waits until the build ends.
  - *`certall.py`:* the run started at about 13:59 ended at 14:59:25 with "done: 947 certified in this run, 0 NOT
    certified, 19763 had a report already; of 20710". So all 20,710 are **exact**. It was started again at 15:47
    (python 2005383): "21515 excluding solves with a kept solution and at most 16 labelled points; 3735 records of
    excluding solves without one".
  - *Level 11 (15:44:09):*
    - kept 1,258; running 46 (37 GB);
    - queued {'11': 6151, 'D2:11': 6993, 'D2:8': 96};
    - stored 24,982; 168.5 process-hours in this level, 2,424.9 in all.
    - The degree-6 phase should start at about 21:20.
* 4 Dec, 14:15 — **`g002-q_2_5_8_2_u` CERTIFIED in a window of level 11 (141 of 160 cells of the top).**
  - *Solve* (`summ.py`): Solved@1e-08, safe-E\* +0.007349, wall 1 h 45 min, 13.4 GB.
  - *Certificate:* made by the queue at 14:11 ("checker exit status 0"). The check log says "B - target >=
    0.007348578640548614 … B > target: PROVED"; the report has `plain` True and its `cfg_sha256` matches the cell file.
  - *Earlier tries:* the window guard ended this cell after 59 minutes at 10:52 today, and it was ended by its process
    number on 2 Dec 09:33.
  - *`topstatus.py`:* "graph g002: cover VERIFIED; 9 cells: 3 -, 4 CERTIFIED, 2 running"; "in all: 17 -, 141
    CERTIFIED, 2 running; every cover verified: True".
  - *The windows now:* `g002-q_2_5_8_3_u` (since 14:04:52) and `g002-q_2_5_8_4_u` (since 14:05:22) run. Chain 1903009
    goes on with `onion-th3_10-torn0-p0_7-q0_6-r0.03`.
* 4 Dec, 14:05 — **Two more cells of the candidate's cell CERTIFIED in the windows of level 11 (140 of 160 cells of
  the top).** Both took 1 h 35 min of wall time and 13.4 GB, and their certificates were made by the queue at 13:59 and
  14:00 ("checker exit status 0").

  | cell | solve (`summ.py`) | check log (`top30/logs/<cell>.check.log`) | report |
  |---|---|---|---|
  | `onion-th3_10-torn0-p0_1-q7_9-r0.03` | Solved@1e-08, safe-E\* +0.003630 | "B - target >= 0.003628709977638067 … B > target: PROVED" | `plain` True; `cfg_sha256` matches `cfg/<cell>.json` |
  | `onion-th3_10-torn0-p0_1-q8_9-r0.03` | Solved@1e-08, safe-E\* +0.003320 | "B - target >= 0.003318973688415238 … B > target: PROVED" | `plain` True; `cfg_sha256` matches `cfg/<cell>.json` |

  - *`topstatus.py`:* "candidate's cell: cover VERIFIED; 96 cells: 3 -, 93 CERTIFIED"; "in all: 19 -, 140 CERTIFIED,
    1 running; every cover verified: True". The cell running is `g002-q_2_5_8_2_u`, in its window since 12:24.
  - *Next in the windows:* chains 1902818 and 1903166 go on with `g002-q_2_5_8_3_u` and `g002-q_2_5_8_4_u`.
  - *The enumeration's certificates:* `certall.py` ended at 12:37:25 ("done: 212 certified in this run, 0 NOT
    certified, 19551 had a report already; of 19763") and was started again at 13:59. `resolve.py` had 441 left at
    13:56 (521 at 09:22).
  - *Other work of the account:* since 14:00 a Lean build of the owner's Kepler-Verification runs
    (`scripts/build.py -j 1 --reserve 9 --jobmem 5`, one `lean` of about 4 GB). It is small; nothing was changed.
* 4 Dec, 12:30 — **Windows of level 11 started again; `certall.py` caught up.**
  - *The cap:* `capcheck.sh` at 11:54 said "the master has the cap 103 GB, levels.conf gives 103 GB". Master 1892515
    has been solving since 12:02:33, after reading the states (12:03: kept 987).
  - *Dry run* of `winfill.py` at 12:23:33: 9,967 requests of degree 4, falling by 21.2 a minute (about 7.8 h left);
    the account at 34 GiB; it planned four chains.
  - *`winfill.py go`* was started at 12:23 detached, with its output in `top30/logs/winfill-go-20261204-1224.out`. By
    then the account held 38 GiB, so it started three chains, each until 16:53–16:54:
    - 1902818: `onion-th3_10-torn0-p0_1-q7_9-r0.03`, then `g002-q_2_5_8_3_u`;
    - 1903009: `g002-q_2_5_8_2_u`, then `onion-th3_10-torn0-p0_7-q0_6-r0.03`;
    - 1903166: `onion-th3_10-torn0-p0_1-q8_9-r0.03`, then `g002-q_2_5_8_4_u`.
  - *Memory at 12:25:40:* the cells 27 GiB, the account 60.9 GiB, no `lean` process of the account.
  - *Certificates:* `certall.py` ended at 11:31:12 ("done: 496 certified in this run, 0 NOT certified, 19055 had a
    report already; of 19551"), so all 19,551 excluding solves with a kept solution are exact. It was started again at
    12:24.
* 4 Dec, 11:55 — **Level 11 resumed with the full cap after the GH_N13 build ended.** The build's last batch ("F jobs
  16 targets 1") ended at 11:50:59, and at 11:51:50 the account held 2.2 GiB with 121 GiB available. A final `lake
  build` of GH_N13 with `LEAN_NUM_THREADS=8` was started at 11:51 by the owner's other session. From 11:52 to 11:53 it
  held 0 to 13 GiB, with no more than 3 `lean` processes; it was left running.
  - *Done by the Now block's steps:* `memcut-L11` (8) and `HOLD` removed at 11:53:19; `srccheck.sh`: "src unchanged
    (43 files)"; `levels.conf` unchanged (`MEM[11]` 103).
  - *Started:* the supervisor (Section 6) at 11:53:22, bash 1892492, with "first open level 11". It started master
    1892515 at once with "cap 103 GB", 46 processes, and the launcher removed `enum/T30/STOP`.
  - *The pause* lasted from 11:15 to 11:53. Lost: the 46 solves that were running at the guard's event of 11:08.
* 4 Dec, 11:20 — **The memory guard ended level 11's master (event 1 of the level); the enumeration is paused until the
  owner's GH_N13 build ends.** At 11:08:49 the account held 117 GiB with 12 GiB available, and the supervisor ended
  master 1683298 at once (it had kept 967 states, with 23,019 solves stored, 1,899 of them in this session; the 46
  solves that were running are lost).
  - *What took the memory:* the Lean build of the owner's GH_N13 (`~/GH_N13_tools/build.sh B2`, not of this project
    and not touched). It sizes each batch at its start so that 12 GB stay available. It had reached its stage D, with
    22 `lean` processes at a time of up to 4.8 GB each against the 4.2 GB it plans for. Measured from 11:11 to 11:13,
    with N = 16 at only 4 GiB, the build alone swung between 11 and 106 GiB about every 25 s.
  - *Why pause:* beside a build that fills all but 12 GB, every master would be ended again. The guard counts the whole
    account at 114 GiB, and the supervisor gives up after the fourth event.
  - *Done:* the supervisor had started master 1808087 at 11:10 with cap 74 GB (`memcut-L11` 8; 91 GiB available). At
    11:15:20, while that master was still reading the states, `enum/campaign-T30/HOLD` and `enum/T30/STOP` were
    created. The master stopped at 11:19:48, right after reading the states and with no solve running ("stopped
    (file STOP) with 5018 requests queued at level 11"). The supervisor ended at 11:20:10 without an alarm. With no
    master running, `queue.sh` starts nothing.
  - *The windows of `winfill.py`:* all nine cells were started, and the window guard (104 GiB) ended every one of them
    before it finished, on the build's peaks. Seven ran 0.5 to 8 minutes; `onion-th3_10-torn0-p0_1-q7_9-r0.03` ran 23
    and `g002-q_2_5_8_2_u` 59. All three chains have ended; no cell was gained. The lines "… is being solved by
    another process: skipped" in `queue.log` are the queue stepping over the windows' cells, as intended.
  - *Certificates:* `certall.py` ended at 10:59:07 ("done: 1667 certified in this run, 0 NOT certified, 17388 had a
    report already; of 19055"), so all 19,055 are exact. It was started again at 11:15, with 19,551 on record.
    `resolve.py` runs on (about 1 GiB). No `cert/FAILED.txt`.
  - *The build:* it has stage D (1,890 modules in 18 batches of 110; 9 batches done by 11:15) and stage E (261 modules)
    left, about an hour.
  - *To resume:* remove `memcut-L11` (the cut came from the build, not from the enumeration) and `HOLD`; start the
    supervisor by Section 6; then `capcheck.sh`, and `winfill.py` twenty minutes later.
* 4 Dec, 10:00 — **Windows of level 11 started; a Lean build of the owner's GH_N13 shares the account.** `capcheck.sh`
  09:45: "the master has the cap 103 GB, levels.conf gives 103 GB" (master 1683298 solving again since 09:30, after
  reading the 5,064 states of level 10). `winfill.py` dry run 09:52: 11,828 requests of degree 4 falling by 20.4 a
  minute (about 9.6 h left), the account 46 GiB, three chains of three cells; `winfill.py go` at 09:53: chains 1714359,
  1714718, 1715067 (until 15:40, guard 104 GiB). At 09:55:10 the guard of chain 3 closed its window (105 GiB in all; its
  first cell `onion-…torn0-p0_1-q8_9-r0.03` ended a minute after its start); chains 1 and 2 solve
  `onion-…torn0-p0_1-q7_9-r0.03` and `g002-q_2_5_8_2_u`. The cause: from 09:42 a `lake build` of
  `GH_N13/Certificates/G3_Exclusions/X08` (the owner's project; jobs=4, `LEAN_NUM_THREADS=4`) holds 16 to 33 GiB,
  swinging by 8 GiB within 5 s (sampled 09:55:49 to 09:56:14); the account then held 76 to 95 GiB. Nothing of it was
  touched. When level 11 reaches its degree-6 phase (about 19:30) its master grows to 103 GB; if the build still runs
  then, its cap must come down to about 63 GB (`STATE.md`, plan of 09:42), or the guard ends the master again and again.
  The watcher `watchc.sh 1 4` runs since 09:58.
* 4 Dec, 09:35 — **N = 16 resumed, with the whole server.** The owner (about 09:20): "Let's continue the N=16 work.
  The server is idle and for now can use the whole server (all cores/threads, up to 115GB or RAM)"; so the 60 GB
  limit of 2 Dec 09:32 is lifted until the owner says otherwise. Checked at 09:20:51: server idle (load 0.2, the
  account 0.1 GiB, 122 GiB available), `HOLD`, `enum/T30/STOP`, `cert/STOP.resolve` and `top30/QSTOP` in place, no
  `ALARM`, no `cert/FAILED.txt`, `memcut-L11` 0; `srccheck.sh`: "src unchanged (43 files)". Done by the steps "To
  resume" of `STATE.md`: `levels.conf` back to the full-memory caps (copy of `levels.conf.before-60GB`; the 60 GB
  version kept as `levels.conf.60GB-mode`; only the MEM lines and two comment lines differ, COMMON identical) at
  09:21:51; `HOLD` removed and the supervisor started at 09:21:54 (bash 1683275), which started level 11 at once:
  "starting with 46 processes, **cap 103 GB**", master 1683298 (the launcher removed `enum/T30/STOP`); `STOP.resolve`
  removed and `resolve.py` started at 09:22:11 (521 left) and `certall.py` (19,055 excluding solves with a kept
  solution on record, of which the 17,388 of 3 Dec were certified before: about 1,667 to do); `requeue.sh` at 09:22:20
  (QSTOP removed; queue 1684398, 22 cells, none with a symmetry; its check of the old failed cells g004-q_2_5_1_0_u,
  g005-whole, g011-whole: "exit status 1", as expected). The pause lasted 25.5 hours.
* 3 Dec, 07:55 — **All N = 16 work on worldstream paused at the owner's request** (07:47: "Can you make a pause to the
  N=16 Thomson things we are running right now on the server so that the Lean4CAP can finish the most efficient
  way?"). At 07:46 N = 16 held 34.2 GiB (Lean4CAP 64.8 GiB, the account 99.2 GiB, 24 GiB available, load 77 to 87 on
  64 threads). Paused with the programs' own gentle stops, so nothing was lost: at 07:48:19 `enum/campaign-T30/HOLD`,
  `enum/T30/STOP` (HANDOVER Section 6, "Gentle stop of everything") and `cert/STOP.resolve` (`resolve.py` checks it
  between solves). The master 3181806 finished its 46 running solves and ended at 07:49:56 ("stopped (file STOP) with
  15980 requests queued at level 11; start again to continue"); the supervisor 1020624 ended by itself at 07:50:22
  ("the run was stopped with the file STOP; the supervisor ends"), no ALARM; `resolve.py` ended at 07:49:43 after its
  current solve (13 certified in that process, none failed; **521 left**; its log's "done:" line marks the pause, not
  the end). Level 11 at the pause: kept 727, 15,980 requests queued, 3,777 solves since 04:14, stored 22,523, 156.6
  process-hours in the level. The watcher was stopped, with its loop on the server (process 3305574, by its number).
  Checked at 07:50:36: no process of N = 16 left; N = 16 0.0 GiB, Lean4CAP 46.9 GiB, the account 47.0 GiB, 74 GiB
  available. The steps to resume are in `STATE.md` ("To resume").
* 3 Dec, 04:20 — **Level 11 runs again, with the cap 54 GB.** The waiter woke at 04:13:52: the account minus the
  N = 16 processes had stayed below 55 GiB for 20 minutes (33 GiB; Lean4CAP 36 GiB at 04:14 with 56 `tbx.py` and a few
  `conv13.py level 7`; 86 GiB available). Set `enum/campaign-T30/memcut-L11` from 24 to 0 (old file kept as
  `top30/logs/memcut-L11.before-0414`; all three cuts of the level came from the other work) and removed `HOLD` at
  04:14:21; the supervisor 1020624 started level 11 at 04:14:24 with **cap 54 GB** (= `levels.conf`, 60 GB mode),
  46 processes, master python 3181806 (nice 19); `capcheck.sh` at 04:17: "the master has the cap 54 GB, levels.conf
  gives 54 GB" (the master was reading the 5,064 states of level 10; N = 16 4.1 GiB, Lean4CAP 37.7 GiB, 84 GiB
  available). Level 11 stood 2 h 44 min in all (01:30 to 04:14). `resolve.py`: 574 left at 04:10.
* 3 Dec, 02:10 — **The enumeration put on HOLD** while the other work fills the account. The fresh supervisor started
  level 11 at 01:53:34 (cap 38 GB = 54 − 16, master 3931141, 46 processes); at 02:03:14 the account reached 120 GiB
  with 3 GiB available and the guard ended that master (event 1 of this supervisor; no solve of it recorded, stored
  still 20,856); the cut is now 24 (`memcut-L11`: cap at most 30 GB) and at 02:04:15 it could not start again (32 GiB
  available). The Lean4CAP jobs swing between about 65 and 110 GiB within tens of minutes (107 at 01:33, 95 at 01:43,
  89 at 02:04 with 87 `tbx.py`), and each burst of theirs ends our master, adds 8 GB to the cut (two more and the level
  cannot start at all, cap < 20) and brings the machine near its end of memory (3 GiB available at 02:03, other users
  on it). So: `touch enum/campaign-T30/HOLD`, `QUIT` (supervisor 3193848 ended 02:05:15) and a fresh supervisor by
  Section 6 (bash 1020624 at nice 19, 02:05:23: "level 11: file HOLD: nothing is started while it exists"; its counters
  at 0). ALARM read and renamed `ALARM.seen-2026-12-03-0205`. To go on, once the account minus the N = 16 processes
  stays below 55 GiB: `echo 0 > enum/campaign-T30/memcut-L11` (both cuts came from the other work), `rm
  enum/campaign-T30/HOLD`; the supervisor then starts level 11 with min(54, available − 17). A waiter of this session
  wakes on that (20 minutes in a row below 55 GiB), on ALARM, on `cert/FAILED.txt`, or after four hours. `certall.py`
  went through at 02:05:17: 885 certified in that run, none NOT certified: **all 17,388 then on record exact**; not
  started again (no solve recorded since; start it when the level runs again).
* 3 Dec, 01:50 — **The supervisor started afresh (only its counters change; no code changed).** At 01:41:55 it wrote
  ALARM "the master 3794031 has ended without finishing the level (event 1)": after a start that fails for want of
  memory its variable `started` still names the level, so every retry (about every eleven minutes) counts as an
  unexpected end of the old master, and at the fourth (about 02:15) it would have ended with nothing running. Ended it
  with `touch enum/campaign-T30/QUIT` (01:43:25: "the supervisor ends and leaves the run as it is"; no master was
  running) and started it again by the command of Section 6: bash 3193848 at nice 19, 01:43:34, "first open level
  11". A fresh supervisor does not count failed starts (`started=0` until a start succeeds). It could not start level
  11 (28 GiB available − 17 = 11 GB < 20) and tries every ten minutes. Both ALARMs read and renamed
  (`ALARM.seen-2026-12-03-0143`, `-0144`). `memcut-L11` still 16 (cap at most 38 GB). Lean4CAP at 01:43: 94.7 GiB, the
  account 96.1 GiB. The same will happen after any later guard event whose restart fails; then the same QUIT and
  restart. `certall.py`: 200 more certified by 01:42, none NOT certified.
* 3 Dec, 01:40 — **The memory guard again at level 11 (event 2, 01:30:54); level 11 does not run since.** The other
  work of the account (Lean4CAP: `tbx.py` solves of `Lean4CAP-n13/cfg/enum/L07-D10` configurations, about 3.4 GB
  each, new ones every few minutes) grew from about 65 to about 95 GiB between 01:22 and 01:30; with master 3794031
  (cap 25 GB) the account reached 120 GiB, 6 GiB available, and the supervisor ended that master (lost: its running
  solves; at its end kept 437, 16,012 requests of degree 4 and 1,615 of degree 6 queued, 2,088 solves since 22:51,
  73.6 process-hours in level 11). Lean4CAP then took the freed memory too: 187 processes, 107.3 GiB at 01:33; the
  account 110.4 GiB, 15 GiB available. The supervisor has cut the cap of level 11 by 16 GB in all (file
  `enum/campaign-T30/memcut-L11`: at most 54 − 16 = 38 GB for the rest of the level) and at 01:31:55 could not start
  it (22 GiB available − 17 = 5 GB < 20); it tries every ten minutes and starts once 37 GiB are available. I changed
  nothing in the run. `ALARM` (two lines) read and renamed `ALARM.seen-2026-12-03-0133`. Read in `campaign.sh`: the
  supervisor gives up at the **fourth** guard event of a level (`nhard > MAXHARD = 3`), not after the third as
  HANDOVER Section 4 says; each event cuts 8 GB more, and RECONF does not undo the cut. While the other work holds
  about 107 GiB the enumeration stands, and each such day moves the end by a day (told the owner). `certall.py`: the
  run of 22:54 went through at 00:37:06 (1,005 certified in it, none NOT certified: **all 16,503 then on record
  exact**); started again at 01:34 (python 2357445) for the 17,388 now on record. `resolve.py` (by its own rule it
  waits before each solve while the account holds more than 107 GiB): 654 left at 01:24.
* 2 Dec, 23:10 — **Audit of level 10** (`audit-level.sh 10`, 22:55 to 23:06, 10 min 43 s): `t1_closure` exit 0,
  **HOLES: 0**, INFO items 0 (189,111 witness searches, 37,255,432 embedding tests, 13,530 distinct excluded patterns
  used as witnesses); `t2_chains` exit 0, **PROBLEMS: 0**, no FALSE-EXCLUSION, the renumbered copy gives the same sets
  of kept states; **src unchanged** (43 files); the COMMON line unchanged. The jump of the counts at the restart of
  09:41 (123 more kept states with no solve in between) is no hole; whether those states are in excess cannot be seen
  from the audit, and they could only cost time (2.4 % of the level's 5,064).
* 2 Dec, 23:05 — **Level 10 done at 22:13:59:** 5,064 kept states (4,753 (graph, closed, current), 4,560 patterns,
  2,721 graphs), 5 of them states of `X*` (the candidate is kept); about 1,128 process-hours (839.0 under the first
  master, 289.4 under the second) against the forecast's 1,090; 41 hours from 1 Dec 05:13; 19,773 stored patterns.
  Kept states above the forecast's 3,000 to 4,500 by an eighth, far below the 15,000 of Section 6. `"note": "inf"`:
  the one record in `solves.jsonl` is the known θ = 2/5 solve of 28 Nov (`REVIEW-enum.md`, L1), none at θ = 3/10.
  `audit-level.sh 10` started at 22:55 (result in the entry above). Level 11 started at 22:13:59 with the cap 54 GB.
  **At 22:50:46 the memory guard ended its master** 2256598 (event 1 of 3; the account at 114 GiB, 11 GiB available):
  about 70 Lean4CAP processes (`Lean4CAP-n13` configurations solved by `tbx.py`, nice 19, started about 22:34 and
  22:46) had grown to 78.7 GiB, while N = 16 held about 35 GiB (114 − 79). The supervisor started level 11 again at
  22:51:47 with the **cap 25 GB** (42 GiB available − 17), master python 3794031; lost only running solves of degree
  4. `ALARM` read and renamed `ALARM.seen-2026-12-02-2250`. At 25 GB the phase of degree 6 runs 7 solves at a time in
  place of 16 (60 GB mode) or 31 (full memory); the cap is raised again by RECONF once the other work shrinks (more
  does not fit under the account's guard beside 79 GiB). `certall.py` went through at 19:03 (654 certified in that
  run, none NOT certified: **all 15,498 then on record exact**); started again at 22:54 (python 134274) for the 16,503
  now on record. `resolve.py`: 694 left at 22:46 (the 11-point ones done).
* 2 Dec, 18:05 — The watcher woke at 17:59 on its four hours (no ALARM). Status at 17:59 normal: supervisor and
  master 158455 alive, cap 54 GB = levels.conf; level 10 at 4,836 kept and 919 queued (17:58), 1,927 solves by this
  master, 190.7 process-hours (the level about 1,030 so far, about 1,130 reckoned in all against the forecast's
  1,090); since 13:56 the queue shrank by about 200 an hour (load 42), end reckoned 2 Dec 22:30 to 3 Dec 00:30.
  `certall.py` went through at 14:11 (131 certified in that run, none NOT certified: **all 14,844 then on record
  exact**); started again at 17:59 (python 1021087) for the 15,498 now on record. `resolve.py`: 894 left at 17:21.
  `FAILED.txt` absent. The top unchanged (138 of 160, paused). N = 16 processes 52.1 GiB; the account 101.3 GiB, of it
  48.8 GiB Lean4CAP (20 processes): 12.7 GiB left before the supervisor's 114 GiB guard. **`top30/watchc.sh`
  repaired:** it looked for `../../cert/FAILED.txt` (that is `~/Extrapolation/cert`, which does not exist), so it
  would never have woken on a failed certificate; now `../cert/FAILED.txt`, the same one-line change in the local
  and the server copy (copies of the old one: `top30/logs/watchc.sh.before-1800` on the server). The status command
  of HANDOVER Section 3 always read the right file, so nothing was missed: no `FAILED.txt` has existed. Watcher
  started again (five hours, so that it wakes near the end of level 10).
* 2 Dec, 14:00 — The watcher woke at 13:58 on its four hours (no ALARM). Status at 13:58 normal: supervisor and
  master 158455 alive, cap 54 GB = levels.conf; level 10 at 4,508 kept and 1,728 queued (13:56), 886 solves by this
  master, 97.0 process-hours; since 13:06 the queue shrank by about 170 an hour (the load fell to 47), end reckoned
  3 Dec 00:00 to 02:30. `certall.py` went through at 13:29 (173 certified in that run, none NOT certified: **all
  14,713 then on record exact**); started again at 13:58 (python 667882) for the 14,844 now on record. `resolve.py`:
  1,054 left at 13:43. `FAILED.txt` absent. The top unchanged (138 of 160, paused). N = 16 processes 52.6 GiB, the
  account 91.3 GiB. Watcher started again (four hours).
* 2 Dec, 13:12 — Status at 13:08, all normal: no ALARM, supervisor 2601275 and master 158455 alive, cap 54 GB =
  levels.conf; level 10 at 4,478 kept and 1,872 queued (13:06), 704 solves by this master, 77.0 process-hours; the
  queue shrinks by about 150 an hour, end reckoned 3 Dec 00:30 to 03:00; the level comes to about 1,200 process-hours
  (forecast 1,090). `certall.py` went through at 12:17 (254 certified in that run, none NOT certified: **all 14,540
  then on record exact**); started again at 13:10 (python 1216129) for the 14,713 now on record. `resolve.py`: 1,094
  left at 12:40. `FAILED.txt` absent. The top unchanged (138 of 160, queue paused). N = 16 processes 53.0 GiB, the
  account 96.1 GiB. **Time left under the 54 GB caps** (the owner asked): the solves that fit are 16 instead of 31 at
  level 11, 10 instead of 20 at 12, 7 instead of 14 at 13, 6, 4 and 4 instead of 10, 8 and 7 at 14 to 16 (threads by
  `BIGT` unchanged), so levels 11 to 16 run at about half speed: about 20 to 41 days by the forecast's process-hours
  (9,220 to 15,720; at 384, about 450, about 450 and about 500 a day), about 28 in the middle, a tenth more if they
  overrun like level 10; then 2 to 4 days for the rest (the 22 cells of the top, the last certificates, `F₁₆` against
  the sampled graphs, the final RECHECK pass, the text). In all about five weeks (early January; 3.5 to 7 weeks); with
  the full memory about three weeks (around Christmas). Each day under the limit moves the end by about half a day.
* 2 Dec, 11:52 — Status at 11:48, all normal: no ALARM, supervisor and master 158455 alive, cap 54 GB = levels.conf,
  level 10 at 4,418 kept and 2,067 queued with 23 solves (453 solves by this master since 09:41); the queue shrinks by
  about 150 to 160 an hour (the load rose to 88 from other work of the account), end reckoned 3 Dec 00:30 to 03:00.
  `certall.py` went through at 10:04 (92 certified in that run, none NOT certified: **all 14,286 then on record exact**);
  started again at 11:50 (python 954617) for the 14,540 now on record. `resolve.py`: 1,134 left at 11:34. `FAILED.txt`
  absent. The top unchanged: 138 of 160 certified, every cover verified, queue paused. Memory: the N = 16 processes
  52.3 GiB (56.2 GB, inside the owner's 60 GB); the whole account 94.7 GiB, the other 42 GiB are Lean4CAP jobs
  (about 14 `tbx.py` SDP solves at nice 5, 1 to 7.5 GB each, and `hered13.py`), so about 19 GiB are left before the
  supervisor's 114 GiB guard on the account; the machine had 29 GiB available.
* 2 Dec, 10:00 — The 60 GB limit holds: level 10 stopped gently from 09:34:11 to 09:40:10 (the master waited for its
  26 running solves, none lost) and started again at 09:41:12 with the cap 54 GB (new master python 158455, 23 solves
  at a time); at 09:55 the N = 16 processes held 52.6 GiB (56.5 GB), the whole account 55.8 GiB. On reading the
  records again (32,996 solves, 17,742 stored excluded patterns) the master's counts went from 4,159 kept and 2,474
  queued (09:39:38) to 4,282 kept and 2,383 queued (09:44:08) with no solve in between; to be compared at the level's
  audit (a state kept in excess costs time at level 11, it cannot open a hole). Two more cells certified (`--plain`,
  PROVED, report and cfg checksum matching): `g002-q_2_5_8_1_u` +0.0100, `…torn0-p0_1-q7_8-r0.03` +0.0038. **The top:
  138 of 160 cells certified** (the candidate's cell 91 of 96, g002 3 of 9), every cover verified; none running, 22
  not started (queue paused). `certall.py` went through at 09:45 (335 certified in that run, none NOT certified,
  14,194 then on record); started again at 09:56 (python 406697) for the 14,286 now on record. `resolve.py`: 1,214
  left at 09:34.
* 2 Dec, 09:45 — **The owner's limit: at most 60 GB of memory for all N = 16 work, until the owner says otherwise**
  (asked at 09:32). Done: the top's queue paused with `top30/QSTOP` (09:33); `g002-q_2_5_8_2_u`, started about 09:27,
  ended by its process numbers (6 minutes lost); the two other cells (`…torn0-p0_1-q7_8-r0.03`, `g002-q_2_5_8_1_u`) run
  to their end, about 09:55 to 10:05. In `enum/campaign-T30/levels.conf` `MEM[10]` to `MEM[16]` set to 54 (before 62,
  103, 103, 103, 90, 90, 90; copy `levels.conf.before-60GB`; the line COMMON unchanged, `src` unchanged), RECONF at
  09:34: the supervisor stops level 10 gently and starts it again with the cap 54 GB (about 23 solves of 2.3 GB; with
  the idle workers, the master, `resolve.py` and `certall.py` about 56 GB). Cost while the limit holds: level 10 a
  little slower than before 08:06 and about as fast as since (fewer solves, but they no longer share cores with the
  top's cells and the other work); levels 11 to 16 at about half speed. The other work in the account still counts
  for the supervisor's 114 GiB, so it has about 55 GiB. Before that, at the wake of 09:26, six more cells certified
  (`--plain`, PROVED, report and cfg checksum matching): `g001-q_2_5_10_9_u` +0.0061 (g001 complete, 11 of 11),
  `g002-hs_2_5_8_u` +0.0086, `g002-q_2_5_8_0_u` +0.0130, and of the candidate's cell `…torn0-p0_1-q5_11-r0.03` +0.0032,
  `…torn0-p0_1-q5_15-r0.03` +0.0033, `…torn0-p0_1-q6_12-r0.03` +0.0035. **The top: 136 of 160 cells certified** (the
  candidate's cell 90 of 96), every cover verified; 2 running, 22 not started. A fault found and repaired: at 09:14:24
  the queue dropped five cells of the candidate's cell (`…p0_1-q7_9`, `…p0_1-q8_9`, `…p0_7-q0_6`, `…p0_7-q1_6`,
  `…p0_7-q5_15`, none of them running) as "being solved by another process". `topstatus.py` runs `covercheck.py` with
  the paths `…/top30/cfg/NAME.json` of all cells of a cover as its arguments, and the queue's test for a running cell
  (its `ps` listing searched for `top30/cfg/NAME.json`) matched them; a cell skipped that way leaves the queue's list
  for good. `requeue.sh` at 09:31 put them back (queue 4070856, 24 cells; the old queue had started
  `g002-q_2_5_8_2_u` meanwhile). Lesson: after a status command, look in `logs/queue.log` for "being solved by another
  process" on cells that are not running; if there are any, run `requeue.sh`.
* 2 Dec, 09:16 — `certall.py` went through at 07:47 (440 certified in that run, none NOT certified, 13,859 then on
  record); started again at 09:13 (python 3722949) for the 14,194 now on record. Other work, not of this project,
  shares the account: since 08:06 32 `nlcheck_v5` processes (nice 5 and 10, a few MB each), since 09:08 three
  `tbx.py` SDP probes (nice 5, about 7.5 GiB together). At 09:10 to 09:12 the account held 104 to 107 GiB (16 to 19
  GiB available on the machine): about 3 GiB below the queue's kill line (110) and 7 GiB below the supervisor's 114.
  The load rose from about 41 to about 70 on 64 cores; the level-10 queue shrank by about 175 an hour after 08:06
  against 200 to 220 before (our processes run at nice 19 and yield the cores). `topstatus.py` at 09:14 counts 135 of
  160 cells CERTIFIED, 3 running, 22 not started; the cells certified since 07:08 are checked one by one at the next
  wake.
* 2 Dec, 07:08 — Six more cells certified (`--plain`, PROVED, report and cfg checksum matching): `g001-q_2_5_10_3_u`
  +0.0087, `g001-q_2_5_10_4_u` +0.0056, `g001-q_2_5_10_6_u` +0.0031, and of the candidate's cell
  `…torn0-p0_1-q12_13-r0.03` +0.0042, `…torn0-p0_1-q1_6-r0.03` +0.0034, `…torn0-p0_1-q5_10-r0.03` +0.0033. **The top:
  130 of 160 cells certified** (the candidate's cell 87 of 96; g001 10 of 11), every cover verified; 28 cells left in
  the queue at 07:04, 3 of them running. `certall.py` went through at 05:15 (427 certified in that run, none NOT
  certified, of 13,419) and was started again at 07:05 for the 13,859 now on record; `resolve.py` 1,334 left (06:18;
  the 10-point ones are all done). Level 10: 3,962 kept, 2,959 queued at 07:03 (about 200 an hour; end now reckoned
  2 Dec 21:00 to 23:00). No alarm; account 89.3 GiB.

* 2 Dec, 04:42 — `g018-whole` (B − Ẽ ≥ 0.0093) and `g024-whole` (≥ 0.0135) certified (`--plain`, PROVED, report and
  cfg checksum matching): their four and three cells in `top30/try/acells.txt` replaced by them (backups
  `try/acells.txt.before-g018-whole` and `.before-g024-whole`; the same files on both machines), `topstatus.py`: both
  covers VERIFIED, 1 cell CERTIFIED each; queue started again at 04:38 (36 cells, none with a symmetry; the last g004
  piece 26th). **`g002-whole` failed**: its solve ended at bound − E* = −0.0020 (Solved@1e-08, so no certificate); as
  with g011 and g005 nothing is needed, g002 keeps its nine cells (all queued); no whole cell is left to try. Three more
  certified the same way: `g001-q_2_5_10_2_u` +0.0084, `…torn0-p0_1-q11_12-r0.03` +0.0033, `…torn0-p0_1-q11_13-r0.03`
  +0.0038. **The top: 124 of 160 cells certified** (the candidate's cell 84 of 96), every cover verified. `certall.py`
  went through at 02:28 (190 certified in that run, none NOT certified, of 12,992) and was started again at 04:34 for the
  13,419 now on record; `resolve.py` 1,454 left (04:32). Level 10: 3,776 kept, 3,464 queued at 04:33 (191 an hour over
  the last six hours, 208 over the last two and a half; end now reckoned 2 Dec 21:00 to 3 Dec 01:00). No alarm; account
  86.3 GiB.

* 2 Dec, 02:12 — Six more cells of the candidate's cell certified (`--plain`, PROVED, report and cfg checksum
  matching): `…torn0-p0_1-q0_6-r0.03` +0.0034, `…torn0-p0_1-q10_15-r0.03` +0.0036, `…torn0-p0_7-q11_13-r0.03` +0.0035,
  `…torn0-p0_7-q12_13-r0.03` +0.0037, `…torn0-p0_7-q5_10-r0.03` +0.0035, `…torn0-p0_7-q7_8-r0.03` +0.0040. **The top:
  119 of 165 cells certified** (the candidate's cell 82 of 96; the count of 01:02 still had `…torn0-p0_7-q11_12-r0.03`,
  certified at 00:57, as running), every cover verified; `g024-whole` has run since 01:19, `g018-whole` since 01:35.
  `certall.py` went through at 01:14 (152 certified in that run, none NOT certified, of 12,802) and was started again
  at 02:10 for the 12,992 now on record; `resolve.py` 1,694 left (01:40). Level 10: 3,605 kept, 3,970 queued at 02:07
  (about 180 an hour). No alarm; account 86.7 GiB.

* 2 Dec, 01:02 — `g014-whole` certified (`--plain`, PROVED, B − Ẽ ≥ 0.0055, report and cfg checksum matching): its
  six cells in `top30/try/acells.txt` replaced by it (backup `try/acells.txt.before-g014-whole`; the same file on both
  machines), `topstatus.py`: g014 cover VERIFIED, 1 cell CERTIFIED; queue started again at 00:59 (55 cells, 4 with a
  symmetry; the last g004 piece 38th). Five more cells of the candidate's cell certified the same way:
  `…torn0-p0_1-q10_13-r0.03` +0.0042, `…torn0-p0_1-q1_11-r0.03` +0.0045, `…torn0-p0_1-q8_10-r0.03` +0.0034,
  `…torn0-p0_1-q8_13-r0.03` +0.0040, `…torn0-p0_7-q11_12-r0.03` +0.0033. **The top: 112 of 165 cells certified** (the
  candidate's cell 75 of 96), every cover verified. `certall.py` went through at 00:50 (536 certified in that run, none
  NOT certified, of 12,650) and was started again at 00:57 for the 12,802 now on record; `resolve.py` 1,774 left
  (00:38). Level 10: 3,506 kept, 4,189 queued at 00:55 (170 to 185 an hour). No alarm; account 97.2 GiB.

* 1 Dec, 23:58 — `g008-whole` certified (`--plain`, PROVED, B − Ẽ ≥ 0.0021, report and cfg checksum matching): its
  six cells in `top30/try/acells.txt` replaced by it (backup `try/acells.txt.before-g008-whole`; the same file on both
  machines), `topstatus.py`: g008 cover VERIFIED, 1 cell CERTIFIED; queue started again at 23:56 (68 cells, 10 with a
  symmetry; the last g004 piece 45th). Five more certified the same way: `…b30_W-p0_10-lo` +0.0451, `…b30_W-p0_13-lo`
  +0.0756, `…b30_W-p0_3-hi` +0.0514, `…torn0-p0_1-q0_15-r0.03` +0.0038, `…torn0-p0_1-q0_7-r0.03` +0.0040. **The
  top: 106 of 170 cells certified** (the candidate's cell 70 of 96), every cover verified; `g014-whole` has run since
  23:08. `certall.py` went through at 23:29 (1,563 certified in that run, none NOT certified, of 12,114) and was
  started again at 23:54 for the 12,650 now on record; `resolve.py` 1,854 left (23:33). Level 10: 3,428 kept, 4,371
  queued at 23:51 (about 185 an hour). No alarm; account 91.1 GiB.

* 1 Dec, 22:45 — Six slabs of the candidate's cell certified (`--plain`, PROVED, report and cfg checksum
  matching): `…b30_W-p0_1-lo` +0.0330, `…b30_W-p0_2-hi` +0.0259, `…b30_W-p0_2-lo` +0.0286, `…b30_W-p0_5-hi`
  +0.0283, `…b30_W-p2_3-hi` +0.0287, `…b30_W-p2_3-lo` +0.0481. **The top: 100 of 175 cells certified** (the
  candidate's cell 65 of 96), every cover verified; `g008-whole` has run since 22:22. `certall.py`: 1,000 new ones,
  none failed (22:26); `resolve.py` 1,934 left. Level 10: 3,359 kept, 4,579 queued at 22:43 (about 180 an hour).
  No alarm; account 91.1 GiB.
* 1 Dec, 22:15 — **`g015-whole` certified, +0.0059** (no symmetry, 1 h 15 min; `--plain`, PROVED, report and
  cfg checksum matching). g015's six cells, all without symmetry and none started, were replaced by it (old file
  `try/acells.txt.before-g015-whole`, both machines). `topstatus.py`: "graph g015: cover VERIFIED; 1 cells: 1
  CERTIFIED". `requeue.sh` from 22:13. The plan of 13:45: 13 graphs tried, 11 whole cells certified, 2 failed;
  still to come, all without symmetry: g008, g014, g024, g018 and g002.
  Further certificates (same checks): `…b25_30-p0_13-lo` +0.0664, `…b25_30-p0_1-lo` +0.0250, `…b25_30-p0_3-hi`
  +0.0451, `…b30_W-p0_8-hi` +0.0088, `…b30_W-p0_8-lo` +0.0154. The top: 94 of 175 cells certified (the
  candidate's cell 59 of 96), every cover verified.
  `certall.py`: 800 new ones certified by 22:04, none failed (6.5 s each); `resolve.py` 1,974 left (21:56).
  Level 10: 3,333 kept, 4,676 queued at 22:11 (the queue shrank by 142 in 50 minutes, about 170 an hour). No
  alarm; account 87.3 GiB.
* 1 Dec, 21:25 — **`g023-whole` certified, +0.0107** (no symmetry, 1 h 15 min; `--plain`, PROVED, report and
  cfg checksum matching). g023's four cells, all without symmetry and none started, were replaced by it (old file
  `try/acells.txt.before-g023-whole`, both machines). `topstatus.py`: "graph g023: cover VERIFIED; 1 cells: 1
  CERTIFIED". `requeue.sh` from 21:23. The plan of 13:45: 12 graphs tried, 10 whole cells certified, 2 failed;
  still to come, all without symmetry: g015 (running since 20:43), g008, g014, g024, g018 and g002.
  Further certificates (`--plain`, PROVED, report and cfg checksum matching): `g011-q_2_5_5_3_u` +0.0037,
  `g012-hs_2_5_3_u` +0.0291, `g012-q_2_5_3_2_u` +0.0105, `…b25_30-p0_10-lo` +0.0389, `…b25_30-p2_3-hi` +0.0224.
  The top: 88 of 180 cells certified (the candidate's cell 54 of 96), every cover verified.
  `certall.py`: 400 new ones certified by 21:20, none failed (6.3 s each); `resolve.py` 2,054 left (20:49).
  Level 10: 3,290 kept, 4,818 queued at 21:21 (the queue shrank by 142 in 46 minutes, about 185 an hour). No
  alarm; account 102.9 GiB at 21:22, again with three cells without symmetry at once, within the queue's limits.
* 1 Dec, 20:40 — **`certall.py` went through and was started again.** At 20:09 it ended with "done: 10551
  certified in this run, 0 NOT certified": every excluding solve that had a kept solution on its way through is
  certified exactly. It was started again at 20:37 by the command of Section 6 of `HANDOVER.md` ("whenever it has
  ended"; python 3314635). It now sees 12,114 excluding solves with a kept solution (level 10's since 10:24
  included), so about 1,560 new ones, about 1.4 h. `resolve.py`: 2,094 left (20:18).
  Six more cells certified (`--plain`, PROVED, report and cfg checksum matching): `g011-hs_2_5_5_u` +0.0133,
  `g011-q_2_5_5_1_u` +0.0084, `…b20_25-p0_1-lo` +0.0155, `…b25_30-p0_2-hi` +0.0193, `…b25_30-p0_2-lo` +0.0222,
  `…b25_30-p2_3-lo` +0.0277. The top: 82 of 183 cells certified (the candidate's cell 52 of 96), every cover
  verified. `g023-whole` is in its 74th minute.
  Level 10: 3,257 kept, 4,960 queued at 20:35. In the 44 minutes since 19:51 the queue shrank by 151 (about 205 an
  hour) and only 20 states were kept. No alarm; account 93.6 GiB (101 to 103 GiB between 20:25 and 20:35, within
  the queue's limits).
* 1 Dec, 19:55 — **`g010-whole` certified, +0.0055** (no symmetry, 1 h 14 min; `--plain`, PROVED, report and
  cfg checksum matching). g010's eight cells, all without symmetry and none started (about 10 process-hours of
  solving), were replaced by it (old file `try/acells.txt.before-g010-whole`, both machines). `topstatus.py`:
  "graph g010: cover VERIFIED; 1 cells: 1 CERTIFIED". `requeue.sh` from 19:53. The plan of 13:45: 11 graphs
  tried, 9 whole cells certified; still to come, all without symmetry: g023 (running since 19:24), g015, g008,
  g014, g024, g018 and g002.
  Further certificates (`--plain`, PROVED, report and cfg checksum matching): `g007-q_2_5_4_3_u` +0.0077,
  `…b20_25-p0_1-hi` +0.0061, `…b25_30-p0_5-hi` +0.0176, `…b25_30-p0_8-hi` +0.0067, `…b25_30-p0_8-lo` +0.0090.
  The top: 76 of 183 cells certified, every cover verified.
  **Level 10:** 3,237 kept, 5,111 queued at 19:51. The queue shrank by 172 in the last hour (181 to 199 an hour
  between 11 and 18 h), because more requests arrive. End reckoned for 2 December 23:00 to 3 December 02:00, at
  1,180 to 1,250 process-hours, against the forecast of 1,090 (1,150 expected, Section 6 of `HANDOVER.md`). Since
  10 h, 28 % of the solves kept a state, so about 5,000 states at the end (correcting the 4,400 of 18:45), far
  below the 15,000 of Section 6. This is not a case for Section 7. `certall.py` 10,400, none failed (now at 12
  labelled points); `resolve.py` 2,134 left. No alarm; account 93.1 GiB. Between 19:35 and 19:45 the supervisor saw
  104 to 105 GiB, with three cells without symmetry running at once. That is within the queue's limits
  (`START_GIB` 108, `KILL_GIB` 110) and below the supervisor's 114.
* 1 Dec, 18:45 — **the third cut closes the g004 cell.** The decisive piece `…-c10_15b-c2_6b-c3_7b` (soft edges
  10–15, 2–6 and 3–7 high) is certified at +0.0037, its mirror `…-c2_6a-c3_7a` at +0.0074 (`--plain`, PROVED).
  Each soft edge put high raised the bound by about 0.001 to 0.002. Left of g004: the piece `…-c2_6a-c3_7b` (no
  symmetry, 84th in the queue; two soft edges low, expected to close easily). The cell no longer resists, so there is
  nothing for the owner under Section 7.
  Also certified: `…b20_25-p0_13-lo` +0.0484. The top: 70 of 190 cells certified, every cover verified.
  **Level 10, measured from `rec/enum16/solves.jsonl`:** a steady 200 to 207 solves of degree 6 an hour, all of the
  same size (16,632 equations), mean 450 s each as in the morning. The queue shrinks by about 185 to 190 an hour net
  because new requests keep arriving: 5,312 queued at 18:41, 3,136 kept. Its end is reckoned for 2 December, 23:00
  to midnight, at about 1,200 process-hours against the forecast of 1,090 (+10 %). The share of kept states rose
  in the afternoon (86 and 97 an hour at 16 and 17 h, against 35 to 48 before), so about 4,400 states at the end:
  the top of the forecast of 3,000 to 4,500, far from the 15,000 of Section 6. `certall.py` 10,000 (now at 11
  labelled points), none failed; `resolve.py` 2,294 left. No alarm; account 97.2 GiB.
* 1 Dec, 18:20 — **`g021-whole` certified, +0.0124** (no symmetry, 1 h 19 min; `--plain`, PROVED, cell checksum
  bound). g021's five cells, all without symmetry and none started, were replaced by it (old file
  `try/acells.txt.before-g021-whole`, both machines). `topstatus.py`: "cover VERIFIED; 1 cells: 1 CERTIFIED".
  `requeue.sh` at 18:19: 131 cells. The plan of 13:45: 10 graphs tried, 8 whole cells certified, replacing 33
  unsolved cells (24 without symmetry, 9 with); 2 failed. Still to come, all without symmetry: g010, g023, g015,
  g008, g014, g024, g018 and g002.
  Further certificates: `g007-q_2_5_4_0_u` +0.0037, `g007-q_2_5_4_2_u` +0.0066, `…b20_25-p0_10-lo` +0.0274,
  `…b20_25-p0_3-hi` +0.0313. g004: the decisive piece `…-c10_15b-c2_6b-c3_7b` has run since 18:02, its mirror
  `…-c2_6a-c3_7a` since 18:10. The top: 67 of 190 cells certified, every cover verified. Level 10: 3,099 kept,
  5,387 queued at 18:13 (about 191 an hour since 11:34; end reckoned for 2 December about 22:30). `certall.py`
  9,600, none failed; `resolve.py` 2,334 left. No alarm; account 87.3 GiB.
* 1 Dec, 17:53 — **the upper half `g004-q_2_5_1_0_u-c10_15b` is not excluded either.** The checker printed NOT
  PROVED at −0.00052 (the solver −0.00044); the first cut had raised the bound by 0.0010.
  **Second and third cut, made together at 17:50.** The cell's symmetry swaps its six untyped soft edges in pairs,
  so a single cut would leave both halves without symmetry (2 cells of 14 GB). Instead the swapped pair 2–6, 3–7
  (the soft edges next to the low edge 0–1) was cut at 2/5. Of the four pieces three are needed, since (high, low) is
  the image of (low, high) under the symmetry:
  * `…-c10_15b-c2_6b-c3_7b`: both high, two automorphisms; the decisive one, 2nd in the queue.
  * `…-c2_6a-c3_7a`: both low, two automorphisms.
  * `…-c2_6a-c3_7b`: no symmetry.
  `covercheck.py` verifies g004's cover with its 5 cells (256 products, every cell needed), on both machines. List
  backup `try/acells.txt.before-split2-g004`. `requeue.sh` at 17:52: 141 cells. 10.6 of `STRATEGY.md` has the rows.
  **If the piece with both edges high fails too, this cell has resisted three cuts:** then I stop and tell the owner
  (Section 7, item 2).
  Certified: `g007-hs_2_5_4_u` +0.0173, `…b15_20-p0_4-hi` +0.0455, `…b20_25-p0_2-hi` +0.0110, `…b20_25-p0_2-lo`
  +0.0131, `…b20_25-p2_3-hi` +0.0130. The top: 62 of 194 cells certified, every cover verified. Level 10: 3,067
  kept, 5,453 queued at 17:47 (about 193 an hour since 11:34; end reckoned for 2 December about 22:00).
  `certall.py` 9,400, none failed; `resolve.py` 2,414 left. No alarm; account 96.3 GiB.
* 1 Dec, 17:08 — **`g022-whole` certified, +0.0116** (`--plain`, PROVED, cell checksum bound). g022's two cells
  (both with a symmetry, not started) were replaced by it (old file `try/acells.txt.before-g022-whole`, both
  machines). `topstatus.py`: "cover VERIFIED; 1 cells: 1 CERTIFIED". `requeue.sh` at 17:08: 144 cells.
  `g025-whole` is certified too (+0.0159). It is not a cell of any cover, since g025 is not one of the 24 sampled
  graphs; if g025 is in `F₁₆` after level 16, this certificate covers it.
  The plan of 13:45: of 9 graphs tried, 7 whole cells certified, replacing 28 unsolved cells (19 without symmetry,
  9 with); 2 failed. Still to come, all without symmetry: g021 (running), g010, g023, g015, g008, g014, g024, g018
  and g002.
  Slabs certified: `…b15_20-p0_10-hi` +0.0691, `…b15_20-p0_1-lo` +0.0090, `…b20_25-p0_8-lo` +0.0025 (as its pilot),
  `…b20_25-p2_3-lo` +0.0112. The top: 57 of 192 cells certified, every cover verified. Level 10: 2,987 kept, 5,601
  queued at 17:03 (about 192 an hour since 11:34; end reckoned for 2 December about 22:00). `certall.py` 8,600, none
  failed; `resolve.py` 2,494 left. No alarm; account 95.4 GiB.
* 1 Dec, 16:05 — **four more whole cells certified, four more graphs done** (`--plain`, PROVED, cell checksum bound):
  `g006-whole` +0.0013, `g013-whole` +0.0023 (no symmetry, 1 h 15 min), `g020-whole` +0.0086, `g017-whole` +0.0060.
  Their graphs' lines in `try/acells.txt` were replaced by the whole cells: g006, g013 and g020 at 15:57 (old file
  `…before-g006-g013-g020-whole`), g017 at 16:01 (`…before-g017-whole`), both machines. None of the replaced cells
  had started, except `g006-hs_2_5_5_u`, which was certified but is no longer needed. `topstatus.py`: each "cover
  VERIFIED; 1 cells: 1 CERTIFIED", every cover verified. `requeue.sh` at 15:59 and 16:03: 152 cells left.
  **The plan of 13:45 so far:** 6 of 8 whole cells certified. They replaced 26 unsolved cells (19 without symmetry,
  7 with); the 2 failures cost 2 cells with a symmetry. Slabs certified: `…b15_20-p0_10-lo` +0.0170,
  `…b15_20-p0_13-lo` +0.0305, `…b15_20-p0_3-hi` +0.0195. The top: 52 of 193 cells certified, every cover verified.
  Level 10: 2,890 kept, 5,828 queued at 15:53 (about 192 an hour since 11:34; end reckoned for 2 December about
  22:00). `certall.py` 7,000, none failed; `resolve.py` 2,654 left. No alarm; account 95.8 GiB.
* 1 Dec, 15:22 — **`g016-whole` certified, +0.0021** (`--plain`, PROVED, cell checksum bound). g016's four cells
  (one with a symmetry, three without), none started, were replaced by it (old file
  `try/acells.txt.before-g016-whole`, both machines). `topstatus.py`: "graph g016: cover VERIFIED; 1 cells: 1
  CERTIFIED". `requeue.sh` at 15:21: 177 cells. `g005-whole` fails (−0.0017, NOT PROVED); its own cells follow.
  Whole cells so far: two certified (g009 and g016; they saved 8 cells, 6 of them without symmetry), two failed
  (g011 and g005; they cost 2 cells with a symmetry). Slabs certified: `…b12_15-p0_4-hi` +0.0254,
  `…b15_20-p0_2-hi` +0.0052, `…b15_20-p0_2-lo` +0.0065, `…b15_20-p2_3-hi` +0.0060. The top: 46 of 208 cells
  certified, every cover verified. Level 10: 2,862 kept, 5,946 queued at 15:17 (about 190 an hour since 11:34; end
  reckoned for 2 December about 22:00). `certall.py` 6,000, none failed; `resolve.py` 2,774 left. No alarm; account
  99.0 GiB.
* 1 Dec, 14:45 — **the first whole cell of the new plan closes: `g009-whole` +0.0049** (`--plain`, PROVED, cell
  checksum bound). Graph g009's four cells (one with a symmetry, three without), none of them started, were replaced
  by it in `try/acells.txt` (old file `try/acells.txt.before-g009-whole`, both machines). `topstatus.py`: "graph
  g009: cover VERIFIED; 1 cells: 1 CERTIFIED". `requeue.sh` at 14:43: 187 cells.
  `g011-whole` fails (certified −0.0014, NOT PROVED). Nothing to do: g011's own cells follow, and the attempt cost
  one cell with a symmetry (34 min).
  Further certificates: `g001-q_2_5_10_1_u` +0.0085; `…b12_15-p0_10-hi` +0.0406; `…b15_20-p0_8-lo` +0.0011 (thin, as
  its pilot said); `…b12_15-p0_3-lo` with B − Ẽ ≥ 4.6·10⁶. Such a bound means the slab's box admits essentially no
  configuration, so any bound holds on it; the solver had stopped at +1.45. The top: 41 of 211 cells certified,
  every cover verified. Level 10: 2,823 kept, 6,061 queued at 14:39 (about 198 an hour; end reckoned for
  2 December about 21:30). `certall.py` 5,200 (now at 10 labelled points), none failed; `resolve.py` 2,814 left.
  No alarm; account 101.8 GiB.
* 1 Dec, 13:45 — **the owner's word (13:35): "Do the most efficient thing each time without asking."** The
  directing session now makes operational choices itself; the stops of Section 7 of `HANDOVER.md` still apply. First
  use: **whole cells first.** A certified whole cell `gNNN-whole` covers its graph alone (as g019 since 11:57), so the
  graph's remaining cells are not needed. Ten earlier whole cells give the gap (least energy minus bound) as 0.0002
  to 0.016, median 0.011. So graphs with eps above about 0.011 have a fair chance, and trying the whole cell first
  pays off whenever its chance exceeds 1 over the number of the graph's cells left (12 to 33 %). If it fails, it
  costs one solve.
  * `cover/extra.txt` now lists, in the order of the expected saving: the whole cells with a symmetry of g011, g009,
    g016, g005, g006, g020, g017, g022 and g025 (cheap); those without symmetry of g013, g021, g010, g023, g015,
    g008, g014, g024, g018 and g002 (14 GB each).
  * Left out: g001 (lowest eps); g003, g004, g007 and g012, whose whole cells are known to fail (gaps 0.0097 to
    0.016); g019 (done).
  * `mklist.py` now reads `cover/extra.txt` before `try/acells.txt`, so whole cells come before the other graphs'
    cells, in the queue and in the windows of `winfill.py`. Originals kept as `mklist.py.before-extra-first` and
    `cover/extra.txt.before-1345` on both machines.
  * `requeue.sh` at 13:42: 197 cells, the whole cells at places 2 to 60; `g011-whole` started at once.
  * New routine (also in `HANDOVER.md`, Section 4): when a whole cell is CERTIFIED, replace its graph's lines in
    `try/acells.txt` by it, check that `topstatus.py` shows VERIFIED, and run `requeue.sh`.
  New results (PROVED): `g004-q_2_5_1_0_u-c10_15a` +0.0056 (the first half of the split cell; 9 min),
  `g006-hs_2_5_5_u` +0.0368, `…b12_15-p0_13-lo` +0.0251. The top: 36 of 214 cells certified, every cover verified.
* 1 Dec, 13:30 — six more records. Five certified (`--plain`, PROVED): `g001-hs_2_5_10_u` +0.0068,
  `g005-hs_2_5_4_u` +0.0089, `…b12_15-p0_10-lo` +0.0150, `…b12_15-p0_1-lo` +0.0078, `…b12_15-p0_3-hi` +0.0177.
  **The first cell that is not excluded: `g004-q_2_5_1_0_u`.** The checker printed NOT PROVED: the certified bound
  is 0.0015 below `Ẽ`, the solver gave −0.0014, and `twil.py` gives the least energy as 0.0094, so the gap is 0.011.
  Split by Section 5 of `HANDOVER.md` (first cut). Its untyped soft edges are the seven other edges of the graph's
  soft orbit (a perfect matching, all at 0.454 in the minimizer). Only 10–15 is fixed by the cell's symmetry, so it
  was cut at 2/5 and both halves keep a symmetry: `…-c10_15a` has four automorphisms, `…-c10_15b` two. `try/acells.txt`
  changed accordingly (old file `try/acells.txt.before-split-g004-q0`). `covercheck.py` verifies g004's cover (256
  products, every cell needed). `requeue.sh` at 13:26 put the halves 2nd and 5th in the queue (10.6 of
  `STRATEGY.md` has the row).
  **A false log line, found and repaired.** `runsym.sh` and `certtop.sh` wrote the checker's exit status as `$?`
  inside `"$(date …) … $?"`, where it is always 0. So their lines "checker exit status 0" and "checked again, exit
  status 0" in `logs/queue.log` up to 13:25 are no evidence: this cell's line said 0 while the checker returned 1.
  Nothing was counted wrongly, because `topstatus.py` and `mklist.py` read the checker's report. Both scripts now read
  the status first; the originals are kept as `*.before-status-fix` on both machines. The fixed `certtop.sh` logged
  this cell's recheck with status 1.
  The top: 33 of 214 cells certified, 4 running, every cover verified. `certall.py` 4,000, none failed; `resolve.py`
  2,934 left. No alarm; account 93.1 GiB.
* 1 Dec, 12:41 — three slabs with a symmetry certified (`--plain`, PROVED): `…b12_15-p0_2-hi` +0.0056 (29 min,
  5.8 GB), `…b12_15-p0_2-lo` +0.0064 (30 min, 5.8 GB), `…b12_15-p2_3-hi` +0.0063 (9 min, 3.0 GB). The top: 28 of
  213 certified, 3 running, every cover verified. Level 10: 2,747 kept, 6,447 queued at 12:39 (about 193 an hour
  since 11:34; end reckoned for 2 December between 21:00 and 22:00). `certall.py` 3,400, none failed; `resolve.py`
  3,294 left. No alarm; account 87.5 GiB.
* 1 Dec, 12:28 — three more cells certified (`check16.py --plain` printed PROVED): `…b12_15-p0_4-lo` +0.0041
  (1 h 19 min, 13.1 GB), `g003-q_2_5_2_1_u` +0.0051 and `g004-hs_2_5_1_u` +0.0038, so graph g003 is done. The two
  cells with a symmetry ended with the solver status "NumericalError". That is normal for these cells: of the 16
  certified cells with a symmetry, 9 ended so, 6 "AlmostSolved" and 1 "Solved". The top: 25 of 213 cells certified,
  4 running, every cover verified. Level 10: 2,730 kept, 6,488 queued at 12:25 (about 197 an hour; end reckoned for
  2 December about 21:00). `certall.py` 3,200 certified, none failed; `resolve.py` 3,374 left (about 200 an hour
  since 11:26). No alarm, no `cert/FAILED.txt`, account 98.7 GiB.
* 1 Dec, 11:58 — on the owner's word ("Drop the 3 cells"), graph g019's cover is now its whole cell: in
  `top30/try/acells.txt` the lines `g019-hs_2_5_2_u`, `g019-q_2_5_2_0_u` and `g019-q_2_5_2_1_u` (none of them solved)
  were replaced by `g019-whole 2 0.0141 0.0141` (old file kept as `try/acells.txt.before-g019-whole`, on both
  machines). `topstatus.py`: g019's cover is VERIFIED with one cell, CERTIFIED (+0.0110); every cover is verified. The
  top is now 22 of 213 cells certified, 4 running. `requeue.sh` at 11:57 restarted the queue without the g019 cells
  (196 in its list, five whole cells of `cover/extra.txt` among them). Note: `try/mka.sh` rewrites `acells.txt`; if it
  is ever run again, put this change back.
* 1 Dec, 11:45 — Opus 5.5 directs from here, by `HANDOVER.md`. Status: no alarm, `src` unchanged, account 107 GiB;
  level 10 in its degree-6 phase (2,701 kept, 6,656 solves queued, about 206 an hour, so its end is reckoned for
  2 December about 20:00; 256 process-hours so far, about 1,070 reckoned in all against the forecast of 1,090).
  Certified since 10:45 (`check16.py --plain` printed PROVED): `g003-hs_2_5_2_u` +0.0021, `…b12_15-p0_5-hi` +0.0058,
  `…b20_25-p0_5-hi` +0.0104, `…b12_15-p0_8-lo` +0.0026, `…b12_15-p2_3-lo` +0.0056, `g003-q_2_5_2_0_u` +0.0055.
  Three more by `certtop.sh` at 11:38: `g001-q_2_5_10_7_u` +0.0025 (solved at 11:22, but the queue that started it
  had been stopped, so no certificate had been made); `…torn0-p0_7-q0_1-r0.03` +0.0036 and `g019-whole` +0.0110,
  checked again because their reports were made without `--plain`. The top: 21 of 215 cells certified, 4 running,
  every cover verified. `certall.py`: 2,600 certified, none failed; `resolve.py`: 3,574 left; no `cert/FAILED.txt`.
  `g019-whole` is not part of any cover. Its certificate excludes the whole cell of graph g019, so the three g019
  cells in `try/acells.txt` are not needed. The list is unchanged: that is the owner's decision.
* 1 Dec, 10:57 — the reviewer's test of changed cell files on the final cover check: 120 trials, never "verified"
  when the truth was "not covered".
* 1 Dec, 10:45 — `HANDOVER.md` written (runbook for directing the rest). Three cells of the lowest neighbour graph
  are excluded with margins of 0.0037, 0.0043 and 0.0088; ten slabs and two halves of the candidate's cell likewise.
  The queue holds all 207 cells that are left; the windows of the later levels are filled by `top30/winfill.py`.
* 1 Dec, 10:30 — reviews of the checker (no soundness error; a strict option `--plain` added after its one major
  finding) and of the cover check, the torn cells and Lemma 13 (all correct). No further subagents (owner's word).
* 1 Dec, 10:00 — review of the enumeration's logic: no hole; its findings acted on (programs pinned, certification of
  all finished exclusions started). Covers of the 24 sampled neighbour graphs checked exactly.
* 1 Dec, 09:30 — the weak-edge slab of the second shell closes sharply; the thinnest slab (0.0002) was split and its
  halves close with 0.0027 and 0.0023; three more exact certificates, two of them the first of cells with a symmetry.
* 1 Dec, 09:15 — file started. On this day: first exact certificates of cells of the top (six); the exact step
  works on a sample of 106 solves of the enumeration; the torn cells corrected from 23 to 29 (a hole in the cover)
  and the cover of the candidate's cell checked exactly; Lemma 13 written; two reviews started.
