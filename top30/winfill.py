#!/usr/bin/env python3
"""Fill the free memory of the first phase of a level of the enumeration with cells of the top that have no symmetry.

    python3 winfill.py            what it would do (nothing is started)          (in top30/ on the server)
    python3 winfill.py go         do it

At the start of a level the enumeration solves at degree 4 for hours and holds 25 to 35 GB; when those requests are
used up it goes to degree 6 and fills its memory cap within minutes.  A cell without symmetry holds 14 GB for two to
two and a half hours on four threads.  This program
  1. reads the last lines of enum/T30/run.log: the level L, the number n of requests of degree 4 still queued (the key
     'L' of "queued {...}") and the rate at which n fell during the last 20 minutes; T = n / rate is the time left;
  2. stops if the level is not in that phase or if T is under 3 h 20 min (150 minutes for a cell and 50 in reserve);
  3. takes K = min(4, (104 - 12 - what the account holds now) / 14) chains and deals the cells without symmetry that
     mklist.py lists to them in turn;
  4. with "go": starts each chain as  wchain.sh 104 4 +0 +(T - 200 min) NAME ...  A chain solves its cells one after
     the other and starts none after its time; every cell runs under the guard of window.sh, which ends it if the
     account reaches 104 GiB (then the window has closed early; the enumeration is not touched).
Run it once after a level has started (queue.sh keeps running beside it; both skip a cell that has a record or is
being solved).  Do not run it twice in the same window unless the first chains have ended.
"""
import os
import re
import subprocess
import sys
import time

T = os.path.dirname(os.path.abspath(__file__))
go = "go" in sys.argv[1:]
lines = []
for l in open(os.environ.get("WINFILL_LOG") or os.path.join(T, "..", "enum", "T30", "run.log"), errors="replace").read().split("\n")[-400:]:   # WINFILL_LOG: another log, for a test
    m = re.match(r"(\d\d)-(\d\d) (\d\d):(\d\d):(\d\d)\s+level (\d+):.*queued \{(.*?)\}", l)
    if m:
        mo, d, h, mi, s, L, q = m.groups()
        t = time.mktime((time.localtime().tm_year, int(mo), int(d), int(h), int(mi), int(s), 0, 0, -1))
        k = re.search(r"'%s': (\d+)" % L, q)
        lines.append((t, int(L), int(k.group(1)) if k else 0))
if not lines:
    sys.exit("no status line of a level in enum/T30/run.log")
t1, L, n1 = lines[-1]
if time.time() - t1 > 900:
    sys.exit("the last status line of the enumeration is older than 15 minutes: look at it first")
if n1 == 0:
    sys.exit(f"level {L} is not in its phase of degree 4 (no such requests queued): nothing to do")
old = [x for x in lines if x[1] == L and 1100 <= t1 - x[0] <= 2400 and x[2] > n1]
if not old:
    sys.exit(f"level {L}: {n1} requests of degree 4 queued, but no rate yet (wait 20 minutes after the start of the level)")
t0, _, n0 = old[-1]
rate = (n0 - n1) / ((t1 - t0) / 60.0)
left = n1 / rate
mine = sum(int(x) for x in subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "rss="], capture_output=True, text=True).stdout.split()) / 1048576.0
if os.environ.get("WINFILL_MINE"):                      # for a test only
    mine = float(os.environ["WINFILL_MINE"])
K = int(min(4, (104 - 12 - mine) // 14))
print(f"level {L}: {n1} requests of degree 4 queued, falling by {rate:.1f} a minute: about {left / 60:.1f} h left; the account holds {mine:.0f} GiB")
if left < 200:
    sys.exit("under 3 h 20 min left: no cell without symmetry would end in time; nothing to do")
if K < 1:
    sys.exit("no room for a cell of 14 GB under the limit of the window; nothing to do")
p = subprocess.run([os.path.expanduser("~/N16/env/py/bin/python"), "-B", os.path.join(T, "mklist.py")], capture_output=True, text=True,
                   cwd=os.path.join(T, "..", "src"), env=dict(os.environ, OPENBLAS_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1"))
if p.returncode != 0:
    sys.exit("mklist.py failed: " + p.stderr[-300:])
running = subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "args="], capture_output=True, text=True).stdout
cells = [x for x in p.stdout.split() if not x.startswith("sym:") and f"top30/cfg/{x}.json" not in running]
if not cells:
    sys.exit("no cell without symmetry is left to solve")
percell = 150
maxper = max(1, int((left - 50) // percell))            # cells that one chain can finish in the window
chains = [cells[i::K][:maxper] for i in range(K)]
until = int(left - 200)
for c in chains:
    if not c:
        continue
    cmd = f"cd {T} && setsid nohup bash wchain.sh 104 4 +0 +{until} {' '.join(c)} > /dev/null 2>&1 < /dev/null &"
    print(("starting: " if go else "would start: ") + f"wchain.sh 104 4 +0 +{until} " + " ".join(c))
    if go:
        subprocess.run(["bash", "-c", cmd])
        time.sleep(25)                                    # the next chain sees the memory of this one's first cell growing
if not go:
    print('nothing was started; run "python3 winfill.py go" to start these chains')
