#!/usr/bin/env python3
"""What is left of the top of the proof: the covers, and the state of every cell of them (standard library only).

    python3 topstatus.py [-v]                         (in top30/, on the server, where rec/ and cert/ are)

Reads
  cover/candidate.txt   the cells that cover the candidate's cell W (one name of cfg/NAME.json a line), with
  cover/boxes.txt       the nested boxes for covercheck.py (last: W) and the inner cell ../cfg/near-r-30-d120-b120-D6-c0030.json
  try/acells.txt        the cells of the other graphs (first column: NAME, starting with g<rank>-); whole cell cfg/g<rank>-whole.json
and prints
  1. for the candidate's cell and for every graph: whether covercheck.py verifies the cover (exact);
  2. for every cell its state:
       CERTIFIED   cert/NAME.report.json says target_proved, was made with --plain, and its cfg_sha256 is the sha256 of
                   cfg/NAME.json as it is now (the file that the cover check read)
       solved      a record rec/NAME.json or rec/NAME.sym.json exists, no valid report: make the certificate
                   (runcert.sh NAME for a cell without symmetry; a cell with a symmetry: solve it again with runsym.sh)
       NOT EXCLUDED  a record exists and its bound is not above E* + 1e-4, or the checker did not accept: split the cell
       running     a process solves it now
       -           nothing yet
  3. the totals.  The top is done when every cover is verified and every cell is CERTIFIED.
To change a cover (a cell split in two, see HANDOVER.md): edit cover/candidate.txt or try/acells.txt, run this again.
"""
import hashlib
import json
import os
import subprocess
import sys

T = os.path.dirname(os.path.abspath(__file__))
verbose = "-v" in sys.argv
cfg = lambda n: os.path.join(T, "cfg", n + ".json")
names = lambda f: [l.split()[0] for l in open(os.path.join(T, f)) if l.strip() and not l.startswith("#")]
running = subprocess.run(["ps", "-u", os.environ.get("USER", "lukas"), "-o", "args="], capture_output=True, text=True).stdout


def state(n):
    rep = os.path.join(T, "cert", n + ".report.json")
    if os.path.exists(rep) and os.path.getsize(rep) > 0:
        try:
            r = json.load(open(rep))
            sha = hashlib.sha256(open(cfg(n), "rb").read()).hexdigest()
            if r.get("target_proved") in (True, "True") and r.get("plain") is True and r.get("cfg_sha256") == sha:
                return "CERTIFIED", r.get("bound_minus_target", "")[:10]
            if r.get("target_proved") in (False, "False"):
                return "NOT EXCLUDED", "checker: " + str(r.get("bound_minus_target", ""))[:11]
        except Exception:
            pass
    for suf in (".json", ".sym.json"):
        f = os.path.join(T, "rec", n + suf)
        if os.path.exists(f) and os.path.getsize(f) > 0:
            try:
                r = json.load(open(f))
                b = r.get("safe_minus_ref", r.get("minus_ref"))
                return ("solved" if b is not None and b > 1e-4 else "NOT EXCLUDED"), f"{b:+.6f}" if b is not None else "?"
            except Exception:
                return "running", ""
    if f"top30/cfg/{n}.json" in running:
        return "running", ""
    return "-", ""


def check(args):
    p = subprocess.run([sys.executable, os.path.join(T, "covercheck.py"), "--quiet"] + args, capture_output=True, text=True, cwd=T)
    return p.returncode == 0, [l for l in p.stdout.split("\n") if l.startswith("FAIL")][:3]


tot = {}
def table(title, cells, ok, fails):
    c = {}
    for n in cells:
        st, val = state(n)
        c[st] = c.get(st, 0) + 1
        tot[st] = tot.get(st, 0) + 1
        if verbose or st in ("NOT EXCLUDED",):
            print(f"      {st:13s} {val:14s} {n}")
    print(f"{title}: cover {'VERIFIED' if ok else 'NOT VERIFIED'}; {len(cells)} cells: " + ", ".join(f"{v} {k}" for k, v in sorted(c.items())))
    for l in fails:
        print("      " + l[:200])
    return ok


allok = True
cand = names("cover/candidate.txt")
ok, fails = check(["--near", os.path.join(T, "..", "cfg", "near-r-30-d120-b120-D6-c0030.json"), "--boxes"] + [cfg(n) for n in names("cover/boxes.txt")]
                  + ["--cells"] + [cfg(n) for n in cand])
allok &= table("candidate's cell", cand, ok, fails)
graphs = {}
for n in names("try/acells.txt"):
    graphs.setdefault(n.split("-")[0], []).append(n)
for g in sorted(graphs):
    ok, fails = check(["--graph", cfg(g + "-whole"), "--cells"] + [cfg(n) for n in graphs[g]])
    allok &= table(f"graph {g}", graphs[g], ok, fails)
print("in all: " + ", ".join(f"{v} {k}" for k, v in sorted(tot.items())) + f"; every cover verified: {allok}")
print("THE TOP IS DONE (for these graphs)" if allok and set(tot) == {"CERTIFIED"} else "the top is not done")
