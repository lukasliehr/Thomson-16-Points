#!/usr/bin/env python3
"""The list for queue.sh: every cell of the covers that still has to be solved (run in top30/ on the server).

    ~/N16/env/py/bin/python -B mklist.py > try/list.txt          (requeue.sh does this)

Cells: cover/candidate.txt, then cover/extra.txt if it exists (any further names, for example whole cells
g<rank>-whole), then try/acells.txt (first column).  Since 1 December, 13:45 cover/extra.txt comes before try/acells.txt
(before: after it): a certified whole cell replaces the cover of its graph, so it is solved before that graph's cells,
and the swap in try/acells.txt then saves them.  A cell is left out if topstatus would call it CERTIFIED, or if it has a record
and no symmetry (certtop.sh makes its certificate, or it is NOT EXCLUDED and has to be split by hand).  A cell with a
symmetry that has a record but no certificate (solved with tbsym.py before 1 December, 08:39) is solved again: its old
record is moved to rec/old/.  A cell with a symmetry (a relabelling maps its box to itself) gets the prefix sym:.
Order: cells with a symmetry and cells without alternate two to one; within each kind the cells of the candidate's
cell and the cells of the other graphs take turns, each in the order of its file.
"""
import hashlib, json, os, sys
T = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(T, "..", "src"))
import tbsym  # noqa: E402
names, cand = [], set()
for f in ("cover/candidate.txt", "cover/extra.txt", "try/acells.txt"):
    if os.path.exists(os.path.join(T, f)):
        got = [l.split()[0] for l in open(os.path.join(T, f)) if l.strip() and not l.startswith("#")]
        names += got
        if f == "cover/candidate.txt":
            cand = set(got)
S, N = [], []
for n in dict.fromkeys(names):
    cf = os.path.join(T, "cfg", n + ".json")
    if not os.path.exists(cf):
        print("no configuration file:", n, file=sys.stderr); continue
    rep = os.path.join(T, "cert", n + ".report.json")
    try:
        r = json.load(open(rep))
        if r.get("target_proved") is True and r.get("plain") is True and r.get("cfg_sha256") == hashlib.sha256(open(cf, "rb").read()).hexdigest():
            continue
    except Exception:
        pass
    sym = len(tbsym.automorphisms(json.load(open(cf)))) > 1
    rs, rn = os.path.join(T, "rec", n + ".sym.json"), os.path.join(T, "rec", n + ".json")
    if sym:
        if os.path.exists(rs) and os.path.getsize(rs) > 0:
            if os.path.exists(os.path.join(T, "cert", n + ".cert.json.gz")):
                continue                                   # solved with its certificate: certtop.sh refreshes the report
            os.makedirs(os.path.join(T, "rec", "old"), exist_ok=True)
            os.replace(rs, os.path.join(T, "rec", "old", n + ".sym.json"))
            print("record without a certificate moved to rec/old/, the cell is solved again:", n, file=sys.stderr)
        S.append("sym:" + n)
    else:
        if os.path.exists(rn) and os.path.getsize(rn) > 0:
            continue
        N.append(n)
def mix(lst):                                              # the candidate's cells and the others in turn
    a = [x for x in lst if x.replace("sym:", "") in cand]
    b = [x for x in lst if x.replace("sym:", "") not in cand]
    m = []
    while a or b:
        m += a[:1] + b[:1]
        a, b = a[1:], b[1:]
    return m
S, N = mix(S), mix(N)
out = []
while S or N:
    out += S[:2]; S = S[2:]
    out += N[:1]; N = N[1:]
print(" ".join(out))
print(f"{len(out)} cells to solve ({sum(1 for x in out if x.startswith('sym:'))} with a symmetry)", file=sys.stderr)
