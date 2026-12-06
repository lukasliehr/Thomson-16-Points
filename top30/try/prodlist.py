"""Ordered list of the cells of the candidate's cell that have no record yet (run in top30/ on the server).
Prints one line: the names for queue.sh (sym:NAME for a cell with a symmetry)."""
import os, re, sys
T = os.path.expanduser("~/Extrapolation/N16/top30")
least = {}
k = None
for line in open(os.path.join(T, "logs/onion-th30-shells30.txt")):
    m = re.match(r"shell (\d+):", line)
    if m:
        k = int(m.group(1)); continue
    m = re.match(r"\s+\(\s*(\d+),\s*(\d+)\) orbit\s+(\d+)\s+G\* \S+\s+G' \S+\s+(lo|hi)\s+\[.*?\]\s+(\S+)", line)
    if m and k:
        band = ["b12_15", "b15_20", "b20_25", "b25_30", "b30_W"][k - 1]
        name = f"onion-th3_10-{band}-p{m.group(1)}_{m.group(2)}-{m.group(4)}"
        e = m.group(5)
        least[name] = (float(e) if e[0].isdigit() else 9.0, int(m.group(3)) < 24, k)
torn = []
for f in sorted(os.listdir(os.path.join(T, "cfg"))):
    if f.startswith("onion-th3_10-torn0-p"):
        torn.append(f[:-5])
orb = {}
for line in open(os.path.join(T, "try/tornall.txt")) if os.path.exists(os.path.join(T, "try/tornall.txt")) else []:
    w = line.split()
    if len(w) >= 3:
        orb[w[0]] = int(w[2]) < 24
def has(name, sym):
    f = os.path.join(T, "rec", name + (".sym.json" if sym else ".json"))
    return os.path.exists(f) and os.path.getsize(f) > 0
done_alias = {"onion-th3_10-b12_15-p0_1-hi": "onion-th3_10-k1-p0_1-hi"}       # the same cell under its first name
head = ["onion-th3_10-b15_20-p0_5-hi", "onion-th3_10-b12_15-p0_8-hi", "onion-th3_10-b12_15-p0_4-lo", "onion-th3_10-b20_25-p0_8-hi",
        "onion-th3_10-torn0-p0_7-q0_1-r0.03", "onion-th3_10-torn0-p0_7-q5_15-r0.03", "onion-th3_10-b15_20-p2_3-lo", "g001-hs_2_5_10_u",
        "onion-th3_10-b12_15-p0_5-hi", "onion-th3_10-b20_25-p0_5-hi", "onion-th3_10-b25_30-p0_8-hi", "g010-q_2_5_7_6_u",
        "onion-th3_10-b15_20-p0_2-hi", "onion-th3_10-b15_20-p0_2-lo", "onion-th3_10-b15_20-p2_3-hi", "onion-th3_10-torn0-p0_1-q5_11-r0.03"]
issym = lambda n: (least[n][1] if n in least else orb.get(n, False))
rest_slabs = sorted((n for n in least if n not in head), key=lambda n: (least[n][0]))
rest_torn = [n for n in torn if n not in head]
rest, ti = [], 0
for i, n in enumerate(rest_slabs):
    rest.append(n)
    if i % 2 == 1 and ti < len(rest_torn):
        rest.append(rest_torn[ti]); ti += 1
rest += rest_torn[ti:]
out, skipped = [], []
for n in head + rest:
    sym = issym(n)
    if has(n, sym) or has(n, not sym) or (n in done_alias and has(done_alias[n], False)):
        skipped.append(n); continue
    out.append(("sym:" if sym else "") + n)
print(" ".join(out))
print(f"{len(out)} cells ({sum(1 for x in out if x.startswith('sym:'))} with a symmetry); skipped as done: {len(skipped)}", file=sys.stderr)
