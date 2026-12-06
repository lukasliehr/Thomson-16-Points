"""Ordered production list for queue.sh (run in top30/ on the server): all cells of the candidate's cell without a record,
a sample of the cells of the neighbour graphs, and whole cells of sampled graphs near the cut-off.  Pattern: two cells
with a symmetry, then one without, the latter alternating between neighbour graphs and the candidate's cell."""
import os, re, sys
T = os.path.expanduser("~/Extrapolation/N16/top30")
def has(name):
    for suf in (".sym.json", ".json"):
        f = os.path.join(T, "rec", name + suf)
        if os.path.exists(f) and os.path.getsize(f) > 0:
            return True
    return False
least, k = {}, None
for line in open(os.path.join(T, "logs/onion-th30-shells30.txt")):
    m = re.match(r"shell (\d+):", line)
    if m:
        k = int(m.group(1)); continue
    m = re.match(r"\s+\(\s*(\d+),\s*(\d+)\) orbit\s+(\d+)\s+G\* \S+\s+G' \S+\s+(lo|hi)\s+\[.*?\]\s+(\S+)", line)
    if m and k:
        band = ["b12_15", "b15_20", "b20_25", "b25_30", "b30_W"][k - 1]
        e = m.group(5)
        least[f"onion-th3_10-{band}-p{m.group(1)}_{m.group(2)}-{m.group(4)}"] = (float(e) if e[0].isdigit() else 9.0, int(m.group(3)) < 24)
torn = {}
for line in open(os.path.join(T, "try/tornall.txt")):
    w = line.split()
    if len(w) >= 3 and w[0].startswith("onion"):
        torn[w[0]] = int(w[2]) < 24
acell = {}
for line in open(os.path.join(T, "try/acells.txt")):
    w = line.split()
    acell[w[0]] = (int(w[1]) > 1, float(w[2]), float(w[3]))
alias_done = {"onion-th3_10-b12_15-p0_1-hi": "onion-th3_10-k1-p0_1-hi"}
done = lambda n: has(n) or (n in alias_done and has(alias_done[n]))
o = "onion-th3_10-"
headS = [o + x for x in ("b15_20-p0_5-hi", "b12_15-p0_8-hi", "b20_25-p0_8-hi", "torn0-p0_7-q0_1-r0.03", "b15_20-p2_3-lo", "b12_15-p0_5-hi",
                         "b20_25-p0_5-hi", "b25_30-p0_8-hi", "b15_20-p0_2-hi", "b15_20-p0_2-lo", "b15_20-p2_3-hi", "torn0-p0_1-q0_7-r0.03")]
symslabs = sorted((n for n in least if least[n][1] and n not in headS), key=lambda n: least[n][0])
symtorn = [n for n in torn if torn[n] and n not in headS]
syma = sorted((n for n in acell if acell[n][0]), key=lambda n: (acell[n][1], acell[n][2]))
S = list(headS)
ia = it = 0
for i, n in enumerate(symslabs):
    S.append(n)
    if i % 3 == 1 and it < len(symtorn):
        S.append(symtorn[it]); it += 1
    if i % 3 == 2 and ia < len(syma):
        S.append(syma[ia]); ia += 1
S += symtorn[it:] + syma[ia:]
F = ["g019-whole", "g016-whole", "g025-whole", "g017-whole", "g022-whole", "g020-whole"]
headNb = [o + x for x in ("torn0-p0_7-q5_15-r0.03", "b12_15-p0_4-lo", "torn0-p0_1-q5_11-r0.03", "b20_25-p0_1-hi")]
Nb = headNb + sorted((n for n in least if not least[n][1] and n not in headNb), key=lambda n: least[n][0]) + [n for n in torn if not torn[n] and n not in headNb]
Na = ["g001-q_2_5_10_7_u", "g001-hs_2_5_10_u", "g002-q_2_5_8_7_u", "g001-q_2_5_10_9_u", "g010-q_2_5_7_6_u", "g001-q_2_5_10_6_u", "g002-hs_2_5_8_u",
      "g001-q_2_5_10_4_u", "g008-q_2_5_5_4_u", "g001-q_2_5_10_3_u", "g013-q_2_5_7_6_u", "g001-q_2_5_10_2_u", "g010-hs_2_5_7_u", "g001-q_2_5_10_1_u",
      "g002-q_2_5_8_0_u", "g008-hs_2_5_5_u", "g014-q_2_5_5_4_u", "g015-q_2_5_5_4_u", "g013-hs_2_5_7_u", "g002-q_2_5_8_6_u"]
for n in Na:
    assert n in acell and not acell[n][0], n
S = [n for n in S if not done(n)]; Nb = [n for n in Nb if not done(n)]; Na = [n for n in Na if not done(n)]; F = [n for n in F if not done(n)]
out, si, nb, na, fi, turn = [], 0, 0, 0, 0, 0
while si < len(S) or nb < len(Nb) or na < len(Na) or fi < len(F):
    before = len(out)
    for _ in range(2):
        if si < len(S):
            out.append("sym:" + S[si]); si += 1
    if (turn % 3 == 1 or si >= len(S)) and fi < len(F):          # a whole cell every third round
        out.append("sym:" + F[fi]); fi += 1
    if turn % 2 == 0 and na < len(Na):
        out.append(Na[na]); na += 1
    elif nb < len(Nb):
        out.append(Nb[nb]); nb += 1
    elif na < len(Na):
        out.append(Na[na]); na += 1
    turn += 1
    assert len(out) > before, "no progress"
print(" ".join(out))
print(f"{len(out)} cells: {len(S)} with a symmetry (candidate's cell and neighbour graphs), {len(F)} whole cells, {len(Nb)} without symmetry of the candidate's cell, {len(Na)} of neighbour graphs", file=sys.stderr)
