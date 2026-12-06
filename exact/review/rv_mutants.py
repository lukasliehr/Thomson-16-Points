#!/usr/bin/env python3
"""Reviewer's test of the tests: copies of check16.py with one deliberate error each (written to review/out/mutants/, the
original is not touched) must be detected by rv_random.py.  Prints one line per mutant."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(os.path.dirname(HERE), "check16.py")).read()
MUT = [
    ("mult", "return self.sizes[c] - (c == a) - (c == b)", "return self.sizes[c] - (c == a)"),
    ("npairs", "return comb(self.sizes[a], 2) if a == b else", "return self.sizes[a] * self.sizes[a] if a == b else"),
    ("ntriples", "out *= comb(self.sizes[c], t.count(c))", "out *= self.sizes[c] ** t.count(c)"),
    ("one-root-only", "for root, other in ((a, b), (b, a)):", "for root, other in ((a, b),):"),
    ("zonal-trace", "zsum += Q(sum(ct.sizes[a] * z[\"Cm\"][a][a] for a in range(ct.C)), z[\"den\"])",
     "zsum += Q(sum(z[\"Cm\"][a][a] for a in range(ct.C)), z[\"den\"])"),
    ("root-diag", "rsum += ct.sizes[a] * Q(sum(", "rsum += Q(sum("),
    ("zonal-factor", "K = uadd(K, [Q(2 * cab, z[\"den\"]) * x for x in Pn[n]])", "K = uadd(K, [Q(cab, z[\"den\"]) * x for x in Pn[n]])"),
    ("legendre", "Pn.append([x / (n + 1) for x in nxt])", "Pn.append([x / (n + 2) for x in nxt])"),
    ("det-sign", "pscale(pmul(pmul(u, v), tt), 2)", "pscale(pmul(pmul(u, v), tt), -2)"),
    ("axes", "(b, a, 0, c, 2, 1)", "(b, a, 0, c, 1, 2)"),
    ("rooted-factor", "padd(P, S, -2)", "padd(P, S, -1)"),
    ("no-l1", "return c0 - l1, l1", "return c0, l1"),
    ("eps-s1", "eps = (-rmin / pr[\"s0\"]) if rmin < 0 else Q(0)", "eps = (-rmin / pr[\"s1\"]) if rmin < 0 else Q(0)"),
    ("kernel", "W = pmul(padd(dict(one), pmul(U, U), -1), padd(dict(one), pmul(V, V), -1))", "W = padd(dict(one), pmul(U, U), -1)"),
    ("no-1-t2", "wk = umul(wk, w1)", "wk = wk"),
    ("rho-factor", "lin = uadd(lin, [Q(2 * f * x, den) for x in TAB.T(i)])", "lin = uadd(lin, [Q(f * x, den) for x in TAB.T(i)])"),
    ("beta-g", "fb = [(j, i) for j, (cl, i) in enumerate(blk[\"feats\"]) if cl == \"g\" or cl == b]",
     "fb = [(j, i) for j, (cl, i) in enumerate(blk[\"feats\"]) if cl == b]"),
    ("share-third", "for axis, (pr, third) in enumerate(zip(prs, (c, b, a))):", "for axis, (pr, third) in enumerate(zip(prs, (a, b, c))):"),
    ("minor-sign", "for key, sign in ((\"lo\", 1), (\"hi\", -1)):\n        if key not in pr[\"minor\"]:", "for key, sign in ((\"lo\", -1), (\"hi\", 1)):\n        if key not in pr[\"minor\"]:"),
    ("extra-sign", "K = uadd(K, ucompose(pr[\"extra\"], t), -1)", "K = uadd(K, ucompose(pr[\"extra\"], t), 1)"),
    ("s-of-x", "x = [(2 - pr[\"lo\"] - pr[\"hi\"] - c) / (2 * pr[\"rad\"]) if i == 0", "x = [(2 - pr[\"lo\"] - pr[\"hi\"] - 2 * c) / (2 * pr[\"rad\"]) if i == 0"),
    ("hi-weight", "wp = {(0, 0, 0): Q(1), tuple(ex): Q(1 if w[:2] == \"lo\" else -1)}", "wp = {(0, 0, 0): Q(1), tuple(ex): Q(1)}"),
    ("sos-cross", "acc[key] = acc.get(key, 0) + (v if m1 == m2 else 2 * v)", "acc[key] = acc.get(key, 0) + v"),
    ("mono-cheb", "if m == 0 and p >= 1:\n                c = c / 2", "if m == 0 and p >= 2:\n                c = c / 2"),
]
n = sys.argv[1] if len(sys.argv) > 1 else "40"
missed = 0
for name, old, new in MUT:
    if SRC.count(old) != 1:
        print(f"{name}: pattern found {SRC.count(old)} times, skipped")
        missed += 1
        continue
    d = os.path.join(HERE, "out", "mutants", name)
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "check16.py"), "w").write(SRC.replace(old, new))
    env = dict(os.environ, RV_CHECKER_DIR=d)
    r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "rv_random.py"), n], env=env, capture_output=True, text=True)
    last = (r.stdout.strip().splitlines() or ["(no output)"])[-1]
    err = (r.stderr.strip().splitlines() or [""])[-1]
    det = r.returncode != 0
    missed += not det
    print(f"{name}: {'DETECTED' if det else 'NOT DETECTED'}  ({last[:110]}{' | ' + err[:100] if err else ''})", flush=True)
print(f"{len(MUT) - missed} of {len(MUT)} mutants detected")
