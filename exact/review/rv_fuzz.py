#!/usr/bin/env python3
"""Reviewer's test 5: damaged certificates.

    python3 rv_fuzz.py CERT [--ref FILE.json[:KEY]] [--trials 100] [--seed 1] [--log FILE] [--kinds a,b,...]

Every trial applies one to three random damages to the certificate (in memory), runs check16.Cert + check16.verify on it
and undoes the damage.  Outcomes:

  rejected     check16 refuses the file (Reject)
  crash        check16 raises another exception (no bound is printed in that case; a defect of robustness, not of soundness)
  bound        check16 computes a bound B'.  With --ref (a configuration that lies in the cell): if the configuration still
               lies in the cell that the damaged certificate states, B' must not exceed the value  sum f + extra'  at it
               (computed with `decimal`, 50 digits, extra' as the damaged certificate states it).  A larger B' is a
               SOUNDNESS BUG and is reported with the damage that produced it.  Without --ref, and in any case, B' - B is
               recorded, B the bound of the undamaged file.

Damages (--kinds chooses a subset): see KINDS below.
"""
import argparse
import decimal
import json
import os
import random
import sys
import time
import traceback
from decimal import Decimal as Dec
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_lib                                                                 # noqa: E402
import check16                                                                # noqa: E402

decimal.getcontext().prec = 50
WEIGHTS = ["one", "lo0", "hi0", "lo1", "hi1", "lo2", "hi2", "det"]


class Undo:
    def __init__(self):
        self.ops = []

    def set(self, container, key, value):
        self.ops.append((container, key, container[key] if (key in container if isinstance(container, dict) else True) else Undo, 0))
        container[key] = value

    def delkey(self, d, key):
        self.ops.append((d, key, d[key], 0))
        del d[key]

    def insert(self, lst, pos, value):
        self.ops.append((lst, pos, None, 1))
        lst.insert(pos, value)

    def pop(self, lst, pos):
        self.ops.append((lst, pos, lst[pos], 2))
        lst.pop(pos)

    def undo(self):
        for container, key, old, kind in reversed(self.ops):
            if kind == 1:
                container.pop(key)
            elif kind == 2:
                container.insert(key, old)
            elif old is Undo:
                del container[key]
            else:
                container[key] = old
        self.ops = []


def matrices(obj):
    """All dyadic matrices of the file: (description, object with the keys e and m or c, key of the rows)."""
    out = []
    for p in obj["pairs"]:
        for c, sh in p.get("shares", {}).items():
            out.append((f"share pair ({p['a']},{p['b']}) class {c}", sh, "c"))
        for key, mn in p.get("minor", {}).items():
            out.append((f"minor {key} pair ({p['a']},{p['b']})", mn, "m"))
    for r in obj.get("roots", []):
        out.append((f"root ({r['a']},{r['k']})", r["Y"], "m"))
    for z in obj.get("zonal", []):
        out.append((f"zonal {z['n']}", z["V"], "m"))
    for t in obj.get("triples", []):
        for i, b in enumerate(t["blocks"]):
            out.append((f"sos {t['t']} block {i} {b['w']}", b["U"], "m"))
    return out


def rows_of(mat, key):
    return [mat["c"]] if key == "c" else mat["m"]


def pick_entry(rng, mat, key):
    rows = [r for r in rows_of(mat, key) if r]
    if not rows:
        return None
    r = rng.choice(rows)
    return r, rng.randrange(len(r))


# ---------------------------------------------------------------- the damages; each returns a description or None
def k_sign(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    pe = pick_entry(rng, mat, key)
    if pe is None:
        return None
    r, j = pe
    u.set(r, j, -r[j])
    return f"sign of an entry of {d}"


def k_scale(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    pe = pick_entry(rng, mat, key)
    if pe is None:
        return None
    r, j = pe
    f = rng.choice([2, 3, 10, 1000, 2 ** 20])
    u.set(r, j, r[j] * f)
    return f"entry of {d} times {f}"


def k_zero(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    pe = pick_entry(rng, mat, key)
    if pe is None:
        return None
    r, j = pe
    u.set(r, j, 0)
    return f"entry of {d} set to 0"


def k_add(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    pe = pick_entry(rng, mat, key)
    if pe is None:
        return None
    r, j = pe
    sh = rng.randint(0, mat["e"])
    delta = rng.choice([-1, 1]) * (1 << sh)
    u.set(r, j, r[j] + delta)
    return f"entry of {d} plus {delta}/2^{mat['e']}"


def k_swap_entries(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    a, b = pick_entry(rng, mat, key), pick_entry(rng, mat, key)
    if a is None:
        return None
    (r1, j1), (r2, j2) = a, b
    x, y = r1[j1], r2[j2]
    u.set(r1, j1, y)
    u.set(r2, j2, x)
    return f"two entries of {d} swapped"


def k_swap_rows(obj, rng, u, M):
    d, mat, key = rng.choice([m for m in M if m[2] == "m"])
    rows = mat["m"]
    if len(rows) < 2:
        return None
    i, j = rng.sample(range(len(rows)), 2)
    ri, rj = rows[i], rows[j]
    u.set(rows, i, rj)
    u.set(rows, j, ri)
    return f"rows {i}, {j} of {d} swapped"


def k_transpose(obj, rng, u, M):
    sq = [m for m in M if m[2] == "m" and m[1]["m"] and len(m[1]["m"]) == len(m[1]["m"][0]) and len(m[1]["m"]) > 1]
    if not sq:
        return None
    d, mat, key = rng.choice(sq)
    u.set(mat, "m", [list(c) for c in zip(*mat["m"])])
    return f"{d} transposed"


def k_exp(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    de = rng.choice([-2, -1, 1, 2, -10])
    if mat["e"] + de < 0:
        return None
    u.set(mat, "e", mat["e"] + de)
    return f"exponent of {d} changed by {de}"


def k_negmat(obj, rng, u, M):
    d, mat, key = rng.choice(M)
    if key == "c":
        u.set(mat, "c", [-x for x in mat["c"]])
    else:
        u.set(mat, "m", [[-x for x in r] for r in mat["m"]])
    return f"{d} negated"


def k_drop(obj, rng, u, M):
    what = rng.choice(["root", "zonal", "sos", "triple", "minor", "share"])
    if what == "root" and obj.get("roots"):
        i = rng.randrange(len(obj["roots"]))
        r = obj["roots"][i]
        u.pop(obj["roots"], i)
        return f"root block ({r['a']},{r['k']}) removed"
    if what == "zonal" and obj.get("zonal"):
        i = rng.randrange(len(obj["zonal"]))
        z = obj["zonal"][i]
        u.pop(obj["zonal"], i)
        return f"zonal block {z['n']} removed"
    if what == "sos" and obj.get("triples"):
        t = rng.choice(obj["triples"])
        if t["blocks"]:
            i = rng.randrange(len(t["blocks"]))
            u.pop(t["blocks"], i)
            return f"sos block {i} of {t['t']} removed"
    if what == "triple" and obj.get("triples"):
        i = rng.randrange(len(obj["triples"]))
        t = obj["triples"][i]
        u.pop(obj["triples"], i)
        return f"triple entry {t['t']} removed"
    if what == "minor":
        p = rng.choice(obj["pairs"])
        if p.get("minor"):
            key = rng.choice(sorted(p["minor"]))
            u.delkey(p["minor"], key)
            return f"minor {key} of pair ({p['a']},{p['b']}) removed"
    if what == "share":
        p = rng.choice(obj["pairs"])
        if p.get("shares"):
            key = rng.choice(sorted(p["shares"]))
            u.delkey(p["shares"], key)
            return f"share {key} of pair ({p['a']},{p['b']}) removed"
    return None


def k_swap_blocks(obj, rng, u, M):
    what = rng.choice(["root", "zonal", "sos", "share", "minor", "sharepairs"])
    if what == "root" and len(obj.get("roots", [])) >= 2:
        r1, r2 = rng.sample(obj["roots"], 2)
        y1, y2 = r1["Y"], r2["Y"]
        if len(y1["m"]) != len(y2["m"]):
            return None
        u.set(r1, "Y", y2)
        u.set(r2, "Y", y1)
        return f"factors of the root blocks ({r1['a']},{r1['k']}) and ({r2['a']},{r2['k']}) swapped"
    if what == "zonal" and len(obj.get("zonal", [])) >= 2:
        z1, z2 = rng.sample(obj["zonal"], 2)
        v1, v2 = z1["V"], z2["V"]
        u.set(z1, "V", v2)
        u.set(z2, "V", v1)
        return f"factors of the zonal blocks {z1['n']} and {z2['n']} swapped"
    if what == "sos" and obj.get("triples"):
        t1, t2 = rng.choice(obj["triples"]), rng.choice(obj["triples"])
        if not t1["blocks"] or not t2["blocks"]:
            return None
        b1, b2 = rng.choice(t1["blocks"]), rng.choice(t2["blocks"])
        if b1 is b2 or b1["deg"] != b2["deg"]:
            return None
        u1, u2 = b1["U"], b2["U"]
        u.set(b1, "U", u2)
        u.set(b2, "U", u1)
        return f"factors of the sos blocks {t1['t']} {b1['w']} and {t2['t']} {b2['w']} swapped"
    if what == "share":
        p = rng.choice(obj["pairs"])
        ks = sorted(p.get("shares", {}))
        if len(ks) < 2:
            return None
        k1, k2 = rng.sample(ks, 2)
        s1, s2 = p["shares"][k1], p["shares"][k2]
        u.set(p["shares"], k1, s2)
        u.set(p["shares"], k2, s1)
        return f"shares {k1}, {k2} of pair ({p['a']},{p['b']}) swapped"
    if what == "sharepairs":
        p1, p2 = rng.sample(obj["pairs"], 2)
        k1 = sorted(p1.get("shares", {}))
        k2 = sorted(p2.get("shares", {}))
        if not k1 or not k2:
            return None
        a, b = rng.choice(k1), rng.choice(k2)
        s1, s2 = p1["shares"][a], p2["shares"][b]
        u.set(p1["shares"], a, s2)
        u.set(p2["shares"], b, s1)
        return f"share {a} of pair ({p1['a']},{p1['b']}) and share {b} of pair ({p2['a']},{p2['b']}) swapped"
    if what == "minor":
        p = rng.choice(obj["pairs"])
        if set(p.get("minor", {})) == {"lo", "hi"}:
            a, b = p["minor"]["lo"], p["minor"]["hi"]
            u.set(p["minor"], "lo", b)
            u.set(p["minor"], "hi", a)
            return f"minor lo and hi of pair ({p['a']},{p['b']}) swapped"
    return None


def k_weight(obj, rng, u, M):
    if not obj.get("triples"):
        return None
    t = rng.choice(obj["triples"])
    if not t["blocks"]:
        return None
    b = rng.choice(t["blocks"])
    w = rng.choice([x for x in WEIGHTS if x != b["w"]])
    old = b["w"]
    u.set(b, "w", w)
    return f"weight of a sos block of {t['t']} changed from {old} to {w}"


def k_root_meta(obj, rng, u, M):
    if not obj.get("roots"):
        return None
    r = rng.choice(obj["roots"])
    what = rng.choice(["k", "a", "feat", "featswap", "g"])
    C = len(obj["class_sizes"])
    if what == "k":
        k = rng.randint(0, 6)
        old = r["k"]
        u.set(r, "k", k)
        return f"order of the root block ({r['a']},{old}) changed to {k}"
    if what == "a":
        r2 = rng.choice(obj["roots"])
        if r2 is r:
            return None
        a1, a2 = r["a"], r2["a"]
        u.set(r, "a", a2)
        u.set(r2, "a", a1)
        return f"classes of the root blocks ({a1},{r['k']}) and ({a2},{r2['k']}) swapped"
    if not r["feats"]:
        return None
    if what == "feat":
        i = rng.randrange(len(r["feats"]))
        new = [rng.randrange(C), rng.randint(0, 5)]
        old = r["feats"][i]
        u.set(r["feats"], i, new)
        return f"feature {old} of the root block ({r['a']},{r['k']}) changed to {new}"
    if what == "g":
        i = rng.randrange(len(r["feats"]))
        old = r["feats"][i]
        new = [rng.randrange(C), 0] if old == ["g"] else ["g"]
        u.set(r["feats"], i, new)
        return f"feature {old} of the root block ({r['a']},{r['k']}) changed to {new}"
    if len(r["feats"]) < 2:
        return None
    i, j = rng.sample(range(len(r["feats"])), 2)
    fi, fj = r["feats"][i], r["feats"][j]
    u.set(r["feats"], i, fj)
    u.set(r["feats"], j, fi)
    return f"features {fi} and {fj} of the root block ({r['a']},{r['k']}) swapped"


def k_zonal_n(obj, rng, u, M):
    if not obj.get("zonal"):
        return None
    z = rng.choice(obj["zonal"])
    if rng.random() < 0.5 and len(obj["zonal"]) >= 2:
        z2 = rng.choice(obj["zonal"])
        if z2 is z:
            return None
        n1, n2 = z["n"], z2["n"]
        u.set(z, "n", n2)
        u.set(z2, "n", n1)
        return f"degrees of the zonal blocks {n1} and {n2} swapped"
    n = rng.randint(0, 40)
    old = z["n"]
    u.set(z, "n", n)
    return f"degree of the zonal block {old} changed to {n}"


def k_triple_t(obj, rng, u, M):
    if len(obj.get("triples", [])) < 2:
        return None
    t1, t2 = rng.sample(obj["triples"], 2)
    a, b = t1["t"], t2["t"]
    u.set(t1, "t", b)
    u.set(t2, "t", a)
    return f"triple types {a} and {b} swapped"


def k_dup(obj, rng, u, M):
    if not obj.get("triples"):
        return None
    t = rng.choice(obj["triples"])
    if not t["blocks"]:
        return None
    b = rng.choice(t["blocks"])
    u.insert(t["blocks"], len(t["blocks"]), b)
    return f"a sos block {b['w']} of {t['t']} doubled"


def k_s(obj, rng, u, M):
    p = rng.choice(obj["pairs"])
    key = rng.choice(["s0", "s1"])
    f = rng.choice([Fraction(1, 2), Fraction(9, 10), Fraction(999999, 1000000), Fraction(1000001, 1000000), Fraction(11, 10), 2, -1, 0])
    v = Fraction(p[key]) * f
    old = p[key]
    u.set(p, key, f"{v.numerator}/{v.denominator}")
    return f"{key} of pair ({p['a']},{p['b']}) times {f}"


def k_pair_swap(obj, rng, u, M):
    p1, p2 = rng.sample(obj["pairs"], 2)
    keys = rng.choice([["shares"], ["minor"], ["s0", "s1"], ["lo", "hi", "s0", "s1"], ["minor", "s0", "s1"], ["lo", "hi"], ["extra"]])
    for k in keys:
        a, b = p1.get(k, Undo), p2.get(k, Undo)
        if a is Undo and b is Undo:
            continue
        if b is Undo:
            u.delkey(p1, k)
        else:
            u.set(p1, k, b)
        if a is Undo:
            u.delkey(p2, k)
        else:
            u.set(p2, k, a)
    return f"{keys} of the pairs ({p1['a']},{p1['b']}) and ({p2['a']},{p2['b']}) swapped"


def k_interval(obj, rng, u, M, tref=None):
    """Moves an end of an interval.  If a reference configuration is known, mostly so that it stays inside."""
    p = rng.choice(obj["pairs"])
    lo, hi = Fraction(p["lo"]), Fraction(p["hi"])
    key = rng.choice(["lo", "hi"])
    d = Fraction(rng.randint(1, 2000), 10000) * rng.choice([1, 1, 1, -1])
    if key == "lo":
        new = lo - d                                      # d > 0 enlarges
    else:
        new = hi + d
    u.set(p, key, f"{new.numerator}/{new.denominator}")
    extra = ""
    if rng.random() < 0.7:                                # keep [s0, s1] valid (generously), so that the file is not refused for that
        lo2, hi2 = (new, hi) if key == "lo" else (lo, new)
        if hi2 < 1 and lo2 < hi2:
            u.set(p, "s0", str(Fraction(int(float(2 - 2 * hi2) ** 0.5 * 2 ** 40) - 1, 2 ** 40)))
            u.set(p, "s1", str(Fraction(int(float(2 - 2 * lo2) ** 0.5 * 2 ** 40) + 2, 2 ** 40)))
            extra = " (s0, s1 adapted)"
    return f"{key} of pair ({p['a']},{p['b']}) moved by {float(d):+.4f} outwards{extra}"


def k_extra(obj, rng, u, M):
    p = rng.choice(obj["pairs"])
    old = list(p.get("extra", []))
    mode = rng.choice(["const", "poly", "scale", "drop"])
    if mode == "const":
        new = old + ["0"] * (1 - len(old)) if not old else list(old)
        v = Fraction(new[0]) + Fraction(rng.randint(-1000, 1000), 10 ** rng.choice([3, 6, 9, 12]))
        new[0] = str(v)
    elif mode == "poly":
        new = [str(Fraction(rng.randint(-100, 100), 1000)) for _ in range(rng.randint(1, 4))]
    elif mode == "scale":
        if not old:
            return None
        f = rng.choice([Fraction(1, 2), 2, -1, Fraction(999, 1000)])
        new = [str(Fraction(x) * f) for x in old]
    else:
        if not old:
            return None
        u.delkey(p, "extra")
        return f"extra of pair ({p['a']},{p['b']}) removed"
    u.set(p, "extra", new)
    return f"extra of pair ({p['a']},{p['b']}): {mode}"


def k_share_class(obj, rng, u, M):
    p = rng.choice(obj["pairs"])
    ks = sorted(p.get("shares", {}))
    if not ks:
        return None
    k = rng.choice(ks)
    new = str(rng.randrange(len(obj["class_sizes"])))
    if new in p["shares"]:
        return None
    sh = p["shares"][k]
    u.delkey(p["shares"], k)
    u.set(p["shares"], new, sh)
    return f"share {k} of pair ({p['a']},{p['b']}) given to the class {new}"


def k_deg(obj, rng, u, M):
    if not obj.get("triples"):
        return None
    t = rng.choice(obj["triples"])
    if not t["blocks"]:
        return None
    b = rng.choice(t["blocks"])
    old = b["deg"]
    new = max(0, old + rng.choice([-1, 1]))
    if new == old:
        return None
    from math import comb
    rows = b["U"]["m"]
    need = comb(new + 3, 3)
    newrows = [list(r) for r in rows[:need]] + [[0] * (len(rows[0]) if rows else 0) for _ in range(max(0, need - len(rows)))]
    u.set(b, "deg", new)
    u.set(b, "U", {"e": b["U"]["e"], "m": newrows})
    return f"degree of a sos block {b['w']} of {t['t']} changed from {old} to {new} (rows cut or padded)"


def k_cols(obj, rng, u, M):
    """Changes the number of columns of a factor (its rank): removes one, doubles one, or appends a random one."""
    d, mat, key = rng.choice([m for m in M if m[2] == "m"])
    rows = mat["m"]
    if not rows:
        return None
    w = len(rows[0])
    mode = rng.choice(["drop", "double", "random"])
    if mode == "drop":
        if w == 0:
            return None
        j = rng.randrange(w)
        new = [r[:j] + r[j + 1:] for r in rows]
    elif mode == "double":
        if w == 0:
            return None
        j = rng.randrange(w)
        new = [r + [r[j]] for r in rows]
    else:
        new = [r + [rng.randint(-2 ** mat["e"], 2 ** mat["e"]) >> rng.randint(0, 30)] for r in rows]
    u.set(mat, "m", new)
    return f"columns of {d}: {mode}"


def k_rows(obj, rng, u, M):
    """Removes or appends a row (allowed for the minorant blocks, where the number of rows is free; elsewhere the file
    should be refused)."""
    d, mat, key = rng.choice([m for m in M if m[2] == "m"])
    rows = mat["m"]
    if not rows:
        return None
    if rng.random() < 0.5 and len(rows) > 1:
        new = rows[:-1]
        mode = "last row removed"
    else:
        new = rows + [[rng.randint(-2 ** mat["e"], 2 ** mat["e"]) >> rng.randint(0, 30) for _ in rows[0]]]
        mode = "a random row appended"
    u.set(mat, "m", new)
    return f"rows of {d}: {mode}"


def k_sizes(obj, rng, u, M):
    """Changes a class size (and N with it): another cell, or a file that no longer fits."""
    sizes = list(obj["class_sizes"])
    i = rng.randrange(len(sizes))
    dlt = rng.choice([-1, 1])
    if sizes[i] + dlt < 1:
        return None
    sizes[i] += dlt
    u.set(obj, "class_sizes", sizes)
    if rng.random() < 0.8:
        u.set(obj, "N", sum(sizes))
    return f"size of the class {i} changed by {dlt:+d}"


KINDS = {"cols": k_cols, "rows": k_rows, "sizes": k_sizes, "sign": k_sign, "scale": k_scale, "zero": k_zero, "add": k_add, "swap_entries": k_swap_entries, "swap_rows": k_swap_rows,
         "transpose": k_transpose, "exp": k_exp, "negmat": k_negmat, "drop": k_drop, "swap_blocks": k_swap_blocks, "weight": k_weight,
         "root_meta": k_root_meta, "zonal_n": k_zonal_n, "triple_t": k_triple_t, "dup": k_dup, "s": k_s, "pair_swap": k_pair_swap,
         "interval": k_interval, "extra": k_extra, "share_class": k_share_class, "deg": k_deg}


class Ref:
    """A configuration with exact binary coordinates, normalized in decimal arithmetic."""

    def __init__(self, X, cls):
        D = lambda v: Dec(Fraction(v).numerator) / Dec(Fraction(v).denominator)
        P = [[D(v) for v in p] for p in X]
        nr = [sum(v * v for v in p).sqrt() for p in P]
        self.N = len(X)
        self.cls = cls
        self.t = {}
        self.f = {}
        for i in range(self.N):
            for j in range(i + 1, self.N):
                t = sum(x * y for x, y in zip(P[i], P[j])) / (nr[i] * nr[j])
                self.t[(i, j)] = t
                self.f[(i, j)] = 1 / (2 - 2 * t).sqrt()
        self.energy = sum(self.f.values())

    def value(self, obj):
        """(value of sum f + extra at the configuration, least distance to an end of an interval) for the cell that obj states."""
        D = lambda q: Dec(q.numerator) / Dec(q.denominator)
        pr = {(p["a"], p["b"]): p for p in obj["pairs"]}
        val = self.energy
        margin = None
        for (i, j), t in self.t.items():
            a, b = self.cls[i], self.cls[j]
            p = pr[(a, b) if a <= b else (b, a)]
            lo, hi = D(Fraction(p["lo"])), D(Fraction(p["hi"]))
            m = min(t - lo, hi - t)
            margin = m if margin is None else min(margin, m)
            ex = p.get("extra", [])
            if ex:
                val += sum(D(Fraction(e)) * t ** k for k, e in enumerate(ex))
        return val, margin


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--ref", default=None)
    ap.add_argument("--trials", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--log", default=None)
    ap.add_argument("--kinds", default=None)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    t0 = time.time()
    obj = rv_lib.load_json(a.cert)
    cls = [c for c, n in enumerate(obj["class_sizes"]) for _ in range(n)]
    sizes0 = list(obj["class_sizes"])
    B0 = check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])
    ref = None
    if a.ref:
        path, _, key = a.ref.partition(":")
        X = json.load(open(path))
        X = X[key] if key else X
        if isinstance(X, dict):
            X = X["X"]
        ref = Ref(X, cls)
        v0, m0 = ref.value(obj)
        print(f"{a.cert}: B = {float(B0):.15f}; reference configuration: value {str(v0)[:24]}, margin {float(m0):.3e}, value - B = {float(v0 - Dec(B0.numerator) / Dec(B0.denominator)):+.3e}")
        assert m0 > 0 and Fraction(v0) >= B0
    else:
        print(f"{a.cert}: B = {float(B0):.15f}; no reference configuration")
    kinds = sorted(KINDS) if not a.kinds else a.kinds.split(",")
    stats = {}
    worst_up = (Fraction(0), None)
    bugs = []
    crashes = {}
    log = open(a.log, "w") if a.log else None
    for trial in range(a.trials):
        u = Undo()
        descs = []
        nd = rng.choice([1, 1, 1, 2, 3])
        first = None
        M = matrices(obj)
        for _ in range(nd):
            k = rng.choice(kinds)
            first = first or k
            d = KINDS[k](obj, rng, u, M)
            if d:
                descs.append(d)
        if not descs:
            u.undo()
            continue
        outcome = None
        try:
            ct = check16.Cert(obj)
            B = check16.as_fraction(check16.verify(ct)["bound"])
            outcome = "bound"
        except check16.Reject as ex:
            outcome = "rejected"
            msg = str(ex)
        except Exception as ex:                          # noqa: BLE001
            outcome = "crash"
            msg = f"{type(ex).__name__}: {ex}"
            crashes[type(ex).__name__] = crashes.get(type(ex).__name__, 0) + 1
            if crashes[type(ex).__name__] <= 3:
                print(f"  CRASH trial {trial}: {msg[:150]}  after: {'; '.join(descs)}", flush=True)
        line = f"trial {trial}: {'; '.join(descs)} -> {outcome}"
        if outcome == "bound":
            up = B - B0
            judged = ""
            if ref is not None and obj["class_sizes"] != sizes0:
                judged = "  (other class sizes: not judged)"
            elif ref is not None:
                try:
                    val, margin = ref.value(obj)
                    if margin >= 0:
                        if B > Fraction(val) + Fraction(1, 10 ** 40):
                            judged = "  SOUNDNESS BUG: bound above the value at a configuration of the stated cell"
                            bugs.append((descs, float(B), float(val)))
                            print(f"  !!! trial {trial}: B' = {float(B):.15f} > value {float(val):.15f} at the reference configuration; damage: {'; '.join(descs)}", flush=True)
                        else:
                            judged = f"  (value - B' = {float(Fraction(val) - B):+.3e}, ok)"
                    else:
                        judged = "  (reference configuration outside the damaged cell: not judged)"
                except Exception as ex:                  # noqa: BLE001
                    judged = f"  (value not computed: {type(ex).__name__})"
            if up > worst_up[0]:
                worst_up = (up, descs)
            line += f"  B' - B = {float(up):+.6e}{judged}"
        else:
            line += f" ({msg[:100]})"
        stats[(first, outcome)] = stats.get((first, outcome), 0) + 1
        if log:
            log.write(line + "\n")
            log.flush()
        u.undo()
    # the file must be unchanged after all the undoing
    B1 = check16.as_fraction(check16.verify(check16.Cert(obj))["bound"])
    assert B1 == B0, "undo failed"
    tot = {}
    for (k, o), n in stats.items():
        tot[o] = tot.get(o, 0) + n
    print(f"RESULT {os.path.basename(a.cert)} seed {a.seed}: {sum(tot.values())} damaged certificates: {tot}; "
          f"largest B' - B = {float(worst_up[0]):+.6e}" + (f" (after: {'; '.join(worst_up[1])})" if worst_up[1] else "")
          + f"; soundness bugs: {len(bugs)}; crashes by type: {crashes}   [{time.time() - t0:.0f} s]")
    by = {}
    for (k, o), n in sorted(stats.items()):
        by.setdefault(k, {})[o] = n
    print("   by first damage: " + "; ".join(f"{k}: {v}" for k, v in by.items()))
    return 1 if bugs else 0


if __name__ == "__main__":
    sys.exit(main())
