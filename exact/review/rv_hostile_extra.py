#!/usr/bin/env python3
"""Reviewer's reproduction of finding 1: a certificate for the SAME class sizes and intervals whose bound is raised at will.

    python3 rv_hostile_extra.py CERT OUT [DELTA_NUM/DELTA_DEN = 1/100]

Every share of CERT gets the constant delta added (rounded to its own power of two), and every pair type (a, b) gets the
added polynomial  extra_ab = sum over the classes c with a share of m_c(a, b) * delta  (a constant).  Then K_ab is unchanged,
all minorant conditions hold as before, every c_T grows by delta times the number of its shares, and the checker's B grows
by  delta * sum_T N_T * (number of shares of T).  The statement that is proved (sum of f + extra >= B) is true and
worthless; but class sizes and intervals are those of the configuration file, so `--cfg` accepts it, and `--target`
gives the exit status 0.
"""
import gzip
import json
import sys
from fractions import Fraction


def main():
    src, dst = sys.argv[1], sys.argv[2]
    delta = Fraction(sys.argv[3]) if len(sys.argv) > 3 else Fraction(1, 100)
    raw = open(src, "rb").read()
    obj = json.loads(gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw)
    sizes = obj["class_sizes"]
    for p in obj["pairs"]:
        tot = Fraction(0)
        for cl, sh in p.get("shares", {}).items():
            d = round(delta * 2 ** sh["e"])
            if not sh["c"]:
                sh["c"] = [0]
            sh["c"][0] += d
            c = int(cl)
            tot += (sizes[c] - (c == p["a"]) - (c == p["b"])) * Fraction(d, 2 ** sh["e"])
        old = [Fraction(x) for x in p.get("extra", [])] or [Fraction(0)]
        old[0] += tot
        p["extra"] = [f"{q.numerator}/{q.denominator}" for q in old]
    data = json.dumps(obj).encode()
    open(dst, "wb").write(gzip.compress(data) if dst.endswith(".gz") else data)


if __name__ == "__main__":
    main()
