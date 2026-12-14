"""Optional storage reduction by dropping squares and rounding witnesses.
The result is only released after an exact recalculation of its bound.
The verifier needs none of this code.
"""

from pathlib import Path
import gzip, json, sys, copy
from replay import ck, Q


def rounded(bits, old, x):
    if old <= bits:
        return x << (bits - old)
    return (x + (1 << (old - bits - 1))) >> (old - bits)


def compact(original, bits, cut):
    r = copy.deepcopy(original)

    def mat(M):
        a = M["m"]
        e = M["e"]
        keep = [i for i, c in enumerate(zip(*a)) if sum(x * x for x in c) > ((2**e) * cut) ** 2]
        M.update(m=[[rounded(bits, e, row[j]) for j in keep] for row in a], e=bits)
        return bool(keep)

    for p in r["pairs"]:
        for s in p["shares"].values():
            s.update(c=[rounded(bits + 4, s["e"], v) for v in s["c"]], e=bits + 4)
        p["minor"] = {w: x for w, x in p["minor"].items() if mat(x)}
    for t in r["triples"]:
        t["blocks"] = [x for x in t["blocks"] if mat(x["U"])]
    r["roots"] = [x for x in r["roots"] if mat(x["Y"])]
    r["zonal"] = [x for x in r["zonal"] if mat(x["V"])]
    r.pop("provenance", None)
    return r


def reduce(path, out):
    old = json.loads(gzip.decompress(path.read_bytes()))
    for bits, cut in [(20, 0.0004), (23, 0.00018), (26, 0.00006), (30, 0.00002), (38, 0.000002), (60, 0)]:
        r = compact(old, bits, cut)
        bound = ck.as_fraction(ck.verify(ck.Cert(r))["bound"])
        if bound > Q("92.911655303"):
            buf = gzip.compress(json.dumps(r, separators=(",", ":")).encode(), mtime=0)
            out.parent.mkdir(exist_ok=True, parents=True)
            out.write_bytes(buf)
            print(path.name, bits, cut, path.stat().st_size, len(buf), ck.dec_floor(bound), flush=True)
            return
    raise ValueError(path)


if __name__ == "__main__":
    source, dest, listing = map(Path, sys.argv[1:])
    for s in listing.read_text().splitlines():
        k, d = s.split()
        path = Path("cert/theta-3_10") / ("D" + d) / k.split(".")[0] / (k + ".cert.json.gz")
        reduce(source / path, dest / path)
