"""Typed certificate verification under the marked-pair stationary separation bound.
Adapted from reduction/replay.py. Requires both stationary separation and the no-common-neighbor rule.
"""

from pathlib import Path
from fractions import Fraction as Q
import hashlib, gzip, json, sys

if not __debug__:
    raise RuntimeError("Run without -O")
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "exact"))
import check16 as ck
from enum16 import pat_of_key

ck.use_gmpy2()


def verify(root, k, d):
    n, a, c = pat_of_key(k)
    path = root / "cert/theta-3_10-b717" / ("D" + str(d)) / str(n) / (k + ".cert.json.gz")
    return check_bytes(path.read_bytes(), k, d)


def check_bytes(data, k, d):
    from tight import intervals

    required = dict(intervals(k))
    n, a, c = pat_of_key(k)
    ct = ck.Cert(json.loads(gzip.decompress(data)))
    assert ct.sizes == [1] * n + ([16 - n] if n < 16 else [])
    for i, j in ct.edges:
        p = ct.pair[i, j]
        assert all(x == 0 for x in p["extra"])
        L, H = required[i, j]
        assert ck.as_fraction(p["lo"]) <= L
        assert ck.as_fraction(p["hi"]) >= H
    result = ck.verify(ct)
    assert ck.as_fraction(result["bound"]) > Q("92.911655303")
    return f"{k} {d} {ck.dec_floor(result['bound'])} {hashlib.sha256(data).hexdigest()}"


if __name__ == "__main__":
    root = Path(sys.argv[1])
    items = [s.split() for s in Path(sys.argv[2]).read_text().splitlines() if s.strip()]
    for k, d in items:
        print(verify(root, k, int(d)), flush=True)
    print(f"PASS  {len(items)} rational bounds with zero extra terms", file=sys.stderr)
