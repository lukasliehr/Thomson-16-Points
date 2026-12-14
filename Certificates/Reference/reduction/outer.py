"""Recompute the covering and all exclusion inequalities for the candidate graph."""

import sys
import gzip
import json
from pathlib import Path
import subprocess
from concurrent.futures import ProcessPoolExecutor
from replay import Q, ck, ROOT

HERE = Path(__file__).resolve().parent
TOP = ROOT / "top30"
NEAR = ROOT / "cfg/near-r-30-d120-b120-D6-c0030.json"


def names(name):
    return [s.split()[0] for s in (TOP / "cover" / name).read_text().splitlines() if s.strip()]


def cfg(n):
    return str(TOP / "cfg" / (n + ".json"))


def cover():
    subprocess.run(
        [
            sys.executable,
            "-B",
            str(TOP / "covercheck.py"),
            "--quiet",
            "--near",
            str(NEAR),
            "--boxes",
            *map(cfg, names("boxes.txt")),
            "--cells",
            *map(cfg, names("candidate.txt")),
        ],
        check=True,
    )
    return names("candidate.txt")


def one(n):
    path = HERE / "outer" / (n + ".cert.json.gz")
    if MAKE:
        from compact import reduce

        if not path.exists():
            reduce(Path(MAKE) / "top30" / "cert" / path.name, path)
    with gzip.open(path) as f:
        ct = ck.Cert(json.load(f))
    assert ct.sizes == [1] * 16
    ck.compare_cfg(ct, cfg(n))
    assert not any(v for p in ct.pair.values() for v in p["extra"])
    b = ck.verify(ct)["bound"]
    assert ck.as_fraction(b) > Q("92.911655303")
    return n, ck.dec_floor(b), path.stat().st_size


MAKE = sys.argv[2] if len(sys.argv) > 2 else None
if __name__ == "__main__":
    items = cover()
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv) > 1 else 1) as pool:
        out = []
        for r in pool.map(one, items):
            out.append(r)
            print(*r, flush=True)
    print(
        "PASS  candidate cover and",
        len(out),
        "exact exclusions, smallest floor",
        min((r[1] for r in out), key=Q),
        "total bytes",
        sum(r[2] for r in out),
    )
