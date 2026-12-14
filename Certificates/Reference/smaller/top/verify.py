"""Verify the other 24 exact box covers and the energy inequalities already proved."""

from pathlib import Path
import gzip, json, sys, subprocess
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "reduction"))
from replay import Q, ck

TOP = ROOT / "top30"


def cfg(name):
    return TOP / "cfg" / (name + ".json")


def one(name):
    path = HERE / "certs" / (name + ".cert.json.gz")
    if len(sys.argv) > 2 and not path.exists():
        from compact import reduce

        reduce(Path(sys.argv[2]) / "top30/cert" / path.name, path)
    with gzip.open(path) as f:
        ct = ck.Cert(json.load(f))
    assert ct.sizes == [1] * 16
    ck.compare_cfg(ct, str(cfg(name)))
    assert not any(v for p in ct.pair.values() for v in p["extra"])
    b = ck.verify(ct)["bound"]
    assert ck.as_fraction(b) > Q("92.911655303")
    return name, ck.dec_floor(b), path.stat().st_size


def verify():
    cases = [s.split()[0] for s in (TOP / "try/acells.txt").read_text().splitlines() if s.strip()]
    todo = set((HERE.parent / "cover/results/top-open.txt").read_text().split())
    assert len(set(cases)) == len(cases) == 64 and todo <= set(cases) and len(todo) == 12
    # A single stronger inequality supersedes the four g012 boxes.
    subprocess.run([sys.executable, "-B", HERE / "verify_whole.py", "12"], check=True)
    cases = [k for k in cases if not k.startswith("g012-")]
    todo = {k for k in todo if not k.startswith("g012-")}
    assert len(cases) == 60 and len(todo) == 10
    assert sorted(todo) == (HERE.parent / "results/required-top.txt").read_text().split()
    for j in range(1, 25):
        if j == 12:
            continue
        tag = f"g{j:03}-"
        cc = [v for v in cases if v.startswith(tag)]
        subprocess.run(
            [
                sys.executable,
                "-B",
                TOP / "covercheck.py",
                "--quiet",
                "--graph",
                cfg(tag + "whole"),
                "--cells",
                *map(cfg, cc),
            ],
            check=True,
        )
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv) > 1 else 1) as pool:
        out = []
        for r in pool.map(one, sorted(set(cases) - todo)):
            out.append(r)
            print(*r, flush=True)
    print(
        "PASS  g012 whole plus 23 covers,",
        len(out),
        "exact exclusions, smallest floor",
        min((r[1] for r in out), key=Q),
        "total bytes",
        sum(r[2] for r in out),
        len(todo),
        "assigned to the zonal verifier",
    )


if __name__ == "__main__":
    verify()
