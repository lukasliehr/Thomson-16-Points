"""Generate or check one of the ten remaining slab certificates.
The optional directory is for new witnesses, separate from the archived proof.
"""

import argparse, json, sys, tempfile, gzip, os
from pathlib import Path
from fractions import Fraction as Q
from cell import BASE, setup

sys.path[:0] = [str(BASE.parent / "reduction"), str(BASE.parent / "exact"), str(BASE / "bounds")]
from replay import ck


def domain(name):
    if name not in (BASE / "results/required-top.txt").read_text().split():
        raise ValueError(name)
    cfg = setup(int(name[1:4]))
    given = json.loads((BASE.parent / "top30/cfg" / (name + ".json")).read_text())
    for k, (u, v) in given["pair_bounds"].items():
        a, b = cfg["pair_bounds"][k]
        l, r = max(Q(a), Q(u)), min(Q(b), Q(v))
        if not l < r:
            raise ValueError("Empty or degenerate intersection")
        cfg["pair_bounds"][k] = [str(l), str(r)]
    cfg["name"] = name
    return cfg


def verify(data, cfg):
    ct = ck.Cert(json.loads(gzip.decompress(data)))
    if ct.sizes != [1] * 16:
        raise ValueError("sizes")
    for i, j in ct.edges:
        p = ct.pair[i, j]
        l, r = map(Q, cfg["pair_bounds"][f"{i},{j}"])
        if any(p["extra"]) or ck.as_fraction(p["lo"]) > l or ck.as_fraction(p["hi"]) < r:
            raise ValueError("domain")
    b = ck.as_fraction(ck.verify(ct)["bound"])
    if b <= Q("92.911655303"):
        raise ValueError("margin")
    return ck.dec_floor(b)


def solve(cfg, out, threads):
    import project, certlib
    from compact import compact

    rec, m, sol = project.run(cfg, mode="full", threads=threads, tol=1.0e-9)
    print("Solver", rec["status"], rec["minus_ref"], rec["solve_s"], flush=True)
    if rec["minus_ref"] <= 0:
        raise ValueError("open")
    factors = certlib.factors_from_solution(m, sol["vpsd"])
    fc = certlib.floatcert(m, cfg, certlib.shares_of(m, sol["vfree"]), factors)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / "sol.json"
        certlib.write_cert(fc, tmp, 48)
        obj = json.loads(tmp.read_bytes())
    for bits, cut in [(23, 0.00018), (27, 0.00005), (44, 0)]:
        c = compact(obj, bits, cut)
        buf = gzip.compress(json.dumps(c, separators=(",", ":")).encode(), mtime=0)
        try:
            v = verify(buf, cfg)
        except ValueError:
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(buf)
        print("PASS", cfg["name"], v)
        return
    raise ValueError("no certificate, still open")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--solve", metavar="NAME")
    p.add_argument("--threads", type=int, default=1)
    args = p.parse_args()
    if args.solve:
        os.environ["RAYON_NUM_THREADS"] = str(args.threads)
        os.environ["OPENBLAS_NUM_THREADS"] = "1"
        cfg = domain(args.solve)
        out = args.directory / (args.solve + ".cert.json.gz")
        if out.exists():
            print("PASS", args.solve, verify(out.read_bytes(), cfg))
        else:
            solve(cfg, out, args.threads)
    else:
        missing = []
        for name in (BASE / "results/required-top.txt").read_text().split():
            cfg = domain(name)
            f = args.directory / (name + ".cert.json.gz")
            if f.exists():
                print("PASS", name, verify(f.read_bytes(), cfg))
            else:
                missing.append(name)
        print("Remaining open cells", len(missing), *missing, sep="\n")
