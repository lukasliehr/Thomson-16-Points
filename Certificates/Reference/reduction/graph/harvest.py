"""Turn more saved 11-label solutions into small, independently rechecked inequalities.
Only uses the model's offsets and normalization, and reuses the layout across patterns.
Requires the saved solutions in sol/theta-3_10/D6-z12/11 under the given root.
"""

import os

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
os.environ["ENUM16_THETA"] = "3/10"
import json, sys, gzip, tempfile, multiprocessing, itertools
from fractions import Fraction
from pathlib import Path
import numpy as np
from functools import lru_cache

here = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(here), str(here.parent / "exact"), str(here.parent / "src")]
import tby, certlib, enum16solve
from replay import check_bytes
from compact import compact


@lru_cache(None)
def scale(J):
    return model.det_terms(J)[1]


def harvest(item):
    key, estimate = item
    path = here / "cert/theta-3_10/D6/11" / (key + ".cert.json.gz")
    if path.exists():
        return check_bytes(path.read_bytes(), key, 6)
    cfg = enum16solve.make_cfg(key, 6)
    model.bounds = {
        tuple(map(int, k.split(","))): tuple(float(Fraction(x)) for x in v)
        for k, v in cfg["pair_bounds"].items()
    }
    for tr in model.triples:
        J = tuple(model.bounds[e] for e in itertools.combinations(tr, 2))
        for bl in model.tinfo[tr]["blocks"]:
            if bl["kind"] == "det":
                bl["scale"] = scale(J)
    with np.load(data / enum16solve.sol_path(key, 6, 12)) as z:
        F = certlib.factors_from_solution(model, z["vpsd"])
        fc = certlib.floatcert(model, cfg, certlib.shares_of(model, z["vfree"]), F)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / "sol.json"
        certlib.write_cert(fc, tmp, 48)
        obj = json.loads(tmp.read_bytes())
    for bits, cut, threshold in [
        (20, 0.00045, 0.006),
        (22, 0.00022, 0.0016),
        (25, 0.000080, 0.0003),
        (29, 0.000025, 0),
        (44, 0, 0),
    ]:
        if float(estimate) < threshold:
            continue
        cert = compact(obj, bits, cut)
        buf = gzip.compress(json.dumps(cert, separators=(",", ":")).encode(), compresslevel=5, mtime=0)
        try:
            r = check_bytes(buf, key, 6)
        except (AssertionError, ValueError):
            continue
        path.write_bytes(buf)
        return r
    raise RuntimeError("No valid repair for " + key)


if __name__ == "__main__":
    data = Path(sys.argv[1]) / "sol"
    items = [s.split() for s in Path(sys.argv[2]).read_text().splitlines() if s.strip()]
    (here / "cert/theta-3_10/D6/11").mkdir(exist_ok=True, parents=True)
    model = tby.ModelY(enum16solve.make_cfg(items[0][0], 6))
    with multiprocessing.get_context("fork").Pool(int(sys.argv[3])) as pool:
        for s in pool.imap(harvest, items):
            print(s, flush=True)
