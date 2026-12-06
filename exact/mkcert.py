"""From a cell (configuration file of N16/cfg) to an exact certificate: solve the program of tby.py in floating point (or
load a saved solution), repair the identities (refine.py), round, write the certificate.  Floating point search layer:
nothing here is trusted, the result is whatever check16.py computes from the file that is written.

    python mkcert.py CFG.json OUT.cert.json[.gz] [--over KEY=JSON]... [--sol SOL.npz] [--save SOL.npz]
                     [--refine 4] [--bits 60] [--tau-bits 40] [--tol 1e-9] [--threads 1] [--drop 0]

Writes OUT... and a record OUT....mk.json (floating-point bound, residuals before and after the repair, times, memory).
For cells that are invariant under relabellings (the inner cells) use symcert.py, which solves the reduced program.
"""
import argparse
import json
import os
import resource
import sys
import time

import numpy as np

import certlib
import refine
import tbx
import tby


def model_refine(m, Ys_by_name, vfree, iters, log=print):
    blocks = [(blk["off"], blk["n"]) for blk in m.psd]
    Ys = [Ys_by_name[blk["name"]] if Ys_by_name[blk["name"]].shape[1] else np.zeros((blk["n"], 1)) for blk in m.psd]
    Ys, vfree, hist = refine.newton(m.BP, m.BF, m.rhs, blocks, Ys, vfree, iters=iters, cpsd=m.cpsd, cfree=m.cfree, log=log)
    return {blk["name"]: Y for blk, Y in zip(m.psd, Ys)}, vfree, hist


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("config")
    ap.add_argument("out")
    ap.add_argument("--over", action="append", default=[], help="override a key of the configuration, KEY=JSON")
    ap.add_argument("--sol", default=None, help="a saved solution (npz with vfree, vpsd) instead of a solve")
    ap.add_argument("--save", default=None)
    ap.add_argument("--refine", type=int, default=4)
    ap.add_argument("--bits", type=int, default=60)
    ap.add_argument("--tau-bits", type=int, default=40)
    ap.add_argument("--tol", type=float, default=1e-9)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--drop", type=float, default=0.0)
    a = ap.parse_args()
    log = lambda *x: print(*x, file=sys.stderr, flush=True)
    cfg = json.load(open(a.config))
    for kv in a.over:
        k, v = kv.split("=", 1)
        cfg[k] = json.loads(v)
    t0 = time.time()
    if a.sol:
        m = tby.ModelY(cfg)
        z = np.load(a.sol)
        vfree, vpsd = z["vfree"], z["vpsd"]
        status, solve_s = "loaded", 0.0
    else:
        rec0, m, sol = tby.run(cfg, "clarabel", a.threads, a.tol, 200, False, a.save)
        vfree, vpsd = sol["vfree"], sol["vpsd"]
        status, solve_s = rec0["status"], rec0["solve_s"]
    t1 = time.time()
    fbound = m.bound(vfree, vpsd)
    r0 = m.BP @ vpsd + m.BF @ vfree - m.rhs
    log(f"{cfg.get('name')}: model {m.neq} equations, {len(m.psd)} PSD blocks, {m.npsd} PSD scalars; status {status}; "
        f"float bound {fbound:.12f}; max |residual| {np.max(np.abs(r0)):.3e}")
    Ys = certlib.factors_from_solution(m, vpsd, a.drop)
    hist = []
    if a.refine > 0:
        Ys, vfree, hist = model_refine(m, Ys, vfree, a.refine, log)
    t2 = time.time()
    fc = certlib.floatcert(m, cfg, certlib.shares_of(m, vfree), Ys, a.tau_bits)
    prov = dict(program="mkcert.py", config=os.path.basename(a.config), overrides=a.over, solver_status=status, float_bound=fbound,
                refine_steps=len(hist) - 1 if hist else 0, D=m.D, zonal=int(cfg.get("zonal", 0)), minor_deg=m.Dm, penalty=fc["penalty"])
    count = certlib.write_cert(fc, a.out, a.bits, prov)
    t3 = time.time()
    rec = dict(name=cfg.get("name"), config=a.config, overrides=a.over, out=a.out, status=status, float_bound=fbound,
               reference=cfg.get("reference"), float_bound_minus_reference=fbound - float(cfg.get("reference", "nan")),
               residual_max_solver=float(np.max(np.abs(r0))), refine=hist, bits=a.bits, integers=count,
               file_bytes=os.path.getsize(a.out), equations=m.neq, psd_blocks=len(m.psd), psd_scalars=m.npsd,
               seconds=dict(build_and_solve=round(t1 - t0, 2), solve=round(solve_s, 2), refine=round(t2 - t1, 2), round_and_write=round(t3 - t2, 2)),
               maxrss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 1),
               date_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    json.dump(rec, open(a.out + ".mk.json", "w"), indent=1)
    log(f"written {a.out}: {count} integers, {rec['file_bytes']} bytes; build+solve {t1 - t0:.1f} s, refine {t2 - t1:.1f} s, "
        f"write {t3 - t2:.1f} s, peak {rec['maxrss_mb']:.0f} MB")


if __name__ == "__main__":
    main()
