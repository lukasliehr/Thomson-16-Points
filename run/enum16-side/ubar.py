"""Does the constraint U_i <= 12.2737 (Lemma 4, m = 1; key "ubar" of tbx.py) help the degree-4 bound on kept patterns?"""
import sys, json, os, random
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, ".")
import tby, enum16solve as es
keys = sys.argv[1:]
if keys and keys[0].startswith("@"):
    fn, n = keys[0][1:], int(keys[1])
    allk = sorted({l.split()[0] for l in open(fn) if l.strip()})
    keys = random.Random(2).sample(allk, n)
sol = {}
for l in open("../rec/enum16/solves.jsonl"):
    r = json.loads(l)
    if r["D"] == 4 and r.get("theta", "2/5") == "2/5": sol[r["key"]] = r
nx = 0
for key in keys:
    cfg = es.make_cfg(key, 4, 12)
    cfg["ubar"] = 12.2737
    rec, m, s = tby.run(cfg, "clarabel", 1, 1e-8, 200)
    b0 = sol[key]["b"] if key in sol else float("nan")
    nx += rec["safe_minus_ref"] > 1e-4
    print(f"{key:28s} plain {b0:+.4f}   with U <= 12.2737: {rec['minus_ref']:+.4f} (corrected {rec['safe_minus_ref']:+.4f}) {rec['status']} {rec['solve_s']:.0f}s", flush=True)
print(f"{nx} of {len(keys)} excluded with the constraint")
