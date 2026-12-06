"""Thinned runs of the stub with NPTS points against the complete run: every live kept state is a state of the complete
run, and the mean of the estimates over the salts is compared with the exact numbers.
    python thintest3.py SRC NPTS BASE THIN NSALT [driver args]"""
import sys, json, os, subprocess, shutil
src, NP, base, thin, ns = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]); extra = sys.argv[6:]
full = "tt3full"
shutil.rmtree(full, ignore_errors=True)
subprocess.run([sys.executable, "-B", os.path.join(src, "enum16run.py"), "--stub", "--work", full, "--rec", full, "--maxlevel", "99", "--npoints", str(NP)] + extra, check=True, stdout=subprocess.DEVNULL)
exact = {k: set(json.loads(l)["k4"] for l in open(f"{full}/states-L{k:02d}.jsonl")) for k in range(1, NP + 1)}
closed = {k: json.load(open(f"{full}/level-L{k:02d}.json"))["kept_all_closed"] for k in range(1, NP + 1)}
est = {k: [] for k in range(base + 1, NP + 1)}
estc = []
for i in range(ns):
    out = "tt3s"
    shutil.rmtree(out, ignore_errors=True)
    subprocess.run([sys.executable, "-B", os.path.join(src, "enum16run.py"), "--stub", "--work", out, "--rec", out, "--maxlevel", "99", "--npoints", str(NP),
                    "--base", str(base), "--base-rec", full, "--thin", thin, "--salt", f"s{i}"] + extra, check=True, stdout=subprocess.DEVNULL)
    for k in range(base + 1, NP + 1):
        got = [json.loads(l)["k4"] for l in open(f"{out}/states-L{k:02d}.jsonl")]
        assert set(got) <= exact[k], (k, len(set(got) - exact[k]))
        row = json.load(open(f"{out}/level-L{k:02d}.json"))
        est[k].append(len(got) / row["thin_prob"])
        if k == NP:
            estc.append(row["kept_all_closed"] / row["thin_prob"])
for k in est:
    m = sum(est[k]) / ns
    sd = (sum((x - m) ** 2 for x in est[k]) / (ns - 1)) ** 0.5
    print(f"level {k}: exact {len(exact[k])}, mean of {ns} estimates {m:.1f} (standard error {sd / ns ** 0.5:.1f})")
m = sum(estc) / ns
sd = (sum((x - m) ** 2 for x in estc) / (ns - 1)) ** 0.5
print(f"states with every point closed at level {NP}: exact {closed[NP]}, mean of the estimates {m:.1f} (standard error {sd / ns ** 0.5:.1f})")
