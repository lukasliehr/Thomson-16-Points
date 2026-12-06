"""Python wrapper around the double-double IPM binary (ddipm).  [N] numerical tool."""
import os, re, struct, subprocess, tempfile, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "ddipm")


def write_problem(path, P, x0):
    with open(path, "wb") as f:
        f.write(struct.pack("qqq", P.n, len(P.groups), len(P.blocks)))
        f.write(np.ascontiguousarray(P.c, dtype=np.float64).tobytes())
        f.write(np.ascontiguousarray(x0, dtype=np.float64).tobytes())
        for cols, vals, const in P.groups:
            f.write(struct.pack("qq", vals.shape[0], vals.shape[1]))
            f.write(np.ascontiguousarray(cols, dtype=np.int64).tobytes())
            f.write(np.ascontiguousarray(vals, dtype=np.float64).tobytes())
            f.write(np.ascontiguousarray(const, dtype=np.float64).tobytes())
        for off, size in P.blocks:
            f.write(struct.pack("qq", off, size))
        eq = getattr(P, "eq", None)
        if eq is not None:
            f.write(struct.pack("q", eq[0].shape[0]))
            f.write(np.ascontiguousarray(eq[0], dtype=np.float64).tobytes())
            f.write(np.ascontiguousarray(eq[1], dtype=np.float64).tobytes())


def solve(P, x0, mu0=1e3, maxit=200, tol=1e-14, step=0.95, mustop=1e-22, threads=16, workdir=None,
          verbose=False, log=None):
    workdir = workdir or tempfile.mkdtemp(prefix="ddipm_", dir=os.environ.get("DDIPM_TMP", "/tmp"))
    os.makedirs(workdir, exist_ok=True)
    fin, fout = os.path.join(workdir, "in.bin"), os.path.join(workdir, "out.bin")
    write_problem(fin, P, x0)
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    t = time.time()
    proc = subprocess.Popen([BIN, fin, fout, repr(mu0), str(maxit), repr(tol), repr(step), repr(mustop)],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    lines = []
    for line in proc.stdout:
        lines.append(line.rstrip())
        if verbose:
            print("   ", line.rstrip(), flush=True)
        if log:
            with open(log, "a") as lf:
                lf.write(line)
    proc.wait()
    st = [l for l in lines if l.startswith("STATUS")]
    if proc.returncode != 0 or not st:
        raise RuntimeError("ddipm failed: " + "\n".join(lines[-5:]))
    m = re.match(r"STATUS (\S+) iters=(\d+) p=(\S+) d=(\S+) pres=(\S+) dres=(\S+) mu=(\S+) time=(\S+)", st[-1])
    raw = np.fromfile(fout, dtype=np.float64)
    xx = raw[:2 * P.n].reshape(P.n, 2)
    os.remove(fin)
    return dict(x=xx[:, 0] + xx[:, 1], x_hi=xx[:, 0].copy(), x_lo=xx[:, 1].copy(), w=raw[2 * P.n:],
                status=m.group(1), iters=int(m.group(2)), pobj=float(m.group(3)), dobj=float(m.group(4)),
                pres=float(m.group(5)), dres=float(m.group(6)), mu=float(m.group(7)), time=time.time() - t,
                p_str=m.group(3), d_str=m.group(4))
