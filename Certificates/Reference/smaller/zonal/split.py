"""Branch on pairs with two widely separated minimizing arguments. Only the
explicit binary subdivision trees and their dyadic factors matter for replay."""

import os

for name in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]:
    os.environ[name] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander
from certify import Proof, kernel, U, chord, here
from branches import RANKS, FULL, MAGIC, DEPTH, STEPS, slots_for
from pathlib import Path
import gzip, tempfile, ctypes as ct, subprocess, multiprocessing as mp, time, argparse


def compile_lib(dest):
    lib = Path(dest) / "split.so"
    subprocess.run(
        [
            "g++",
            "-DSUBDIVIDE",
            "-Ofast",
            "-march=native",
            "-funroll-loops",
            "-std=c++20",
            "-fPIC",
            "-shared",
            str(here / "fast.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
    )
    opt = ct.CDLL(str(lib)).minimize
    opt.restype = ct.c_double
    opt.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int, ct.c_int, ct.c_double, ct.c_int]
    return opt


I, J = np.triu_indices(16, 1)


def matrix(V):
    return np.add.reduceat(V[:, I] * V[:, J], np.cumsum([0] + list(RANKS))[:-1], axis=0).T


# An approximate primal distribution supported near active constraints. Fit
# the harmonic annihilation equations by projected gradient in each row.
def gradient_choice(g, V, cuts, base):
    n = 40
    T = np.linspace(*g.T, n).T
    P = legvander(T, 5)[:, :, 1:]
    coef = matrix(V)
    vals = (2 - 2 * T) ** -0.5 - 2 * (P * coef[:, None, :]).sum(axis=2)
    start = vals.argmin(axis=1)
    local = (vals <= np.c_[vals[:, 0], vals[:, :-1]]) & (vals <= np.c_[vals[:, 1:], vals[:, -1]])
    x = T[np.arange(120), start]
    gap = vals - vals.min(axis=1)[:, None]
    spread = np.abs(T - x[:, None])
    score = spread * np.exp(-np.maximum(0, gap - 2.0e-5) / 0.00005) * local
    ii = np.arange(120)
    end = score.argmax(axis=1)
    y = T[ii, end]
    Q = P[ii, start]
    B = P[ii, end] - Q
    # Mean zonal Gram matrices annihilate their optimal dual factors.
    G = np.zeros((5, 16, 16))
    G[:, np.arange(16), np.arange(16)] = 1
    F = np.repeat(np.arange(5), list(RANKS))

    def gradient(u):
        G[:, I, J] = G[:, J, I] = (Q + u[:, None] * B).T
        M = (V[:, None, :] @ G[F])[:, 0, :]
        return ((V[:, I] * M[:, J] + V[:, J] * M[:, I]) * B[:, F].T).sum(axis=0)

    # Accelerated iterations, just for ranking potential cuts.
    t = np.ones(120) * 0.5
    u = t.copy()
    for j in range(13):
        v = np.clip(u - 0.18 * gradient(u), 0.005, 0.995)
        u = v + (j / (j + 3)) * (v - t)
        t = v
    s = score[ii, end] ** 1.7 * (t * (1 - t)) ** 0.8
    s[cuts[:, 1] - cuts[:, 0] < 2] = 0
    i = int(s.argmax())
    if not s[i] > 1.0e-10:
        return None
    r0, r1 = base[i]
    cut = int(round((np.sqrt(2 - x[i] - y[i]) - r0) * STEPS / (r1 - r0)))
    cut = min(int(cuts[i, 1]) - 1, max(int(cuts[i, 0]) + 1, cut))
    return i, cut, x[i] > y[i] if t[i] > 0.5 else x[i] < y[i]


def weighted_choice(g, V, cuts, base):
    n = 40
    T = np.linspace(*g.T, n).T
    P = legvander(T, 5)[:, :, 1:]
    coef = matrix(V)
    vals = (2 - 2 * T) ** -0.5 - 2 * (P * coef[:, None, :]).sum(axis=2)
    # approximate the distribution over competing wells by softmax
    p = np.exp(-np.maximum(0, (vals - vals.min(axis=1)[:, None]) - 0.000007) / 0.000018)
    p /= p.sum(axis=1)[:, None]
    m = (T * p).sum(axis=1)
    partial = np.cumsum(p, axis=1)
    delta = np.cumsum((m[:, None] - T) * p, axis=1)
    score = delta**2 / np.maximum(0.05, partial * (1 - partial))
    # Extra weight for a branch well away from the support.
    score *= 1 + np.minimum(0.75, (vals - vals.min(axis=1)[:, None]) * 1800)
    score *= np.maximum(0.25, m + 1)[:, None] ** 1.25
    score[cuts[:, 1] - cuts[:, 0] < 2] = 0
    score[:, -1] = 0
    if np.max(score) < 1e-8:
        return None
    ids = score.argmax(axis=1)
    group = score.max(axis=1)
    zz = np.argsort(-group)
    best = -1.0e6
    sel = None
    for i in zz[:width]:
        k = ids[i]
        p0 = partial[i, k]
        if p0 < 0.00001 or p0 > 0.99999:
            continue
        H = m[i] + 0.5 * delta[i, k] * (1 / (1 - p0) - 1 / p0)
        r0, r1 = base[i]
        cut = int(round((np.sqrt(2 - 2 * H) - r0) * STEPS / (r1 - r0)))
        cut = min(int(cuts[i, 1]) - 1, max(int(cuts[i, 0]) + 1, cut))
        threshold = 1 - 0.5 * (r0 + (r1 - r0) * cut / STEPS) ** 2
        if width == 1:
            return int(i), cut, partial[i, ids[i]] > 0.5
        pred = []
        for side in range(2):
            h = g.copy()
            h[i, side] = threshold
            f = V.copy()
            pred.append(fast(h.ctypes.data, f.ctypes.data, 0, 17, 0, 0.025, 0))
        v = 0.80 * min(pred) + 0.20 * max(pred)
        if v > best:
            best = v
            sel = int(i), cut, pred[0] > pred[1]
    return sel


def one(key, job=None):
    pending = []
    slots = slots_for(proof, key)
    ids = np.frombuffer(slots, dtype=np.uint8)
    base = grid[ids]
    total = 0
    leaves = 0
    maxdepth = 0
    initial = None

    def visit(cuts, V, depth):
        nonlocal total, leaves, maxdepth, initial
        if job is not None and depth >= 7:
            pending.append((cuts, V, job[2] + depth))
            return len(pending) - 1
        if total >= budget:
            return
        total += 1
        maxdepth = max(maxdepth, depth)
        g = np.ascontiguousarray(
            1 - 0.5 * (base[:, :1] + (base[:, 1:] - base[:, :1]) * cuts[:, ::-1] / STEPS) ** 2
        )
        if V is None:
            V = np.empty((sum(RANKS), 16))
            score = fast(g.ctypes.data, V.ctypes.data, 130, 220, 210, 0.025, 3)
            initial = score
        else:
            V = V.copy()
            score = fast(g.ctypes.data, V.ctypes.data, 15, 85, 110, 0.025, 0)
        if score > 0:
            q = np.rint(V * 32768)
            if np.all(q < 32768) and np.all(q >= -32768):
                buf = q.astype("<i2").tobytes()
                if proof.evaluate(slots, RANKS, buf, cuts.tobytes()) > U:
                    leaves += 1
                    return b"x" + buf
        if depth >= max_depth or total + 2 > budget:
            return
        choice = branch_choice(g, V, cuts, base)
        if choice is None:
            return
        i, j, flip = choice
        sons = [None, None]
        for side in [1, 0] if flip else [0, 1]:
            sub = cuts.copy()
            sub[i, 1 - side] = j
            sons[side] = visit(sub, V, depth + 1)
            if sons[side] is None:
                return
        if job is not None:
            return bytes([i, j]), sons[0], sons[1]
        return bytes([i, j]) + sons[0] + sons[1]

    st = time.monotonic()
    if job is not None:
        data = visit(job[0], job[1], 0)
        return data, pending, total, leaves, maxdepth
    data = visit(np.frombuffer(FULL, dtype="u1").reshape(120, 2), None, 0)
    return key, data, total, leaves, maxdepth, initial, time.monotonic() - st


def run(a):
    global fast, proof, budget, grid, width, branch_choice, max_depth
    width = a.width
    branch_choice = gradient_choice if a.original else weighted_choice
    max_depth = a.depth
    budget = a.nodes
    with gzip.open(a.keys, "rt") if a.keys.suffix == ".gz" else a.keys.open() as f:
        keys = f.read().split()[:: a.stride]
    with tempfile.TemporaryDirectory() as tmp:
        fast = compile_lib(tmp)
        proof = Proof(kernel(tmp), 5, DEPTH, any(k.startswith("g") for k in keys))
        grid = np.array([(chord(hi), chord(lo) + 1) for lo, hi in proof.bounds], float) / 1.0e9
        start = time.monotonic()
        done = 0
        count = 0
        nodes = 0
        terms = 0
        with (
            mp.get_context("fork").Pool(a.workers) as pool,
            a.out.with_suffix(".log").open("w") as log,
            a.out.open("wb") as f,
            gzip.GzipFile("", mode="wb", fileobj=f, compresslevel=2, mtime=0) as writer,
        ):
            writer.write(MAGIC)
            for k, tree, total, leaves, depth, score, s in pool.imap(one, keys):
                done += 1
                nodes += total
                if tree:
                    writer.write(k.encode() + b"\n" + tree)
                    count += 1
                    terms += leaves
                print(
                    k,
                    int(bool(tree)),
                    total,
                    leaves,
                    depth,
                    round(score, 6),
                    round(s, 3),
                    file=log,
                    flush=True,
                )
                if done % 50 == 0 or done == len(keys):
                    print(done, count, nodes, terms, round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("keys", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--nodes", type=int, default=63)
    p.add_argument("--stride", type=int, default=1)
    p.add_argument("--width", type=int, default=1)
    p.add_argument("--depth", type=int, default=60)
    p.add_argument("--original", action="store_true")
    run(p.parse_args())
