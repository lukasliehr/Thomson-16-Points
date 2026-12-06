"""COPY of src/enum16run.py for the reduction attack (red/): only the table MEM_GB has entries for the degrees 106 to 108
(the sampled bound of red/tq.py, see red/enum16solve.py).

The enumeration of contact patterns along breadth-first chains with real solves (step 3 of Section 6 of STRATEGY.md).
Floating point throughout: the result is a table of numbers, not a proof, and no record here is a certificate.

    python enum16run.py --work DIR --rec DIR --threads T --maxlevel 12 [--sample L:FRACTION] [--stub]

States, patterns and the chain rule: enum16.py.  Level k = states with k labelled points.

What is decided.  A candidate state (an extension of a kept state by one point, or a kept state with its current point
closed) is kept unless its pattern (graph of the labelled points, set of closed points) is excluded.  A pattern is
excluded when the typed bound of degree D with two-point terms (tby.py) on its cell exceeds E* by more than 1e-4 after
correction for the residuals.  Every decision is one of
    solve   the bound was solved on the cell of the pattern itself;
    cover   a sub-pattern (enum16.py) has an excluded solve: then the cell is contained in an excluded cell;
    infer   the same graph with more closed points has a solve that is not excluded: then the cell contains that cell.
The last two are exact consequences of solves (the relaxation is monotone under refinement of the classes).

How solves are spent.  For a candidate with focus f (the new point, or the point that was closed) the sub-patterns on the
m points nearest to f ("chain") are decided first, m = deg(f) + 1, ..., n - gap: they are small, cheap and shared by many
candidates.  If none is excluded the pattern itself is solved.  If that solve excludes it, the remaining chain members
(n - gap + 1, ..., n - 1) are solved to find the smallest excluded one.  An excluded pattern with at most `mincap` points
is then minimized: labelled points are removed and closed points are opened one at a time as long as the bound stays
above E* + 1e-3 (the procedure of minpat16.py).  Excluded patterns are kept in a store; candidates that contain a stored
pattern need no solve.  Requests are served smallest first.

First point with the fewest neighbours (--root-mindeg).  The first point of the chain may be taken to be a point with the
least number of contact neighbours.  Its degree is known when it is closed; after that no point can be closed with fewer
neighbours.  Such closings are dropped without a solve ("wlog").

Thinned levels (--base B --thin "B:q,B+1:q,...").  Above the last complete level B the family can be followed on a random
part only.  Every state above level B gets one "canonical" predecessor: the least key among the predecessors that can be
reached from the complete level B (those that add a point, if there are any; otherwise those that close a point).  A state
of level B is live with probability q_B; a state above is live iff its canonical predecessor is live and, when that
predecessor has one point less, its own random number (a hash of its key) is below q of its level.  Only live candidates
are solved.  Every state of level L has the same chance q_B ... q_L of being live, so (number of live kept states) /
(q_B ... q_L) is an unbiased estimate of the number of kept states of level L.  (That a predecessor of a kept state is
kept is the monotonicity above; that it can be reached is tested by going back to level B.)

Two degrees (--D2 6).  A candidate pattern that the bound of degree D does not exclude is solved again with degree D2 on
its own cell, and that solve decides ("solve6"; "infer6": the same graph with more closed points is not excluded at
degree D2).  Sub-patterns of the chain and the trials of the minimization are solved with degree D only.  The family that
is kept is then the family of the bound of degree D2: a state is kept iff its own pattern is not excluded at degree D2,
because its predecessors have sub-patterns.  Patterns excluded at degree D2 are stored like the others.

Selective use of the second degree (--tau-lo -0.04 --tau-hi -0.02).  On samples the bound of degree 6 exceeds that of
degree 4 by 0.012 to 0.06 (STRATEGY.md, Section 8).  (i) A candidate whose own bound of degree D is below E* + tau_lo is
kept without a solve of degree D2 ("skip6"; keeping a state is always sound, and D2 would not exclude it).  (ii) A chain
member with at least --trig-from points whose bound of degree D lies above E* + tau_hi is solved with degree D2 at once
("chain6"): if that excludes it, the candidate is excluded by a small pattern and its own solves are saved.  Both are
choices of where solves are spent; the family that is kept contains the family of degree D2, and equals it when (i) never
keeps a state that D2 would exclude.  The gain of degree D2 over degree D grows with the number of points, so the limit
can be given by size: --tau-lo "8:-0.04,11:-0.05,13:none" means -0.04 for candidates with 8 to 10 labelled points, -0.05
with 11 and 12, and no candidate kept without its solve from 13 points on (and none below 8).

A sharper second degree on small patterns (--small2-D 8 --small2-n 7 [--small2-all]).  Patterns with at most small2-n
labelled points get the second degree small2-D in place of D2 (measured in 7.6 of STRATEGY.md: degree 8 excludes small
patterns that degree 6 keeps, at 3 to 5 minutes and 2 to 3.5 GB a solve with 6 or 7 points).  --tau-lo does not apply to
them.  With --small2-all every chain member of that size which the first degree keeps is solved with its second degree at
once, whatever its bound: an excluded small pattern is stored and covers all later candidates that contain it.

Forecast with other margins (--margins "7:-0.015,8:-0.0225,9:-0.026,10:-0.03").  A pattern with at least N labelled
points then counts as excluded when its corrected bound exceeds E* by more than the margin given for N (default: 1e-4 for
all sizes).  With negative margins a run of degree 4 imitates the family of the bound of degree 6, which exceeds the bound
of degree 4 by 0.02 to 0.04 on the cells that matter (calibrated on samples; margins must not increase with N, so that the
rule stays monotone under sub-patterns).  Such a run is a FORECAST of the sizes of the families: its "excluded" patterns
have no bound above E* at the degree that was solved.  The records of the solves keep the status of the margin 1e-4.

All points labelled (level 16).  With 16 labelled points there is no unlabelled point, so the cell of a pattern does
not depend on its set of closed points: every point is closed.  The candidates of that level are therefore decided by the
pattern (graph, all points closed), whatever their own closed set, and the steps that close a point need no solve there.
A state of level 16 with every point closed ("kept_all_closed" in the level file) is the end of a chain; its graph is a
member of the list F16 of the strategy.  (--npoints: a smaller number of points, for the tests of the machinery only.)

Memory (--mem-gb).  Solves are started only while the estimated memory of the running solves stays below the cap (table
MEM_GB: measured resident memory by degree and number of labelled points).

Threads (--big-threads T --big-gb G).  A solve whose estimated memory is at least G GB runs with T threads (the linear
algebra of the solver; measured: 1.55 times faster with 2 threads, 2.2 times with 4).  --threads is then the number of
cores that all running solves may use together.  Worth it only where memory, not cores, limits the number of solves.
By size of the solve: --big-threads "4.5:2,6.5:3" gives 2 threads to a solve of at least 4.5 GB and 3 threads to one of
at least 6.5 GB (--big-gb is not used then).

Files (in --rec):  solves.jsonl (one line per solve), states-L<k>.jsonl (kept states), cands-L<k>.jsonl (decisions of the
candidate patterns), level-L<k>.json (the table row), and in --work: run.log.  A run can be stopped and started again:
solves are read back from solves.jsonl and finished levels from their files.
"""
import argparse
import collections
import hashlib
import heapq
import json
import os
import signal
import sys
import time

import enum16 as e
import enum16solve as es

MINM = 1e-3            # margin of the bound for the patterns of the minimization
# resident memory of one solve in GB by degree and number of labelled points (measured, Clarabel with QDLDL; 13 to 15 points
# at degree 4 and 14, 15 at degree 6 interpolated)
MEM_GB = {4: {7: 0.25, 8: 0.3, 9: 0.4, 10: 0.6, 11: 0.8, 12: 1.2, 13: 1.7, 14: 2.2, 15: 2.9, 16: 2.9},
          6: {5: 0.3, 6: 0.4, 7: 0.6, 8: 0.9, 9: 1.4, 10: 2.3, 11: 3.3, 12: 5.1, 13: 6.9, 14: 8.9, 15: 10.9, 16: 12.8},
          8: {3: 0.5, 4: 1.4, 5: 2.3, 6: 2.3, 7: 3.5},
          # red/: degree 100 + K = the sampled bound of red/tq.py (rough values, to be measured)
          106: {3: 0.3, 4: 0.4, 5: 0.5, 6: 0.6, 7: 0.7, 8: 0.9, 9: 1.2, 10: 1.6, 11: 2.2, 12: 3.0, 13: 4.0, 14: 5.0, 15: 6.0, 16: 6.0},
          108: {3: 0.3, 4: 0.4, 5: 0.5, 6: 0.7, 7: 0.9, 8: 1.1, 9: 1.5, 10: 2.1, 11: 2.9, 12: 4.0, 13: 5.5, 14: 7.0, 15: 8.0, 16: 8.0},
          110: {3: 0.4, 4: 0.5, 5: 0.6, 6: 0.8, 7: 1.0, 8: 1.3, 9: 1.9, 10: 2.7, 11: 3.8, 12: 5.5, 13: 7.5, 14: 9.5, 15: 11.0, 16: 11.0},
          112: {3: 0.5, 4: 0.6, 5: 0.8, 6: 1.0, 7: 1.4, 8: 1.9, 9: 2.7, 10: 4.0, 11: 5.5, 12: 8.0, 13: 11.0, 14: 14.0, 15: 16.0, 16: 16.0}}


def mem_gb(D, n):
    t = MEM_GB.get(D, MEM_GB[6])
    if n in t:
        return t[n]
    return 0.2 if n < min(t) else t[max(t)]


def parse_steps(s, conv):
    """'V' -> [(0, V)];  'K:V,K:V,...' -> the pairs (K, V) sorted by K;  V = None for the word 'none'."""
    out = []
    for x in str(s).split(","):
        k, _, v = x.strip().rpartition(":")
        out.append((float(k) if k else 0.0, None if v.strip().lower() == "none" else conv(v)))
    return sorted(out, key=lambda t: t[0])


def step(steps, x, default=None):
    """The value of the last pair (K, V) with K <= x; `default` if there is none."""
    v = default
    for k, w in steps:
        if x >= k:
            v = w
    return v


def log(*a):
    print(time.strftime("%m-%d %H:%M:%S"), *a, flush=True)


# --------------------------------------------------------------------------------------------- store without numba
class PyStore:
    """The interface of enum16nb.Store with the reference sub-pattern test (slow; for tests without numpy)."""

    def __init__(self):
        self.keys, self.pats, self.dead, self.index = [], [], [], {}

    @property
    def n(self):
        return len(self.keys)

    def add(self, key):
        if key in self.index:
            return self.index[key]
        self.index[key] = len(self.keys)
        self.keys.append(key)
        self.pats.append(e.pat_of_key(key))
        self.dead.append(False)
        return self.index[key]

    def kill(self, key):
        b = self.index.get(key)
        if b is not None:
            self.dead[b] = True

    def cover(self, n, adj, closed, f=-1, mode=2, start=0):
        for b in range(start, len(self.keys)):
            if self.dead[b]:
                continue
            m, aM, cM = self.pats[b]
            if m > n:
                continue
            if f < 0:
                if e.embeds(m, aM, cM, n, adj, closed):
                    return b
            else:
                for r in range(m):
                    cr = (cM >> r) & 1
                    if (mode == 0 and cr) or (mode == 1 and not cr):
                        continue
                    if e.embeds(m, aM, cM, n, adj, closed, (r, f)):
                        return b
        return -1

    def ext_uncovered(self, st):
        out, nb = [], 0
        n = st[0]
        for S in e.ext_sets(st):
            st2 = e.extend_state(st, S)
            if self.cover(n + 1, st2[1], st2[2], n, 0) < 0:
                out.append(S)
            else:
                nb += 1
        return out, nb


def stub_excluded(n, adj, closed):
    """A monotone rule in place of the solver (tests of the machinery only)."""
    for v in range(n):
        d = e.popcount(adj[v])
        if d >= 6:
            return True
        if (closed >> v) & 1 and d <= 2:
            return True
        nb = list(e.bits(adj[v]))
        for i in range(len(nb)):                      # K4, and four pairwise non-adjacent neighbours
            for j in range(i + 1, len(nb)):
                for k in range(j + 1, len(nb)):
                    a, b, c = nb[i], nb[j], nb[k]
                    if (adj[a] >> b) & 1 and (adj[a] >> c) & 1 and (adj[b] >> c) & 1:
                        return True
                    for l in range(k + 1, len(nb)):
                        q = [a, b, c, nb[l]]
                        if all(not (adj[x] >> y) & 1 for x in q for y in q if x != y):
                            return True
    return False


def stub_excluded2(n, adj, closed):
    """A second monotone rule (the stub of the bound of degree D2): two closed neighbours with three neighbours each."""
    for v in range(n):
        if (closed >> v) & 1 and e.popcount(adj[v]) == 3:
            for w in e.bits(adj[v]):
                if (closed >> w) & 1 and e.popcount(adj[w]) == 3:
                    return True
    return False


def stub_solve(task):
    key, D, zonal, tol, tag = task[:5]
    n, adj, closed = e.pat_of_key(key)
    x1, x2 = stub_excluded(n, adj, closed), stub_excluded2(n, adj, closed)
    x = x1 or (D >= 6 and x2)
    v = 1.0 if x else (-0.01 if x2 else -0.05)          # degree 4 on a pattern that degree 6 excludes: just below E*
    return dict(key=key, D=D, zonal=zonal, tol=tol, tag=tag, n=n, theta=es.THETA, status="Solved@stub", it=0, b=v,
                safe=v, primal=0.0, build_s=0.0, solve_s=0.0, eqs=0, psd=0, rss_mb=0.0, loss_id=0.0,
                st="X" if x else "A", note="ok", wall_s=0.0, pid=0, date="")


class _Now:
    def __init__(self, v):
        self.v = v

    def ready(self):
        return True

    def get(self):
        return self.v


class InlinePool:
    def __init__(self, fn):
        self.fn = fn

    def apply_async(self, fn, args):
        return _Now(self.fn(*args))


# --------------------------------------------------------------------------------------------- jobs
class DJob:
    """Decision of the pattern of candidate states."""
    __slots__ = ("key", "n", "adj", "cl", "f", "mode", "kind", "bchk", "chain", "ci", "res", "states", "order", "posted")

    def __init__(self, key, n, adj, cl, f, mode, kind, bchk):
        self.key, self.n, self.adj, self.cl, self.f, self.mode, self.kind, self.bchk = key, n, adj, cl, f, mode, kind, bchk
        self.chain, self.ci, self.res, self.states, self.order, self.posted = None, 0, None, [], None, False

    def finish(self, run, res, how=None):
        if self.res is not None:
            return
        self.res = res
        how = how or run.cache[self.key][1]
        run.cnt[(self.kind, res, how)] += 1
        if res == "A":
            for k4, cst in self.states:
                run.todo.append((k4, cst))
        elif how == "solve" and not self.posted:
            self.posted = True
            PostJob(self).advance(run)

    def quick(self, run):
        """Decide without a solve if possible."""
        c = run.cache.get(self.key)
        if c is None:
            b = run.store.cover(self.n, self.adj, self.cl, -1 if self.n == e.N else self.f, self.mode, self.bchk)
            self.bchk = run.store.n
            if b >= 0:
                c = run.setc(self.key, "X", "cover", run.store.keys[b])
            elif run.infer_alive(self.key, self.n, self.adj, self.cl):
                c = run.cache[self.key]
        if c is None:
            return False
        if c[0] == "A" and run.needs2(self.n):
            if run.skip2(self.key):
                self.finish(run, "A", "skip6")
                return True
            return self.quick2(run)
        self.finish(run, c[0])
        return True

    def quick2(self, run):
        """The pattern is not excluded at the first degree: decide at the second degree without a solve if possible."""
        c6 = run.cache6.get(self.key)
        if c6 is None:
            b = run.store.cover(self.n, self.adj, self.cl, -1 if self.n == e.N else self.f, self.mode, self.bchk)
            self.bchk = run.store.n
            if b >= 0:
                run.setx(self.key, "cover", run.store.keys[b])
                self.finish(run, "X", "cover")
                return True
            if run.infer_alive6(self.key, self.n, self.adj, self.cl):
                c6 = run.cache6[self.key]
        if c6 is None:
            return False
        self.finish(run, c6[0], c6[1])
        return True

    def make_chain(self):
        if self.f >= 0:
            self.order = e.near_order(self.n, self.adj, self.cl, self.f)
            lo = max(e.popcount(self.adj[self.f]) + 1, 3)
        else:
            self.order = list(range(self.n))
            lo = 3
        self.chain = []
        for m in range(lo, self.n):
            self.chain.append((m, e.pkey(*e.sub(self.n, self.adj, self.cl, self.order[:m]))))

    def advance(self, run):
        if self.res is not None or self.quick(run):
            return
        if self.key in run.cache:                         # not excluded at the first degree: the second degree decides
            run.request(self.key, self, "full6", 2)
            return
        if self.chain is None:
            self.make_chain()
        top = self.n - run.gap(self.n)
        while self.ci < len(self.chain) and self.chain[self.ci][0] <= top:
            m, qk = self.chain[self.ci]
            c = run.cache.get(qk)
            if c is None:
                run.request(qk, self, "chain")
                return
            if c[0] == "X":
                run.maybe_min(qk, self, m)
                run.setc(self.key, "X", "cover", qk)
                self.finish(run, "X")
                return
            if run.trig2(qk, m):                          # close to E* at the first degree: the second degree on this sub-pattern
                run.request(qk, self, "chain6", 2)
                return
            self.ci += 1
        run.request(self.key, self, "full")

    def still(self, run, key):
        """Called before `key` is solved: does this job still need it?"""
        return self.res is None and not self.quick(run)


class PostJob:
    """After a pattern was excluded by its own solve: the smallest excluded member of the rest of its chain."""
    __slots__ = ("job", "ci")

    def __init__(self, job):
        self.job = job
        if job.chain is None:
            job.make_chain()
        self.ci = job.ci

    def advance(self, run):
        J = self.job
        if J.n > run.a.postcap:
            return
        while self.ci < len(J.chain):
            m, qk = J.chain[self.ci]
            c = run.cache.get(qk)
            if c is None:
                run.request(qk, self, "post")
                return
            if c[0] == "X":
                run.maybe_min(qk, J, m)
                run.store.kill(J.key)
                return
            self.ci += 1
        run.maybe_min(J.key, J, J.n)

    def still(self, run, key):
        return True


class MinJob:
    """Minimization of an excluded pattern (base labelling: the points in the order of nearness to the focus, which is 0)."""

    def __init__(self, run, n, adj, cl):
        self.n0, self.adj0, self.cl0 = n, adj, cl
        self.keep = list(range(n))
        self.uncl = 0
        self.ess_v, self.ess_c = set(), set()
        self.trials = None
        self.key = e.pkey(n, adj, cl)
        self.first = self.key

    def pattern(self, keep, uncl):
        return e.sub(self.n0, self.adj0, self.cl0 & ~uncl, keep)

    def start(self, run):
        n, adj, cl = self.pattern(self.keep, self.uncl)
        moves = [("v", x) for x in reversed(self.keep) if x != 0 and x not in self.ess_v]
        moves += [("c", self.keep[i]) for i in range(n) if (cl >> i) & 1 and self.keep[i] not in self.ess_c]
        self.trials = []
        for kind, x in moves:
            if kind == "v":
                t = self.pattern([y for y in self.keep if y != x], self.uncl)
            else:
                t = self.pattern(self.keep, self.uncl | (1 << x))
            if t[0] < 3:
                continue
            tk = e.pkey(*t)
            self.trials.append((kind, x, tk))
            if tk not in run.cache:
                b = run.store.cover(*t)
                if b >= 0:
                    run.setc(tk, "X", "cover", run.store.keys[b])
                elif not run.infer_alive(tk, *t):
                    run.request(tk, self, "trial")
        self.advance(run)

    def advance(self, run):
        if self.trials is None:
            return
        if any(tk not in run.cache for _, _, tk in self.trials):
            return
        chosen = None
        for kind, x, tk in self.trials:
            c = run.cache[tk]
            good = c[0] == "X" and (c[1] == "cover" or (c[1] == "solve" and run.strong(run.sol[tk])))
            if good:
                if chosen is None:
                    chosen = (kind, x, tk, c[1])
            elif kind == "v":
                self.ess_v.add(x)
            else:
                self.ess_c.add(x)
        self.trials = None
        if chosen is None:
            run.minimal[self.key] = self.first
            run.cnt[("min", "done", str(len(self.keep)))] += 1
            return
        kind, x, tk, how = chosen
        run.store.kill(self.key)
        if kind == "v":
            self.keep = [y for y in self.keep if y != x]
        else:
            self.uncl |= 1 << x
        self.key = tk
        if how == "cover":                                  # a stored pattern is already below: nothing more to find here
            run.cnt[("min", "merged", "")] += 1
            return
        self.start(run)

    def still(self, run, key):
        return True


# --------------------------------------------------------------------------------------------- the run
class Run:
    def __init__(self, a):
        self.a = a
        self.cache = {}                                    # pattern key -> (st, how, by)
        self.sol = {}                                      # pattern key -> record of its own solve
        self.alive_g = {}                                  # graph key -> alive solved patterns
        self.two = a.D2 > 0                                # a second degree decides
        self.cache6 = {}                                   # pattern key -> (st, how, by) at the second degree
        self.sol6 = {}                                     # pattern key -> record of its solve at the second degree
        self.alive6_g = {}                                 # graph key -> patterns with a solve of the second degree that is not excluded
        self.mem_run = 0.0                                 # estimated memory of the running solves (GB)
        self.mem_of = {}
        self.cores_run = 0                                 # threads of the running solves
        self.cores_of = {}
        self.minimal = {}
        self.minstarted = set()
        self.cnt = collections.Counter()
        self.scnt = collections.Counter()
        self.heap, self.seq, self.queued, self.running = [], 0, {}, {}
        self.waiters = collections.defaultdict(list)
        self.ready = collections.deque()
        self.todo = collections.deque()
        self.level = 0
        self.t_solve = collections.Counter()
        self.t2 = collections.Counter()
        self.rss = collections.Counter()
        self.lastlog = time.time()
        self.nsolve_session = 0
        self.cpu_total = 0.0
        self.stopping = None
        self.vmemo = {}
        self.exact = None
        self.grp = {}
        self.thin_k = False
        os.makedirs(a.rec, exist_ok=True)
        os.makedirs(a.work, exist_ok=True)
        if a.stub:
            self.store = PyStore()
            self.pool = InlinePool(stub_solve)
            self.embeds = e.embeds
        else:
            os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(os.path.abspath(a.work), "numba"))
            import enum16nb as nb
            self.store = nb.Store()
            self.embeds = nb.embeds_pair
            import multiprocessing as mp
            self.pool = mp.get_context("spawn").Pool(a.threads, initializer=es.init_worker, maxtasksperchild=a.tasks_per_child)
        self.fsol = None
        self.load_solves()
        self.fsol = open(a.solves, "a")

    # ---- decisions
    def setc(self, key, st, how, by=None):
        c = self.cache.get(key)
        if c is None:
            c = self.cache[key] = (st, how, by)
        return c

    def setx(self, key, how, by=None):
        """Excluded after all (a stored pattern or the second degree), whatever the first degree said."""
        c = self.cache[key] = ("X", how, by)
        return c

    def deg(self, n):
        return self.a.small_D if n <= self.a.small_n else self.a.D

    def mgn(self, n):
        """Margin of the decision for a pattern with n labelled points (see --margins)."""
        m = es.MARGIN
        for k, v in self.a.margins:
            if n >= k:
                m = v
        return m

    def strong(self, r):
        """Excluded with room to spare (the patterns of the minimization)."""
        return r["note"] == "inf" or r["safe"] > self.mgn(r["n"]) + MINM - es.MARGIN

    def deg2(self, n):
        """The second degree for a pattern with n labelled points (--small2-D for the small ones)."""
        return self.a.small2_D if (self.a.small2_D and n <= self.a.small2_n) else self.a.D2

    def small2(self, n):
        return bool(self.a.small2_D) and n <= self.a.small2_n

    def needs2(self, n):
        return self.two and n >= self.a.two_from and self.deg(n) != self.deg2(n)

    def skip2(self, key):
        """The bound of the first degree is so far below E* that the second degree is not tried (--tau-lo)."""
        n = int(key.split(".")[0])
        t = step(self.a.tau_lo, n)                          # the limit for this number of labelled points
        if t is None or self.small2(n):
            return False
        c = self.cache.get(key)
        if c is None or c[0] != "A":
            return False
        r = self.sol.get(key) if c[1] == "solve" else self.sol.get(c[2]) if c[1] == "infer" else None
        return r is not None and r["safe"] < t              # infer: the bound of the larger cell is not above that of the cell inside

    def trig2(self, key, m):
        """A chain member that is not excluded at the first degree but close to E*: try the second degree on it (--tau-hi)."""
        if not self.needs2(m) or key in self.cache6:
            return False
        c = self.cache[key]
        if c[1] != "solve":
            return False
        if self.a.small2_all and self.small2(m):          # a small pattern: always its second degree
            return True
        if self.a.tau_hi is None or m < self.a.trig_from:
            return False
        return self.sol[key]["safe"] > self.a.tau_hi

    def infer_alive6(self, key, n, adj, cl):
        lst = self.alive6_g.get(e.gkey(n, adj))
        if not lst:
            return False
        nc = e.popcount(cl)
        for kA, nA, adjA, clA in lst:
            if e.popcount(clA) >= nc and self.embeds(n, adj, cl, nA, adjA, clA):
                self.cache6[key] = ("A", "infer6", kA)
                return True
        return False

    def gap(self, n):
        return self.a.gap_big if n >= self.a.gap_from else self.a.gap

    def infer_alive(self, key, n, adj, cl):
        lst = self.alive_g.get(e.gkey(n, adj))
        if not lst:
            return False
        nc = e.popcount(cl)
        for kA, nA, adjA, clA in lst:
            if e.popcount(clA) >= nc and self.embeds(n, adj, cl, nA, adjA, clA):
                self.setc(key, "A", "infer", kA)
                return True
        return False

    def maybe_min(self, key, job, m):
        """Start the minimization of the excluded chain member with m points of `job` (once per pattern)."""
        if key in self.minstarted or m > self.a.mincap or self.level > self.a.minlevel:
            return
        c = self.cache.get(key)
        if c is None or c[1] != "solve":
            return
        r = self.sol[key]
        if not self.strong(r):
            return
        self.minstarted.add(key)
        if job.order is None:
            job.make_chain()
        n, adj, cl = e.sub(job.n, job.adj, job.cl, job.order[:m])
        mj = MinJob(self, n, adj, cl)
        assert mj.key == key, (mj.key, key)
        self.cnt[("min", "start", str(m))] += 1
        mj.start(self)

    # ---- solves
    def load_solves(self):
        k = k6 = 0
        for p in [self.a.solves] + [x for x in self.a.solves_read.split(",") if x]:
            if not os.path.exists(p):
                continue
            for line in open(p):
                try:
                    r = json.loads(line)
                except Exception:                              # noqa
                    continue
                if r.get("zonal") != self.a.zonal or r.get("theta", "2/5") != self.a.theta or "key" not in r:
                    continue
                n, D = r.get("n", 99), r.get("D")
                if D == self.deg(n) and not r.get("tag", "").startswith("deg"):
                    self.absorb(r)
                    k += 1
                elif self.needs2(n) and D == self.deg2(n):
                    self.absorb(r)
                    k6 += 1
        log(f"read {k} solves" + (f" and {k6} of the second degree" if self.two else "") + f": {self.store.n} stored excluded patterns")

    def absorb(self, r):
        key = r["key"]
        self.cpu_total += r["solve_s"] + r["build_s"]
        n, adj, cl = e.pat_of_key(key)
        if self.a.margins and not r["status"].endswith("stub"):
            r = dict(r)
            r["st"], r["note"] = es.classify(r["status"], r["safe"], r.get("primal"), self.mgn(n))
        if self.needs2(n) and r["D"] == self.deg2(n):        # a solve of the second degree
            self.sol6[key] = r
            self.cache6[key] = (r["st"], "solve6", None)
            if r["st"] == "X":
                self.setx(key, "solve6")
                if self.store.cover(n, adj, cl) < 0:
                    self.store.add(key)
            else:
                self.alive6_g.setdefault(e.gkey(n, adj), []).append((key, n, adj, cl))
            return r
        self.sol[key] = r
        c6 = self.cache6.get(key)
        if not (c6 and c6[0] == "X"):
            self.cache[key] = (r["st"], "solve", None)
        if r["st"] == "X":
            if self.store.cover(n, adj, cl) < 0:
                self.store.add(key)
        else:
            self.alive_g.setdefault(e.gkey(n, adj), []).append((key, n, adj, cl))
        return r

    def request(self, key, job, tag, stage=1):
        """Queue a solve of the pattern `key`: stage 1 at the degree of its size, stage 2 at the second degree."""
        qk = key if stage == 1 else key + "@2"
        self.waiters[qk].append(job)
        if qk not in self.queued and qk not in self.running:
            n, cols, _ = key.split(".")
            self.seq += 1
            heapq.heappush(self.heap, (int(n) + (self.a.rank2 if stage == 2 else 0), -cols.count("1"), self.seq, qk))
            self.queued[qk] = tag

    def wake(self, key):
        for J in self.waiters.pop(key, []):
            self.ready.append(J)

    def drain(self):
        """Advance everything that can advance without a solve."""
        while self.ready or self.todo:
            while self.ready:
                self.ready.popleft().advance(self)
            while self.todo:
                self.keep(*self.todo.popleft())

    def pump(self):
        """Serve all requests (smallest first) until nothing is queued or running."""
        self.drain()
        while self.heap or self.running:
            self.check_stop()
            if self.stopping and not self.running:
                self.fsol.close()
                log(f"stopped ({self.stopping}) with {len(self.heap)} requests queued at level {self.level}; start again to continue")
                if not self.a.stub:
                    self.pool.terminate()
                sys.exit(3)
            while len(self.running) < self.a.threads and self.heap and not self.stopping:
                ent = heapq.heappop(self.heap)
                qk = ent[3]
                tag = self.queued.pop(qk, None)
                if tag is None or qk in self.running:       # a second entry of a key that was served already
                    continue
                two = qk.endswith("@2")
                key = qk[:-2] if two else qk
                pn, padj, pcl = e.pat_of_key(key)
                if two:
                    decided = key in self.cache6 or self.cache[key][0] == "X"
                else:
                    decided = key in self.cache
                if not decided:
                    ws = [J for J in list(self.waiters.get(qk, [])) if J.still(self, qk)]
                    self.drain()
                    ws = [J for J in self.waiters.get(qk, []) if J in ws or J.still(self, qk)]
                    decided = (key in self.cache6 or self.cache[key][0] == "X") if two else key in self.cache
                if not decided:
                    if not ws:
                        self.waiters.pop(qk, None)
                        self.scnt[("skipped", pn)] += 1
                        continue
                    self.waiters[qk] = ws
                    b = self.store.cover(pn, padj, pcl)
                    if b >= 0:
                        if two:
                            self.setx(key, "cover", self.store.keys[b])
                        else:
                            self.setc(key, "X", "cover", self.store.keys[b])
                    elif not (self.infer_alive6(key, pn, padj, pcl) if two else self.infer_alive(key, pn, padj, pcl)):
                        D = self.deg2(pn) if two else self.deg(pn)
                        need = mem_gb(D, pn)
                        nt = step(self.a.big_threads, need, 1)
                        if self.running and ((self.a.mem_gb and self.mem_run + need > self.a.mem_gb) or self.cores_run + nt > self.a.threads):
                            heapq.heappush(self.heap, ent)      # no room now: wait for a running solve to end
                            self.queued[qk] = tag
                            break
                        self.mem_run += need
                        self.mem_of[qk] = need
                        self.cores_run += nt
                        self.cores_of[qk] = nt
                        self.running[qk] = self.pool.apply_async(es.solve if not self.a.stub else stub_solve,
                                                                 ((key, D, self.a.zonal, self.a.tol, f"L{self.level}:{tag}", nt),))
                        continue
                self.wake(qk)
                self.drain()
            done = [k for k, r in self.running.items() if r.ready()]
            if not done:
                time.sleep(0.02)
                if time.time() - self.lastlog > self.a.log_every:
                    self.progress()
                continue
            for k in done:
                r = self.running.pop(k).get()
                self.mem_run -= self.mem_of.pop(k, 0.0)
                self.cores_run -= self.cores_of.pop(k, 1)
                self.fsol.write(json.dumps(r) + "\n")
                self.fsol.flush()
                r = self.absorb(r)
                self.nsolve_session += 1
                tag = r["tag"].split(":")[1]
                self.scnt[(tag, r["n"], r["st"])] += 1
                self.t_solve[r["n"]] += r["solve_s"] + r["build_s"]
                self.rss[r["n"]] = max(self.rss[r["n"]], r["rss_mb"])
                if k.endswith("@2"):
                    self.t2[r["n"]] += r["solve_s"] + r["build_s"]
                if r["note"] in ("err",):
                    log("ERROR in solve", k, r["status"])
                self.wake(k)
            self.drain()

    def check_stop(self):
        if self.stopping:
            return
        if self.cpu_total / 3600.0 > self.a.cpu_cap:
            self.stopping = f"CPU cap of {self.a.cpu_cap} h reached"
        elif os.path.exists(os.path.join(self.a.work, "STOP")):
            self.stopping = "file STOP"
        if self.stopping:
            log(f"stopping: {self.stopping}; waiting for {len(self.running)} running solves")

    def progress(self):
        self.lastlog = time.time()
        q = collections.Counter(("D2:" if k.endswith("@2") else "") + k.split(".")[0] for _, _, _, k in self.heap)
        log(f"  level {self.level}: kept {len(self.kept)}  running {len(self.running)} ({self.mem_run:.0f} GB)  queued {dict(sorted(q.items()))}  "
            f"solves this session {self.nsolve_session}  stored {self.store.n}  "
            f"cpu-h this level {sum(self.t_solve.values()) / 3600:.2f}, in all {self.cpu_total / 3600:.2f}")

    def may_close(self, st):
        """With --root-mindeg: the current point may not be closed with fewer neighbours than the (closed) first point."""
        if not self.a.root_mindeg:
            return True
        n, adj, cl, v, root = st
        return v == root or not (cl >> root) & 1 or e.popcount(adj[v]) >= e.popcount(adj[root])

    def preds(self, st):
        out = e.predecessors(st)
        if self.a.root_mindeg:
            out = [x for x in out if x[0] == "e" or self.may_close(x[2])]
        return out

    # ---- thinning
    def unif(self, key, salt=""):
        h = int.from_bytes(hashlib.blake2b((self.a.salt + salt + key).encode(), digest_size=8).digest(), "big")
        return h / 2.0 ** 64

    def valid(self, key, st):
        """Can the (formal) state be reached from the complete level `base`?"""
        v = self.vmemo.get(key)
        if v is None:
            if st[0] <= self.a.base:
                v = st[0] == self.a.base and key in self.exact
            else:
                v = any(self.valid(kp, cp) for _, kp, cp in self.preds(st))
            self.vmemo[key] = v
        return v

    def canon_pred(self, st):
        """(kind, key) of the canonical predecessor of a state above the base level."""
        be = bc = None
        for kind, kp, cp in self.preds(st):
            if not self.valid(kp, cp):
                continue
            if kind == "e":
                be = kp if be is None or kp < be else be
            else:
                bc = kp if bc is None or kp < bc else bc
        if be is not None:
            return "e", be
        return ("c", bc) if bc is not None else (None, None)

    # ---- states
    def keep(self, k4, cst):
        """A candidate state whose pattern is not excluded: keep it, and make the candidate with its current point closed."""
        if k4 in self.kept:
            return
        self.kept[k4] = cst
        n, adj, cl, v, root = cst
        if v < 0:
            return
        if not self.may_close(cst):
            self.cnt[("close", "X", "wlog")] += 1
            return
        st2 = e.close_state((n, adj, cl, v, root))
        k4c, cst2, order = e.canon_state(st2, True)
        if k4c in self.kept or k4c in self.cstates:
            return
        if self.thin_k:
            kind, pk = self.canon_pred(cst2)
            if kind != "c" or pk != k4:
                self.cnt[("thin", "close-not-canonical", "")] += 1
                return
            self.grp[k4c] = self.grp.get(k4, 0)
        self.cstates[k4c] = cst2
        f = order.index(v)
        self.add_candidate(k4c, cst2, f, 1, "close", 0)

    def add_candidate(self, k4, cst, f, mode, kind, bchk):
        n, adj, cl, v, root = cst
        if n == e.N:                                       # every point is labelled: the cell is that of the graph (see the head)
            cl, mode, bchk = (1 << n) - 1, 2, 0
        k2 = e.pkey(n, adj, cl)
        J = self.pjobs.get(k2)
        if J is None:
            J = self.pjobs[k2] = DJob(k2, n, adj, cl, f, mode, kind, bchk)
            J.states.append((k4, cst))
            self.ready.append(J)
        elif J.res is None:
            J.states.append((k4, cst))
        elif J.res == "A":
            self.todo.append((k4, cst))

    def sampled(self, k2, frac):
        h = int.from_bytes(hashlib.blake2b(k2.encode(), digest_size=8).digest(), "big")
        return h / 2.0 ** 64 < frac

    def run_level(self, k, prev):
        """Decide the states with k labelled points; prev = kept states with k - 1 labelled points (None for k = 1)."""
        t0 = time.time()
        self.level = k
        self.kept, self.cstates, self.pjobs = {}, {}, {}
        self.cnt, self.scnt, self.t_solve, self.rss = collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter()
        self.t2 = collections.Counter()
        b0 = self.store.n
        row = dict(level=k, parents=0, table=0, table_cover=0)
        frac = self.a.sample.get(k, 1.0)
        cand = {}
        if prev is None:
            k4, cst, order = e.canon_state(e.START, True)
            cand[k4] = (cst, 0)
        else:
            row["parents"] = len(prev)
            for st in prev.values():
                Sl, nc = self.store.ext_uncovered(st)
                row["table"] += len(Sl) + nc
                row["table_cover"] += nc
                n = st[0]
                for S in Sl:
                    k4, cst, order = e.canon_state(e.extend_state(st, S), True)
                    if k4 not in cand:
                        cand[k4] = (cst, order.index(n))
        row["cand_states"] = len(cand)
        bnow = self.store.n
        self.thin_k = bool(self.a.thin) and k > self.a.base
        if self.thin_k:
            q = self.a.thin.get(k, 1.0)
            row["thin_q"] = q
            row["thin_prob"] = 1.0
            for j in range(self.a.base, k + 1):
                row["thin_prob"] *= self.a.thin.get(j, 1.0)
            nlive = 0
            for k4, (cst, f) in cand.items():
                kind, pk = self.canon_pred(cst)
                if kind != "e" or pk not in prev or self.unif(k4) >= q:
                    continue
                self.grp[k4] = self.grp.get(pk, 0)
                nlive += 1
                self.add_candidate(k4, cst, f, 0, "ext", bnow)
            row["cand_live"] = nlive
        else:
            for k4, (cst, f) in cand.items():
                if frac < 1.0 and not self.sampled(e.pkey(cst[0], cst[1], cst[2]), frac):
                    continue
                self.add_candidate(k4, cst, f, 0, "ext", bnow)
        row["cand_patterns"] = len(self.pjobs)
        row["sample_fraction"] = frac
        log(f"level {k}: {row['parents']} parents, {row['table']} extensions, {row['table_cover']} contain a stored pattern, "
            f"{len(cand)} candidate states, {len(self.pjobs)} candidate patterns" + (f" (sample {frac})" if frac < 1 else ""))
        del cand
        if self.a.dry:
            self.drain()
            q = collections.Counter(k.split(".")[0] for _, _, _, k in self.heap)
            dec = collections.Counter((J.res, self.cache[J.key][1]) for J in self.pjobs.values() if J.res)
            log(f"dry run of level {k}: decided without a solve {dict(dec)}; first requests by size {dict(sorted(q.items()))}")
            sys.exit(0)
        self.pump()
        # consistency: kept states that contain a pattern stored later
        late = [k4 for k4, st in self.kept.items() if self.store.cover(st[0], st[1], st[2] if st[0] < e.N else (1 << st[0]) - 1) >= 0]
        for k4 in late:
            del self.kept[k4]
        # the table row
        keys = {k4: e.skey(st) for k4, st in self.kept.items()}
        row.update(late_cover=len(late), kept_states=len(self.kept), kept_gcv=len({x[1] for x in keys.values()}),
                   kept_patterns=len({x[2] for x in keys.values()}), kept_graphs=len({x[3] for x in keys.values()}),
                   kept_all_closed=sum(1 for st in self.kept.values() if st[3] < 0),
                   close_states=len(self.cstates), patterns=len(self.pjobs),
                   decisions={f"{a}|{b}|{c}": v for (a, b, c), v in sorted(self.cnt.items())},
                   solves={f"{a}|{b}|{c}": v for (a, b, c), v in sorted((x for x in self.scnt.items() if len(x[0]) == 3), key=str)},
                   skipped={str(x[1]): v for x, v in self.scnt.items() if x[0] == "skipped"},
                   solve_cpu_s={str(n): round(v, 1) for n, v in sorted(self.t_solve.items())},
                   rss_mb={str(n): v for n, v in sorted(self.rss.items())},
                   stored_new=self.store.n - b0, stored=self.store.n,
                   stored_live=self.store.n - int(sum(self.store.Bdead[:self.store.n])) if not self.a.stub else sum(1 for d in self.store.dead if not d),
                   wall_s=round(time.time() - t0, 1), open_hist=dict(collections.Counter(st[0] - e.popcount(st[2]) for st in self.kept.values())))
        nsol = sum(v for x, v in self.scnt.items() if len(x) == 3)
        row["n_solves"] = nsol
        if self.thin_k:
            row["live_by_group"] = dict(sorted(collections.Counter(self.grp.get(k4, 0) for k4 in self.kept).items()))
            row["estimate_states"] = round(len(self.kept) / row["thin_prob"], 1)
        row["cpu_h"] = round(sum(self.t_solve.values()) / 3600, 3)
        if self.a.margins:
            row["margins"] = self.a.margins
        if self.two:
            row["D2"] = self.a.D2
            if self.a.small2_D:
                row["small2"] = [self.a.small2_D, self.a.small2_n, self.a.small2_all]
            row["n_solves_D2"] = sum(v for x, v in self.scnt.items() if len(x) == 3 and x[0] == "full6")
            row["cpu_h_D2"] = round(sum(self.t2.values()) / 3600, 3)
            row["solve_cpu_s_D2"] = {str(n): round(v, 1) for n, v in sorted(self.t2.items())}
        with open(os.path.join(self.a.rec, f"states-L{k:02d}.jsonl"), "w") as f:
            for k4, st in self.kept.items():
                f.write(json.dumps(dict(k4=k4, k3=keys[k4][1], k2=keys[k4][2], k1=keys[k4][3], g=self.grp.get(k4, 0))) + "\n")
        with open(os.path.join(self.a.rec, f"cands-L{k:02d}.jsonl"), "w") as f:
            for k2, J in self.pjobs.items():
                c = self.cache.get(k2)
                f.write(json.dumps(dict(k2=k2, kind=J.kind, st=c[0] if c else None, how=c[1] if c else None, by=c[2] if c else None,
                                        nstates=len(J.states))) + "\n")
        json.dump(row, open(os.path.join(self.a.rec, f"level-L{k:02d}.json"), "w"), indent=1)
        log(f"level {k} done: kept {row['kept_states']} states / {row['kept_gcv']} (graph, closed, current) / {row['kept_patterns']} patterns / "
            f"{row['kept_graphs']} graphs; {nsol} solves, {row['cpu_h']} CPU-h" + (f" (degree {self.a.D2}: {row['n_solves_D2']} solves, {row['cpu_h_D2']} CPU-h)" if self.two else "")
            + f", wall {row['wall_s']} s; stored patterns {row['stored_live']}"
            + (f"; {len(late)} kept states dropped (contain a pattern stored later)" if late else ""))
        return self.kept

    def load_level(self, k, rec=None):
        rec = rec or self.a.rec
        p = os.path.join(rec, f"states-L{k:02d}.jsonl")
        if not os.path.exists(p) or not os.path.exists(os.path.join(rec, f"level-L{k:02d}.json")):
            return None
        out = {}
        for line in open(p):
            jr = json.loads(line)
            k4 = jr["k4"]
            if jr.get("g"):
                self.grp[k4] = jr["g"]
            n, adj, cols = e.from_key(k4)
            cl = sum(1 << i for i, c in enumerate(cols) if c & 1)
            v = next((i for i, c in enumerate(cols) if c & 2), -1)
            root = next(i for i, c in enumerate(cols) if c & 4)
            out[k4] = (n, tuple(adj), cl, v, root)
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="../enum")
    ap.add_argument("--rec", default="../rec/enum16")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--maxlevel", type=int, default=12)
    ap.add_argument("--D", type=int, default=4)
    ap.add_argument("--zonal", type=int, default=12)
    ap.add_argument("--theta", default="2/5", help="contact threshold (a fraction)")
    ap.add_argument("--D2", type=int, default=0, help="second degree: decides the candidate patterns that degree D does not exclude (0: none)")
    ap.add_argument("--two-from", type=int, default=1, help="patterns with at least this many points get the second degree")
    ap.add_argument("--rank2", type=int, default=3, help="a solve of the second degree is queued like one of the first degree with this many more points")
    ap.add_argument("--tau-lo", default=None, help="no solve of the second degree for a candidate whose bound of the first degree is below E* + tau_lo; "
                    "one value, or N:VALUE,... by number of labelled points (VALUE none: every candidate is solved)")
    ap.add_argument("--tau-hi", type=float, default=None, help="chain members whose bound of the first degree is above E* + tau_hi are solved with the second degree")
    ap.add_argument("--trig-from", type=int, default=7, help="smallest chain member for --tau-hi")
    ap.add_argument("--small2-D", type=int, default=0, help="second degree for the patterns with at most --small2-n points (0: --D2 for all sizes)")
    ap.add_argument("--small2-n", type=int, default=0)
    ap.add_argument("--small2-all", action="store_true", help="a chain member with at most --small2-n points that the first degree keeps is always solved with its second degree")
    ap.add_argument("--mem-gb", type=float, default=0.0, help="cap for the estimated memory of the running solves (0: none)")
    ap.add_argument("--big-threads", default="1", help="threads of a solve whose estimated memory is at least --big-gb; or GB:THREADS,... by estimated memory")
    ap.add_argument("--big-gb", type=float, default=6.0)
    ap.add_argument("--margins", default="", help="N:MARGIN,...: forecast with other margins for patterns with at least N points (see the head of the file)")
    ap.add_argument("--solves-read", default="", help="further files of solves that are read and not written (comma separated)")
    ap.add_argument("--small-D", type=int, default=4, help="degree for the patterns with at most --small-n points")
    ap.add_argument("--small-n", type=int, default=0)
    ap.add_argument("--tol", type=float, default=1e-8)
    ap.add_argument("--gap", type=int, default=2, help="chain members up to n - gap are solved before the pattern itself")
    ap.add_argument("--gap-big", type=int, default=3)
    ap.add_argument("--gap-from", type=int, default=10, help="patterns with at least this many points use --gap-big")
    ap.add_argument("--mincap", type=int, default=10, help="largest excluded pattern that is minimized")
    ap.add_argument("--minlevel", type=int, default=99, help="no minimization above this level")
    ap.add_argument("--postcap", type=int, default=11, help="largest excluded pattern whose chain is completed")
    ap.add_argument("--sample", default="", help="LEVEL:FRACTION[,LEVEL:FRACTION]: decide a random part of the candidate patterns of a level")
    ap.add_argument("--tasks-per-child", type=int, default=20)
    ap.add_argument("--log-every", type=float, default=120.0)
    ap.add_argument("--redo-from", type=int, default=99, help="recompute the levels from this one on even if their files exist")
    ap.add_argument("--root-mindeg", action="store_true", help="the first point has the fewest contact neighbours (see the head of the file)")
    ap.add_argument("--base", type=int, default=0, help="last complete level (for --thin)")
    ap.add_argument("--thin", default="", help="LEVEL:q,...: follow a random part of the family above --base (see the head of the file)")
    ap.add_argument("--salt", default="", help="changes the random numbers of --thin")
    ap.add_argument("--base-rec", default=None, help="directory with the files of the complete levels (default: --rec)")
    ap.add_argument("--solves", default=None, help="file of the solves (default: solves.jsonl in --rec)")
    ap.add_argument("--cpu-cap", type=float, default=1e9, help="stop when the solves of all sessions together have used this many CPU-hours")
    ap.add_argument("--dry", action="store_true", help="make the candidates of the first unfinished level, print the first requests, stop")
    ap.add_argument("--stub", action="store_true", help="a combinatorial rule instead of the solver (test of the machinery)")
    ap.add_argument("--npoints", type=int, default=e.N, help="number of points (other than 16: only with --stub, for tests)")
    a = ap.parse_args()
    a.sample = {int(x.split(":")[0]): float(x.split(":")[1]) for x in a.sample.split(",") if x}
    a.thin = {int(x.split(":")[0]): float(x.split(":")[1]) for x in a.thin.split(",") if x}
    a.margins = sorted((int(x.split(":")[0]), float(x.split(":")[1])) for x in a.margins.split(",") if x)
    assert all(a.margins[i][1] >= a.margins[i + 1][1] for i in range(len(a.margins) - 1)), "margins must not increase with the number of points"
    a.base_rec = a.base_rec or a.rec
    a.solves = a.solves or os.path.join(a.rec, "solves.jsonl")
    assert a.npoints == e.N or a.stub, "--npoints other than 16: only with --stub"
    e.N = a.npoints
    a.maxlevel = min(a.maxlevel, e.N)
    os.environ["ENUM16_THETA"] = a.theta
    es.THETA = a.theta
    a.tau_lo = parse_steps(a.tau_lo, float) if a.tau_lo not in (None, "") else []
    a.big_threads = parse_steps(a.big_threads, int) if ":" in a.big_threads else [(a.big_gb, int(a.big_threads))]
    assert all(v is not None and v >= 1 for _, v in a.big_threads), "--big-threads: a number of threads for every step"
    nt_max = max(v for _, v in a.big_threads)
    if nt_max > 1:                                     # the workers inherit the size of the thread pool; one solve uses what its task says
        os.environ["RAYON_NUM_THREADS"] = str(nt_max)
    try:
        os.nice(19)
    except Exception:                                                   # noqa
        pass
    log("enum16run", vars(a))
    run = Run(a)

    def on_term(sig, frm):
        log("SIGTERM: terminating the workers")
        if not a.stub:
            run.pool.terminate()
        os._exit(4)
    signal.signal(signal.SIGTERM, on_term)
    prev = None
    for k in range(1, a.maxlevel + 1):
        if a.thin and k <= a.base:
            if k < a.base:
                continue
            st = run.load_level(k, a.base_rec)
            run.exact = set(st)
            qb = a.thin.get(k, 1.0)
            prev = {k4: s_ for k4, s_ in st.items() if run.unif(k4) < qb}
            for k4 in prev:
                run.grp[k4] = 1 + int(4 * run.unif(k4, "group"))
            log(f"level {k}: {len(st)} kept states of the complete run, {len(prev)} live (q = {qb})")
            continue
        st = run.load_level(k) if k < a.redo_from else None
        if st is not None:
            log(f"level {k}: {len(st)} kept states read from file")
            prev = st
            continue
        prev = run.run_level(k, prev)
        if not prev:
            log("no state is left")
            break
    log("finished")
    run.fsol.close()
    if not a.stub:
        run.pool.close()
        run.pool.join()


if __name__ == "__main__":
    main()
