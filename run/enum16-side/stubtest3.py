"""Test of the machinery of enum16run.py with monotone combinatorial rules in place of the solver, for a configuration of
NPTS points (so that the last level, where every point is labelled, is reached): the kept states of every level must
equal those of a direct breadth-first search that applies the rules to every state; at the last level the rules are
applied to the pattern with every point closed.

    python stubtest3.py SRC OUT NPTS [arguments of enum16run.py]
"""
import sys, json, os, subprocess, shutil
src = sys.argv[1]; out = sys.argv[2]; NP = int(sys.argv[3]); extra = sys.argv[4:]
sys.path.insert(0, src)
import enum16 as e
import enum16run as r
two = "--D2" in extra


def excl(n, adj, cl):
    if n == NP:
        cl = (1 << n) - 1
    return r.stub_excluded(n, adj, cl) or (two and r.stub_excluded2(n, adj, cl))


shutil.rmtree(out, ignore_errors=True)
subprocess.run([sys.executable, "-B", os.path.join(src, "enum16run.py"), "--stub", "--work", out, "--rec", out, "--maxlevel", "99", "--npoints", str(NP)] + extra,
               check=True, stdout=open(out + ".log", "w"))
k4, cst = e.canon_state(e.START)
front = {k4: cst} if not excl(cst[0], cst[1], cst[2]) else {}
for k in range(1, NP + 1):
    kept = dict(front)
    todo = list(front.values())
    while todo:
        st = todo.pop()
        if st[3] < 0:
            continue
        if "--root-mindeg" in extra:
            n_, adj_, cl_, v_, root_ = st
            if v_ != root_ and (cl_ >> root_) & 1 and e.popcount(adj_[v_]) < e.popcount(adj_[root_]):
                continue
        k4, c2 = e.canon_state(e.close_state(st))
        if k4 in kept or excl(c2[0], c2[1], c2[2]):
            continue
        kept[k4] = c2
        todo.append(c2)
    got = set(json.loads(l)["k4"] for l in open(os.path.join(out, f"states-L{k:02d}.jsonl")))
    row = json.load(open(os.path.join(out, f"level-L{k:02d}.json")))
    ok = got == set(kept)
    nfull = sum(1 for st in kept.values() if st[3] < 0)
    print(f"level {k}: brute force {len(kept)} states ({nfull} with every point closed), run {len(got)} states ({row['kept_all_closed']}), equal: {ok}; "
          f"table {row['table']}, covered {row['table_cover']}, solves {row['n_solves']}" + (f" (second degree {row['n_solves_D2']})" if two else "")
          + f", by size {row['solves'] if k == NP else ''}, stored {row['stored_live']}")
    assert ok, (len(got - set(kept)), len(set(kept) - got))
    assert nfull == row["kept_all_closed"]
    front = {}
    if k < NP:
        for st in kept.values():
            for S in e.ext_sets(st):
                k4, c2 = e.canon_state(e.extend_state(st, S))
                if k4 not in front and not excl(c2[0], c2[1], c2[2]):
                    front[k4] = c2
print("all levels agree")
