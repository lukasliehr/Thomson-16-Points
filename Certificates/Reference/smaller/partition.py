"""Recompute the stationary graph partition after the direct census and
check the ten-star census has exactly the stated exclusion premises.
No sampling or solver logs are used.
"""

from pathlib import Path
import collections, json, gzip, sys

base = Path(__file__).resolve().parent
repo = base.parent
sys.path[:0] = [str(repo / "src"), str(base / "bounds")]
import enum16 as E
from check_faces import LIMITS

if not __debug__:
    raise RuntimeError("Assertions required")
p = base / "maps/planar/results"


def lines(path):
    data = path.read_text().splitlines()
    assert len(set(data)) == len(data)
    for row in data:
        k, d = row.split()
        assert int(d) in (4, 6, 8) and k.startswith(tuple(f"{n}." for n in range(1, 17)))
    return set(data)


def premises():
    local = lines(p / "local.txt")
    history = lines(p / "archived.txt")
    assert len(local) == 531 and len(history) == 5601 and not (local & history)
    assert local | history == lines(p / "witnesses.txt")
    print("PASS  direct census premises", len(history), "historical and", len(local), "other local files")


def labels():
    result = {}
    for j in range(25):
        a = [0] * 16
        cfg = json.loads((repo / "top30/cfg" / f"g{j:03}-whole.json").read_text())
        assert cfg["class_sizes"] == [1] * 16
        if j == 0:
            boxes = (repo / "top30/cover/boxes.txt").read_text().splitlines()
            cfg = json.loads((repo / "top30/cfg" / (boxes[-1].split()[0] + ".json")).read_text())
        b = cfg["pair_bounds"]
        assert len(b) == 120
        for i in range(16):
            for v in range(i + 1, 16):
                pair = b[f"{i},{v}"]
                assert pair in (["3/10", "19/25"], ["-1", "3/10"])
                if pair[0] == "3/10":
                    a[i] |= 1 << v
                    a[v] |= 1 << i
        k, order = E.canon(16, a, [0] * 16)
        n, g, colors = E.from_key(k)
        assert sorted(order) == list(range(16))
        assert n == 16 and not any(colors) and E.relabel(n, a, order) == g
        assert k not in result
        result[k] = j
    return result


def partition():
    premises()
    with gzip.open(p / "graphs.txt.gz", "rt") as f:
        graphs = f.read().split()
    assert len(set(graphs)) == len(graphs) == 68205
    live = set()
    counts = collections.Counter()
    for k in graphs:
        n, a, col = E.from_key(k)
        assert n == 16 and not any(col)
        assert all(not a[i] >> i & 1 and all(a[j] >> i & 1 for j in E.bits(a[i])) for i in range(n))
        d = [row.bit_count() for row in a]
        assert min(d) >= 4 and max(d) <= 6
        m = sum(d) // 2
        tri = sum((a[i] & a[j]).bit_count() for i in range(n) for j in E.bits(a[i]))
        assert not tri % 6
        H = tri // 6 - 2 * m + 56
        assert d.count(4) <= 9 and (not H or d.count(4) <= 8)
        if d.count(4) > LIMITS[H][m]:
            continue
        live.add(k)
        counts[m, H] += 1
    tags = labels()
    assert len(live) == 53790 and tags.keys() <= live
    print("PASS  discarded by vertex and face bounds", len(graphs) - len(live), "left", len(live))
    print("By (contacts,pentagons)", sorted(counts.items()))
    print("PASS  explicit relabelings for candidate and 24 alternative graphs")
    live.difference_update(tags)
    print("Other graphs for the zonal verifier", len(live))
    return live


if __name__ == "__main__":
    keys = partition()
    text = "".join(k + "\n" for k in sorted(keys))
    target = base / "results/full-graphs.txt.gz"
    if "--build" in sys.argv:
        target.write_bytes(gzip.compress(text.encode(), mtime=0))
    with gzip.open(target, "rt") as f:
        assert text == f.read()
