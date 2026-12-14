"""Generate a whole contact cell under the sharper stationary bounds."""

import json, sys
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(BASE / "solve"), str(BASE.parent / "src")]
from tight import intervals
from enum16 import from_key


def setup(num):
    c = json.loads((BASE.parent / f"top30/cfg/g{num:03}-whole.json").read_text())
    k = c["meta"]["key"]
    n, a, colors = from_key(k)
    assert n == 16 and c["class_sizes"] == [1] * 16 and len(c["pair_bounds"]) == 120
    expected = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            b = c["pair_bounds"][f"{i},{j}"]
            assert b in (["3/10", "19/25"], ["-1", "3/10"])
            if b[0] == "3/10":
                expected[i] |= 1 << j
                expected[j] |= 1 << i
    assert a == expected
    c["name"] = f"g{num:03}-tighter"
    c["pair_bounds"] = {f"{a},{b}": [str(x), str(y)] for (a, b), (x, y) in intervals(k)}
    return c


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(json.dumps(setup(int(sys.argv[1]))))
