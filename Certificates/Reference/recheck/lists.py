"""Form a target list directly from the individual whole cells and the energy-input set."""

from pathlib import Path
import gzip, sys, json

root = Path.cwd()
top = root / "top30"
dst = Path(sys.argv[1])
with gzip.open("smaller/results/full-graphs.txt.gz", "rt") as f:
    rows = f.read().split()
assert len(set(rows)) == len(rows) == 53765
names = ["g%03d-whole" % i for i in range(25)]
names[0] = (top / "cover/boxes.txt").read_text().splitlines()[-1].split()[0]
for name in names:
    pairs = json.loads((top / "cfg" / (name + ".json")).read_text())["pair_bounds"]
    assert len(pairs) == 120
    a = [0] * 16
    for i in range(16):
        for j in range(i + 1, 16):
            p = pairs[f"{i},{j}"]
            assert p in (["3/10", "19/25"], ["-1", "3/10"])
            if p[0] == "3/10":
                a[i] |= 1 << j
                a[j] |= 1 << i
    rows.append("16." + "0" * 16 + "." + "".join(f"{v:04x}" for v in a))
assert len(rows) == len(set(rows)) == 53790
(dst / "whole").write_text("\n".join(rows) + "\n")
