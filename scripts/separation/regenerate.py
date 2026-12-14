"""Reproduce the marked-pair certificate sources using only standard Python.

Default checks committed files byte-for-byte, using a scratch directory.
Use --write to replace the generated files with the recomputed ones.
"""

import argparse
import json
import io
import contextlib
import tempfile
from pathlib import Path
from fractions import Fraction as Q
import generate_pair as g
import signs
import split_layers
import node_checks
import assembly

base = g.BASE
dest = base / "Certificates" / "Separation"
sources = base / "LeanCode" / "N16" / "Separation"


def run(root, write):
    g.BASE = root
    c = root / "Certificates" / "Separation"
    l = root / "LeanCode" / "N16" / "Separation"
    c.mkdir(parents=True, exist_ok=True)
    l.mkdir(parents=True, exist_ok=True)
    assembly.L = l
    assembly.C = signs.C = split_layers.C = node_checks.C = c

    def record(name, a, b, data, lo, hi):
        with contextlib.redirect_stdout(io.StringIO()):
            den, coeff, _, _ = g.harmonics(data)
            g.emit(Q(a), Q(b), data, Q(lo), Q(hi), name)
            signs.gen(name, den, coeff)
            band = name.startswith("Band")
            split_layers.branch(name, cut=3 if band else 6)
            if band:
                node_checks.split(name)
        print(
            name,
            "interval",
            a,
            b,
            "leaves",
            (c / (name + ".lean")).read_text().count(".leaf"),
            flush=True,
        )

    top = json.loads(Path(__file__).with_name("upper.json").read_text(), parse_float=Q)
    lower = json.loads(
        (base / "Certificates/Reference/smaller/stationary/separation.json").read_text(), parse_float=Q
    )
    record("Upper", "0.76", "0.8", top, ".632", ".632")
    record("Lower", ".717", ".76", lower, ".6928", ".6928")
    for name, a, b, data in json.loads(
        Path(__file__).with_name("gap.json").read_text()
    ):
        data["c"] = Q(data["c"])
        data["h"] = list(map(Q, data["h"]))
        data["ws"] = {key: Q(v) for key, v in data["ws"].items()}
        record(name, a, b, data, "1.183215956", ".752329")
    assembly.write()
    n = 0
    for target, source in ((dest, c), (sources, l)):
        for path in sorted(source.glob("*.lean")):
            data = path.read_bytes()
            test = target / path.name
            if write:
                test.write_bytes(data)
            if data != test.read_bytes():
                raise ValueError("mismatch at " + str(test))
            n += 1
    print("Reproduced", n, "Lean files")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), opt.write)
