"""Optional regeneration of four-point inequalities. Solver is outside the proof."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def cell(name):
    pb = {f"{i},{j}": ["3/10", "19/25"] for i in range(4) for j in range(i + 1, 4)}
    for i in range(5):
        pb[f"{i},4"] = ["-1", "19/25"]
    if name == "cross":
        # dyadic coefficients, sum of constants (5/8)*(81/32)
        pb["0,1"] = ["-1", "3/10"]
        extra = {"0,3": [135 / 256, -5 / 8], "1,2": [135 / 256, -5 / 8], "2,3": [135 / 256, -15 / 16]}
    elif name == "inside":
        extra = {"0,1": [3 / 8, -1 / 2], "0,2": [3 / 8, -1 / 2], "0,3": [5 / 16, -1 / 2]}
    else:
        raise ValueError(name)
    return dict(
        name=name,
        N=16,
        D=4,
        zonal=12,
        minor_deg=12,
        class_sizes=[1, 1, 1, 1, 12],
        pair_bounds=pb,
        pair_extra=extra,
        reference=92.911655302545,
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for name in ("cross", "inside"):
            path = Path(tmp) / (name + ".json")
            path.write_text(json.dumps(cell(name)))
            out = HERE / "certs" / (name + ".cert.json.gz")
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(HERE.parent / "exact" / "mkcert.py"),
                    str(path),
                    str(out),
                    "--bits",
                    "42",
                    "--drop",
                    "1e-8",
                    "--refine",
                    "0",
                ],
                check=True,
            )
            Path(str(out) + ".mk.json").unlink()
