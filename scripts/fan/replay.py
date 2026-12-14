#!/usr/bin/env python3
"""Build the graph continuation proofs in order of decreasing source size.

A schedule can change the total time, never the conclusion. Lake decides which
modules need recompiling. The assembly checks every leaf against its own index.
"""
import argparse
import os
from pathlib import Path
import subprocess
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("LEAN_NUM_THREADS", 2)))
    parser.add_argument("--batch", type=int, default=2048)
    parser.add_argument("--list", action="store_true", help="Only print the proposed order")
    args = parser.parse_args()
    if args.jobs < 1 or not 1 <= args.batch <= 3000:
        parser.error("Choose at least one worker and between 1 and 3000 modules per batch")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    start = monotonic()
    for part, count in (("Short", 628), ("Long", 6795)):
        files = list((ROOT / "Certificates/Fan" / part).glob("*.lean"))
        if len(files) != count:
            raise SystemExit(f"Found {len(files)}/{count} {part} modules. Run Certificates/unpack.py first.")
        files.sort(key=lambda f: (-f.stat().st_size, f.name))
        names = [".".join(f.relative_to(ROOT).with_suffix("").parts) for f in files]
        if args.list:
            print(*names, sep="\n")
            continue
        for offset in range(0, len(names), args.batch):
            print(f"{part}  {offset}/{count}  {monotonic()-start:.1f} s", flush=True)
            subprocess.run(["lake", "build", *names[offset:offset+args.batch]],
                           cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
