"""Verify the explicit set difference. Requires the inputs to have been proved separately."""

from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
frontier, proved, remainder = map(Path, sys.argv[1:])
lst = frontier.read_text().split()
ks = [l.split()[0] for l in proved.read_text().splitlines()]
assert len(ks) == len(set(ks)) and set(ks) <= set(lst)
assert all(k.startswith("11.") for k in ks)
assert sorted(set(lst) - set(ks)) == remainder.read_text().split()
print("PASS ", len(lst), "patterns minus", len(ks), "further exclusions leaves", len(lst) - len(ks))
