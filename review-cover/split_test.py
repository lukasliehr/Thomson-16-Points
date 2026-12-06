"""10.5 (b): a slab may be replaced by its two halves while the other slabs stay.  Tested with the reviewer's exact
subdivision (no nested boxes needed) for the halves that exist as files."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec
cfg = os.path.join(TOP30, "cfg")
H = {"hi": ("onion-th3_10-b15_20-p0_8-hi", ["onion-th3_10-b15_17-p0_8-hi", "onion-th3_10-b17_20-p0_8-hi"]),
     "lo": ("onion-th3_10-b15_20-p0_8-lo", ["onion-th3_10-b15_17-p0_8-lo", "onion-th3_10-b17_20-p0_8-lo"])}
for split in ([], ["hi"], ["lo"], ["hi", "lo"]):
    drop = [H[s][0] + ".json" for s in split]
    extra = [os.path.join(cfg, n + ".json") for s in split for n in H[s][1]]
    ok, w = ec.run_candidate(drop=drop, extra_cells=extra, quiet=True)
    print("slabs split:", split or "none", "->", "COVERED" if ok else "NOT COVERED")
    for s in split:                                          # and with one half missing it must fail
        for miss in H[s][1]:
            ex2 = [e for e in extra if miss not in e]
            ok2, w2 = ec.run_candidate(drop=drop, extra_cells=ex2, quiet=True)
            print("      without", miss, "->", "COVERED" if ok2 else "NOT COVERED", "(witness in no image: %s)" % (w2[2] == []) if not ok2 else "")
