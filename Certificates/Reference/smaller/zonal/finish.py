"""Close the graph and slab lists. Exit unsuccessfully on any omission,
duplicate, bad branch, extra key or inadequate energy bound.
"""

import gzip
import tempfile
from certify import Proof, kernel, here, replay as flat
from branches import DEPTH, replay as trees


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    results = here.parent / "results"
    with gzip.open(results / "full-graphs.txt.gz", "rt") as f:
        graphs = f.read().split()
    slabs = (results / "required-top.txt").read_text().split()
    assert len(set(graphs)) == len(graphs) == 53765 and all(k.startswith("16.") for k in graphs)
    assert len(set(slabs)) == len(slabs) == 10 and all(k.startswith("g") for k in slabs)
    other = flat([here / "fast.gz", here / "additional.gz"], set(graphs))
    with tempfile.TemporaryDirectory() as tmp:
        proof = Proof(kernel(tmp), 5, DEPTH, True)
        for name in ("additional-trees", "additional-end", "second", "third", "fourth"):
            trees(proof, here / (name + ".gz"), other)
        assert not other, sorted(other)[:10]
        print("PASS  all 53765 unlisted graphs excluded", flush=True)
        top = set(slabs)
        for name in ("slabs", "g004", "g007"):
            trees(proof, here / (name + ".gz"), top)
        assert not top, sorted(top)
        print("PASS  all ten assigned slabs excluded", flush=True)


if __name__ == "__main__":
    main()
