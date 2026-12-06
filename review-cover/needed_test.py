"""Is every cell of the lists really needed?  (10.10: "all 95 cells are needed", "every cell is needed".)
covercheck.py calls a cell needed if it is the FIRST image found for one of its test boxes; here: the cell C is needed
iff C is not contained in the union of the images of the other cells (and of the near cell)  [exact subdivision]."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec

near, hulls, slabs, torn = candidate_lists()
W = load(hulls[-1])
aut = automorphisms(graph_of(W))
allf = [near] + slabs + torn
tag = ec.all_images(allf, aut)
red = []
for f in slabs + torn:
    others = [b for g, b in tag if g != f]
    res = ec.decide(load(f), others)
    if res[0]:
        red.append(os.path.basename(f))
print(f"candidate: {len(slabs) + len(torn)} cells; cells that could be left out (contained in the union of the others): {len(red)}", red)
# the near cell itself: is it needed (it must be: it holds G*)
res = ec.decide(load(near), [b for g, b in tag if g != near])
print("near cell contained in the images of the 95 cells:", res[0])
tot = 0
for name, (whole, files) in sorted(graph_lists().items()):
    Wg = load(whole)
    autg = automorphisms(graph_of(Wg))
    tg = ec.all_images(files, autg)
    for f in files:
        res = ec.decide(load(f), [b for g, b in tg if g != f])
        tot += 1
        if res[0]:
            print("   graph cell that could be left out:", os.path.basename(f))
print("graph cells tested:", tot)
