"""Do the test boxes of covercheck.py (the boxes A(j, p, side) and V(p, q) that it asks to lie in one image), together
with N+ and N-, cover W?  If they do, and each lies in an image of a cell, W is covered.  covercheck.py is imported
unchanged; its function `inside` is wrapped to record the first argument of every call made from `find`.
Decided with the reviewer's exact subdivision.  Also with the chain that contains hull0.17."""
import os, sys, io, contextlib, importlib.util
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import *
import exact_cover as ec

spec = importlib.util.spec_from_file_location("covercheck", os.path.join(TOP30, "covercheck.py"))
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)
assert cc.PAIRS == PAIRS
rec = {}
orig_inside = cc.inside
def spy(A, D):
    if sys._getframe(1).f_code.co_name == "find":
        rec[(tuple(A[0]), tuple(A[1]))] = True
    return orig_inside(A, D)
cc.inside = spy

near, hulls, slabs, torn = candidate_lists()
cfg = os.path.join(TOP30, "cfg")
for label, boxes in (("chain of 10.10", hulls),
                     ("chain with hull0.17", hulls[:2] + [os.path.join(cfg, "onion-th3_10-hull0.17.json")] + hulls[2:]),
                     ("chain with all ten hull files", [os.path.join(cfg, f"onion-th3_10-hull{b}.json") for b in
                                                        ("0.12", "0.15", "0.16", "0.17", "0.18", "0.19", "0.20", "0.25", "0.30", "W")]),
                     ("chain hull0.12, W only", [hulls[0], hulls[-1]]),
                     ("W alone", [hulls[-1]])):
    rec.clear()
    sys.argv = ["covercheck.py", "--near", near, "--boxes"] + boxes + ["--cells"] + slabs + torn + ["--quiet"]
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cc.main()
    out = buf.getvalue()
    den = 10000                                             # covercheck's integers: ends times 10000 for these files
    fam = [([2 * v for v in lo], [2 * v for v in hi]) for (lo, hi) in rec]      # to the reviewer's units (1/20000)
    W = load(hulls[-1])
    aut = automorphisms(graph_of(W))
    NPb = load(near)
    NM = image(NPb, [g for g in aut if image(NPb, g) != NPb][0])
    res = ec.decide(W, fam + [NPb, NM])
    print(f"{label}: covercheck exit {rc} ({'VERIFIED' if 'COVER VERIFIED' in out else 'not verified'}), {len(fam)} test boxes recorded; "
          f"test boxes + N+ + N- cover W: {res[0]}")
    # and no test box may reach outside W
    assert all(box_in(b, W) for b in fam)
