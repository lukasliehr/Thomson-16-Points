"""Does the bound of degree 6 need its degree on every pair?  (floating point; a test of the existing typed model)

    python mixtest.py KEY MODE [D=6]

Solves the cell of the pattern KEY with the typed bound of src/ (degree D, two-point terms of degree 12) in which the
features of some pair types are cut down to those of degree 4 (T_i with i <= 2 - k for the harmonic k):
    MODE none    nothing is cut (the bound of the enumeration)
    MODE edges   every pair type that is not a contact of two labelled points is cut (non-contacts and all pairs with
                 a free point)
    MODE free    only the pair types with a free point are cut
The number of equations is NOT reduced here (the identities are still compared up to degree D), so the time says
nothing; the question is what the bound loses.  If little, a model with a degree per triple type is worth building.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))
os.environ.setdefault("ENUM16_THETA", "3/10")
import enum16 as e  # noqa: E402
import enum16solve as es  # noqa: E402
import tb2  # noqa: E402

key, mode = sys.argv[1], sys.argv[2]
D = int(sys.argv[3]) if len(sys.argv) > 3 else 6
n, adj, closed = e.pat_of_key(key)
edges = {(a, b) for a in range(n) for b in range(a + 1, n) if (adj[a] >> b) & 1}


def fdeg(self, a, b, k):
    m = self.d - k
    p = tuple(sorted((a, b)))
    if mode == "none" or (mode == "edges" and p in edges) or (mode == "free" and p[1] < n):
        return m
    return min(m, 2 - k)


tb2.Model.fdeg = fdeg
r = es.solve((key, D, 12, 1e-9, "mix:" + mode))
print(json.dumps(dict(key=key, mode=mode, D=D, b=r["b"], safe=r["safe"], status=r["status"], wall_s=r["wall_s"], eqs=r["eqs"], psd=r["psd"],
                      rss_gb=round(r["rss_mb"] / 1024, 2))), flush=True)
