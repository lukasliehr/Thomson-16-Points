"""Remove any forbidden pattern already covered by an earlier one.
Only a search heuristic. The graph proof is rerun on the result.
"""

from frontier import Store, E, vec
import sys
from pathlib import Path

src = Path(sys.argv[2])
items = dict(s.split() for s in src.read_text().splitlines() if s.strip())
order = lambda k: (int(k.split(".")[0]), k.split(".")[1].count("1"), int(items[k]), k)
db = Store(Path(sys.argv[1]), [])
for k in sorted(items, key=order):
    n, a, c = E.pat_of_key(k)
    if db.find(n, a, c):
        continue
    print(k, items[k])
    db.lib.insert(n, c, vec(*a), len(db.ps))
    db.ps.append((k, n, a, c))
