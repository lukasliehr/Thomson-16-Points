"""One exact stationary bound may discharge an entire old multi-cell cover."""

from cell import BASE, setup
import sys

sys.path.insert(0, str(BASE / "solve"))
from verify_stationary import check_bytes

for j in sys.argv[1:]:
    i = int(j)
    cfg = setup(i)
    p = BASE / "top/certs" / f"g{i:03}-tighter.cert.json.gz"
    print("g%03d PASS" % i, check_bytes(p.read_bytes(), cfg["meta"]["key"], 6))
