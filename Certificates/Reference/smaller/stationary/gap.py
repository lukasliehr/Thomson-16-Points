"""A stationary pair with no common contact has product outside [-3/20,1/2]."""

from check import F, polynomial, layers, verify, check
from pathlib import Path
import json


def main():
    intervals = json.loads(Path(__file__).with_name("ranges.json").read_text(), parse_float=F)
    a = F(1183215956, 10**9)
    b = F(752329, 10**6)
    check(a > 0 and b > 0 and a * a <= F(7, 5) and b * b <= F(566, 1000), "chord endpoints")
    ptr = F(-3, 20)
    n = 0
    for l, h, data in sorted(intervals, key=lambda t: F(t[0])):
        lo, hi = F(l), F(h)
        check(ptr == lo and lo < hi <= F(1, 2), "interval continuity")
        P = polynomial(data, lo)
        n += sum(verify(y) for y in layers(P, lo, hi, a, b))
        ptr = hi
    check(ptr == F(1, 2), "last interval")
    print(f"PASS  common-contact gap: {len(intervals)} intervals, {n} rectangles")


if __name__ == "__main__":
    main()
