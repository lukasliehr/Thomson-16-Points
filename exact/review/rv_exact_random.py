#!/usr/bin/env python3
"""Reviewer's test 11b: the second exact implementation (rv_exact.py) against check16.py on random certificates of all
shapes (rv_random.random_cert): the six rational numbers must be equal.     python3 rv_exact_random.py [SEEDS=100] [extreme]"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get("RV_CHECKER_DIR") or os.path.dirname(HERE))
import rv_exact                                                               # noqa: E402
import rv_random                                                              # noqa: E402
import check16                                                                # noqa: E402

n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
extreme = len(sys.argv) > 2 and sys.argv[2] == "extreme"
rv_random.EXTREME = extreme
bad = 0
for seed in range(n):
    obj = rv_random.random_cert(seed, extreme)
    mine = rv_exact.Exact(obj).bound()
    res = check16.verify(check16.Cert(obj))
    same = all(check16.as_fraction(res[k]) == mine[k] for k in mine)
    bad += not same
    if not same or seed < 3:
        print(f"seed {seed}: classes {obj['class_sizes']}: second implementation {float(mine['bound']):.9e}, check16 {float(check16.as_fraction(res['bound'])):.9e}, "
              f"all six numbers equal: {same}", flush=True)
print(f"{n - bad} of {n} random certificates{' (extreme shapes)' if extreme else ''}: the second exact implementation and check16.py give equal rational numbers")
sys.exit(1 if bad else 0)
