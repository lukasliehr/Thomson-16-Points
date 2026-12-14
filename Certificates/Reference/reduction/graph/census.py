"""Measure the reduced frontier against the paused solve ledger. For planning only."""

import sys, json
from pathlib import Path
from collections import Counter
from frontier import Store, E, HERE
from triangulations import getkeys


def main():
    root = Path(sys.argv[1])
    out = HERE / "results"
    sv = {}
    with (root / "rec/enum16/solves.jsonl").open() as f:
        for line in f:
            r = json.loads(line)
            if r.get("theta") == "3/10":
                sv[r["key"], r["D"]] = r
    used = [(k, int(d)) for k, d in (s.split() for s in (out / "patterns.txt").read_text().splitlines())]
    print("historical witnesses", len(used), "degree counts", sorted(Counter(d for k, d in used).items()))
    print(
        "historical sum of single-solve wall times in hours",
        round(sum(sv[p]["wall_s"] for p in used) / 3600, 2),
    )
    keys = (out / "frontier-11.txt").read_text().split()
    recovered = {s.split()[0] for s in (out / "recovered.txt").read_text().splitlines()}
    print("entering patterns", len(keys), "recovered on this list", len(recovered & set(keys)))
    todo = sorted(set(keys) - recovered)
    status = lambda k: tuple(sv.get((k, d), {}).get("st", "-") for d in (4, 6))
    print("remaining", len(todo), "by (D4,D6) status", sorted(Counter(status(k) for k in todo).items()))
    assert not any("X" in status(k) for k in todo)
    sample = getkeys()
    table = Store(Path(sys.argv[2]), todo)
    hit = []
    for k, j in sample.items():
        n, a, _ = E.from_key(k)
        witness = table.find(n, a, 65535)
        if witness:
            hit.append(j)
    print("sampled graph IDs admitting a remaining pattern", sorted(hit))
    assert 0 in hit
    (out / "remaining-11.txt").write_text("".join(k + "\n" for k in todo))
    (out / "remaining-status.tsv").write_text(
        "key\tD4\tD6\n" + "".join(k + "\t" + "\t".join(status(k)) + "\n" for k in todo)
    )


if __name__ == "__main__":
    main()
