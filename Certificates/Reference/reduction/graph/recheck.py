"""Fresh exact arithmetic for each enumerating witness in a list.
Use --data DIR for an unpacked snapshot, or --tar for a tar stream of these files.
The output is a log, never a substitute for the certificates."""

import argparse, hashlib, sys, tarfile
from pathlib import Path
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay import check_bytes, Q


def do_one(data, k, d, digest):
    if digest and hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("snapshot checksum mismatch")
    return check_bytes(data, k, d)


def stream(items, a):
    if a.tar:
        seen = set()
        with tarfile.open(fileobj=sys.stdin.buffer, mode="r|", bufsize=262144) as tar:
            for info in tar:
                if not info.isfile() or info.name not in items or info.name in seen:
                    raise ValueError("unexpected member")
                seen.add(info.name)
                yield info.name, tar.extractfile(info).read()
        if seen != items.keys():
            raise ValueError("missing files")
    else:
        for path in items:
            yield path, (a.data / path).read_bytes()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("witnesses", type=Path)
    p.add_argument("--manifest", type=Path)
    p.add_argument("--workers", type=int, default=1)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--data", type=Path)
    group.add_argument("--tar", action="store_true")
    group.add_argument("--paths", action="store_true")
    a = p.parse_args()
    items = {}
    for s in a.witnesses.read_text().splitlines():
        k, d = s.split()
        n = int(k.split(".")[0])
        path = f"cert/theta-3_10/D{int(d)}/{n}/{k}.cert.json.gz"
        if path in items:
            raise ValueError("duplicate key")
        items[path] = (k, int(d))
    if a.paths:
        print(*items, sep="\n")
        return
    hashes = {}
    if a.manifest:
        for s in a.manifest.read_text().splitlines():
            h, f = s.split()
            if f in items:
                hashes[f] = h
        if hashes.keys() != items.keys():
            raise ValueError("manifest incomplete")
    t0 = monotonic()
    size = 0
    done = 0
    lo = Q(1000000000)

    def receive(future):
        nonlocal done, lo
        result = future.result()
        print(result, flush=True)
        done += 1
        lo = min(lo, Q(result.split()[2]))
        if done % 500 == 0:
            print(done, len(items), round(monotonic() - t0, 1), file=sys.stderr, flush=True)

    with ProcessPoolExecutor(max_workers=a.workers) as pool:
        queue = deque()
        for path, data in stream(items, a):
            size += len(data)
            queue.append(pool.submit(do_one, data, *items[path], hashes.get(path)))
            if len(queue) >= 4 * a.workers:
                receive(queue.popleft())
        while queue:
            receive(queue.popleft())
    assert done == len(items) > 0
    print(
        f"PASS  {done} exact exclusions, {size} bytes, minimum bound floor {lo}, {monotonic() - t0:.1f} s",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
