"""One-time conversion of the archive stream to local short witnesses.
Every compressed object is checked from the final bytes before publication.
The verification path in check.sh needs only the new local certificates.
"""

from pathlib import Path
import sys, gzip, hashlib, time, tarfile, json, collections
from concurrent.futures import ProcessPoolExecutor

here = Path(__file__).resolve().parent
base = here.parent
root = base.parent
sys.path.insert(0, str(root / "reduction"))
from replay import check_bytes, Q
from compact import compact


def convert(task):
    path, key, degree, digest, data = task
    assert hashlib.sha256(data).hexdigest() == digest
    out = here / path
    if out.exists():
        blob = out.read_bytes()
        record = check_bytes(blob, key, degree)
        return record, len(data), len(blob), "local"
    obj = json.loads(gzip.decompress(data))
    for bits, cut in [(22, 0.0003), (26, 0.00006), (38, 0.000002), (60, 0)]:
        short = compact(obj, bits, cut)
        blob = gzip.compress(json.dumps(short, separators=(",", ":")).encode(), compresslevel=5, mtime=0)
        try:
            record = check_bytes(blob, key, degree)
        except (ValueError, AssertionError):
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        tmp = out.with_suffix(".part")
        tmp.write_bytes(blob)
        tmp.replace(out)
        return record, len(data), len(blob), bits
    raise ValueError(f"conversion failed {key}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    log = Path(sys.argv[1])
    items = {}
    for line in (base / "maps/planar/results/archived.txt").read_text().splitlines():
        k, d = line.split()
        name = f"cert/theta-3_10/D{d}/{k.split('.')[0]}/{k}.cert.json.gz"
        assert name not in items
        items[name] = (k, d)
    assert len(items) == 5601
    manifest = {s.split()[1]: s.split()[0] for s in log.read_text().splitlines()}
    workers = int(sys.argv[2])
    start = time.monotonic()
    done = 0
    total = 0
    packed = 0
    minimum = Q(1000)

    def accept(task):
        nonlocal done, total, packed, minimum
        record, n, m, b = task.result()
        print(record, n, m, b, flush=True)
        minimum = min(minimum, Q(record.split()[2]))
        done += 1
        total += n
        packed += m
        if done % 250 == 0:
            print(done, total, packed, round(time.monotonic() - start, 1), file=sys.stderr, flush=True)

    with (
        ProcessPoolExecutor(max_workers=workers) as pool,
        tarfile.open(fileobj=sys.stdin.buffer, mode="r|", bufsize=262144) as tar,
    ):
        pending = collections.deque()
        for f in tar:
            assert f.isfile()
            k, d = items.pop(f.name)
            data = tar.extractfile(f).read()
            pending.append(pool.submit(convert, (f.name, k, int(d), manifest[f.name], data)))
            if len(pending) >= workers * 4:
                accept(pending.popleft())
        while pending:
            accept(pending.popleft())
    assert done == 5601 and not items
    print(
        "PASS",
        done,
        "input bytes",
        total,
        "output bytes",
        packed,
        "minimum",
        minimum,
        "seconds",
        round(time.monotonic() - start, 1),
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
