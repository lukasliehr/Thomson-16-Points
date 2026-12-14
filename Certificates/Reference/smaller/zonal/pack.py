"""Store only the rounded factors which pass the exact continuum check."""

from certify import Proof, kernel, U
import gzip, numpy as np, argparse, time, tempfile, collections
from pathlib import Path


def reduce(V4):
    # Roughly unit scale, absolute accuracy 2^-16 on the entries.
    q = np.rint(V4 * 32768)
    if not (np.all(q < 32768) and np.all(q >= -32768)):
        return None
    q = q.astype("<i2")
    keep = np.sum(V4**2, axis=-1) > 1.0e-6
    return bytes(keep.sum(axis=1).tolist()), q[keep].tobytes()


def pack(folder, dest, depth=4, degree=5, partial=False):
    counts = collections.Counter()
    total = 0
    ok = 0
    minimum = 999
    elapsed = time.monotonic()
    keys = set()
    failed = []
    with (
        tempfile.TemporaryDirectory() as tmp,
        dest.with_suffix(".part").open("wb") as writer,
        gzip.GzipFile("", fileobj=writer, mode="wb", mtime=0, compresslevel=5) as out,
    ):
        fn = kernel(tmp)
        proof = None
        out.write(b"N16-zonal-1\n")
        for path in sorted(folder.glob("*.npz")):
            with np.load(path) as data:
                assert data["V"].shape[1] == degree
                if proof is None:
                    proof = Proof(fn, degree, depth)
                for k, v, b in zip(data["keys"], data["V"], data["B"], strict=True):
                    k = str(k)
                    assert k not in keys
                    keys.add(k)
                    total += 1
                    result = reduce(v)
                    if result is None:
                        counts["range"] += 1
                        failed.append(k)
                        continue
                    ranks, buf = result
                    value = proof.bound(k, ranks, buf)
                    if value <= U:
                        counts["sample_negative" if b < 0 else "continuum_or_rounding"] += 1
                        failed.append(k)
                        continue
                    minimum = min(value, minimum)
                    ok += 1
                    out.write(f"{k} {degree} {depth}\n".encode() + ranks + buf)
            if total % 2048 == 0:
                print(total, ok, "time", round(time.monotonic() - elapsed, 1), flush=True)
    dest.with_suffix(".part").replace(dest)
    print(
        total,
        "accepted",
        ok,
        "reasons left",
        counts,
        "lowest floor *10^12",
        int(minimum * 10**12),
        "seconds",
        round(time.monotonic() - elapsed, 2),
    )
    if partial:
        dest.with_suffix(".left").write_text("".join(k + "\n" for k in sorted(failed)))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("file", type=Path)
    ap.add_argument("--depth", type=int, default=4)
    ap.add_argument("--degree", type=int, default=5)
    ap.add_argument("--partial", action="store_true", help="write the list of failures in this batch alone")
    a = ap.parse_args()
    pack(a.folder, a.file, a.depth, a.degree, a.partial)
