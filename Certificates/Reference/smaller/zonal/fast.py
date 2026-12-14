"""Generate all five-harmonic graph witnesses by direct low-rank factor search.
Only successful replays with certify.py imply anything about the energy."""

from certify import kernel, Proof, U, here, intervals
import ctypes as ct, concurrent.futures, subprocess, tempfile, time, gzip, argparse
from pathlib import Path
from array import array


def library(folder):
    lib = Path(folder) / "fast.so"
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-march=native",
            "-funroll-loops",
            "-std=c++20",
            "-fPIC",
            "-shared",
            str(here / "fast.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
    )
    opt = ct.CDLL(str(lib)).minimize
    opt.restype = ct.c_double
    opt.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int, ct.c_int, ct.c_double, ct.c_int]
    return opt


def chunk(keys):
    accepted = []
    failed = []
    ranks = bytes([9, 3, 4, 3, 2])
    for key in keys:
        g = array("d", (float(x) for p, b in intervals(key) for x in b))
        assert len(g) == 240
        result = (ct.c_double * (21 * 16))()
        value = fast(g.buffer_info()[0], result, 115, 135, 90, 0.024, 1)
        if value > 0:
            try:
                buf = array("h", (round(x * 32768) for x in result)).tobytes()
            except OverflowError:
                failed.append(key)
                continue
            if proof.bound(key, ranks, buf) > U:
                accepted.append(f"{key} 5 4\n".encode() + ranks + buf)
                continue
        failed.append(key)
    return accepted, failed


def run(opt):
    global fast, proof
    if opt.keys.suffix == ".gz":
        with gzip.open(opt.keys, "rt") as f:
            keys = f.read().split()
    else:
        keys = [s.split()[0] for s in opt.keys.read_text().splitlines() if s.strip()]
    with tempfile.TemporaryDirectory() as tmp:
        fast = library(tmp)
        proof = Proof(kernel(tmp), 5, 4)
        start = time.monotonic()
        total = 0
        left = []
        opt.out.mkdir(exist_ok=True, parents=True)
        import multiprocessing as mp

        with (
            concurrent.futures.ProcessPoolExecutor(
                max_workers=opt.workers, mp_context=mp.get_context("fork")
            ) as pool,
            (opt.out / "fast.gz").open("wb") as f,
            gzip.GzipFile("", mode="wb", fileobj=f, compresslevel=2, mtime=0) as writer,
        ):
            writer.write(b"N16-zonal-1\n")
            for pos, (certs, failed) in enumerate(
                pool.map(chunk, (keys[i : i + 48] for i in range(0, len(keys), 48)))
            ):
                for entry in certs:
                    writer.write(entry)
                total += len(certs) + len(failed)
                left.extend(failed)
                if pos % 20 == 0 or total == len(keys):
                    print(total, total - len(left), len(left), round(time.monotonic() - start, 1), flush=True)
        (opt.out / "fast-left.txt").write_text("".join(k + "\n" for k in left))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--keys", type=Path, default=here.parent / "results/unlisted.txt.gz")
    p.add_argument("--workers", type=int, default=1)
    run(p.parse_args())
