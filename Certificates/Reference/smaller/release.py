"""List and hash the portable N16 proof subset, or make a tar of the checked files.
Run from the N16 folder. No tar is created unless --tar is requested.
"""

from pathlib import Path
import argparse, hashlib, tarfile

ROOT = Path(__file__).resolve().parents[1]
SUMS = ROOT / "smaller/SHA256SUMS"


def selected():
    names = {
        "SMALLER.md",
        "REDUCTION.md",
        "STRATEGY.md",
        "src/enum16.py",
        "exact/check16.py",
        "exact/STATEMENT.md",
        "exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz",
        "cfg/near-r-30-d120-b120-D6-c0030.json",
        "reduction/PROOF.md",
        "reduction/README.md",
        "reduction/requirements.txt",
        "reduction/verify.sh",
        "reduction/connectivity.sh",
        "reduction/link-witnesses.txt",
        "reduction/links.txt",
        "top30/covercheck.py",
        "top30/cover/boxes.txt",
        "top30/cover/candidate.txt",
        "top30/try/acells.txt",
        "smaller/cover/results/top-open.txt",
        "smaller/solve/tight.py",
        "smaller/solve/verify_stationary.py",
        "smaller/maps/README.md",
        "smaller/maps/stars.hpp",
        "smaller/history/compact.py",
        "smaller/history/make.sh",
        "smaller/history/converted.txt",
        "smaller/history/summary.txt",
    }
    names.update(
        "reduction/results/" + f
        for f in ("patterns.txt", "recovered.keys", "connectivity.txt", "cut-extra.txt", "separators.txt")
    )
    names.update(f"top30/cfg/g{i:03}-whole.json" for i in range(25))
    for fn in ("top30/cover/boxes.txt", "top30/cover/candidate.txt", "top30/try/acells.txt"):
        for row in (ROOT / fn).read_text().splitlines():
            if row.strip():
                names.add(f"top30/cfg/{row.split()[0]}.json")
    for folder, listfile in (
        ("reduction", "reduction/link-witnesses.txt"),
        ("reduction", "reduction/results/connectivity.txt"),
        ("reduction", "reduction/results/cut-extra.txt"),
        ("reduction", "smaller/maps/planar/results/local.txt"),
        ("smaller/history", "smaller/maps/planar/results/archived.txt"),
    ):
        for s in (ROOT / listfile).read_text().splitlines():
            k, d = s.split()
            names.add(f"{folder}/cert/theta-3_10/D{d}/{k.split('.')[0]}/{k}.cert.json.gz")
    for pattern in (
        "reduction/*.py",
        "reduction/certs/*",
        "reduction/degree/*.py",
        "reduction/degree/bern.cpp",
        "reduction/graph/*.py",
        "reduction/graph/find.cpp",
        "reduction/outer/*.gz",
        "recheck/*.md",
        "recheck/*.py",
        "recheck/*.sh",
        "recheck/*.cpp",
        "recheck/*.log",
        "smaller/*.md",
        "smaller/*.py",
        "smaller/*.sh",
        "smaller/stationary/*",
        "smaller/bounds/*",
        "smaller/bounds/certs/*.json",
        "smaller/maps/planar/*",
        "smaller/maps/planar/results/*",
        "smaller/top/*.py",
        "smaller/top/certs/*.gz",
        "smaller/top/g012-search.json",
        "smaller/zonal/*",
        "smaller/results/full-graphs.txt.gz",
        "smaller/results/required-top.txt",
        "smaller/results/identify.txt",
        "smaller/results/partition.txt",
        "smaller/results/full-replay.txt",
        "smaller/results/regeneration.txt",
    ):
        names.update(str(p.relative_to(ROOT)) for p in ROOT.glob(pattern) if p.is_file())
    names = {f for f in names if not f.startswith("smaller/top/certs/g012-") or "tighter" in f}
    return sorted(names)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--build", action="store_true", help="maintainer action, replace the manifest")
    arg.add_argument("--tar", type=Path)
    opt = arg.parse_args()
    if opt.build:
        names = selected()
        rows = [f"{digest(ROOT / k)}  {k}\n" for k in names]
        SUMS.write_text("".join(rows))
    records = [row.split("  ", 1) for row in SUMS.read_text().splitlines()]
    names = [k for h, k in records]
    assert len(set(names)) == len(names)
    total = 0
    for h, k in records:
        p = ROOT / k
        assert p.is_file() and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and digest(p) == h, k
        total += p.stat().st_size
    print("Checked files", len(names), "total bytes", total, flush=True)
    if opt.tar:
        with tarfile.open(opt.tar, "x", format=tarfile.GNU_FORMAT) as tar:
            for k in ["smaller/SHA256SUMS"] + names:
                p = ROOT / k
                meta = tar.gettarinfo(str(p), "N16/" + k)
                meta.uid = meta.gid = meta.mtime = 0
                meta.uname = meta.gname = ""
                meta.mode = 0o644
                with p.open("rb") as f:
                    tar.addfile(meta, f)
        print(opt.tar, opt.tar.stat().st_size, "bytes", digest(opt.tar))


if __name__ == "__main__":
    main()
