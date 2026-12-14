# How to verify the small N16 proof

[Global argument](PROOF.md) · [Proof status](../SMALLER.md) · [Five-degree arithmetic](zonal/README.md)

Run from the root of **N16**. The intended verification environment is a little-endian Linux system, ordinary Python with assertions enabled, Bash, GNU core utilities, gzip and a C++20 compiler supporting signed 128-bit integers. The tested versions are Python 3.13, g++ 14, python-flint 0.9.0 and gmpy2 2.3.2. The two Python dependencies are listed in [the requirements file](../reduction/requirements.txt).

```bash
python3 -m venv /tmp/n16-check
source /tmp/n16-check/bin/activate
python3 -m pip install -r reduction/requirements.txt
bash smaller/verify.sh 8
```

The integer argument is a worker or shard count for the parallel stages. Four is the default. The script first checks [the local SHA-256 manifest](SHA256SUMS), runs [the global checks](check.sh) and then verifies [the hundred-place energy enclosure](identify.py). It exits on failure. Verification has no network access requirement and does not invoke a numerical SDP solver. Run on a filesystem that permits executables in the temporary directory or set `TMPDIR` accordingly.

The [audit record](../recheck/README.md) documents the corrected third-derivative constant and the separate checks of plane graphs, box coverage, energy bounds and the local root. The audit programs are optional. The ordinary verifier needs neither an external graph generator nor network access.

## What the scripts check

| Stage | What is established |
|---|---|
| [Earlier verification](../reduction/verify.sh) | Explicit upper bound, rotation slice and Hessian, penalty, unconditional separation, crossing and interior lemmas, links, degree bounds and all 96 noncentral candidate cells |
| [Connectivity](../reduction/connectivity.sh) | Four-vertex-connectivity using the earlier small-pattern checks and the complete separator recursion |
| [Stationary pair checks](stationary/README.md) | Upper product bound $717/1000$ and the forbidden interval for pairs without a common contact |
| [New inequalities](bounds/README.md) | No four-clique, face structure and the degree-four count bounds |
| [Direct planar replay](maps/planar/README.md) | Ten closed stars cover every possible minimizer after the graph exclusions. The sorted file of 68,205 keys is regenerated and compared in full. |
| [Partition](partition.py) | The two lists of graph premises form the exact input pool, 14,415 keys fail the count bounds, and the 25 named graph cells and the 53,765 other graphs exhaust the rest. |
| [Named alternatives](top/verify.py) | A new whole-cell bound for g012, coverage of the other 23 graphs and 50 ordinary strict inequalities, leaving exactly ten identified slabs for the next step |
| [Table cross-check](zonal/audit.py) and [zonal replay](zonal/finish.py) | All 53,765 other keys and all ten slabs removed using 263,418 exact leaf bounds |
| [Earlier exclusion arithmetic](../reduction/graph/recheck.py) | Each of the 531 local and 5,601 converted graph premises has the necessary domain, zero added potential and a strict bound. A temporary file holds verbose per-key output. |
| [Identification](identify.py) | Symmetry, degree-six axis set, clearance of the reference from the graph boundary and the decimal enclosure |

Some prerequisite calculations are verified after the computations which use them. The conclusion requires the success of the entire command. The exact inequality formats are described in [the typed certificate statement](../exact/STATEMENT.md), [the local and geometric derivation](../reduction/PROOF.md), [the new bounds](bounds/README.md) and [the final interval arithmetic](zonal/README.md).

The optional command `python3 smaller/zonal/rejection_tests.py` exercises failure paths with truncated data, zero factors, illegal splits, missing children and unassigned keys. It leaves the proof inputs unchanged.

The recorded [main replay](results/full-replay.txt), [energy refinement](results/identify.txt) and [conversion summary](history/summary.txt) are useful for comparison. No result depends on reading a success flag from a log.

## Provenance and packaging

The original 5,601 archived graph inequalities were retrieved from Worldstream in a read-only tar stream, with digests compared with the handoff manifest. [The converter](history/compact.py) removed small square factors and rounded the retained data. It accepted each new object only after an exact check from the final compressed bytes. The local proof uses these smaller objects. The [ledger](history/converted.txt) lists key, degree, lower bound rounded down, new digest, original and new sizes in bytes, and precision in bits.

The corresponding original objects are interchangeable as proof premises. To replay from those instead, point the following command at a restored copy with its `cert/theta-3_10` data and `data/data-files.sha256`. This is optional.

```bash
bash smaller/check.sh 8 /absolute/path/to/restored/Thomson-16-Points
python3 smaller/identify.py
```

The portable archive, when extracted, creates an `N16/` directory. From a new directory use

```bash
tar -xf /absolute/path/to/N16-proof-audited.tar
cd N16
bash smaller/verify.sh 8
```

The manifest lists a portable proof subset of the workspace. To check the hashes only, use `sha256sum --quiet -c smaller/SHA256SUMS`. To package that subset in a new uncompressed tar, run the command below. The large files inside it are individually compressed. The script requires a new output file and prints its size and digest.

```bash
python3 smaller/release.py --tar /tmp/thomson16-proof.tar
```

The package is for replay. The full workspace also contains the development history, older experiments, further search code and handoff material. Do not run `release.py --build` as a verification step. That maintainer option creates a new manifest from current files.

## Reproducing the new search

This is a distinct optional test. The additional dependency is NumPy, tested with 2.5.5. The remaining sets and constants are derived from the verified graph list and cell files. Use a new directory on a machine allowing native compilation. The directory receives generated factors, trees, and timing logs.

```bash
python3 -m pip install numpy==2.5.5
bash smaller/zonal/regenerate.sh /tmp/n16-fresh-witnesses 9
```

First [fast.py](zonal/fast.py) attempts a proof over all intervals on each unlisted graph. Next [parallel.py](zonal/parallel.py) splits the unresolved cases and ten named slabs. Finally [compare.py](zonal/compare.py) compares the key set and individual records, ignoring compression and file order. Floating search can give different factors or different subdivisions on other processors and compilers. To check a different complete output from the new search, run

```bash
python3 smaller/zonal/compare.py /tmp/n16-fresh-witnesses --recheck
```

That alternative checker removes keys only by exact verification and fails on any omissions. The separate common premises, candidate and named-graph covers must still be checked.

## Which earlier calculations are superseded

The 136-pattern grouping, the three degree-six pilots, and the scheduling tool in `campaign/` were intermediate attempts. They are outside the final proof. The final path avoids the old eleven-label queue, the general map census allowing crossings, the initial 5,137-pattern list and any hypothesis that the sampled graphs were exhaustive. No unproved exclusion of a partial pattern is needed. The 5,601 earlier numerical inputs are the selected subset needed by the direct planar route. The historical data referenced in earlier status notes describe earlier stages of the project.
