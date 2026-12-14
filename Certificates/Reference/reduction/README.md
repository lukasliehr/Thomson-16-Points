# Verification guide

Start with [the status and main conclusions](../REDUCTION.md) and [the argument](PROOF.md). This directory is separate from the paused campaign. The earlier solver, exact checker, graphs and covers remain unchanged.

## Check the smaller independent results

Run from the original N16 directory. The reference replay used Python 3.13.5, python-flint 0.9.0, gmpy2 2.3.2 and g++ 14.2.0 on Linux. No SDP solver is needed for verification. The scripts use an ordinary, non-optimized Python interpreter with assertions enabled. The C++ checks require C++20 with signed 128-bit integer support. The argument after each shell script is the desired number of independent workers for the larger batches.

```bash
python3 -m venv /tmp/thomson16-check
source /tmp/thomson16-check/bin/activate
python3 -m pip install python-flint==0.9.0 gmpy2==2.3.2
bash reduction/verify.sh 4
bash reduction/connectivity.sh 4
```

[verify.sh](verify.sh) replays the upper and local checks, separation, the two four-point inequalities, the 42 link witnesses, both degree exclusions, the contact count and the entire candidate graph. [connectivity.sh](connectivity.sh) uses those results and proves four-connectivity with a separate set of 699 historical and six new small witnesses. These two scripts need only the local N16 tree. They do not use Worldstream, another repository or the 44 GiB release. Reference outputs are [replay.txt](results/replay.txt) and [connectivity-replay.txt](results/connectivity-replay.txt).

## Check the eleven-label reduction

[graph.sh](graph.sh) separately checks the combinatorial implications and compares the resulting lists byte for byte. It assumes the listed SDP exclusions. The 369 recovered witnesses are included here and can be verified locally. From N16, with the environment above active, run

```bash
python3 reduction/graph/recheck.py reduction/results/recovered.keys --data reduction --workers 4
bash reduction/graph.sh 4
```

The remaining 12,841 historical witnesses live in the archived project. To check **all** the claims from scratch, supply the absolute path of a restored handoff repository containing the original `cert/theta-3_10` directory and `data/data-files.sha256`. The unexpanded sibling Git checkout alone lacks the certificate payload. Run

```bash
bash reduction/verify-all.sh /absolute/path/to/restored/Thomson-16-Points 4
```

Only the paths emitted by the following command are needed from its certificate tree.

```bash
python3 reduction/graph/recheck.py reduction/results/patterns.txt --paths
```

In this session I checked the same inputs by passing a tar stream of those paths from Worldstream to `graph/recheck.py --tar`, with the local handoff manifest passed to `--manifest`. No historical witness was accepted on a solver flag or a report alone. The stream was checked locally and discarded. The 14.25 GB of original witnesses have not been copied into this folder. [The recheck log](results/pattern-replay.txt) gives the pattern key, relaxation degree, rational lower bound rounded down and SHA-256 per input. Logs are evidence of the replay and cannot replace the certificate files. See also [the timing and size](results/pattern-summary.txt), [recovered inequalities](results/recovered.txt), [the combinatorial checks](results/graph-check.txt) and [the remaining patterns](results/remaining-11.txt).

## Reproduce the comparison

The original handoff checkout is enough for the following **planning** comparison. Its two certification ledgers select candidates, while the actual proof above depends on replaying the inequalities. From N16, run

```bash
scratch=$(mktemp -d)
python3 reduction/inventory.py ../Thomson-16-Points > "$scratch/keys"
g++ -std=c++20 -O3 -fPIC -shared reduction/graph/find.cpp -o "$scratch/find.so"
python3 reduction/graph/antichain.py "$scratch/find.so" "$scratch/keys" > "$scratch/anti"
python3 reduction/graph/frontier.py "$scratch/find.so" "$scratch/anti" --order plain
python3 reduction/graph/frontier.py "$scratch/find.so" "$scratch/anti" --order rich+
```

An isomorphic copy of an earlier forbidden pattern makes a larger forbidden pattern dispensable. Removing these produced an initial pool of 21,859 keys. The final replay uses only its selected subset. The output sizes are independent of timing. Solver times and the list in [remaining-status.tsv](results/remaining-status.tsv) are historical diagnostics. In that list A means the floating run kept the pattern and a dash means no such solve was found. Neither implies feasibility. The 5,137 entries do not constitute a replacement queue for the old supervisor.

## Search and compression outside the proof

The discovery tools need NumPy and SciPy, and the original SDP searches also use Clarabel. Verification never invokes them. The work here used NumPy 2.5.5, SciPy 1.18.1 and Clarabel 0.11.1.

* [generate.py](generate.py) prepares the two four-point problems. The multipliers are exact dyadics chosen using the corners of the comparison matrices in §3.
* [degree/search](degree/search) includes the final floating vectors, a reusable high-degree search driver, the local separation heuristic and the small linear program used to repair degree three. Its objective estimates can be wrong near untested boundaries. Only the integer Bernstein check decides. The degree-three LP adjusts the univariate shares and constants and rescales individual rank-one summands. Mixing a few sampled solutions helps. This is cheaper than restarting the SDP for each small violation. The exact data in [certs](certs) are authoritative.
* [compact.py](compact.py) removes numerically small squares, rounds the others and tests the resulting lower bound. [outer.py](outer.py) optionally takes a second argument pointing to an unpacked snapshot for producing missing compact candidate certificates.
* [graph/harvest.py](graph/harvest.py) uses the recorded 11-label solutions. Array layout is reusable across these instances, while the feature and determinant normalizations must be updated for the actual intervals. The proposed coefficients still go through the full independent arithmetic check. It uses a Linux process pool and does not change the old logs.

For example, to reproduce the LP repair from the included iterates and test the saved final vector, run the following from N16. The exact byte representation from floating eigendecomposition can vary with the installed linear algebra library.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
scratch=$(mktemp -d)
python3 reduction/degree/search/repair.py "$scratch"
python3 reduction/degree/export.py 3 12 9 reduction/degree/search/lpend-4.npy "$scratch/d3.json"
g++ -std=c++20 -O3 reduction/degree/bern.cpp -o "$scratch/bern"
python3 reduction/degree/check.py "$scratch/d3.json" "$scratch/bern" 3
```

The degree-seven export arguments are `7 10 8` with `c7s.npy`, and the pair export arguments are `0 10 8` with `pair.npy`. Pass `7` or `pair` respectively as the checker's last argument. The one-class edge-count proof has its own checker [edges.py](degree/edges.py).

## Archive integrity

From N16, `sha256sum --quiet -c reduction/SHA256SUMS` checks the local package, referenced cells, the sharp inner certificate and the local checker sources against the versions used here. The checksums protect against copying or storage errors. Correctness rests on the verification scripts and the written argument. The sublevel and connectivity results can be checked without any of the archived enumeration files. The full eleven-label result additionally requires the historical witnesses above.
