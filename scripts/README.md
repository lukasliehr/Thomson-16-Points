# Verification and witness generation

[scripts/verify.sh](verify.sh) is the entry point from the repository root. It uses Python's standard library to unpack and check the sources, then calls Lake. A warm build reuses the completed Lake targets.

| Command | Scope |
| --- | --- |
| `bash scripts/verify.sh candidate` | Check the candidate graph theorem, including the 55-place parameter bounds, 100-place energy enclosure and symmetry group. Only the inner and 96 outer packed witnesses are needed. |
| `bash scripts/verify.sh showcase` | Check the public theorem and its dependencies. |
| `bash scripts/verify.sh all` | Check every library, including the alternate nine-label reduction and examples. |
| `python3 -B Certificates/unpack.py --check` | Decompress each archive in memory and compare its SHA-256 digest with the source manifest. |
| `python3 -B scripts/challenge.py` | Generate an isolated statement-only `Challenge.lean` for the optional [Comparator configuration](../comparator.json). |

The default worker count is two. The [certificate guide](../Certificates/README.md) explains how to set it separately for each stage. The graph replay driver [replay.py](fan/replay.py) lists the largest sources first to reduce waiting at the end of each batch. Run it with `--list` after unpacking to see the module order. Parallelism affects scheduling only.

## Regenerating witnesses

The programs below are development tools. They are unnecessary for Lean verification. Some overwrite the generated sources in place. Use a disposable copy if experimenting with new witnesses. The C++ search drivers that call SSH use the Worldstream host alias and a project checkout named `~/Thomson-16-Points`. The conversion scripts may require additional Python packages, particularly NumPy, SciPy, python-flint and gmpy2. Build the binary extensions on the intended worker.

| Source | Purpose |
| --- | --- |
| [competitor.py](competitor.py), [gradient.py](gradient.py) | Rational stereographic tuple, exact distance bounds and radial force residuals |
| [centres.py](centres.py), [local_data.py](local_data.py), [orbit.py](orbit.py) | Reference Gram coordinates, quantitative form certificates and tetrahedral action |
| [certgen](certgen), [typed](typed), [cover](cover) | Packed arithmetic, three-point inequalities, typed patch bounds and closed box covers |
| [separation](separation/README.md), [net](net) | Pair estimates, degree exclusions and Bernstein polynomial checks |
| [zonal](zonal) | The tree of pairwise estimates and the assembly of the interval proofs |
| [graph](graph/README.md) | Root lists, initial segments, permutation data and the final two-label tests |
| [linktable](linktable/README.md) | Link constraints, the common-neighbor rule and alternate graph witnesses |
| [fan](fan) | Continuation programs for every retained eleven-label graph |

## Reproducing the final graph modules

The compressed search records in [Source](../Certificates/Fan/Source) and [StrongSource](../Certificates/Fan/StrongSource) are proposed witnesses. The original numbering comes from [trace11.gz](graph/front/trace11.gz). The generator uses the companion page logs to select a proof program. These files are distinct from the compressed Lean modules listed in [the source manifest](../Certificates/LEAN-SHA256SUMS).

After unpacking, the following commands regenerate the graph proofs from those records. The long generator uses a process pool with `fork` on Linux. Its default piece size is 1,050. Changing this size changes intermediate statements and the source digests.

```sh
python3 -B scripts/fan/small.py 0 628
python3 -B scripts/fan/long.py --lo 0 --hi 628 -j 8
python3 -B scripts/fan/assemble.py
python3 -B Certificates/unpack.py --check
```

The first 75 pages use the general piece checker for long proofs. Pages 75 onward use the tuned checker. From page 200, two witness streams are available. Each long case independently selects the less expensive estimated replay. The measured savings and tests are described in [the graph guide](graph/README.md). Every choice still has to produce an exact proof of the required graph statement.

For a deliberately changed set of witnesses, run `python3 -B Certificates/unpack.py --pack`, then `--check`, then rebuild the theorem. Refreshing a manifest checks consistency of files. Only Lean proves that those files suffice.
