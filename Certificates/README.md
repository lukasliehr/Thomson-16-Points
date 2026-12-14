# Certificate replay

Lean checks explicit witnesses by kernel reduction. The search programs, certificate converters and timing reports do not enter the proof as assumptions. The hexadecimal reader produces natural number literals at elaboration time. The checkers and their soundness proofs are in [LeanCode](../LeanCode/README.md).

## Unpacking

From the repository root, `python3 -B Certificates/unpack.py` restores the generated source modules. It checks each uncompressed SHA-256 digest in [LEAN-SHA256SUMS](LEAN-SHA256SUMS) and refuses to replace modified sources. The compressed modules occupy 7,758,382,828 bytes. They expand to 27,482,649,103 bytes across 18,392 Lean files. Only the compressed copy of each packed file needs to be versioned.

* `python3 -B Certificates/unpack.py --candidate` extracts only the 97 packed files needed for the public candidate theorem.
* `python3 -B Certificates/unpack.py --check` validates every compressed file and any corresponding unpacked copy.
* `python3 -B Certificates/unpack.py --pack` refreshes the archives and manifest after intentional regeneration. Run this only with all files unpacked.

## What each group proves

| Lean target | Result |
| --- | --- |
| [Certificates.Inner.Sharp](Inner/Sharp.lean) | Penalized energy bound with the same dyadic centres as the local theorem |
| [N16.Candidate.Showcase](../LeanCode/N16/Candidate/Showcase.lean) | Public candidate theorem with the sharp energy and coordinate bounds and symmetry group |
| [Certificates.Cones.Degree](Cones/Degree.lean) | Necessary degree and link restrictions |
| [Certificates.Estimates.Counts](Estimates/Counts.lean) | Six affine cuts for the triangle and degree table |
| [Certificates.Zonal.Conclusions](Zonal/Conclusions.lean) | The unlisted catalogue entries, 635 additional keys and ten named slabs |
| [Certificates.Typed.Named](Typed/Named.lean) | The remaining named alternatives, including the specially tightened g012 cell |
| [Certificates.Localization](Localization.lean) | Graph coverage implies the penalized energy bound for a minimizer |
| [Certificates.Patches.Prefix11.All](Patches/Prefix11/All.lean) | Eleven-label prefixes and their energy exclusions |
| [Certificates.Graph.Tail.Library](Graph/Tail/Library.lean) | Validity of the shared obstruction and catalogue data |
| [Certificates.Fan.Conclusion](Fan/Conclusion.lean) | From all five root classes to coverage of all minimizers |
| [Certificates.Fan.Assembly.All](Fan/Assembly/All.lean) | Assembly of all 20,086 continuations |

## Worker counts

The [staged driver](../scripts/verify.sh) uses Lake with two workers by default. Some of the 16-point three-point bounds can require more than 10 GiB per concurrent process. Use one worker on a memory-constrained host. The 2,585 zonal case modules and the graph continuations are smaller. Raise the worker counts for those stages independently.

```sh
LEAN_NUM_THREADS=2 ZONAL_THREADS=24 PATCH_THREADS=8 FAN_THREADS=40 bash scripts/verify.sh all
```

These settings are an example for a machine with 64 hardware threads and 125 GiB RAM. Concurrent tasks on the same host affect the available memory. The packaged files occupy about 12.7 GB before extraction. Reserve another 27.5 GB for the extracted sources and at least 55 GB for Lake build products and temporary files, in addition to Mathlib and the toolchain. The [case builder](../scripts/zonal/build_batches.sh) and [patch builder](../scripts/typed/build_patches.sh) support optional starting and ending indices. The [graph driver](../scripts/fan/replay.py) schedules the larger files first. Lake caches completed modules on every restart.

The two Worldstream zonal runs took 471 and 2,251 seconds with 26 and 32 workers. The combined runs cover the 264,053 leaf tests and their local subdivisions. The short graph batch took 115 seconds with 12 of its 628 modules already cached. These timings describe individual stages on a shared machine. They exclude the separate graph assembly and the analytic layer.

## Final check

The [Lean verification report](Reports/Lean.txt) records the final incremental build and a fresh import of the theorem. All 6,795 long graph modules are accounted for in the successful replay logs. From the first long batch to the end of the last, the continuation jobs ran for about four hours on the shared Worldstream host. This interval includes overlapping jobs, changes to the checker during development and competition for CPU time. A later run of the full staged driver with the compiled proofs already cached took 4 minutes 29 seconds. A clean end-to-end build time was not measured.

## Independent computer-assisted proof

[Reference](Reference/smaller/README.md) contains the audited replay package. The 7,089 entries in [its own manifest](Reference/smaller/SHA256SUMS) are independent of Lean. Run its verification from that directory using its pinned Python packages, including python-flint 0.9.0. [The Worldstream replay log](Reports/Reference.txt) records the successful run with eight workers. Its last line of digits is the lower endpoint of the same width $10^{-100}$ interval as in the [Showcase](../Showcase.lean).
