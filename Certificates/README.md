# Certificates

The computational part of the proof consists of the statements of the table below; they are stated
in [AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), in the
sections that the table names. Each of them is established by certificates: exact data on which
the Lean kernel evaluates a checker. The checkers and the theorems that derive a mathematical
statement from an accepted check are in [LeanCode](../LeanCode). This folder holds the data:
27,026 Lean modules.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [Upper](Upper) | An explicit rational configuration $Y$ of distinct points of the sphere has energy at most $E_0+10^{-100}$ (statement (I) of Section 2) | 2 | `N16.Upper.separation`, `N16.Upper.upper` |
| [Local](Local) | The local data: bounds for the two quadratic forms at a reference configuration with dyadic coordinates, and the distance of its inner products from the 120 centres of the inner box (Section 3) | 3 | `N16.LData.quadratic`, `N16.LData.constants`, `N16.LData.centers` |
| [Precision](Precision) | The tangential force at $Y$ is at most $32\cdot2^{-200}$, and the energy of $Y$ exceeds $E_0+10^{-104}$ (Section 4) | 1 | `N16.Precision.tangent`, `N16.Precision.lower_price` |
| [Inner](Inner) | In the inner box $K$ of inner products around the candidate, the energy minus a quadratic penalty exceeds $L=92.91165530254478$ (statement (II) of Section 2) | 3 | `N16.Inner.sharp` |
| [Separation](Separation) | Two marked points: the inner products of a minimizer are below $717/1000$; two points without a common neighbour have an inner product below $-3/20$ or above $1/2$; no point has three or seven neighbours (Section 6) | 72 | `N16.Separation.stationary`, `N16.Separation.noCommonGap`, `N16.Minimum.not_three`, `N16.Minimum.not_seven` |
| [Cones](Cones) | 42 partial graphs around one point do not occur in a minimizer, so that every point has between three and six neighbours (Section 6) | 86 | `N16.Minimum.avoidsCones`, `N16.Minimum.degree_range` |
| [Estimates](Estimates) | Five polynomial inequalities exclude four mutually adjacent points (folder `Crossing`), and six inequalities bound the numbers of the edges, of the triangles and of the points with four neighbours (Sections 7 and 8) | 146 | `N16.Minimum.affine_cuts`, `N16.Minimum.counts` |
| [LinkTable](LinkTable) | The tables of the possible neighbourhoods of a point, and the two certificates for the common neighbours of two points that are not adjacent (Sections 9 to 11) | 10 | `N16.Graph.LinkTable.covers` |
| [Graph](Graph) | The catalogue of 54,425 graphs, the neighbourhoods of the first point, the partial graphs on at most eleven points (folders `Prefix9`, `Prefix11`), and the obstructions and catalogue entries that the last two points use (folder `Tail`) (Sections 9 to 11) | 226 | `N16.Graph.links_census`, `N16.Graph.Prefix11.coverage`, `N16.Graph.Tail.blockers_valid` |
| [Patches](Patches) | 7,664 partial graphs do not occur in a minimizer: three-point bounds, with one data module (folder `Data`) and one statement module (folder `Proofs`) for each (Section 11) | 15,427 | `N16.Graph.Prefix11.verified`, `N16.Graph.Blockers.avoided` |
| [Fan](Fan) | The enumeration: the continuations of the 20,086 partial graphs on eleven points (folders `Short`, `Long`) and their assembly for the five neighbourhoods of the first point (folder `Assembly`). The contact graph of every global minimizer is a graph of the catalogue (Section 11) | 7,710 | `N16.Graph.Fan.census`, `N16.Graph.Fan.covered` |
| [Zonal](Zonal) | The bound with five Legendre polynomials: 53,765 graphs of the catalogue, its 635 additional graphs and ten further boxes do not occur in a minimizer (Section 12) | 3,036 | `N16.Zonal.Proofs.unlisted_bounds`, `N16.Zonal.Proofs.additional_bounds` |
| [Cover](Cover) | The covers of the cells of the 25 remaining graphs of the catalogue by boxes (Section 12) | 4 | `N16.Cover.candidate_split`, `N16.Cover.named_localization` |
| [Typed](Typed) | Three-point bounds for 147 boxes of these covers: 96 boxes in the cell of the graph of the candidate outside the inner box, and 51 for the other 24 graphs (Section 12) | 296 | `N16.Typed.outer_bound`, `N16.Typed.named_bound` |
| [Localization.lean](Localization.lean), [Reduction.lean](Reduction.lean), [Candidate.lean](Candidate.lean) | The global comparison for a minimizer whose contact graph is in the catalogue; the hypotheses of the enumeration for a minimizer; the theorem for the configurations with the contact graph of the candidate | 3 | `N16.penalty_of_enumeration`, `N16.Minimum.matrix`, `N16.Candidate.solved` |
| [Theorem](Theorem) | The localization of the global minimizers and the theorem in the form of the proof | 1 | `N16.localization`, `N16.thomson16Structure` |

The modules of the folders `Precision` and `Separation` contain data and checks only; the theorems that the
table names for them are in [LeanCode/N16/Precision](../LeanCode/N16/Precision) and
[LeanCode/N16/Separation](../LeanCode/N16/Separation). A *partial graph* prescribes the contacts among some
of the sixteen points, where two points are in contact if their inner product is at least $3/10$.

## Data modules and statement modules

A **data module** contains natural numbers in hexadecimal notation (`hex% "…"`), a few definitions that
arrange them, and theorems of the form `check data = true := by decide +kernel`: the Lean kernel evaluates
the checker on the data. There are 18,392 data modules with 27.5 GB of source. They are stored compressed, as
`<name>.lean.xz` (7.8 GB in total).

A **statement module** applies the soundness theorems of the library to the checks of data modules and
obtains statements about configurations of points or about graphs. The 8,634 statement modules are stored
as they are. Most of them were written by programs as well: 7,664 of them are the modules of
[Patches/Proofs](Patches/Proofs), a few lines each. The files to read are those of the last two rows of the
table. Start with [Theorem/Thomson16.lean](Theorem/Thomson16.lean), [Localization.lean](Localization.lean),
[Fan/Conclusion.lean](Fan/Conclusion.lean) and [Fan/Assembly/All.lean](Fan/Assembly/All.lean). The statement
modules of the main theorems end with a test that they depend on the axioms `propext`, `Classical.choice`
and `Quot.sound` only (`#guard_msgs in #print axioms …`).

Every Lean file below this folder, outside [Reference](Reference), is a module of the Lake library
`Certificates`; the module `Certificates.Fan.Long.L00000` is the file `Fan/Long/L00000.lean`. The header of
a generated module names its program. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `<name>.lean` next to every `<name>.lean.xz` (27.5 GB) and then compares all 27,026 modules with
[MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every module in its unpacked form. The
program needs Python 3 only. Without Python the same is done by

```sh
find Certificates -name '*.lean.xz' -exec xz -dk {} +
```

and, on Linux, the comparison by `cd Certificates && sha256sum --quiet -c MANIFEST.sha256`.
`python3 Certificates/unpack.py --clean` removes the unpacked files again.

## The proof that does not use Lean

[Reference](Reference) is a copy of the verification package of a second computer-assisted proof of the
theorem, without changes. Its programs, in Python and C++, verify their own certificates in exact
arithmetic; they use another enumeration of the contact graphs than the Lean proof. The Lean modules do
not read this folder, and the Lean proof does not depend on it. The file
[Reference/smaller/PROOF.md](Reference/smaller/PROOF.md) contains the argument, and
[Reference/smaller/README.md](Reference/smaller/README.md) describes the files and the verification
(`bash smaller/verify.sh 8` in the folder `Reference`, with Python 3.13, python-flint, gmpy2 and g++).
The paths in the files of the package are relative to `Reference`, and its list of checksums
[Reference/smaller/SHA256SUMS](Reference/smaller/SHA256SUMS) covers its 7,089 files. The package also
contains notes and logs of the search for the proof.
