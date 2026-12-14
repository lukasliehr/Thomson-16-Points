# Lean source guide

The public statement is [Showcase.lean](../Showcase.lean). [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) connects it to the internal Euclidean formulation and checks the axioms.

| Module or directory | Role |
| --- | --- |
| [N16/Minimizer.lean](N16/Minimizer.lean) | Existence on a compact separated sublevel and equilibrium under one-point variations |
| [N16/Analytic](N16/Analytic) and [N16/Local](N16/Local) | Coordinate conversion, the rotation slice, Hessian, Gram estimates and local uniqueness |
| [N16/Candidate](N16/Candidate) | A constrained minimizer is interior, hence stationary, inherits the symmetries and gives the candidate-graph comparison |
| [N16/Cover](N16/Cover) | Closed intervals and permutations of all labels, with exact handling of endpoints |
| [N16/Separation](N16/Separation) | Harmonic completion, stationary product bounds and the no-common-contact gap |
| [N16/Legendre](N16/Legendre) and [N16/Typed](N16/Typed) | Three-point estimates with additional positive semidefinite zonal terms |
| [N16/Zonal](N16/Zonal) | The five-degree test and its general proof, from an interval polynomial to an entire list of graphs |
| [N16/Graph](N16/Graph) | Contact graphs, links, extensions, counters and the enumeration proof |
| [N16/Crossing](N16/Crossing) and [N16/Triples](N16/Triples) | Geometry of a four-clique and the identities used in the count inequalities |
| [N16/NetLink](N16/NetLink) | Exact link from integer polynomial expressions to rounded Bernstein controls |
| [N16/Thomson.lean](N16/Thomson.lean) | Global implication from the penalized localization estimate |

## Source revisions

The project uses Lean 4.33.0 and [Mathlib at db584cd](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d).

* The packed integer infrastructure, hexadecimal reader and two-sphere typed checker follow [Lean4CAP at f307423](https://github.com/lukasliehr/Lean4CAP/tree/f307423bb2c845e05d2a6ed08dbe1cc825fc34e6). The checker here uses 42-bit centre slots for the penalized inequality. Class weights for the additional Legendre blocks are checked independently.
* The local analysis adapts [Thomson-13-Points at f577a0e](https://github.com/lukasliehr/Thomson-13-Points/tree/f577a0e0ae36146cd35705133a84296c2645e451). The new matrices have 48 coordinate directions. The stronger Gram estimate makes a separate cubic confinement step unnecessary.
* The public presentation also follows [Thomson-14-Points at 82f405c](https://github.com/lukasliehr/Thomson-14-Points/tree/82f405cde13f1dad435b39a8729de960c105efbc). Earlier point counts in namespaces identify the source of a general theorem or checker. The statements for this problem quantify over sixteen points.

See the [mathematical guide](../AnalyticArguments/README.md) for the order of the reductions.

## Precision and symmetry

[Precision](N16/Precision) retains the linear term in the local energy comparison at an exactly rational tuple. The integer residual bounds imply the last 100-place energy enclosure. The [four anchor products](N16/Precision/Anchors.lean) enclose the orbit representative, and [Symmetry](N16/Symmetry) identifies its full orthogonal stabilizer. The [public candidate theorem](N16/Candidate/Showcase.lean) can be built independently of the global enumeration.

## Finite coverage

The [graph continuation checker](N16/Graph/Fan) permits a branch to split into independently verified subtrees. [The correspondence theorem](N16/Graph/Fan/Census.lean) checks consecutive positions within each saved prefix bank. It cannot skip an eleven-label patch. [The graph conclusion](../Certificates/Fan/Conclusion.lean) uses the geometric hypotheses of an actual global minimizer. The stronger sufficient condition over arbitrary Boolean matrices in [Reduction.lean](../Certificates/Reduction.lean) is a separate route.
