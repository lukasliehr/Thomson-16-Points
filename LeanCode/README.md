# LeanCode

The Lean code of the verification: the statement, the checkers with their soundness theorems, the
enumeration of the contact graphs, and the analytic part of the proof. The certificates on which
the checkers run are the Lean modules of [Certificates](../Certificates). The folder is the source
directory of five Lake libraries; the module `N16.Analytic.Main` is the file
`N16/Analytic/Main.lean`. It contains 379 files with 51,945 lines.

| Path | Contents |
| --- | --- |
| [N16/Structure.lean](N16/Structure.lean) | The theorem in the form of the proof, as the proposition `N16.Thomson16Structure`: the family `N16.orbit` in the labels of the statement, the 55 decimal places of its parameters, minimality and uniqueness, the symmetry group, the polyhedron and the 100 decimal places of the energy. The theorem `N16.thomson16Structure_of` derives it from `N16.Localization`, the statement that every global minimizer lies near the candidate after a relabelling of its points. |
| [N16/Polyhedron.lean](N16/Polyhedron.lean) | The statements on the convex hull of a configuration: `N16.Polyhedron` says that its faces are the sixteen points, 42 edges and 28 triangles of two lists, and `N16.EdgeAngles` bounds the inner products of the pairs of points. The file also contains the table `N16.Xdec` of the candidate with decimal coordinates of fifteen places. |
| [N16/Thomson.lean](N16/Thomson.lean), [N16/Statement.lean](N16/Statement.lean) | A first form of the theorem with wider bounds, `N16.Thomson16`, and its derivation from the bound `N16.PenalizedLocalization`; the energy of a configuration that is given by its coordinates. |
| [N16/Minimizer.lean](N16/Minimizer.lean) | Existence of a minimizer on the compact set of the configurations whose points keep a distance, and the equations of equilibrium at a minimizer, from the variation of one point. |
| [N16/Analytic](N16/Analytic) | The analytic part: the alignment of a configuration with a reference configuration by an orthogonal transformation, rigidity, the increase of the energy near the reference configuration, and uniqueness. The file [Main.lean](N16/Analytic/Main.lean) states `N16.Localization` and `N16.PenalizedLocalization` and proves the existence of a global minimizer (`N16.exists_global`) and the local comparison (`N16.local_comparison`). The files [Symmetry.lean](N16/Analytic/Symmetry.lean) and [Orbit.lean](N16/Analytic/Orbit.lean) prove that the minimizer inherits the symmetries of the reference configuration and is a configuration `N16.tetra a b c`. The file [Polyhedron.lean](N16/Analytic/Polyhedron.lean) proves the two statements of `N16/Polyhedron.lean` for every configuration within `10⁻¹⁰` of the candidate (`N16.Analytic.polyhedron_of_close`, `N16.Analytic.edgeAngles_of_close`); it uses the table of the candidate and no certificate. |
| [N16/Local](N16/Local) | The local constants: the checks for the kernel on the two quadratic forms in 48 coordinates, and the theorem that derives the local data from them. |
| [N16/Candidate](N16/Candidate) | The box of inner products around the candidate: its minimizer lies in the interior and is a critical point, and a configuration with the contact graph of the candidate lies in the box after a relabelling. |
| [N16/Precision](N16/Precision) | The estimates at a rational configuration with a small tangential force: the comparison of the energies with the linear term, the four inner products with the vertices of the tetrahedron, and the theorem `N16.Precision.solution` with the 55 decimal places of the point and the 100 decimal places of the energy. |
| [N16/Symmetry](N16/Symmetry) | The symmetry group: the twelve rotations with their permutations of the labels (`N16.Symmetry.image`), and the theorem `N16.Symmetry.group` that an orthogonal transformation which permutes the points is one of them. The file [Conclusion.lean](N16/Symmetry/Conclusion.lean) contains the theorem for the configurations with the contact graph of the candidate, `N16.Precision.branch`, which does not use the enumeration. |
| [N16/Typed](N16/Typed), [N16/Legendre](N16/Legendre) | The three-point bound with additional positive semidefinite terms of Legendre polynomials, on a cell of inner products whose points are divided into classes. |
| [N16/Zonal](N16/Zonal) | The bound with five Legendre polynomials on a box of intervals of distances: the checker of a box, trees of bisections, and the theorem that excludes all graphs of a list (`N16.Zonal.leaf_sound`, `N16.Zonal.Closed.sound`). |
| [N16/Cover](N16/Cover) | Covers of a cell of inner products by boxes with relabellings of the points: closed intervals, the check of a cover, and its soundness (`N16.Cover.check_sound`). |
| [N16/Separation](N16/Separation) | Two marked points: the bound `4/5` for the inner products without the equations of equilibrium, the bound `717/1000` and the gap for two points without a common neighbour with them, and the exclusion of the degrees three and seven. The folder `Net` contains the checker of polynomial inequalities in three variables by subdivision of Bernstein coefficients. |
| [N16/Triples](N16/Triples), [N16/Crossing](N16/Crossing), [N16/NetLink](N16/NetLink) | The use of the equations of equilibrium in a three-point bound; the exclusion of four mutually adjacent points (`N16.Minimum.noFour`); the six inequalities for the numbers of edges, triangles and points of degree four; the passage from polynomial expressions with integer coefficients to rounded Bernstein coefficients. |
| [N16/Graph](N16/Graph) | The contact graphs: keys and tables of graphs, partial graphs with closed vertices, and the statement `N16.Graph.Enumerates` that the contact graph of every global minimizer is one of the graphs of a list ([Route.lean](N16/Graph/Route.lean)). Its folders: `Sectors` (the cyclic order of the edges at a point, the parity argument and the bound for the number of triangles), `LinkTable` (the possible neighbourhoods of a point), `Propagate` (one step of the restrictions on an unlabelled point, and the bound for the common neighbours of two points that are not adjacent), `Tail` (the last two points, with relabellings by networks of switches), `Fan` and `Turbo` (the checkers that replay the continuations of a partial graph on eleven points; the rules of [Fan/Census.lean](N16/Graph/Fan/Census.lean) ensure that no partial graph of a list is left out, `N16.Graph.Fan.finish_root`). |
| [N11/ParallelResearch1/Circ](N11/ParallelResearch1/Circ) | The typed three-point bound on the two-sphere with the kernels of the circle, patterns and exclusions, cells and covers, the upper bound of the energy. These files do not depend on the number of points; they are shared with the verification for 11 points. Files named `…Kernel.lean` are the checkers that the Lean kernel evaluates; the other files prove their soundness. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to sixteen points: packed arithmetic, positive definiteness, the sign of a polynomial on an interval, the three-point bound and its typed form. |
| [N14](N14) | Three files of checks that the local constants share with a verification for 14 points. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator that Lake compiles to native code; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof of the theorem in the form of the proof is `N16.thomson16Structure` in
[Certificates/Theorem/Thomson16.lean](../Certificates/Theorem/Thomson16.lean): it applies
`N16.thomson16Structure_of` to `N16.localization`, which follows from two theorems of the
certificates, the enumeration `N16.Graph.Fan.covered` and the bounds for the energy
`N16.penalty_of_enumeration`.
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) passes from it to the definitions of
[Showcase.lean](../Showcase.lean); the family, the rotations and the faces are the same objects
there under other names.

A checker is a function with values in `Bool` that computes with natural numbers. A certificate is accepted
by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the
checker; the soundness theorem of the checker turns this into a mathematical statement. No file uses
`native_decide`, `sorry` or an additional axiom.

## The labels of the points

The files of the proof number the sixteen points in the order of the certificates: the points
`2`, `3`, `4` and `14` are the vertices of the tetrahedron, and the point `5` is the point
`(a, b, c)` (`N16.shape`, `N16.tetra` in [N16/Analytic/Orbit.lean](N16/Analytic/Orbit.lean)). The
statement of [Showcase.lean](../Showcase.lean) lists the vertices first and then the twelve other
points. The permutation `N16.toProof` of [N16/Structure.lean](N16/Structure.lean) maps a label of
the statement to the label of the proof, and `N16.orbit a b c = N16.tetra a b c ∘ N16.toProof`.
The two lists of [N16/Polyhedron.lean](N16/Polyhedron.lean) use the labels of the statement.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `N13/Analytic`, `N13/Local`, `N13.Enum.LP` | The files of the analytic part and of the local constants of the theorem for 13 points, from which those for 16 points were made. They are published in the repository [Thomson-13-Points](https://github.com/lukasliehr/Thomson-13-Points). |
| `Circ` | The files of [N11/ParallelResearch1/Circ](N11/ParallelResearch1/Circ), which are published also in the repository [Thomson-11-Points](https://github.com/lukasliehr/Thomson-11-Points). |
| the candidate, the reference configuration | The configuration `X(a₀, b₀, c₀)` of the statement, and the configuration with dyadic coordinates near it at which the local constants are computed. |
| the inner box, the tube | The box $K$ of inner products around the candidate, and the neighbourhood of the candidate in which the local analysis applies (`N16.InTube`); see [AnalyticArguments](../AnalyticArguments), Section 2. |
| contact, link, star | Two points are in contact if their inner product is at least `3/10`. The link of a point is the graph of the contacts among its neighbours, and its star is the point with its neighbours. |
| generated modules | The modules of [Certificates](../Certificates). |
| `scripts/…` and other programs | The programs that computed the certificates and wrote the modules of [Certificates](../Certificates). They are not part of this repository, and nothing in the verification depends on them. |
