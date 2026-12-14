# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves, which meet in a neighbourhood of one configuration. Both rest on
certificates and on analytic arguments.

* Sections 1 and 2 state the theorem and the two halves: a local comparison, which says that the
  energy has a minimizer of the form $X(a,b,c)$ in a box of inner products and that every
  configuration of the neighbourhood with at most its energy arises from it by an orthogonal
  transformation, and a global comparison, which says that every global minimizer lies in the
  neighbourhood after a relabelling of its points. They derive existence and uniqueness of the
  main theorem from the two.
* Sections 3 and 4 prove the local comparison: a minimizer is a critical point; a configuration
  is aligned with a reference configuration by an orthogonal transformation; two quadratic forms
  bound the increase of the energy; the minimizer is unique. The symmetries of the reference
  configuration then force the form $X(a,b,c)$, a rational configuration with a small force gives
  the 55 decimal places of the point and the 100 decimal places of the energy, and a row of inner
  products excludes every further symmetry. The Lean files are those of
  [LeanCode/N16/Analytic](../LeanCode/N16/Analytic), [Local](../LeanCode/N16/Local),
  [Precision](../LeanCode/N16/Precision) and [Symmetry](../LeanCode/N16/Symmetry).
* Sections 5 and 6 contain the bounds for the energy on a cell of inner products: the two-point
  and the three-point bound, the use of the equations of equilibrium in them, and the polynomial
  inequalities by which the certificates are checked. They give the bound $0.717$ for the inner
  products of a minimizer, a gap for two points without a common neighbour, and the degrees
  four, five and six. The Lean files are those of [Typed](../LeanCode/N16/Typed),
  [Triples](../LeanCode/N16/Triples) and [Separation](../LeanCode/N16/Separation).
* Sections 7 and 8 exclude four mutually adjacent points and bound the numbers of the edges and
  of the triangles of the contact graph. The lower bound for the number of the triangles follows
  from a parity argument on the cyclic orders of the edges at the points. The Lean files are
  those of [Crossing](../LeanCode/N16/Crossing) and [Graph/Sectors](../LeanCode/N16/Graph/Sectors).
* Sections 9 to 11 contain the enumeration of the contact graphs: the first vertex can be chosen
  with one of five neighbourhoods; two points that are not adjacent have at most three common
  neighbours; an induction over partial graphs then shows that the contact graph of every global
  minimizer is one of 54,425 graphs of a catalogue.
  The Lean files are those of [Graph](../LeanCode/N16/Graph), and the theorem is
  `N16.Graph.Fan.covered` in
  [Certificates/Fan/Assembly/All.lean](../Certificates/Fan/Assembly/All.lean).
* Section 12 proves the global comparison: a bound with five Legendre polynomials, further
  three-point bounds and covers by closed boxes exclude every graph of the catalogue except the
  graph of the minimizer, and place a minimizer with this graph in the neighbourhood. The Lean
  files are those of [Zonal](../LeanCode/N16/Zonal) and [Cover](../LeanCode/N16/Cover), and the
  theorem is `N16.penalty_of_enumeration` in
  [Certificates/Localization.lean](../Certificates/Localization.lean).
* Section 13 proves that the convex hull of the minimizer is a polyhedron with 42 edges and 28
  triangular faces. The statement holds for every configuration within $10^{-10}$ of a table of
  decimal numbers: the signs of finitely many determinants of the table decide which planes
  through three points have all other points on one side. The Lean file is
  [Polyhedron.lean](../LeanCode/N16/Analytic/Polyhedron.lean) of the folder
  [LeanCode/N16/Analytic](../LeanCode/N16/Analytic).
* Section 14 lists the parts of the proof in Lean.

The note numbers the sixteen points as the certificates do. The statement of
[Showcase.lean](../Showcase.lean) lists them in another order, with the vertices of the
tetrahedron first; Table 1 of the note gives both numbers of every point.
