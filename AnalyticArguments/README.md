# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | *The Thomson problem for sixteen points. The arguments of the proof.* The theorem, the statements established by the certificates and the arguments that lead from them to the theorem, with the names of the corresponding theorems of Lean. |

* Sections 1 and 2 state the theorem and reduce it to two comparisons. A minimizer on a box of inner products is unique up to congruence among configurations in a specified neighbourhood. Every global minimizer belongs to that neighbourhood after relabelling.
* Sections 3 and 4 prove the local comparison. Alignment with the reference configuration and two quadratic forms give uniqueness. The symmetries of the reference then force the exact tetrahedral configuration. The residual force at a rational configuration gives the bounds on the three coordinates and the energy. See [Analytic](../LeanCode/N16/Analytic), [Local](../LeanCode/N16/Local), [Precision](../LeanCode/N16/Precision) and [Symmetry](../LeanCode/N16/Symmetry).
* Sections 5 and 6 give the two-point and three-point bounds, the role of the equations of equilibrium, the polynomial inequalities used to check the certificates, and the restrictions on the inner products and degrees. See [Typed](../LeanCode/N16/Typed), [Triples](../LeanCode/N16/Triples) and [Separation](../LeanCode/N16/Separation).
* Sections 7 and 8 exclude four mutually adjacent points and bound the numbers of edges and triangles. The lower bound on the number of triangles follows by a parity argument on the cyclic orders of the edges. See [Crossing](../LeanCode/N16/Crossing) and [Sectors](../LeanCode/N16/Graph/Sectors).
* Sections 9 to 11 reduce the choice of the first vertex to five possibilities, prove the restriction on the common neighbours of a nonedge and give the induction that covers the contact graphs of all global minimizers. See [Graph](../LeanCode/N16/Graph) and [the assembly of the five cases](../Certificates/Fan/Assembly/All.lean).
* Section 12 uses five Legendre polynomials, further three-point bounds and covers by closed boxes to prove the global comparison. See [Zonal](../LeanCode/N16/Zonal), [Cover](../LeanCode/N16/Cover) and [Localization.lean](../Certificates/Localization.lean).
* Section 13 identifies the Lean statements used in the proof of [the public theorem](../Showcase_WithProofs.lean).

The [certificate guide](../Certificates/README.md) gives instructions for checking the proof. The separate [computer-assisted argument](../Certificates/Reference/smaller/PROOF.md) uses a different graph enumeration.

To typeset the note, run `pdflatex analytic_arguments.tex` in this directory until the cross-references have settled.
