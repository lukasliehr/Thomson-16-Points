module

public import Certificates.Fan.Assembly.All
public import N16.Structure

/-!
# The Thomson problem for 16 points: the theorem in the form of the proof

This file combines the two halves of the proof.

* The computational half (`Certificates/Fan/Assembly/All.lean`, `Certificates/Localization.lean`): the contact
  graph of every global minimizer is one of the graphs of the checked catalogue (`N16.Graph.Fan.covered`), and for
  the graphs of the catalogue the energy certificates give the bound `N16.PenalizedLocalization`
  (`N16.penalty_of_enumeration`). Together they place every global minimizer, after a relabelling of its points, in
  the neighbourhood of the candidate in which the local analysis applies: `N16.localization`.
* The analytic half (`N16/Structure.lean`): `N16.thomson16Structure_of` derives the theorem from this statement.

The result is `N16.thomson16Structure : N16.Thomson16Structure`, the theorem in the coordinates of the proof.
`Showcase_WithProofs.lean` translates it to the definitions of the showcase.
-/

@[expose] public section

namespace N16

/-- **The localization of the global minimizers**: every configuration of sixteen distinct points of the sphere
with the least energy lies, after a relabelling of its points, in the neighbourhood of the candidate. -/
theorem localization : Localization :=
  localization_of_penalty (penalty_of_enumeration Graph.Fan.covered)

/-- **The Thomson problem for 16 points**, in the form of the proof. -/
theorem thomson16Structure : Thomson16Structure :=
  thomson16Structure_of localization

/-- info: 'N16.thomson16Structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson16Structure

end N16
