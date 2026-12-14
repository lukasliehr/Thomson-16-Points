import Showcase
import N16.Candidate.Showcase
import Certificates.Fan.Assembly.All
import Certificates.Cones.Degree
import Certificates.Candidate
import N16.Candidate.Pattern
import Certificates.Inner.Sharp
import N16.Zonal.Restrictions

/-!
# Results verified in Lean for sixteen points

The global result combines two proofs. The energy comparison covers a
finite catalogue of graphs. The census shows that every global minimum
has a representative in that catalogue. They meet at
`thomson_16_of_enumeration`.
-/
noncomputable section
namespace Thomson16

theorem thomson_16_bounds : Bounds := by
  obtain ⟨Z,hZ,lo,hi,_⟩ := N16.global_bounds
  refine ⟨Z,hZ.1,hZ.2,?_,?_,hZ.cap,hZ.equilibrium⟩
  · exact le_trans (by norm_num) lo
  · exact le_trans hi (by norm_num)

/-- The graph hypothesis says that, up to relabeling, the contact
graph of every global minimizer occurs in the checked finite list. -/
theorem thomson_16_of_enumeration (h : N16.Graph.Enumerates N16.Graph.extended) :
    Solution :=
  solution_of_penalty (N16.penalty_of_enumeration h)

/-- An alternative sufficient statement quantifies over Boolean matrices on 16
labels. No premise about sphere geometry or energy is required here. -/
theorem thomson_16_of_completion (h : N16.Completion) : Solution :=
  thomson_16_of_enumeration (N16.enumeration_of_completion h)

/-- The five initial link classes and their continuations suffice for
the global comparison. -/
theorem thomson_16_of_census (h : N16.Graph.Fan.Census) : Solution :=
  thomson_16_of_enumeration (N16.Graph.Fan.enumeration h)

/-- info: 'Thomson16.thomson_16_of_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_of_census
/-- info: 'Thomson16.thomson_16_of_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_of_completion
/-- info: 'Thomson16.thomson_16_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_bounds
/-- info: 'Thomson16.thomson_16_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_candidate
/-- info: 'Thomson16.solution_of_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms solution_of_penalty
/-- info: 'Thomson16.thomson_16_of_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_of_enumeration

/-- **The Thomson problem for sixteen points.** Existence, uniqueness
up to congruence, the exact rotation group and the numerical enclosures.
The checked census discharges the last graph hypothesis. -/
theorem thomson_16_points : Solution :=
  thomson_16_of_census N16.Graph.Fan.census

/-- info: 'Thomson16.thomson_16_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_points

end Thomson16
