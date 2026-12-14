import Showcase_WithProofs

/-!
Run with `lake env lean scripts/inspect.lean` after building the showcase.
This file imports the completed proof from disk. It records the public
quantifiers, parameters and energy convention together with the axiom list.
-/

open Thomson16
#print Thomson16.Point
#print Thomson16.IsConfiguration
#print Thomson16.E
#print Thomson16.Congruent
#print Thomson16.IsUniqueMinimizer
#print Thomson16.X
#print Thomson16.signs
#print Thomson16.HasTetrahedralGroup
#print Thomson16.a₀
#print Thomson16.b₀
#print Thomson16.c₀
#print Thomson16.E₀
#print Thomson16.Solution
#print Thomson16.thomson_16_points
#check Thomson16.thomson_16_points
example : Thomson16.Solution := Thomson16.thomson_16_points
#print axioms N16.Graph.Fan.census
#print axioms N16.Graph.Fan.covered
#print axioms Thomson16.thomson_16_points
/-- info: 'Thomson16.thomson_16_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson16.thomson_16_points
