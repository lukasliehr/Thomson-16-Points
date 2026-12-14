module
public import N16.Triples.Radial.Sound
public import N16.Triples.Radial.CheckCross


/-! # Certified pointwise radial estimates -/
@[expose] public section
open N16.Triples

namespace N16.Estimates.Crossing
theorem validSA : Radial.Valid rSA rSA .edge := Radial.sound checkSA
theorem validDA : Radial.Valid rDA rDA .edge := Radial.sound checkDA
theorem validXA : Radial.Valid rXA rXB .free := Radial.sound checkXA
theorem validXB : Radial.Valid rXB rXA .free := Radial.sound checkXB
theorem validYB : Radial.Valid rYB rYB .free := Radial.sound checkYB
end N16.Estimates.Crossing

/-- info: 'N16.Estimates.Crossing.validXA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Estimates.Crossing.validXA
