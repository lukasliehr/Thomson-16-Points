module
public import N16.Triples.Radial.Sound
public import N16.Triples.Radial.CheckEstimates


/-! # Certified pointwise radial estimates -/
@[expose] public section
open N16.Triples

namespace N16.Estimates.Quad
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .tight := Radial.sound check1
end N16.Estimates.Quad

namespace N16.Estimates.First
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .tight := Radial.sound check1
end N16.Estimates.First

namespace N16.Estimates.Second
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .tight := Radial.sound check1
end N16.Estimates.Second

namespace N16.Estimates.Edges
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .edge := Radial.sound check1
end N16.Estimates.Edges

namespace N16.Estimates.Excess
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .edge := Radial.sound check1
end N16.Estimates.Excess

namespace N16.Estimates.Pentagon
theorem valid0 : Radial.Valid (s.radial 0) (s.radial 0) .far := Radial.sound check0
theorem valid1 : Radial.Valid (s.radial 1) (s.radial 1) .edge := Radial.sound check1
end N16.Estimates.Pentagon

/-- info: 'N16.Estimates.First.valid0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Estimates.First.valid0
