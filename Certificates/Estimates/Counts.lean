module
public import Certificates.Estimates.Edges.Affine
public import Certificates.Estimates.Excess.Affine
public import Certificates.Estimates.Pentagon.Affine
public import Certificates.Estimates.Quad.Affine
public import Certificates.Estimates.First.Affine
public import Certificates.Estimates.Second.Affine

/-! # All count inequalities under the four-clique exclusion -/
@[expose] public section
namespace N16
open N16.Graph N16.Estimates

theorem Minimum.affine_cuts {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4) :
    Triples.Cuts ((degreeSum (contacts x):ℝ)/2) ((orderedTriangles (contacts x):ℝ)/6)
      (degreeFour (contacts x)) :=
  ⟨Edges.cut hx hq _ _ _ rfl rfl rfl,
   Excess.cut hx hq _ _ _ rfl rfl rfl,
   Pentagon.cut hx hq _ _ _ rfl rfl rfl,
   Quad.cut hx hq _ _ _ rfl rfl rfl,
   First.cut hx hq _ _ _ rfl rfl rfl,
   Second.cut hx hq _ _ _ rfl rfl rfl⟩

theorem Minimum.counts {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4) :
    Aggregate (contacts x) := hx.aggregate_of_cuts hq (hx.affine_cuts hq)

/-- info: 'N16.Minimum.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.counts
end N16
