module
public import Certificates.Estimates.Crossing.Proofs

/-! # Four mutually adjacent vertices cannot occur at a minimum -/
@[expose] public section
namespace N16

theorem Minimum.noFour {x : Family} (hx : Minimum x) :
    ¬Graph.Realizes x Graph.clique4 :=
  Crossing.excludes Estimates.Crossing.all_checked hx

/-- info: 'N16.Minimum.noFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.noFour

end N16
