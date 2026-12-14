module
public import N16.Typed.Patch
public import Certificates.Cones.Data.Cone04

set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Typed.Cone04
open CAP.Wsos N11.Circ

theorem layout : LayoutInj params.D params.k1 params.k2 := N16.Typed.layoutInj_8

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 5 cert X) :=
  tysOk_holds layout tg0 tys_ok0

/-- The hypotheses of the typed bound on the data of the certificate. -/
theorem holds : CertHolds2 params 5 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall


theorem exclusion {x : Family} (hx : Minimum x) : ¬Graph.Realizes x ⟨4,63,8⟩ :=
  patch_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok
    (by decide +kernel) hx

end N16.Typed.Cone04
