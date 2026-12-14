module
public import N16.Typed.Patch
public import Certificates.Patches.Data.Patch0596

set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Typed.Patch0596
open CAP.Wsos N11.Circ

theorem layout : LayoutInj params.D params.k1 params.k2 := N16.Typed.layoutInj_4

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 10 cert X) :=
  tyAll2_append (tysOk_holds layout tg0 tys_ok0) (tyAll2_append (tysOk_holds layout tg1 tys_ok1) (tyAll2_append (tysOk_holds layout tg2 tys_ok2) (tyAll2_append (tysOk_holds layout tg3 tys_ok3) (tyAll2_append (tysOk_holds layout tg4 tys_ok4) (tyAll2_append (tysOk_holds layout tg5 tys_ok5) (tyAll2_append (tysOk_holds layout tg6 tys_ok6) (tyAll2_append (tysOk_holds layout tg7 tys_ok7) (tysOk_holds layout tg8 tys_ok8))))))))

/-- The hypotheses of the typed bound on the data of the certificate. -/
theorem holds : CertHolds2 params 10 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall


theorem exclusion {x : Family} (hx : Minimum x) : ¬Graph.Realizes x ⟨9,64610305637,448⟩ :=
  patch_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok
    (by decide +kernel) hx

end N16.Typed.Patch0596
