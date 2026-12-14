module
public import N16.Typed.Patch
public import Certificates.Patches.Data.Tail0610

set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Typed.Tail0610
open CAP.Wsos N11.Circ

theorem layout : LayoutInj params.D params.k1 params.k2 := N16.Typed.layoutInj_4

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 13 cert X) :=
  tyAll2_append (tysOk_holds layout tg0 tys_ok0) (tyAll2_append (tysOk_holds layout tg1 tys_ok1) (tyAll2_append (tysOk_holds layout tg2 tys_ok2) (tyAll2_append (tysOk_holds layout tg3 tys_ok3) (tyAll2_append (tysOk_holds layout tg4 tys_ok4) (tyAll2_append (tysOk_holds layout tg5 tys_ok5) (tyAll2_append (tysOk_holds layout tg6 tys_ok6) (tyAll2_append (tysOk_holds layout tg7 tys_ok7) (tyAll2_append (tysOk_holds layout tg8 tys_ok8) (tyAll2_append (tysOk_holds layout tg9 tys_ok9) (tyAll2_append (tysOk_holds layout tg10 tys_ok10) (tyAll2_append (tysOk_holds layout tg11 tys_ok11) (tyAll2_append (tysOk_holds layout tg12 tys_ok12) (tyAll2_append (tysOk_holds layout tg13 tys_ok13) (tyAll2_append (tysOk_holds layout tg14 tys_ok14) (tyAll2_append (tysOk_holds layout tg15 tys_ok15) (tyAll2_append (tysOk_holds layout tg16 tys_ok16) (tyAll2_append (tysOk_holds layout tg17 tys_ok17) (tysOk_holds layout tg18 tys_ok18))))))))))))))))))

/-- The hypotheses of the typed bound on the data of the certificate. -/
theorem holds : CertHolds2 params 13 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall


theorem exclusion {x : Family} (hx : Minimum x) : ¬Graph.Realizes x ⟨12,65746373126210063411,3840⟩ :=
  patch_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok
    (by decide +kernel) hx

end N16.Typed.Tail0610
