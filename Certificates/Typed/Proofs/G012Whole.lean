module
public import N16.Typed.Sound
public import Certificates.Typed.Data.G012Whole
public import N11.ParallelResearch1.Circ.Layout
public import Certificates.Cover.Route
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Typed.G012Whole
open CAP.Wsos N11.Circ

theorem layout : LayoutInj params.D params.k1 params.k2 := N11.Circ.layoutInj_6

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 16 cert X) :=
  tyAll2_append (tysOk_holds layout tg0 tys_ok0) (tyAll2_append (tysOk_holds layout tg1 tys_ok1) (tyAll2_append (tysOk_holds layout tg2 tys_ok2) (tyAll2_append (tysOk_holds layout tg3 tys_ok3) (tyAll2_append (tysOk_holds layout tg4 tys_ok4) (tyAll2_append (tysOk_holds layout tg5 tys_ok5) (tyAll2_append (tysOk_holds layout tg6 tys_ok6) (tyAll2_append (tysOk_holds layout tg7 tys_ok7) (tyAll2_append (tysOk_holds layout tg8 tys_ok8) (tyAll2_append (tysOk_holds layout tg9 tys_ok9) (tyAll2_append (tysOk_holds layout tg10 tys_ok10) (tyAll2_append (tysOk_holds layout tg11 tys_ok11) (tyAll2_append (tysOk_holds layout tg12 tys_ok12) (tyAll2_append (tysOk_holds layout tg13 tys_ok13) (tyAll2_append (tysOk_holds layout tg14 tys_ok14) (tyAll2_append (tysOk_holds layout tg15 tys_ok15) (tyAll2_append (tysOk_holds layout tg16 tys_ok16) (tyAll2_append (tysOk_holds layout tg17 tys_ok17) (tyAll2_append (tysOk_holds layout tg18 tys_ok18) (tyAll2_append (tysOk_holds layout tg19 tys_ok19) (tyAll2_append (tysOk_holds layout tg20 tys_ok20) (tyAll2_append (tysOk_holds layout tg21 tys_ok21) (tyAll2_append (tysOk_holds layout tg22 tys_ok22) (tyAll2_append (tysOk_holds layout tg23 tys_ok23) (tyAll2_append (tysOk_holds layout tg24 tys_ok24) (tyAll2_append (tysOk_holds layout tg25 tys_ok25) (tyAll2_append (tysOk_holds layout tg26 tys_ok26) (tyAll2_append (tysOk_holds layout tg27 tys_ok27) (tyAll2_append (tysOk_holds layout tg28 tys_ok28) (tyAll2_append (tysOk_holds layout tg29 tys_ok29) (tyAll2_append (tysOk_holds layout tg30 tys_ok30) (tyAll2_append (tysOk_holds layout tg31 tys_ok31) (tyAll2_append (tysOk_holds layout tg32 tys_ok32) (tyAll2_append (tysOk_holds layout tg33 tys_ok33) (tysOk_holds layout tg34 tys_ok34))))))))))))))))))))))))))))))))))

/-- The hypotheses of the typed bound on the data of the certificate. -/
theorem holds : CertHolds2 params 16 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall


theorem ones_ok : onesOk 16 params.q cert dom = true := by decide +kernel

theorem exclusion : Cover.MinExclusion Cover.g012Whole :=
  tight_exclusion (k := 0x1132223144c888c461039203940c680c5411a8225144a28885614a9225941a68) (B := 0x240040340020444044030042040442030402404404304020044440202044304422040344024243044204344024404240032420023432002300022220) holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok ones_ok
    (by decide +kernel)

end N16.Typed.G012Whole
