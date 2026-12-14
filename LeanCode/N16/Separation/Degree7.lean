module
public import N16.Separation.Star
public import Certificates.Separation.Star7

/-! # No vertex of degree seven in a minimizing configuration -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16
namespace Separation.Star7
open CAP.Wsos N11.Circ

theorem layout : LayoutInj params.D params.k1 params.k2 := CAP.Wsos.layoutInj_16

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 3 cert X) :=
  tyAll2_append (tysOk_holds layout tg0 tys_ok0)
    (tyAll2_append (tysOk_holds layout tg1 tys_ok1)
    (tyAll2_append (tysOk_holds layout tg2 tys_ok2)
    (tyAll2_append (tysOk_holds layout tg3 tys_ok3)
    (tyAll2_append (tysOk_holds layout tg4 tys_ok4)
    (tyAll2_append (tysOk_holds layout tg5 tys_ok5)
    (tysOk_holds layout tg6 tys_ok6))))))

theorem holds : CertHolds2 params 3 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall

theorem minorant : Minorant2 params cert dom sP (signOfRows signs) :=
  minorant2_of_signs (by decide +kernel) signs_ok

end Separation.Star7
open Separation.Star7 N11.Circ

theorem Minimum.not_seven {x : Family} (hx : Minimum x) (v : Fin 16) :
    Graph.degree x v ≠ 7 := by
  intro eq
  have hS : InSource2 params.q cert dom (Separation.starClass x v) x :=
    Separation.star_source hx v rfl rfl (by rw [eq]; rfl) (by rw [eq]; rfl)
      rfl rfl rfl rfl rfl rfl rfl
  have h := coulomb2_gt_rows holds dom_ok minorant pens_ok (boundOk3_imp holds bound_ok) hS
  have t : (tp : ℝ) / tq = U₀ := by
    change ((92911655303 : ℕ) : ℝ) / ((1000000000 : ℕ) : ℝ) = U₀
    norm_num [U₀]
  rw [t] at h
  exact h.not_ge hx.sublevel

/-- info: 'N16.Minimum.not_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.not_seven
end N16
