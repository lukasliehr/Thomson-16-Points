module
public import Certificates.Inner.Statements
public import N16.Typed.Bridge
public import N16.Cover.Route
public import Certificates.Cover.Inputs

/-!
# The sharp penalized inequality

All 120 endpoints and the exact dyadic penalty centers are checked against
the data used by the covering and local rigidity arguments.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Inner
open N11.Circ N16.Typed

theorem box_ok : exactBox Cover.near dom = true := by decide +kernel

theorem sharp : Cover.Sharp Cover.near := by
  intro x hx hin
  have h := N11.Circ.conf_of_valid holds dom_ok minorant (boundOk3_imp holds bound_ok)
    ones_ok pens_are hx numbering (exactBox_sound box_ok hin)
  have he : (∑ i : Fin 16, ∑ j : Fin 16 with i < j,
        (inner ℝ (x i) (x j) - tauV LData.taus 40 (min (clsOf order 16 i) (clsOf order 16 j))
          (max (clsOf order 16 i) (clsOf order 16 j))) ^ 2) = Analytic.gramError LData.τ x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have lt : i.val < j.val := (Finset.mem_filter.mp hj).2
    rw [class_order, class_order, min_eq_left lt.le, max_eq_right lt.le]
    rfl
  rw [he, show tp = 9291165530254478 from by decide +kernel,
    show tq = 100000000000000 from by decide +kernel] at h
  norm_num only [L, Nat.cast_ofNat, Nat.cast_pow, show (10:ℝ)^14 = 100000000000000 by norm_num] at h ⊢
  exact h

#print axioms sharp
end N16.Inner
