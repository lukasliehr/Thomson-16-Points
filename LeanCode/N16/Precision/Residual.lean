module
public import N16.Precision.Pairs
public import Certificates.Precision.Data
/-!
# Exact Cartesian residuals

The numerator tests bound each coordinate after subtracting one radial
multiple of the point. No division in the force approximation is trusted.
-/
@[expose] public section
namespace N16.Precision
open Finset CAP CAP.Wsos N11.Circ
set_option maxHeartbeats 1500000
noncomputable section

namespace Data
variable {D : Data}

def tuple (D : Data) : Family := confOf D.pts 16

theorem point_checks (h : D.check = true) (i : I) :
    0 < D.denominator ∧ unitOk (D.point i) = true ∧
    (D.point i).d * nth D.factors i = D.denominator ∧
    ∀ k : Fin 3, D.tests i k = true := by
  simp only [check,Bool.and_eq_true,Nat.blt_eq] at h
  have a := (allN_iff _ _).mp h.1.2 _ i.isLt
  simp only [Bool.and_eq_true,Nat.beq_eq] at a
  exact ⟨h.1.1,a.1.1,a.1.2,fun k => (allN_iff _ _).mp a.2 _ k.isLt⟩

theorem pair_checks (h : D.check = true) (i j : I) (lt : i < j) :
    (price (D.radius i j) : ℝ) / lengthScale ≤ 1 / ‖D.tuple i-D.tuple j‖ ∧
    |(forceScale:ℝ) / ‖D.tuple i-D.tuple j‖^3 - weight (D.radius i j)| ≤ 1 := by
  have g := h
  rw [check,Bool.and_eq_true] at g
  exact pair_bounds (D.point_checks h i).2.1 (D.point_checks h j).2.1
    ((allN_iff _ _).mp ((allN_iff _ _).mp g.2 _ j.isLt) _ lt)

theorem weight_error (h : D.check = true) (i j : I) (ne : i ≠ j) :
    |(forceScale:ℝ) / ‖D.tuple i-D.tuple j‖^3 - D.w i j| ≤ 1 := by
  have e : Nat.beq i j = false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq]; exact fun a => ne (Fin.ext a)
  rw [w,e,cond_false]
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (D.pair_checks h i j lt).2
  · rw [norm_sub_rev,radius,min_comm,max_comm]
    exact (D.pair_checks h j i lt).2

theorem lower (h : D.check = true) : (D.total:ℝ)/lengthScale ≤ N16.energy D.tuple := by
  unfold total N16.energy
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range _ 16,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range _ 16,Finset.sum_filter,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  by_cases lt : i<j
  · rw [if_pos lt,show Nat.blt i j = true from Nat.blt_eq.mpr lt,cond_true]
    exact (D.pair_checks h i j lt).1
  · have e : Nat.blt i j = false := by
      rw [Bool.eq_false_iff,Ne,Nat.blt_eq]
      exact lt
    rw [if_neg lt,e,cond_false,Nat.cast_zero,zero_div]

theorem pos_eq (h : D.check = true) (i : I) (k : Fin 3) :
    (D.pos i k:ℝ) = D.denominator * (D.tuple i k + 1) := by
  have a := (D.point_checks h i).2.1
  rw [unitOk,Bool.and_eq_true,Nat.blt_eq] at a
  have hp : (0:ℝ) < (D.point i).d := Nat.cast_pos.mpr a.1
  have hf : (↑(D.point i).d : ℝ)*nth D.factors i = D.denominator := by
    exact_mod_cast (D.point_checks h i).2.2.1
  have ev : D.tuple i k = ((coord (D.point i) k:ℝ) - (D.point i).d) / (D.point i).d := by
    fin_cases k <;> rfl
  change (((coord (D.point i) k * nth D.factors i : ℕ):ℝ)) = _
  rw [ev,Nat.cast_mul,←hf]
  field_simp
  ring

def residual (D : Data) (i : I) : Point :=
  (∑ j : I, (D.w i j:ℝ) • D.tuple j) - (nth D.scalar i:ℝ) • D.tuple i

theorem residual_coord (h : D.check = true) (i : I) (k : Fin 3) :
    |D.residual i k| ≤ 8 := by
  obtain ⟨hp,_,_,ht⟩ := D.point_checks h i
  have hh := ht k
  simp only [tests,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq] at hh
  have hi : (0:ℝ) < D.denominator := Nat.cast_pos.mpr hp
  let L : ℕ := sumN (fun j => D.w i j * D.pos j k) 16 + nth D.scalar i * D.denominator
  let R : ℕ := sumN (D.w i) 16 * D.denominator + nth D.scalar i * D.pos i k
  have a : (L:ℝ) ≤ R + 8*(D.denominator:ℝ) := by exact_mod_cast (show L ≤ R + 8*D.denominator from hh.1)
  have b : (R:ℝ) ≤ L + 8*(D.denominator:ℝ) := by exact_mod_cast (show R ≤ L + 8*D.denominator from hh.2)
  have eq : (D.denominator:ℝ)*D.residual i k = (L:ℝ) - R := by
    unfold L R
    rw [sumN_eq,sumN_eq,←Fin.sum_univ_eq_sum_range _ 16,←Fin.sum_univ_eq_sum_range _ 16]
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,D.pos_eq h]
    have he : D.residual i k =
        ∑ j : I, (D.w i j:ℝ)*D.tuple j k - (nth D.scalar i:ℝ)*D.tuple i k := by
      simp [residual]
    rw [he,mul_sub,mul_sum]
    simp only [mul_add,mul_sum,sum_add_distrib,sum_mul]
    have step : (∑ j : I,(D.w i j:ℝ)*((D.denominator:ℝ)*D.tuple j k)) =
        ∑ j : I,(D.denominator:ℝ)*((D.w i j:ℝ)*D.tuple j k) :=
      sum_congr rfl fun j _ => by ring
    rw [step]
    ring
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hi
    linarith
  · apply le_of_mul_le_mul_left _ hi
    linarith

theorem norm_residual (h : D.check = true) (i : I) : ‖D.residual i‖ ≤ 16 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have e (k : Fin 3) : D.residual i k ^ 2 ≤ 8^2 :=
    sq_le_sq' (abs_le.mp (D.residual_coord h i k)).1 (abs_le.mp (D.residual_coord h i k)).2
  change D.residual i 0 ^ 2 + D.residual i 1 ^ 2 + D.residual i 2 ^ 2 ≤ 16^2
  linarith [e 0,e 1,e 2]

end Data

def endpoint : ℝ :=
  929116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646 / 10^100

set_option exponentiation.threshold 800 in
theorem lower_price : endpoint + 1/10^104 < N16.energy Upper.competitor := by
  have h := Data.lower (D := data) checked
  change (data.total:ℝ)/lengthScale ≤ N16.energy Upper.competitor at h
  exact lt_of_lt_of_le (by rw [total]; norm_num [endpoint,lengthScale]) h

end
end N16.Precision
