module
public import N16.Zonal.Leaf
public import N16.Zonal.Interval

/-! # The real energy inequality for a checked leaf -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Zonal
open Finset CAP CAP.Wsos
open scoped RealInnerProductSpace

noncomputable def realF (F : ℕ) : Factors :=
  fun d k i => (factor F d k i : ℝ) - 2^15

theorem plus_minus (F i j d : ℕ) :
    (plus F i j d : ℝ) - (minus F i j d : ℝ) =
    2^34 + gram (realF F) i j d := by
  change (((2^34 + sumN (fun k => factor F d k i * factor F d k j + 2^30) (numRows d) : ℕ) : ℝ)
      - ((sumN (fun k => factor F d k i + factor F d k j) (numRows d) <<< 15 : ℕ) : ℝ)) = _
  rw [Nat.shiftLeft_eq,sumN_eq,sumN_eq]
  have e : numRows d = rank d := by rfl
  rw [e]
  push_cast
  rw [sum_mul,add_sub_assoc,← sum_sub_distrib]
  unfold gram realF
  norm_num
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem gram_lo (F i j d : ℕ) : -(2:ℝ)^34 ≤ gram (realF F) i j d := by
  have hb (i k : ℕ) : |realF F d k i| ≤ 2^15 := by
    have hz : (factor F d k i : ℝ) < 2 ^ 16 := by
      exact_mod_cast (show factor F d k i < 2^16 from slot_lt _ _ _)
    have hl := Nat.cast_nonneg (α:=ℝ) (factor F d k i)
    unfold realF
    rw [abs_le]
    constructor <;> linarith
  have each (k : ℕ) : -(2:ℝ)^30 ≤ realF F d k i * realF F d k j := by
    have h := mul_le_mul (hb i k) (hb j k) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  have n : rank d ≤ 9 := by unfold rank; split <;> decide
  have n' : (rank d : ℝ) ≤ 9 := by exact_mod_cast n
  unfold gram
  refine le_trans ?_ (sum_le_sum (s:=range (rank d)) fun k _ => each k)
  simp only [sum_const,card_range,nsmul_eq_mul]
  linarith

theorem gDigit_val (F i j d : ℕ) :
    (gDigit F i j d : ℝ) = 2^34 + gram (realF F) i j d := by
  have e := plus_minus F i j d
  have h : minus F i j d ≤ plus F i j d := by
    rw [← Nat.cast_le (α:=ℝ)]
    linarith [gram_lo F i j d]
  unfold gDigit
  change (((plus F i j d - minus F i j d : ℕ) : ℝ)) = _
  rw [Nat.cast_sub h,e]

/-- The box uses chord lengths. The upper endpoint of slot h-1 is endpoint h. -/
def InRange (T : ℕ → Table) (B R : ℕ) (x : Points) : Prop :=
  ∀ i j : Index, i < j →
    let t := T (tag B i j)
    (endpoint t (lo R i j):ℝ) ≤ D * ‖x i - x j‖ ∧
      (D:ℝ) * ‖x i - x j‖ ≤ endpoint t (hi R i j)

theorem pair_bound {T : ℕ → Table} {B R F P : ℕ}
    (ht : ∀ t, tableOK (T t) = true)
    (h : leafOK T B R F P = true) {x : Points} (hx : ∀ i, ‖x i‖ = 1) (inj : Function.Injective x)
    (hin : InRange T B R x) (i j : Index) (hij : i < j) :
    price (priceAt P i j) ≤ 2^30 * (1 / ‖x i - x j‖) - 2 * G (realF F) x i j := by
  unfold leafOK at h
  rw [Bool.and_eq_true] at h
  have check := (allN_iff _ _).mp ((allN_iff _ _).mp h.2 j j.isLt) i hij
  have hd : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne hij.ne))
  have e : 1 - ‖x i - x j‖ ^ 2 / 2 = ⟪x i, x j⟫ := by
    rw [norm_sub_sq_real,hx i,hx j]
    ring
  have h₁ := interval hd (ht _) check (hin i j hij).1 (hin i j hij).2
  rw [e] at h₁
  simp only [gDigit_val,add_sub_cancel_left] at h₁
  exact h₁

theorem total_val (P : ℕ) :
    (total P:ℝ) = ∑ i : Index, ∑ j : Index with i < j, (priceAt P i j:ℝ) := by
  unfold total
  simp only [sumN_eq,Nat.cast_sum]
  simp only [sum_filter]
  rw [sum_comm (s:=univ)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, (priceAt P i j:ℝ)) 16]
  refine sum_congr rfl fun j _ => ?_
  have e : ∑ i ∈ range 16, (if i < j.val then (priceAt P i j:ℝ) else 0) =
      ∑ i ∈ range j.val, (priceAt P i j:ℝ) := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← e, ← Fin.sum_univ_eq_sum_range (fun i => if i < j.val then (priceAt P i j:ℝ) else 0) 16]
  exact sum_congr rfl fun i _ => by rfl

theorem card_pairs :
    ∑ i : Index, ∑ _j : Index with i < _j, (1:ℝ) = 120 := by
  have h : ∑ i : Index, ∑ _j : Index with i < _j, (1:ℕ) = 120 := by decide
  exact_mod_cast h

theorem price_sum (P : ℕ) :
    ∑ i : Index, ∑ j : Index with i < j, price (priceAt P i j) =
       ((total P:ℝ) - 120*2^76)/2^36 := by
  rw [total_val, ← card_pairs]
  simp only [price, ← sum_div, sum_sub_distrib, sum_mul, one_mul]

theorem diag_val (F : ℕ) :
    (diagonal F:ℝ) = 80*2^34 + trace (realF F) := by
  unfold diagonal trace
  simp only [sumN_eq,Nat.cast_sum,gDigit_val,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem leaf_sound {T : ℕ → Table} {B R F P : ℕ}
    (ht : ∀ t, tableOK (T t) = true)
    (h : leafOK T B R F P = true) {x : Points} (hx : ∀ i, ‖x i‖ = 1) (inj : Function.Injective x)
    (hin : InRange T B R x) : 92911655303 / 10^9 < energy x := by
  have L := lower x hx (realF F) _ (pair_bound ht h hx inj hin)
  rw [price_sum] at L
  unfold leafOK at h
  rw [Bool.and_eq_true] at h
  have hh := h.1
  unfold budget at hh
  rw [Nat.blt_eq] at hh
  change (92911655303 <<< 66) + 1000000000*((120 <<< 76) + (diagonal F <<< 36)) <
    1000000000*(total P + (80 <<< 70)) at hh
  simp only [Nat.shiftLeft_eq] at hh
  have cast := (Nat.cast_lt (α:=ℝ)).mpr hh
  push_cast at cast
  rw [diag_val] at cast
  linarith

end N16.Zonal
