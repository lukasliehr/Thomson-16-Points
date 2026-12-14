module
public import N16.Zonal.Packed

/-! # The polynomial bound on an entire interval

The checked columns are evaluated at nonnegative Bernstein weights.
Their linear combination cancels the shifts needed for natural arithmetic.
-/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Zonal
open Finset

noncomputable def avg (x y : ℝ) (A B : ℕ) (f : ℕ → ℝ) : ℝ :=
  moment x y (fun k => f k * m1 D A B k)

theorem column_bound {T : Table} (ht : tableOK T = true) {s d : ℕ} (hs : s < 32)
    (hd : d < 6) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=1)
    (hr : (endpoint T s:ℝ)*x + (endpoint T (s+1):ℝ)*y = D*r) :
    avg x y (endpoint T s) (endpoint T (s+1)) (fun k => (row T d (12*s+k) : ℝ)) ≤
      2^36 * (D:ℝ)^11 * component r d := by
  have cmp := moment_mono hx hy (fun k hk => Table.entry_le ht hs hk hd)
  rw [moment_mul, component_identity D _ _ x y r h hr d hd] at cmp
  unfold avg
  linarith

theorem avg_score (T : Table) (H : ℕ → ℕ) (x y : ℝ) (s A B : ℕ) :
    avg x y A B (fun k => (score T H (12*s+k) : ℝ)) =
    avg x y A B (fun k => (row T 0 (12*s+k) : ℝ)) +
      ∑ d ∈ range 5, (H d:ℝ) * avg x y A B (fun k => (row T (d+1) (12*s+k) : ℝ)) := by
  unfold avg moment score
  push_cast
  simp only [add_mul, mul_add, sum_mul, mul_sum, sum_add_distrib]
  rw [sum_comm (s := range 5)]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_)
  ring

theorem combined {T : Table} {H : ℕ → ℕ} {s m l u : ℕ} {r : ℝ}
    (ht : tableOK T = true) (hv : boundOK T H m l u = true)
    (hs : l ≤ s) (hu : s < u) (hs' : s < 32)
    (hr₁ : (endpoint T s : ℝ) ≤ D*r) (hr₂ : (D:ℝ)*r ≤ endpoint T (s+1)) :
    (target H m:ℝ) * r ≤ 2^36 * (component r 0 + ∑ d ∈ range 5, H d * component r (d+1)) := by
  obtain ⟨x,y,hx,hy,h,hr⟩ := Table.segment ht hs' hr₁ hr₂
  let A := endpoint T s
  let B := endpoint T (s+1)
  have he : avg x y A B (fun _ => (target H m:ℝ)) = target H m * ((D:ℝ)^11 * r) := by
    unfold avg
    rw [moment_mul x y (target H m : ℝ), moment_1 D A B x y r h hr]
    ring
  have le : avg x y A B (fun _ => (target H m:ℝ)) ≤
      avg x y A B (fun k => (score T H (12*s+k) : ℝ)) := by
    refine moment_mono hx hy fun k hk => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (score_ok ht hv hs hu hk)
  rw [he,avg_score] at le
  have hsum : (∑ d ∈ range 5, (H d:ℝ) * avg x y A B (fun k => (row T (d+1) (12*s+k) : ℝ))) ≤
      2^36 * (D:ℝ)^11 * ∑ d ∈ range 5, H d * component r (d+1) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have h' := column_bound ht hs' (d:=d+1) (by have := mem_range.mp hd; omega) hx hy h hr
    exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (H d))).trans_eq (by ring)
  have a0 := column_bound ht hs' (d:=0) (by decide) hx hy h hr
  have z := le.trans (add_le_add a0 hsum)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (D:ℝ)^11 by norm_num [D])
  linarith

theorem segment_exists (T : Table) {l u : ℕ} (hl : l < u)
    {r : ℝ} (hr : (endpoint T l : ℝ) ≤ D*r) (hr' : (D:ℝ)*r ≤ endpoint T u) :
    ∃ s, l ≤ s ∧ s < u ∧ (endpoint T s:ℝ) ≤ D*r ∧ (D:ℝ)*r ≤ endpoint T (s+1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : (endpoint T u:ℝ) ≤ D*r
    · exact ⟨u,by omega,by omega,h,hr'⟩
    have hu : l < u := by
      by_contra hn
      obtain rfl : l = u := by omega
      exact h hr
    obtain ⟨s,a,b,c,d⟩ := ih hu (le_of_not_ge h)
    exact ⟨s,a,by omega,c,d⟩

noncomputable def price (m : ℕ) : ℝ := ((m:ℝ) - 2^76)/2^36

theorem interval {T : Table} {H : ℕ → ℕ} {m l u : ℕ} {r : ℝ} (hr : 0 < r)
    (ht : tableOK T = true) (hv : boundOK T H m l u = true)
    (hr₁ : (endpoint T l : ℝ) ≤ D*r) (hr₂ : (D:ℝ)*r ≤ endpoint T u) :
    price m ≤ 2^30 * (1/r) - 2 * ∑ d ∈ range 5, ((H d:ℝ)-2^34) * poly d (1-r^2/2) := by
  have key : l < u ∧ u ≤ 32 := by
    have hv' := hv
    unfold boundOK at hv'
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hv'
    exact hv'.1.1.1
  obtain ⟨s,hs,hu,a,b⟩ := segment_exists T key.1 hr₁ hr₂
  have z := combined ht hv hs hu (hu.trans_le key.2) a b
  rw [← mul_div_assoc, mul_one, le_sub_iff_add_le, le_div_iff₀ hr]
  unfold price
  simp only [target,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    component,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    mul_sub, sub_mul, sum_sub_distrib, ← mul_sum, ← sum_mul] at z ⊢
  simp only [sum_range_succ,sum_range_zero] at z ⊢
  linarith
end N16.Zonal
