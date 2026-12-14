module
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Bernstein evaluation and right subdivision at the midpoint -/
@[expose] public section
namespace N16.Separation.Net
open Finset
noncomputable section

def weight (d : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  (d.choose i : ℝ) * u^i * (1-u)^(d-i)

def bern (d : ℕ) (u : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (d+1), weight d u i * v i

theorem weight_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (d i : ℕ) :
    0 ≤ weight d u i := by
  have : 0 ≤ 1-u := by linarith
  unfold weight; positivity

theorem bern_mono {d : ℕ} {u : ℝ} {v w : ℕ → ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : ∀ i ≤ d, v i ≤ w i) :
    bern d u v ≤ bern d u w := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (weight_nonneg hu hu' _ _)

theorem bern_congr {d : ℕ} {u : ℝ} {v w : ℕ → ℝ} (h : ∀ i ≤ d, v i = w i) :
    bern d u v = bern d u w := by
  exact sum_congr rfl fun i hi => congrArg (weight d u i * ·)
    (h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))

@[simp] theorem bern_zero (u : ℝ) (v : ℕ → ℝ) : bern 0 u v = v 0 := by
  simp [bern,weight]

theorem bern_succ (n : ℕ) (u : ℝ) (v : ℕ → ℝ) :
    bern (n+1) u v = (1-u)*bern n u v + u*bern n u (fun i => v (i+1)) := by
  have key (i : ℕ) (hi : i < n+1) :
      weight (n+1) u (i+1) = (1-u)*weight n u (i+1) + u*weight n u i := by
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl|hlt
    · simp [weight, pow_succ,mul_comm]
    · unfold weight
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ u,
        show n-i=n-(i+1)+1 by omega, pow_succ (1-u)]
      ring
  have last : ∑ i ∈ range (n+1), weight n u (i+1) * v (i+1) =
      bern n u v - weight n u 0 * v 0 := by
    have e := sum_range_succ' (fun i => weight n u i * v i) (n+1)
    rw [sum_range_succ] at e
    have z : weight n u (n+1) = 0 := by simp [weight]
    rw [z,zero_mul,add_zero] at e
    unfold bern
    linarith
  have q : ∑ i ∈ range (n+1), weight (n+1) u (i+1)*v (i+1) =
      (1-u)*(∑ i ∈ range (n+1),weight n u (i+1)*v (i+1)) +
        u*bern n u (fun i => v (i+1)) := by
    unfold bern
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [key i (mem_range.mp hi)]
    ring
  have ini : weight (n+1) u 0 = (1-u)*weight n u 0 := by simp [weight,pow_succ,mul_comm]
  unfold bern at *
  rw [sum_range_succ', q, last, ini]
  ring

theorem bern_half (n : ℕ) (u : ℝ) (v : ℕ → ℝ) :
    bern n u (fun i => (v i + v (i+1))/2) =
      (bern n u v + bern n u (fun i => v (i+1)))/2 := by
  unfold bern
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem bern_avg (n : ℕ) (v : ℕ → ℝ) :
    bern n (1/2) (fun i => (v i + v (i+1))/2) = bern (n+1) (1/2) v := by
  rw [bern_succ,bern_half]
  ring

theorem bern_rev (d : ℕ) (u : ℝ) (v : ℕ → ℝ) :
    bern d u (fun i => v (d-i)) = bern d (1-u) v := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [bern_succ,bern_succ]
    have eq : bern d u (fun i => v (d+1-i)) = bern d u (fun i => v (d-i+1)) :=
      bern_congr fun i hi => by rw [show d+1-i = d-i+1 by omega]
    rw [eq,ih (fun i => v (i+1))]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih]
    ring

def right (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ := bern (n-i) (1/2) (fun j => v (i+j))

theorem bern_right (d : ℕ) (u : ℝ) (v : ℕ → ℝ) :
    bern d u (right d v) = bern d ((1+u)/2) v := by
  induction d generalizing v with
  | zero => simp [right]
  | succ d ih =>
    have e : bern d u (right (d+1) v) =
        bern d u (right d (fun i => (v i+v (i+1))/2)) := by
      refine bern_congr fun i hi => ?_
      unfold right
      rw [show d+1-i=d-i+1 by omega, ←bern_avg]
      simp only [Nat.add_assoc]
    have e' : (fun i => right (d+1) v (i+1)) = right d (fun i => v (i+1)) := by
      funext i
      unfold right
      simp only [Nat.succ_sub_succ_eq_sub,Nat.add_right_comm i 1]
    rw [bern_succ,bern_succ,e,e',ih,ih,bern_half]
    ring

end
end N16.Separation.Net
