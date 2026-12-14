module
public import N16.Analytic.Main
public import N16.Separation.Stationary
public import N16.Zonal.TreeSound
public import Certificates.Zonal.Grid

/-! # Domain restrictions for stationary configurations -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16

theorem Minimum.balanced {x : Family} (h : Minimum x) : Separation.Balanced x :=
  stationarity_inner h.1.1 h.1.2 (fun y hy hi => h.2 y ⟨hy,hi⟩)

theorem Minimum.cap {x : Family} (h : Minimum x) (i j : Fin 16) (ne : i ≠ j) :
    inner ℝ (x i) (x j) < 717/1000 :=
  Separation.stationary h.1.1 h.1.2 h.balanced h.sublevel i j ne

namespace Zonal
open Finset
open scoped RealInnerProductSpace

/-- This conclusion is used when neither open cap sees a common point.
The weak threshold convention also handles points on a box boundary. -/
def Gap (x : Points) : Prop :=
  ∀ i j, i ≠ j → (∀ k, k ≠ i → k ≠ j → ⟪x i, x k⟫ ≤ 3/10 ∨ ⟪x j, x k⟫ ≤ 3/10) →
    ⟪x i, x j⟫ < -(3/20) ∨ 1/2 < ⟪x i, x j⟫

noncomputable def lowerDot (n : ℕ) : ℝ :=
  180 * n / (1000 + 717 * ((n:ℝ)-1)) - 1

/-- The sum of n common neighbours has positive projection on the sum
of the two anchor points. The uniform cap controls its squared norm. -/
theorem common_bound {x : Points} (h : Minimum x) (i j : Index)
    (S : Finset Index) (hp : 0 < S.card)
    (hits : ∀ k ∈ S, 3/10 ≤ ⟪x i,x k⟫ ∧ 3/10 ≤ ⟪x j,x k⟫) :
    lowerDot S.card ≤ ⟪x i,x j⟫ := by
  let v := ∑ k ∈ S, x k
  let n : ℝ := S.card
  have hn : 0 < n := Nat.cast_pos.mpr hp
  have hu := h.1.1
  have hproj : n*(6/10) ≤ ⟪x i + x j,v⟫ := by
    unfold v
    rw [inner_sum]
    calc
      _ = ∑ _ ∈ S, (6/10 : ℝ) := by simp [n]
      _ ≤ _ := sum_le_sum fun k hk => by rw [inner_add_left]; linarith [(hits k hk).1,(hits k hk).2]
  have hnorm : ‖v‖^2 ≤ n * (1+(n-1)*(717/1000)) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold v
    rw [sum_inner]
    calc
      _ ≤ ∑ _ ∈ S, (1+(n-1)*(717/1000)) := by
        refine sum_le_sum fun k hk => ?_
        rw [inner_sum, ← add_sum_erase S _ hk, real_inner_self_eq_norm_sq, hu k, one_pow]
        refine add_le_add le_rfl ?_
        calc
          _ ≤ ∑ _ ∈ S.erase k, (717/1000:ℝ) :=
            sum_le_sum fun u hu' => (h.cap k u (ne_of_mem_erase hu').symm).le
          _ = _ := by
            rw [sum_const, nsmul_eq_mul,card_erase_of_mem hk,Nat.cast_sub hp,Nat.cast_one]
      _ = _ := by simp [n]; ring
  have hcs := real_inner_le_norm (x i + x j) v
  have bound := pow_le_pow_left₀ (show 0 ≤ n*(6/10) by positivity) (hproj.trans hcs) 2
  rw [mul_pow (‖x i + x j‖) ‖v‖] at bound
  have bound' := bound.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
  rw [norm_add_sq_real,hu i,hu j] at bound'
  unfold lowerDot
  change 180 * n / (1000 + 717 * (n-1)) - 1 ≤ _
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ hn
  linarith

noncomputable def lowDot (z : ℕ) : ℝ :=
  if z=0 ∨ z=9 then 3/10 else if z=1 then 1/2 else if z=2 then -1
  else if z=10 then 2/5 else lowerDot (z-2)

noncomputable def highDot (z : ℕ) : ℝ :=
  if z=0 ∨ z=1 ∨ z=10 then 717/1000 else if z=2 then -(3/20)
  else if z=9 then 2/5 else 3/10

theorem endpoint_limits (z : ℕ) (hz : z < 11) :
    ((endpoint (grid z) 0:ℝ) / D)^2 ≤ 2-2*highDot z ∧
    2-2*lowDot z ≤ ((endpoint (grid z) 32:ℝ) / D)^2 := by
  interval_cases z <;> norm_num [D,lowDot,highDot,lowerDot,grid,
    t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,endpoint,Nat.add_eq,Nat.mul_eq]

theorem interval_of_inner {x : Points} (hx : ∀ i, ‖x i‖ = 1) {i j : Index} {z : ℕ}
    (hz : z < 11) (hl : lowDot z ≤ ⟪x i,x j⟫) (hu : ⟪x i,x j⟫ ≤ highDot z) :
    (endpoint (grid z) 0:ℝ) ≤ D * ‖x i - x j‖ ∧
      (D:ℝ) * ‖x i - x j‖ ≤ endpoint (grid z) 32 := by
  obtain ⟨a,b⟩ := endpoint_limits z hz
  have he : ‖x i - x j‖ ^ 2 = 2-2*⟪x i,x j⟫ := by rw [norm_sub_sq_real,hx i,hx j];ring
  have hd : 0 < (D:ℝ) := by norm_num [D]
  constructor
  · rw [mul_comm, ← div_le_iff₀ hd]
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  · rw [mul_comm, ← le_div_iff₀ hd]
    exact le_of_sq_le_sq (by linarith) (by positivity)

theorem full_ranges : ∀ i j : Index, i < j → lo full i j = 0 ∧ hi full i j = 32 := by
  decide +kernel

theorem complete {B : ℕ} (proof : Closed grid B full) {x : Points} (hx : Minimum x)
    (ranges : ∀ i j : Index, i < j → tag B i j < 11 ∧
      lowDot (tag B i j) ≤ ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ ≤ highDot (tag B i j)) :
    U₀ < energy x := by
  apply proof.sound grid_ok hx.1.1 hx.1.2
  intro i j hij
  obtain ⟨a,b,c⟩ := ranges i j hij
  dsimp only
  rw [(full_ranges i j hij).1, (full_ranges i j hij).2]
  exact interval_of_inner hx.1.1 a b c
end Zonal
end N16
