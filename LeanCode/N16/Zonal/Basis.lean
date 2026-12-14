module
public import N16.Zonal.Bernstein
public import N16.Zonal.Bound

/-! # Exact interpolation identities for the five harmonic degrees -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
@[expose] public section
namespace N16.Zonal
open Finset CAP.Wsos

noncomputable def moment (x y : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range 12, x ^ (11-k) * y ^ k * f k

theorem moment_0 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m0 D A B k : ℝ)) = D^11 * r^0 := by
  calc
    _ = (D:ℝ)^11 * (A*x+B*y)^0 * (x+y)^11 := by
      norm_num [moment, sum_range_succ, m0]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_1 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m1 D A B k : ℝ)) = D^11 * r^1 := by
  calc
    _ = (D:ℝ)^10 * (A*x+B*y)^1 * (x+y)^10 := by
      norm_num [moment, sum_range_succ, m1]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_3 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m3 D A B k : ℝ)) = D^11 * r^3 := by
  calc
    _ = (D:ℝ)^8 * (A*x+B*y)^3 * (x+y)^8 := by
      norm_num [moment, sum_range_succ, m3]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_5 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m5 D A B k : ℝ)) = D^11 * r^5 := by
  calc
    _ = (D:ℝ)^6 * (A*x+B*y)^5 * (x+y)^6 := by
      norm_num [moment, sum_range_succ, m5]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_7 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m7 D A B k : ℝ)) = D^11 * r^7 := by
  calc
    _ = (D:ℝ)^4 * (A*x+B*y)^7 * (x+y)^4 := by
      norm_num [moment, sum_range_succ, m7]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_9 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m9 D A B k : ℝ)) = D^11 * r^9 := by
  calc
    _ = (D:ℝ)^2 * (A*x+B*y)^9 * (x+y)^2 := by
      norm_num [moment, sum_range_succ, m9]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_11 (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) :
    moment x y (fun k => (m11 D A B k : ℝ)) = D^11 * r^11 := by
  calc
    _ = (D:ℝ)^0 * (A*x+B*y)^11 * (x+y)^0 := by
      norm_num [moment, sum_range_succ, m11]
      ring
    _ = _ := by rw [hr,h]; ring

theorem moment_add (x y : ℝ) (f g : ℕ → ℝ) :
    moment x y (fun k => f k + g k) = moment x y f + moment x y g := by
  simp only [moment, mul_add, sum_add_distrib]

theorem moment_sub (x y : ℝ) (f g : ℕ → ℝ) :
    moment x y (fun k => f k - g k) = moment x y f - moment x y g := by
  simp only [moment, mul_sub, sum_sub_distrib]

theorem moment_mul (x y a : ℝ) (f : ℕ → ℝ) :
    moment x y (fun k => a * f k) = a * moment x y f := by
  unfold moment
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

noncomputable def component (r : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 2^30 + r * (2^40 + 2^35 * ∑ l ∈ range 5, poly l (1-r^2/2))
  else r * (4 - 2 * poly (d-1) (1-r^2/2))

theorem component_identity (D A B : ℕ) (x y r : ℝ)
    (h : x+y=1) (hr : (A:ℝ)*x+B*y=D*r) (d : ℕ) (hd : d < 6) :
    moment x y (fun k => (pos D A B k d : ℝ) - neg D A B k d) =
      128 * (D:ℝ)^11 * component r d := by
  have h0 := moment_0 D A B x y r h hr
  have h1 := moment_1 D A B x y r h hr
  have h3 := moment_3 D A B x y r h hr
  have h5 := moment_5 D A B x y r h hr
  have h7 := moment_7 D A B x y r h hr
  have h9 := moment_9 D A B x y r h hr
  have h11 := moment_11 D A B x y r h hr
  have hz : moment x y (fun _ => 0) = 0 := by simp [moment]
  interval_cases d <;>
    simp only [pos, neg, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat,
      moment_sub, moment_add, moment_mul, hz, h0, h1, h3, h5, h7, h9, h11] <;>
    norm_num [component, sum_range_succ, poly, qV, qPair, Nat.factorial] <;> ring

end N16.Zonal
