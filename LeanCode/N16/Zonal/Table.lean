module
public import N16.Zonal.Kernel
public import N16.Zonal.Basis
public import CAP.UniPos.Packed

/-! # From integer table entries to bounds on a real segment -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Zonal
open Finset CAP CAP.Wsos

theorem Table.step_pos {T : Table} (h : tableOK T = true) : 0 < T.step := by
  simp only [tableOK, Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1.1

theorem Table.width {T : Table} (h : tableOK T = true) {d : ℕ} (hd : d < 6) :
    T.col d < 2 ^ (80*384) := by
  simp only [tableOK, Bool.and_eq_true] at h
  have t := (allN_iff _ _).mp h.1.2 d hd
  rw [Nat.blt_eq] at t
  change T.col d < 1 <<< (80*384) at t
  rwa [Nat.one_shiftLeft] at t

theorem Table.entry {T : Table} (h : tableOK T = true) {s k d : ℕ}
    (hs : s < 32) (hk : k < 12) (hd : d < 6) :
    entryOK T s k d = true := by
  simp only [tableOK, Bool.and_eq_true] at h
  exact (allN_iff _ _).mp ((allN_iff _ _).mp ((allN_iff _ _).mp h.2 s hs) k hk) d hd

theorem Table.size {T : Table} (h : tableOK T = true) {j d : ℕ}
    (hj : j < 384) (hd : d < 6) : row T d j < 2 ^ (if d = 0 then 77 else 39) := by
  have t := Table.entry h (s:=j/12) (k:=j%12) (by omega) (by omega) hd
  unfold entryOK at t
  rw [Bool.and_eq_true] at t
  have z := t.1
  change Nat.blt (row T d (12 * (j / 12) + j % 12)) (Nat.shiftLeft 1 (cond (Nat.beq d 0) 77 39)) = true at z
  rw [Nat.blt_eq, Nat.div_add_mod] at z
  cases d <;> exact z

theorem moment_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {f g : ℕ → ℝ}
    (h : ∀ i, i < 12 → f i ≤ g i) : moment x y f ≤ moment x y g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (by positivity)

theorem moment_sum (x y : ℝ) (f : ℕ → ℕ → ℝ) :
    moment x y (fun k => ∑ i ∈ range 5, f i k) = ∑ i ∈ range 5, moment x y (f i) := by
  unfold moment
  simp only [mul_sum]
  rw [sum_comm]

/-- Every checked row gives a lower bound for its unnormalized Bernstein coefficient. -/
theorem Table.entry_le {T : Table} (h : tableOK T = true) {s k d : ℕ}
    (hs : s < 32) (hk : k < 12) (hd : d < 6) :
    (row T d (12*s+k) : ℝ) * m1 D (endpoint T s) (endpoint T (s+1)) k ≤
      (2^36 / 128 : ℝ) * ((pos D (endpoint T s) (endpoint T (s+1)) k d : ℝ) -
        neg D (endpoint T s) (endpoint T (s+1)) k d) := by
  have hh := Table.entry h hs hk hd
  unfold entryOK at hh
  rw [Bool.and_eq_true] at hh
  have e := hh.2
  rw [Nat.ble_eq] at e
  change row T d (12*s+k) * (128*m1 D (endpoint T s) (endpoint T (s+1)) k) +
    (neg D (endpoint T s) (endpoint T (s+1)) k d <<< 36) ≤
    (pos D (endpoint T s) (endpoint T (s+1)) k d <<< 36) at e
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at e
  have er := (Nat.cast_le (α := ℝ)).mpr e
  push_cast at er
  linarith

theorem Table.segment {T : Table} (h : tableOK T = true) {s : ℕ} (hs : s < 32)
    {r : ℝ} (hl : (endpoint T s : ℝ) ≤ D*r) (hu : (D:ℝ)*r ≤ endpoint T (s+1)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=1 ∧
      (endpoint T s : ℝ)*x + (endpoint T (s+1) : ℝ)*y = D*r := by
  set a := (endpoint T s : ℝ)
  set b := (endpoint T (s+1) : ℝ)
  have he : a < b := by
    have := Table.step_pos h
    have h' : endpoint T s < endpoint T (s+1) := by
      change T.left + T.step*s < T.left + T.step*(s+1)
      rw [Nat.mul_succ]
      omega
    exact Nat.cast_lt.mpr h'
  have hb : 0 < b-a := by linarith
  refine ⟨(b-D*r)/(b-a), (D*r-a)/(b-a), div_nonneg (by linarith) hb.le,
    div_nonneg (by linarith) hb.le, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

end N16.Zonal
