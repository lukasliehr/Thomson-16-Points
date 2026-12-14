module
public import N16.Analytic.Symmetry
public import N16.Analytic.Main
public import Mathlib.Tactic.FinCases

/-! # Tetrahedral orbit, in the labeling used for the inner box -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
@[expose] public section
namespace N16
open Analytic LData Local

noncomputable def shape (d a b c : ℝ) : Rows :=
  ![![-a, b, -c],
    ![-b, c, -a],
    ![d, d, d],
    ![d, -d, -d],
    ![-d, -d, d],
    ![a, b, c],
    ![-c, a, -b],
    ![c, -a, -b],
    ![b, -c, -a],
    ![a, -b, -c],
    ![c, a, b],
    ![-c, -a, b],
    ![-b, -c, a],
    ![-a, -b, c],
    ![-d, d, -d],
    ![b, c, a]]

noncomputable def tetra (a b c : ℝ) : Family :=
  toE (shape (Real.sqrt (1 / 3)) a b c)

namespace Orbit
def turn : Equiv.Perm (Fin 16) where
  toFun := ![13, 12, 3, 2, 14, 9, 11, 10, 15, 5, 7, 6, 1, 0, 4, 8]
  invFun := ![13, 12, 3, 2, 14, 9, 11, 10, 15, 5, 7, 6, 1, 0, 4, 8]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def cycle : Equiv.Perm (Fin 16) where
  toFun := ![11, 13, 2, 14, 3, 10, 12, 1, 0, 6, 15, 8, 9, 7, 4, 5]
  invFun := ![8, 7, 2, 4, 14, 15, 9, 13, 11, 12, 5, 0, 6, 1, 3, 10]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def rotate : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

noncomputable def halfTurn : Action where
  σ := turn
  rot := Equiv.refl _
  s := fun i => if i = 0 then 1 else -1
  sign := by intro k; split <;> norm_num

noncomputable def thirdTurn : Action where
  σ := cycle
  rot := rotate
  s := fun _ => 1
  sign := by simp

theorem turn_ref : halfTurn.Preserves (rp dat) := by
  have h : ∀ i : Fin 16, ∀ k : Fin 3,
      gp dat (turn i) k = if k = 0 then gp dat i k else (gp dat i k).swap := by decide +kernel
  intro i k
  change rp dat (turn i) k = (if k = 0 then 1 else -1) * rp dat i k
  unfold rp Pz zr
  rw [h]
  split
  · ring
  · simp only [Prod.fst_swap, Prod.snd_swap]; ring

theorem cycle_ref : thirdTurn.Preserves (rp dat) := by
  have h : ∀ i : Fin 16, ∀ k : Fin 3, gp dat (cycle i) k = gp dat i (rotate k) := by decide +kernel
  intro i k
  change rp dat (cycle i) k = 1 * rp dat i (rotate k)
  unfold rp Pz
  rw [h, one_mul]

theorem orbit_eq {Z : Rows} (h : NearP (rp dat) (toN Z)) (hm : CriticalPoint Z) :
    Z = shape (Z 2 0) (Z 5 0) (Z 5 1) (Z 5 2) := by
  have ht (i : Fin 16) (k : Fin 3) : Z (turn i) k = (if k = 0 then 1 else -1) * Z i k :=
    halfTurn.inherited quadratic constants turn_ref h hm i k
  have hc (i : Fin 16) (k : Fin 3) : Z (cycle i) k = Z i (rotate k) := by
    have := thirdTurn.inherited quadratic constants cycle_ref h hm i k
    exact this.trans (one_mul _)
  have e2 : Z 2 = ![Z 2 0, Z 2 0, Z 2 0] := by
    funext k
    fin_cases k
    · rfl
    · exact hc 2 1
    · exact (hc 2 0).symm
  have e5 : Z 5 = ![Z 5 0, Z 5 1, Z 5 2] := by funext k; fin_cases k <;> rfl
  have e3 : Z 3 = ![Z 2 0, -Z 2 0, -Z 2 0] := by
    funext k
    change Z (turn 2) k = _
    rw [ht, e2]
    fin_cases k <;> norm_num <;> rfl
  have e9 : Z 9 = ![Z 5 0, -Z 5 1, -Z 5 2] := by
    funext k
    change Z (turn 5) k = _
    rw [ht, e5]
    fin_cases k <;> norm_num <;> rfl
  have e10 : Z 10 = ![Z 5 2, Z 5 0, Z 5 1] := by
    funext k
    change Z (cycle 5) k = _
    rw [hc, e5]
    fin_cases k <;> rfl
  have e14 : Z 14 = ![-Z 2 0, Z 2 0, -Z 2 0] := by
    funext k
    change Z (cycle 3) k = _
    rw [hc, e3]
    fin_cases k <;> rfl
  have e6 : Z 6 = ![-Z 5 2, Z 5 0, -Z 5 1] := by
    funext k
    change Z (cycle 9) k = _
    rw [hc, e9]
    fin_cases k <;> rfl
  have e7 : Z 7 = ![Z 5 2, -Z 5 0, -Z 5 1] := by
    funext k
    change Z (turn 10) k = _
    rw [ht, e10]
    fin_cases k <;> norm_num <;> rfl
  have e15 : Z 15 = ![Z 5 1, Z 5 2, Z 5 0] := by
    funext k
    change Z (cycle 10) k = _
    rw [hc, e10]
    fin_cases k <;> rfl
  have e4 : Z 4 = ![-Z 2 0, -Z 2 0, Z 2 0] := by
    funext k
    change Z (turn 14) k = _
    rw [ht, e14]
    fin_cases k <;> norm_num <;> rfl
  have e11 : Z 11 = ![-Z 5 2, -Z 5 0, Z 5 1] := by
    funext k
    change Z (turn 6) k = _
    rw [ht, e6]
    fin_cases k <;> norm_num <;> rfl
  have e12 : Z 12 = ![-Z 5 1, -Z 5 2, Z 5 0] := by
    funext k
    change Z (cycle 6) k = _
    rw [hc, e6]
    fin_cases k <;> rfl
  have e1 : Z 1 = ![-Z 5 1, Z 5 2, -Z 5 0] := by
    funext k
    change Z (cycle 7) k = _
    rw [hc, e7]
    fin_cases k <;> rfl
  have e8 : Z 8 = ![Z 5 1, -Z 5 2, -Z 5 0] := by
    funext k
    change Z (turn 15) k = _
    rw [ht, e15]
    fin_cases k <;> norm_num <;> rfl
  have e13 : Z 13 = ![-Z 5 0, -Z 5 1, Z 5 2] := by
    funext k
    change Z (cycle 1) k = _
    rw [hc, e1]
    fin_cases k <;> rfl
  have e0 : Z 0 = ![-Z 5 0, Z 5 1, -Z 5 2] := by
    funext k
    change Z (cycle 8) k = _
    rw [hc, e8]
    fin_cases k <;> rfl
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11
  · exact e12
  · exact e13
  · exact e14
  · exact e15

theorem close {Z : Rows} (h : NearP (rp dat) (toN Z)) (i : Fin 16) (k : Fin 3) :
    |Z i k - rp dat i k| ≤ 5 / 10 ^ 6 := by
  have hc := h.close i i.isLt
  have hk := sq_le_dot_self (fun l => toN Z i l - rp dat i l) k.isLt
  simp only [toN_apply] at hk
  exact abs_le_of_sq_le_sq (le_trans (hk.trans hc) (by norm_num)) (by norm_num)

theorem identify_critical {Z : Rows} (h : NearP (rp dat) (toN Z)) (hm : CriticalPoint Z) :
    toE Z = tetra (Z 5 0) (Z 5 1) (Z 5 2) := by
  have hz : OnSphere Z := (onSphere_iff_dot Z).mpr h.sph
  have e := orbit_eq h hm
  have base : Z 2 = ![Z 2 0, Z 2 0, Z 2 0] := congrFun e 2
  have norm := hz 2
  rw [Fin.sum_univ_three, base] at norm
  change Z 2 0 ^ 2 + Z 2 0 ^ 2 + Z 2 0 ^ 2 = 1 at norm
  have near := (abs_le.mp (close h 2 0)).1
  change -(5 / 10 ^ 6 : ℝ) ≤ Z 2 0 - rp dat 2 0 at near
  have value : gp dat 2 0 = (665639541039271463,0) := by decide +kernel
  have pos : (1:ℝ) / 2 < rp dat 2 0 := by
    unfold rp Pz
    rw [value, zr_pair]
    norm_num
  have root : Z 2 0 = Real.sqrt (1/3) := by
    have hn : 0 < Z 2 0 := by linarith
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1 / 3 by norm_num), Real.sqrt_nonneg (1/3 : ℝ)]
  rw [root] at e
  exact congrArg toE e

theorem identify {Z : Rows} (h : NearP (rp dat) (toN Z)) (hm : Minimum (toE Z)) :
    toE Z = tetra (Z 5 0) (Z 5 1) (Z 5 2) :=
  identify_critical h (critical_global quadratic constants ((onSphere_iff_dot Z).mpr h.sph)
    (ofE_min hm) h)

end Orbit
end N16
