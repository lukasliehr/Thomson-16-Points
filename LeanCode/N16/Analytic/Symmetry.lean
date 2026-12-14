module
public import N16.Analytic.Euclidean

/-!
# Symmetries inherited by the aligned minimizer

The two generators needed for the tetrahedron are signed permutations of
coordinates. The same proof works for every such symmetry of the reference.
-/
@[expose] public section
namespace N16.Analytic
open Finset N16.Local

abbrev Rows := Fin 16 → Fin 3 → ℝ
structure Action where
  σ : Equiv.Perm (Fin 16)
  rot : Equiv.Perm (Fin 3)
  s : Fin 3 → ℝ
  sign : ∀ k, s k * s k = 1

/-- Vanishing tangential component of every Coulomb force. -/
def CriticalPoint (Z : Rows) : Prop :=
  ∀ i, i < 16 → ∀ k, k < 3 → frc (toN Z) (alpha (toN Z)) i k =
    dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k

namespace Action
variable (g : Action)
def act (Z : Rows) : Rows := fun i k => g.s k * Z (g.σ.symm i) (g.rot k)
def Preserves (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ (i : Fin 16) (k : Fin 3), p (g.σ i) k = g.s k * p i (g.rot k)
theorem sq (k : Fin 3) (a : ℝ) : (g.s k * a) ^ 2 = a ^ 2 := by
  rw [mul_pow, pow_two (g.s k), g.sign, one_mul]

theorem sphere {Z : Rows} (hZ : OnSphere Z) : OnSphere (g.act Z) := by
  intro i
  simp only [act, g.sq]
  exact ((Equiv.sum_comp g.rot (fun j => Z (g.σ.symm i) j ^ 2))).trans (hZ _)

theorem energy_act (Z : Rows) : coordEnergy (g.act Z) = coordEnergy Z := by
  rw [← energy_comp_perm Z g.σ.symm]
  unfold coordEnergy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : ∑ k, (g.act Z i k - g.act Z j k)^2 =
      ∑ k, (Z (g.σ.symm i) k - Z (g.σ.symm j) k)^2 := by
    simp only [act, ← mul_sub, g.sq]
    exact Equiv.sum_comp g.rot (fun k => (Z (g.σ.symm i) k - Z (g.σ.symm j) k)^2)
  rw [h]

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

theorem norm_perm (hp : g.Preserves p) (i : Fin 16) : nrm p (g.σ i) = nrm p i := by
  unfold nrm
  congr 1
  unfold dot
  rw [← sum_fin3, ← sum_fin3]
  unfold Preserves at hp
  simp only [hp, ← pow_two, g.sq]
  exact Equiv.sum_comp g.rot (fun k => p i k ^ 2)

theorem near_act (hp : g.Preserves p) {Z : Rows} (h : NearP p (toN Z)) :
    NearP p (toN (g.act Z)) := by
  refine ⟨(onSphere_iff_dot _).mp (g.sphere ((onSphere_iff_dot Z).mpr h.sph)), ?_, ?_⟩
  · intro j hj
    suffices ∀ i : Fin 16,
        dot (fun k => toN (g.act Z) (g.σ i) k - p (g.σ i) k)
          (fun k => toN (g.act Z) (g.σ i) k - p (g.σ i) k) ≤ 25 / 10 ^ 12 by
      have hh := this (g.σ.symm ⟨j,hj⟩)
      simpa only [Equiv.apply_symm_apply] using hh
    intro i
    unfold Preserves at hp
    have old := h.close i i.isLt
    unfold dot at old ⊢
    rw [← sum_fin3] at old ⊢
    simp only [toN_apply, act, Equiv.symm_apply_apply, hp, ← mul_sub, ← pow_two, g.sq] at old ⊢
    exact le_of_eq_of_le (Equiv.sum_comp g.rot (fun k => (Z i k - p i k) ^ 2)) old
  · have eq : ∀ k l : Fin 3,
        (∑ i ∈ range 16, scl p (toN (g.act Z)) i k * p i l) =
          g.s k * g.s l * ∑ i ∈ range 16, scl p (toN Z) i (g.rot k) * p i (g.rot l) := by
      intro k l
      rw [← sum_fin16, ← sum_fin16, ← Equiv.sum_comp g.σ, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold scl
      rw [g.norm_perm hp, hp, toN_apply, toN_apply]
      simp only [act, Equiv.symm_apply_apply]
      ring
    intro k l hk hl
    have aux (i j : Fin 3) :
        (∑ a ∈ range 16, scl p (toN (g.act Z)) a i * p a j) =
        ∑ a ∈ range 16, scl p (toN (g.act Z)) a j * p a i := by
      rw [eq, eq, h.gauge (g.rot i) (g.rot j) (g.rot i).isLt (g.rot j).isLt, mul_comm (g.s i)]
    exact aux ⟨k,hk⟩ ⟨l,hl⟩

theorem inherited (G : G7 p a b c K) (hK : CK K) (hp : g.Preserves p)
    {Z : Rows} (h : NearP p (toN Z)) (crit : CriticalPoint Z) (i : Fin 16) (k : Fin 3) :
    Z (g.σ i) k = g.s k * Z i (g.rot k) := by
  have sph := (onSphere_iff_dot _).mpr h.sph
  have ha := g.near_act hp h
  have le : En (toN (g.act Z)) ≤ En (toN Z) := by
    rw [← energy_eq_En _ (g.sphere sph), ← energy_eq_En _ sph, g.energy_act]
  have val := unique G hK h ha crit le (g.σ i) (g.σ i).isLt k k.isLt
  rw [toN_apply, toN_apply] at val
  simpa only [act, Equiv.symm_apply_apply] using val.symm
end Action
end N16.Analytic
