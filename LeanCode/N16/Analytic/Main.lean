module
public import N16.Analytic.Euclidean
public import Certificates.Upper.Bound
public import Certificates.Local.Bounds
public import N16.Separation.Initial

/-!
# Global reductions for sixteen charges

The assertions of this file are independent of any proposed numerical solver.
In particular the statement of `local_comparison` has the Gram hypothesis
on both configurations. The reduction `solution_of_localization` isolates
precisely the additional global implication needed for uniqueness.
-/

@[expose] public section
namespace N16

open Analytic LData Local

noncomputable def U : ℝ := 92911655302545 / 10 ^ 12
noncomputable def U₀ : ℝ := 92911655303 / 10 ^ 9
noncomputable def L : ℝ := 9291165530254478 / 10 ^ 14

/-- This configuration may be relabelled to fit the local Gram neighbourhood. -/
def InTube (X : Family) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16), gramError τ (X ∘ σ) < 74 / 10 ^ 12

def Localization : Prop := ∀ X, Minimum X → InTube X

/-- A sharper form of the localization requirement from the inner inequality. -/
def PenalizedLocalization : Prop :=
  ∀ X, Minimum X → ∃ σ : Equiv.Perm (Fin 16),
    L < energy X - 3 / 1000 * gramError τ (X ∘ σ)

/-- Global existence for the collision-free Coulomb problem. -/
theorem exists_global : ∃ X, Minimum X := by
  obtain ⟨X,hx,hi,_,hmin⟩ := exists_minimizer Upper.separation.unit Upper.separation.inj
  exact ⟨X, ⟨hx, hi⟩, fun Y hY => hmin Y hY.1 hY.2⟩

theorem Minimum.energy_le {X : Family} (h : Minimum X) : energy X ≤ U :=
  (h.2 Upper.competitor ⟨Upper.separation.unit, Upper.separation.inj⟩).trans Upper.sublevel

theorem Minimum.sublevel {X : Family} (h : Minimum X) : energy X ≤ U₀ :=
  h.energy_le.trans (by norm_num [U, U₀])

theorem Minimum.separation {X : Family} (h : Minimum X) :
    ∀ i j, i ≠ j → inner ℝ (X i) (X j) < 4/5 :=
  Separation.initial h.1.1 h.1.2 h.sublevel

theorem Minimum.equilibrium {X : Family} (h : Minimum X) (i : Fin 16) :
    (∑ j : Fin 16 with j ≠ i, (‖X i - X j‖ ^ 3)⁻¹ • (X j - inner ℝ (X i) (X j) • X i)) = 0 :=
  stationarity h.1.1 h.1.2 (fun Y hu hi => h.2 Y ⟨hu,hi⟩) i

theorem local_comparison {X Y : Family} (hX : Minimum X) (hY : Valid Y)
    (hE : energy Y ≤ energy X) (hx : InTube X) (hy : InTube Y) : Congruent Y X :=
  rigidity_of_error quadratic constants centers hX hY hE hx hy

theorem localization_of_penalty (h : PenalizedLocalization) : Localization := by
  intro X hx
  obtain ⟨σ,hs⟩ := h X hx
  refine ⟨σ,?_⟩
  have hb := hx.energy_le
  unfold L at hs
  unfold U at hb
  linarith

theorem lower_of_penalty (h : PenalizedLocalization) {X : Family} (hx : Minimum X) :
    L < energy X := by
  obtain ⟨σ,hs⟩ := h X hx
  have hp : 0 ≤ gramError τ (X ∘ σ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem unique_of_localization (h : Localization) {X Y : Family} (hx : Minimum X)
    (hy : Minimum Y) : Congruent Y X :=
  local_comparison hx hy.1 (hy.2 _ hx.1) (h X hx) (h Y hy)

/-- If every minimizer lies in the Gram neighbourhood, an aligned copy of
one of them is within five millionths of the dyadic reference per point. -/
theorem solution_of_localization (h : Localization) :
    ∃ Z : Family, Minimum Z ∧
      (∀ i k, |Z i k - rp dat i k| ≤ 5 / 10 ^ 6) ∧
      ∀ Y, Valid Y → (energy Y = energy Z ↔ Congruent Y Z) := by
  obtain ⟨X,hx⟩ := exists_global
  obtain ⟨z,hz,hn⟩ := near_of_relabel quadratic constants centers hx.1 (h X hx)
  have hm := minimum_congr hz hx
  refine ⟨toE z,hm,?_,?_⟩
  · intro i k
    have hc := hn.close i i.isLt
    have hk := sq_le_dot_self (fun l => toN z i l - rp dat i l) k.isLt
    simp only [toN_apply] at hk
    change |z i k - rp dat i k| ≤ _
    exact abs_le_of_sq_le_sq (le_trans (hk.trans hc) (by norm_num)) (by norm_num)
  · intro Y hy
    refine ⟨fun hEq => ?_,congruent_energy⟩
    exact unique_of_localization h hm ⟨hy, fun A hA => hEq.le.trans (hm.2 _ hA)⟩

end N16
