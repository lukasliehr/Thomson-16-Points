module

public import N16.Cover.Sound
public import N16.Analytic.Main

/-!
# From rational covers and energy inequalities to localization

The finite box checks do not prove an energy bound. This file spells out
which inequalities suffice and propagates the permutations of all labels
through the minimizer and the penalized-energy statements.
-/

@[expose] public section

namespace N16.Cover
open N16.Analytic N16.LData

/-- A bound for the full valid box, including noncritical configurations. -/
def Exclusion (b : Box) : Prop :=
  ∀ X : Family, Valid X → InBox b X → U₀ < energy X

/-- The weaker form suffices when a stationary inequality is used. -/
def MinExclusion (b : Box) : Prop :=
  ∀ X : Family, Minimum X → InBox b X → U₀ < energy X

/-- The penalty must use the same centers as the local comparison theorem. -/
def Sharp (b : Box) : Prop :=
  ∀ X : Family, Valid X → InBox b X → L < energy X - 3 / 1000 * gramError τ X

def HasBranch (W : Box) : Prop :=
  ∀ X : Family, Minimum X → ∃ σ : Equiv.Perm (Fin 16), InBox W (X ∘ σ)

abbrev CellGroup := Box × List Box

def GroupCovers (groups : List CellGroup) : Prop :=
  ∀ p ∈ groups, ∀ {X : Family}, InBox p.1 X → Covered p.2 X

def GroupBounds (groups : List CellGroup) : Prop :=
  ∀ p ∈ groups, ∀ b ∈ p.2, MinExclusion b

def InNamed (W : Box) (groups : List CellGroup) (X : Family) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16),
    InBox W (X ∘ σ) ∨ ∃ p ∈ groups, InBox p.1 (X ∘ σ)

theorem relabel_congruent (X : Family) (σ : Equiv.Perm (Fin 16)) : Congruent (X ∘ σ) X :=
  ⟨LinearIsometryEquiv.refl ℝ Point, σ, fun _ => rfl⟩

theorem relabel_minimum {X : Family} (h : Minimum X) (σ : Equiv.Perm (Fin 16)) :
    Minimum (X ∘ σ) :=
  minimum_congr (relabel_congruent X σ) h

theorem Exclusion.for_minimum {b : Box} (h : Exclusion b) : MinExclusion b :=
  fun X hX => h X hX.1

theorem singleton_cover {X : Family} {b : Box} (h : InBox b X) : Covered [b] X :=
  ⟨Equiv.refl _, b, List.mem_singleton_self _, h⟩

theorem eliminate_groups {W : Box} {groups : List CellGroup}
    (hc : GroupCovers groups) (hb : GroupBounds groups)
    (hn : ∀ X, Minimum X → InNamed W groups X) : HasBranch W := by
  intro X hx
  obtain ⟨σ, hw | ⟨p, hp, hi⟩⟩ := hn X hx
  · exact ⟨σ, hw⟩
  · obtain ⟨ρ, b, hm, hbox⟩ := hc p hp hi
    have hg := relabel_minimum (relabel_minimum hx σ) ρ
    exact False.elim ((hb p hp b hm _ hg hbox).not_ge hg.sublevel)

/-- Move a minimizer into W and apply the cover there. Excluded cells
are impossible. The other cell yields the error estimate in its own labeling. -/
theorem penalty_of_cover {W N : Box} {outer : List Box}
    (cover : ∀ {X : Family}, InBox W X → Covered (N :: outer) X)
    (branch : HasBranch W) (excluded : ∀ b ∈ outer, MinExclusion b)
    (sharp : Sharp N) : PenalizedLocalization := by
  intro X hx
  obtain ⟨σ, hw⟩ := branch X hx
  obtain ⟨ρ, b, hm, hb⟩ := cover hw
  have hg := relabel_minimum (relabel_minimum hx σ) ρ
  rcases List.mem_cons.mp hm with rfl | ho
  · refine ⟨ρ.trans σ, ?_⟩
    have h := sharp _ hg.1 hb
    rw [congruent_energy (relabel_congruent (X ∘ σ) ρ),
      congruent_energy (relabel_congruent X σ)] at h
    exact h
  · exact False.elim ((excluded b ho _ hg hb).not_ge hg.sublevel)

end N16.Cover
