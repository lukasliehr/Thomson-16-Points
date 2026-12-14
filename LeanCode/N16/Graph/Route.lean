module

public import N16.Cover.Route
public import N16.Graph.Catalogue

/-!
# Graph labels and the reduction to named cells

The catalogue hypothesis concerns only the graph at threshold 3/10.
A separate upper bound is needed to pass from edges to the closed energy
boxes. A nonedge has product strictly below 3/10, so membership in its
closed interval also follows at once.
-/

@[expose] public section

namespace N16.Graph
open N16.Cover

def HasKey (k : ℕ) (X : Family) : Prop :=
  ∀ i j : Fin 16, i ≠ j → (edge k i j = true ↔ 3 / 10 ≤ inner ℝ (X i) (X j))

def Capped (X : Family) : Prop :=
  ∀ i j : Fin 16, i ≠ j → inner ℝ (X i) (X j) ≤ 19 / 25

def Enumerates (catalogue : List ℕ) : Prop :=
  ∀ X, Minimum X → ∃ σ : Equiv.Perm (Fin 16), ∃ k ∈ catalogue, HasKey k (X ∘ σ)

def Bounds (s : Finset ℕ) : Prop :=
  ∀ k ∈ s, ∀ X, Minimum X → HasKey k X → U₀ < energy X

/-- A positive label check supplies an actual permutation into the prescribed box. -/
theorem label_sound {k g r : ℕ} {B : Box} {X : Family}
    (h : labelOk B k g r = true) (hu : ∀ i, ‖X i‖ = 1) (ht : Capped X) (hk : HasKey k X) :
    ∃ σ : Equiv.Perm (Fin 16), InBox B (X ∘ σ) := by
  unfold labelOk at h
  rw [Bool.and_eq_true] at h
  let σ := permutation h.1
  refine ⟨σ, fun i j hij => ?_⟩
  have hp := (every_iff _ _).mp ((every_iff _ _).mp h.2 j j.isLt) i hij
  have hne := σ.injective.ne hij.ne
  have he := hk (σ i) (σ j) hne
  change edge k (image g i) (image g j) = true ↔ _ at he
  change decode (low B i j) ≤ inner ℝ (X (σ i)) (X (σ j)) ∧
    inner ℝ (X (σ i)) (X (σ j)) ≤ decode (high B i j)
  cases en : edge k (image g i) (image g j) with
  | false =>
    rw [en, cond_false, Bool.and_eq_true] at hp
    rw [Nat.eq_of_beq_eq_true hp.1, Nat.eq_of_beq_eq_true hp.2]
    have hn : inner ℝ (X (σ i)) (X (σ j)) < 3/10 :=
      lt_of_not_ge (fun q => (Bool.false_ne_true (en.symm.trans (he.mpr q))))
    have hi := abs_real_inner_le_norm (X (σ i)) (X (σ j))
    rw [hu, hu, mul_one] at hi
    rw [show decode 0 = -1 by norm_num [decode], show decode 13000 = 3/10 by norm_num [decode]]
    exact ⟨(abs_le.mp hi).1, hn.le⟩
  | true =>
    rw [en, cond_true, Bool.and_eq_true] at hp
    rw [Nat.eq_of_beq_eq_true hp.1, Nat.eq_of_beq_eq_true hp.2]
    rw [show decode 13000 = 3/10 by norm_num [decode], show decode 17600 = 19/25 by norm_num [decode]]
    exact ⟨he.mp en, ht _ _ hne⟩

theorem named_of_catalogue {all named : List ℕ} {W : Box} {groups : List CellGroup}
    (enumeration : Enumerates all)
    (sep : ∀ X, Minimum X → Capped X)
    (other : Bounds (all.toFinset \ named.toFinset))
    (labels : ∀ k ∈ named, ∀ {X : Family}, Valid X → Capped X → HasKey k X → InNamed W groups X) :
    ∀ X, Minimum X → InNamed W groups X := by
  intro X hx
  obtain ⟨σ, k, hk, hkey⟩ := enumeration X hx
  have hm := relabel_minimum hx σ
  by_cases hn : k ∈ named
  · obtain ⟨ρ, hr⟩ := labels k hn hm.1 (sep _ hm) hkey
    exact ⟨ρ.trans σ, hr⟩
  · have hb := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hk, mt List.mem_toFinset.mp hn⟩
    exact False.elim ((other k hb _ hm hkey).not_ge hm.sublevel)

end N16.Graph
