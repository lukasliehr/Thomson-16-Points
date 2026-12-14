module

public import N16.Graph.Star
public import N16.Graph.Batch

/-!
# Restrictions used in rooted searches

A branch can assume the absence of every earlier root. An already
closed star with fewer than four leaves and an open star with at least
seven leaves are impossible by degree. All remaining eliminations
require explicit pattern exclusions.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover Finset

/-- Enough assumptions to handle the geometric and degree cuts on rows. -/
structure Restrictions (X : Family) : Prop where
  unit : ∀ i, ‖X i‖ = 1
  cap : SharpCap X
  clique : ¬ Realizes X clique4
  lower : ∀ i, 4 ≤ degree X i
  upper : ∀ i, degree X i ≤ 6

/-- Even when unclosed, a star witnesses a lower bound on the degree. -/
theorem star_le_degree {X : Family} {P : Patch} {p : ℕ → Fin 16}
    (hs : starOk (P.close 0) = true) (h : Fits X p P) : P.n ≤ degree X (p 0) + 1 := by
  unfold starOk at hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at hs
  have hn : 0 < P.n := hs.1.1
  let S := (range P.n).erase 0
  have hinj : Set.InjOn p (S : Set ℕ) := by
    intro i hi j hj
    exact h.inj i j (mem_range.mp (mem_erase.mp hi).2) (mem_range.mp (mem_erase.mp hj).2)
  have he : S.image p ⊆ neighbors X (p 0) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨h0,hj⟩ := mem_erase.mp hj
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_univ _, fun e => h0 (h.inj _ _ hj' hn e.symm), ?_⟩
    apply (h.adj 0 j hn hj' h0.symm).mp
    cases j with
    | zero => contradiction
    | succ j =>
      have e : j < P.n.pred := by rw [Nat.pred_eq_sub_one]; omega
      exact (every_iff _ _).mp hs.2 j e
  have hsize := card_le_card he
  rw [card_image_of_injOn hinj] at hsize
  unfold S at hsize
  rw [card_erase_of_mem (mem_range.mpr hn), card_range] at hsize
  unfold degree
  omega

def DegreeConflict (P : Patch) : Prop :=
  (P.n ≤ 4 ∧ starOk P = true) ∨ (8 ≤ P.n ∧ starOk (P.close 0) = true)

theorem no_degree_conflict {X : Family} (hx : Restrictions X) {P : Patch} (h : Realizes X P) :
    ¬ DegreeConflict P := by
  obtain ⟨p,hp⟩ := h
  rintro (⟨hs,hstar⟩ | ⟨hs,hstar⟩)
  · have := star_degree hstar hp
    have := hx.lower (p 0)
    omega
  · have := star_le_degree hstar hp
    have := hx.upper (p 0)
    omega

/-- The non-geometric witnesses. Earlier roots are allowed to be used in a
branch only after a proof that none of them occurs. -/
def TypedPremises (X : Family) (earlier : List Patch) (bad : Bank) : Prop :=
  ∀ P ∈ bad.patches, P ∉ earlier → P ≠ clique4 → P ≠ book → ¬ DegreeConflict P →
    ¬ Realizes X P

theorem avoids_bank {X : Family} {earlier : List Patch} {bad : Bank}
    (hx : Restrictions X) (he : Avoids X earlier)
    (ht : TypedPremises X earlier bad) : Avoids X bad.patches := by
  intro P hm hp
  exact ht P hm (fun h => he P h hp)
    (fun h => hx.clique (h ▸ hp)) (fun h => no_book hx.unit hx.cap (h ▸ hp))
    (no_degree_conflict hx hp) hp

theorem start_branch {cut : ℕ} {X : Family} {earlier : List Patch} {bad src : Bank}
    {stages : List Bank} {root : Patch} (hi : src.patches = [root])
    (transfer : Transfer cut bad src stages)
    (hx : Restrictions X) (ht : TypedPremises X earlier bad) (he : Avoids X earlier)
    (hr : Realizes X root) : ∃ v, Frontier cut X v stages := by
  obtain ⟨p, hp⟩ := hr
  refine ⟨p 0, transfer (avoids_bank hx he ht) ?_⟩
  rw [hi]
  exact ⟨root,List.mem_singleton_self _,p,rfl,hp⟩

end N16.Graph
