module
public import N16.Graph.Sectors.Euler

/-! # Cyclic successor from a cut direction at each vertex -/

@[expose] public section

namespace N16.Graph.Sectors
open Finset

variable {α : Type} [LinearOrder α]

def before (N : Finset V) (key : V → α) (u : V) := N.filter fun v => key v < key u

def Immediate (N : Finset V) (key : V → α) (u v : V) : Prop :=
  v ∈ N ∧
    (before N key v = insert u (before N key u) ∨
     (before N key v = ∅ ∧ insert u (before N key u) = N))

theorem not_before_self (N : Finset V) (key : V → α) (u : V) : u ∉ before N key u := by
  simp [before]

theorem exists_immediate (N : Finset V) (key : V → α) (hinj : Set.InjOn key (N : Set V))
    {u : V} (hu : u ∈ N) : ∃ v, Immediate N key u v := by
  let S := N.filter (fun v => key u < key v)
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv,hm⟩ := S.exists_min_image key hn
    obtain ⟨hN,hlt⟩ := mem_filter.mp hv
    refine ⟨v,hN,Or.inl ?_⟩
    ext w
    simp only [before,mem_filter,mem_insert]
    constructor
    · rintro ⟨hw,hle⟩
      rcases lt_trichotomy (key w) (key u) with a | a | a
      · exact Or.inr ⟨hw,a⟩
      · exact Or.inl (hinj hw hu a)
      · exact (hle.not_ge (hm w (mem_filter.mpr ⟨hw,a⟩))).elim
    · rintro (rfl | ⟨hw,a⟩)
      · exact ⟨hu,hlt⟩
      · exact ⟨hw,a.trans hlt⟩
  · obtain ⟨v,hv,hm⟩ := N.exists_min_image key ⟨u,hu⟩
    refine ⟨v,hv,Or.inr ⟨?_,?_⟩⟩
    · apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hN,hlt⟩ := mem_filter.mp hi
      exact hlt.not_ge (hm i hN)
    · ext i
      rw [mem_insert,before,mem_filter]
      constructor
      · rintro (rfl | ⟨hi,_⟩)
        · exact hu
        · exact hi
      · intro hi
        rcases lt_trichotomy (key i) (key u) with a | a | a
        · exact Or.inr ⟨hi,a⟩
        · exact Or.inl (hinj hi hu a)
        · exact (hn ⟨i,mem_filter.mpr ⟨hi,a⟩⟩).elim

theorem no_short_turn {N : Finset V} {key : V → α} (size : 3 ≤ N.card)
    {u v : V} (h : Immediate N key u v) (g : Immediate N key v u) : False := by
  have step {a b : V} (hr : Immediate N key a b) :
      (before N key b).card = (before N key a).card + 1 ∨
      ((before N key b).card = 0 ∧ (before N key a).card + 1 = N.card) := by
    rcases hr.2 with he | ⟨he,h'⟩
    · exact Or.inl (by rw [he,card_insert_of_notMem (not_before_self _ _ _)])
    · exact Or.inr ⟨by rw [he,card_empty],
        by rw [← card_insert_of_notMem (not_before_self _ _ _),h']⟩
  have := step h
  have := step g
  omega

variable {A : Adj}

structure Ranking (A : Adj) (α : Type) [LinearOrder α] where
  key : V → V → α
  inj : ∀ i, Set.InjOn (key i) (adjacent A i : Set V)

theorem incoming_mem (h : Simple A) (d : Dart A) : src d ∈ adjacent A (dst d) :=
  mem_filter.mpr ⟨mem_univ _,(h.sym _ _).trans d.property⟩

theorem turn_exists (h : Simple A) (s : Ranking A α) (large : ∀ i, 3 ≤ deg A i) :
    ∃ R : Turns A, ∀ d, Immediate (adjacent A (dst d)) (s.key (dst d)) (src d) (dst (R.move d)) := by
  choose go step using fun d : Dart A =>
    exists_immediate _ _ (s.inj _) (incoming_mem h d)
  let next : Dart A → Dart A := fun d => ⟨(dst d,go d),(mem_filter.mp (step d).1).2⟩
  have noTwo : ∀ d e, dst d = dst e → dst (next d) = src e → dst (next e) ≠ src d := by
    intro d e hde h₁ h₂
    change go d = src e at h₁
    change go e = src d at h₂
    have sd := step d
    have se := step e
    rw [hde,h₁] at sd
    rw [h₂] at se
    exact no_short_turn (large _) sd se
  exact ⟨⟨next,fun _ => rfl,noTwo⟩,step⟩

end N16.Graph.Sectors
