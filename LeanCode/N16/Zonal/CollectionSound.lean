module
public import N16.Zonal.Collection
public import N16.Zonal.Slab

/-! # From verified ordered chunks to the graph exclusion implication -/
@[expose] public section
namespace N16.Zonal
open N16.Graph

theorem Prefix.sound {T : ℕ → Table} {named : List ℕ} {c : Chunk} {n : ℕ}
    (p : Prefix T named c n) (i : ℕ) (hi : i < n) :
    entry c i ∈ named ∨ Proved T (entry c i) := by
  induction p with
  | start => omega
  | @keep n prev h ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
    · exact ih h'
    · exact .inl h
  | @exclude n prev key b h check tree ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
    · exact ih h'
    · rw [h]; exact .inr ⟨b,check,tree⟩

theorem Collection.sound {T : ℕ → Table} {named : List ℕ} {cs : List Chunk}
    (h : Collection T named cs) {k : ℕ} (hk : k ∈ keys cs) :
    k ∈ named ∨ Proved T k := by
  induction h with
  | empty => simp [keys] at hk
  | next head tail ih =>
    rw [keys,List.flatMap_cons,List.mem_append] at hk
    rcases hk with h | h
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      rw [← e]
      exact head.sound i (List.mem_range.mp hi)
    · exact ih h
  | append _ _ l r =>
    rw [keys,List.flatMap_append,List.mem_append] at hk
    exact hk.elim l r

theorem Collection.exclusions {named : List ℕ} {cs : List Chunk}
    (h : Collection grid named cs) (gap : ∀ X, Minimum X → Gap X) :
    Bounds ((keys cs).toFinset \ named.toFinset) := by
  intro k hk X hX key
  obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp hk
  have hp := (h.sound (List.mem_toFinset.mp hk)).resolve_left (fun hn' => hn (List.mem_toFinset.mpr hn'))
  exact hp.excludes hX (gap X hX) key

end N16.Zonal
