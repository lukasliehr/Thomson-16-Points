module

public import N16.Graph.Kernel
public import N16.Cover.Sound

/-! # Soundness of packed graph tables -/

@[expose] public section

namespace N16.Graph
open N16.Cover

def entries (c : Chunk) : List ℕ := (List.range c.1).map (entry c)
def keys (cs : List Chunk) : List ℕ := cs.flatMap entries

theorem located_sound {cs : List Chunk} {k row col : ℕ} (h : located cs k row col = true) :
    k ∈ keys cs := by
  unfold located at h
  cases e : cs[row]? with
  | none => simp [e] at h
  | some c =>
    simp only [e, Bool.and_eq_true, Nat.blt_eq] at h
    exact List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? e,
      List.mem_map.mpr ⟨col, List.mem_range.mpr h.1, Nat.eq_of_beq_eq_true h.2⟩⟩

theorem length_keys (cs : List Chunk) : (keys cs).length = count cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (entries c ++ keys cs).length = c.1 + count cs
    simp [entries, ih]

private theorem chunk_sound {c : Chunk} {prev : ℕ} (h : orderedChunk c prev = true) :
    prev < lastKey c ∧
    (∀ k ∈ entries c, prev < k ∧ k ≤ lastKey c) ∧
    (entries c).Pairwise (· < ·) := by
  unfold orderedChunk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hc, hp⟩, h⟩ := h
  have hpred : c.1.pred = c.1 - 1 := Nat.pred_eq_sub_one
  have step (i : ℕ) (hi : i < c.1.pred) : entry c i < entry c (i+1) :=
    Nat.blt_eq.mp ((every_iff _ _).mp h i hi)
  have strict (i j : ℕ) (hij : i < j) (hj : j < c.1) : entry c i < entry c j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hlast := step j (by omega)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
      · exact (ih hlt (by omega)).trans hlast
      · exact hlast
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j < c.1) : entry c i ≤ entry c j := by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (strict i j hlt hj).le
    · exact le_rfl
  refine ⟨hp.trans_le (mono 0 c.1.pred (Nat.zero_le _) (by omega)), ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have hi' := List.mem_range.mp hi
    exact ⟨hp.trans_le (mono 0 i (Nat.zero_le i) hi'), mono i c.1.pred (by omega) (by omega)⟩
  · rw [List.pairwise_iff_getElem]
    intro i j _ hj hij
    simp only [entries, List.getElem_map, List.getElem_range]
    exact strict i j hij (by simpa [entries] using hj)

theorem ordered_sound {cs : List Chunk} {prev : ℕ} (h : ordered cs prev = true) :
    (∀ k ∈ keys cs, prev < k) ∧ (keys cs).Pairwise (· < ·) := by
  induction cs generalizing prev with
  | nil => simp [keys]
  | cons c cs ih =>
    change (orderedChunk c prev && ordered cs (lastKey c)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hc, hpw⟩ := chunk_sound h.1
    obtain ⟨ht, ht'⟩ := ih h.2
    change (∀ k ∈ entries c ++ keys cs, prev < k) ∧
      (entries c ++ keys cs).Pairwise (· < ·)
    refine ⟨?_, List.pairwise_append.mpr ⟨hpw, ht', ?_⟩⟩
    · intro k hk
      exact (List.mem_append.mp hk).elim (fun h => (hc k h).1) (fun h => hp.trans (ht k h))
    · intro a ha b hb
      exact (hc a ha).2.trans_lt (ht b hb)

end N16.Graph
