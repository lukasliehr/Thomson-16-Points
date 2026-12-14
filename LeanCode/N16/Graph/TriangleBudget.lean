module

public import N16.Graph.Counts

/-!
# A global obstruction from link-edge counts

The ordered triples incident with a center are exactly the ordered edges
of its complete link. If each link has at most 2d−6 edges and every degree
d is at least five, the total contradicts the lower bound T ≥ 2m−56.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ Finset N16.Cover

def incident (A : Adj) (v : Fin 16) : ℕ :=
  ∑ j, ∑ k, if A v j && A v k && A j k then 1 else 0

def linkCount (P : Patch) : ℕ :=
  ∑ j ∈ (range P.n).erase 0, ∑ k ∈ (range P.n).erase 0,
    if j = k then 0 else if adjG P.edges j k then 1 else 0

theorem incident_eq (A : Adj) (v : Fin 16) :
    incident A v =
      ∑ j ∈ adjacent A v, ∑ k ∈ adjacent A v, if A j k then 1 else 0 := by
  simp only [incident, adjacent, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  cases ej : A v j with
  | false => simp
  | true =>
    simp only [if_true]
    refine sum_congr rfl fun k _ => ?_
    cases A v k <;> simp

theorem incident_link {X : Family} {P : Patch} {p : ℕ → Fin 16}
    (hs : starOk P = true) (h : Fits X p P) :
    incident (contacts X) (p 0) = linkCount P := by
  unfold starOk at hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at hs
  obtain ⟨⟨hpos,hc⟩,he⟩ := hs
  let S := (range P.n).erase 0
  have hinj : Set.InjOn p (S : Set ℕ) := by
    intro i hi j hj
    exact h.inj i j (mem_range.mp (mem_erase.mp hi).2) (mem_range.mp (mem_erase.mp hj).2)
  have heq : neighbors X (p 0) = S.image p := by
    ext v
    rw [neighbors, mem_filter, mem_image]
    constructor
    · rintro ⟨_,hne,ht⟩
      obtain ⟨j,hj,rfl⟩ := h.closed 0 hpos hc v ht
      exact ⟨j, mem_erase.mpr ⟨fun e => hne (congrArg p e.symm), mem_range.mpr hj⟩, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨h0,hj⟩ := mem_erase.mp hj
      have hj' := mem_range.mp hj
      refine ⟨mem_univ _, fun e => h0 (h.inj _ _ hj' hpos e.symm), ?_⟩
      apply (h.adj 0 j hpos hj' h0.symm).mp
      cases j with
      | zero => contradiction
      | succ j =>
        exact (every_iff _ _).mp he j (by rw [Nat.pred_eq_sub_one]; omega)
  rw [incident_eq, adjacent_eq, heq, sum_image hinj]
  unfold linkCount
  refine sum_congr rfl fun j hj => ?_
  rw [sum_image hinj]
  refine sum_congr rfl fun k hk => ?_
  by_cases e : j = k
  · subst k
    simp [contacts]
  · have ne : p j ≠ p k := fun heq => e (hinj hj hk heq)
    have h₁ := mem_range.mp (mem_erase.mp hj).2
    have h₂ := mem_range.mp (mem_erase.mp hk).2
    have eq : contacts X (p j) (p k) = adjG P.edges j k := by
      apply Bool.eq_iff_iff.mpr
      rw [contacts_iff, and_iff_right ne, h.adj j k h₁ h₂ e]
    rw [if_neg e, eq]

theorem rich_center {A : Adj} (h : Aggregate A) :
    ∃ v, deg A v < 5 ∨ 4 * deg A v < incident A v + 12 := by
  by_contra ht
  push Not at ht
  have hd : 80 ≤ degreeSum A := by
    have hn : (∑ _i : Fin 16, (5:ℕ)) ≤ ∑ i, deg A i := sum_le_sum fun i _ => (ht i).1
    simpa [degreeSum] using hn
  have hsum : orderedTriangles A + 192 ≤ 4 * degreeSum A := by
    have hn : (∑ i, (incident A i + 12)) ≤ ∑ i, 4 * deg A i :=
      sum_le_sum fun i _ => (ht i).2
    rw [sum_add_distrib, ← mul_sum] at hn
    simpa [incident, orderedTriangles,degreeSum] using hn
  have hlow : 6 * degreeSum A ≤ orderedTriangles A + 336 := by
    rcases h.2.2 with h | h <;> omega
  omega

end N16.Graph
