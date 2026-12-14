module
public import N16.Graph.Priority

/-! # Preserve the selected center through the frontier

We can insist that the center is best in its entire class for *any*
secondary criterion. The primary criterion is the order in which the
complete stars are tested. In particular this covers ties in the sum of
the degrees of the neighbors without relying on the labels used in a row.
-/

@[expose] public section

namespace N16.Graph
open Finset

noncomputable def secondary (X : Family) (v : Fin 16) : ℕ :=
  ∑ w ∈ neighbors X v, degree X w

def Best (X : Family) (root : Patch) (v : Fin 16) : Prop :=
  ∀ p : ℕ → Fin 16, Fits X p root → secondary X (p 0) ≤ secondary X v

theorem choose_best {X : Family} {root : Patch} (hr : Realizes X root) :
    ∃ p, Fits X p root ∧ Best X root (p 0) := by
  classical
  let S := univ.filter (fun v : Fin 16 => ∃ p, Fits X p root ∧ p 0 = v)
  obtain ⟨q,hq⟩ := hr
  have hn : S.Nonempty := ⟨q 0, mem_filter.mpr ⟨mem_univ _,q,hq,rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := S.exists_max_image (secondary X) hn
  obtain ⟨p,hp,he⟩ := (mem_filter.mp hv).2
  refine ⟨p,hp,?_⟩
  rw [he]
  exact fun r h => hm _ (mem_filter.mpr ⟨mem_univ _,r,h,rfl⟩)

def RankedFrontier (cut : ℕ) (X : Family) (root : Patch) (earlier : List Patch)
    (layers : List Bank) : Prop :=
  Avoids X earlier ∧ ∃ v, (∃ p, p 0 = v ∧ Fits X p root) ∧ Best X root v ∧ Frontier cut X v layers

theorem ranked_branch {cut : ℕ} {X : Family} {earlier : List Patch} {bad src : Bank}
    {stages : List Bank} {root : Patch} (hi : src.patches = [root])
    (transfer : Transfer cut bad src stages)
    (hx : Restrictions X) (ht : TypedPremises X earlier bad) (he : Avoids X earlier)
    (hr : Realizes X root) : RankedFrontier cut X root earlier stages := by
  obtain ⟨p, hp, best⟩ := choose_best hr
  refine ⟨he,p 0,⟨p,rfl,hp⟩,best,transfer (avoids_bank hx he ht) ?_⟩
  rw [hi]
  exact ⟨root,List.mem_singleton_self _,p,rfl,hp⟩

end N16.Graph
