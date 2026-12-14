module
public import N16.Graph.Fan.Cleared
/-! # Checking the correspondence with the prefix banks -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP N16.Cover

def Complete (r : ℕ) (layers : List Bank) : Prop :=
  ∀ b ∈ layers, ∀ P ∈ b.patches, 11 ≤ P.n → Excluded r P

def segment (r : ℕ) (b : Bank) (a z : ℕ) : Prop :=
  ∀ i, a ≤ i → i < z → 11 ≤ (b.atIndex i).n → Excluded r (b.atIndex i)

theorem segment.empty (r : ℕ) (b : Bank) (a : ℕ) : segment r b a a := by
  intro i hi hz
  omega

variable {r : ℕ} {b : Bank} {a z : ℕ}

theorem segment.join {m : ℕ} (h : segment r b a m) (g : segment r b m z) :
    segment r b a z := by
  intro i hi hz hn
  rcases lt_or_ge i m with hm | hm
  · exact h i hi hm hn
  · exact g i hm hz hn

theorem segment.push (h : segment r b a z) (g : Excluded r (b.atIndex z)) :
    segment r b a (z+1) := by
  intro i hi hz hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with lt | rfl
  · exact h _ hi lt hn
  · exact @g

theorem segment.omitSmall (h : segment r b a z) (n : ℕ)
    (ok : every (fun i => Nat.blt (b.atIndex (z+i)).n 11) n = true) :
    segment r b a (z+n) := by
  intro i hi hz hn
  rcases lt_or_ge i z with lt|le
  · exact h i hi lt hn
  · have e := (every_iff _ _).mp ok (i-z) (by omega)
    rw [Nat.add_sub_of_le le,Nat.blt_eq] at e
    omega

theorem segment.all (h : segment r b 0 b.size) :
    ∀ P ∈ b.patches, 11 ≤ P.n → Excluded r P := by
  intro P hp hn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact h i (by omega) (List.mem_range.mp hi) hn

theorem finish_root {x : Family} {keys : List ℕ} {layers : List Bank}
    (ctx : Avoids x (LinkTable.earlier r) → Context x r keys Tail.blockers Tail.complete)
    (hc : Complete r layers)
    (h : RankedFrontier 11 x (LinkTable.root r) (LinkTable.earlier r) layers) :
    InCatalogue (contacts x) keys := by
  obtain ⟨avoid,v,_,best,b,hb,P,hp,hn,p,rfl,hfit⟩ := h
  exact hc b hb P hp hn (ctx avoid) hfit best

end N16.Graph.Fan
