module

public import N16.Graph.Layer
public import N16.Graph.Lens

/-!
# Star sizes and the forbidden three-page book

The five-vertex graph with three triangles on a common edge and no
edges between the three remaining vertices is excluded by the direct
metric bound. Together with absence of a four-clique this limits the
number of triangles at an edge to two.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover CAP Finset

def clique4 : Patch := ⟨4, 63, 0⟩
def book : Patch := ⟨5, 223, 0⟩

def SharpCap (X : Family) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (X i) (X j) ≤ 717/1000

theorem no_book {X : Family} (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) :
    ¬Realizes X book := by
  rintro ⟨p,h⟩
  have cap (i j : ℕ) (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
      inner ℝ (X (p i)) (X (p j)) ≤ 717/1000 :=
    ht _ _ (fun e => hne (h.inj _ _ hi hj e))
  have lens (i : ℕ) (hi : i < 5) (h₀ : 0 ≠ i) (h₁ : 1 ≠ i)
      (e₀ : adjG book.edges 0 i = true) (e₁ : adjG book.edges 1 i = true) :
      InLens (X (p 0)) (X (p 1)) (X (p i)) :=
    ⟨hu _, (h.adj 0 i (by decide) hi h₀).mp e₀, cap 0 i (by decide) hi h₀,
      (h.adj 1 i (by decide) hi h₁).mp e₁, cap 1 i (by decide) hi h₁⟩
  have edge01 := (h.adj 0 1 (by decide) (by decide) (by decide)).mp (by decide)
  have dilemma := three_common (hu _) (hu _) edge01 (cap 0 1 (by decide) (by decide) (by decide))
    (lens 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (lens 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (lens 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  rcases dilemma with he | he | he
  · have hb := (h.adj 2 3 (by decide) (by decide) (by decide)).mpr he.le
    exact (by decide : adjG book.edges 2 3 ≠ true) hb
  · have hb := (h.adj 2 4 (by decide) (by decide) (by decide)).mpr he.le
    exact (by decide : adjG book.edges 2 4 ≠ true) hb
  · have hb := (h.adj 3 4 (by decide) (by decide) (by decide)).mpr he.le
    exact (by decide : adjG book.edges 3 4 ≠ true) hb

theorem avoid_special {X : Family} (hu : ∀ i, ‖X i‖ = 1)
    (ht : SharpCap X) (hq : ¬Realizes X clique4) : Avoids X [clique4,book] := by
  intro P hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hq
  · obtain rfl := List.mem_singleton.mp hp
    exact no_book hu ht

noncomputable def neighbors (X : Family) (v : Fin 16) : Finset (Fin 16) :=
  univ.filter fun j => v ≠ j ∧ 3/10 ≤ inner ℝ (X v) (X j)

noncomputable def degree (X : Family) (v : Fin 16) : ℕ := (neighbors X v).card

noncomputable def starOk (P : Patch) : Bool :=
  Nat.blt 0 P.n && tbit P.closed 0 &&
    every (fun j => adjG P.edges 0 j.succ) P.n.pred

theorem star_degree {X : Family} {P : Patch} {p : ℕ → Fin 16}
    (hs : starOk P = true) (h : Fits X p P) : degree X (p 0) + 1 = P.n := by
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
  rw [degree, heq, card_image_of_injOn hinj]
  unfold S
  rw [card_erase_of_mem (mem_range.mpr hpos), card_range]
  omega

noncomputable def trim (lo hi : ℕ) (bad keep : List Patch) :
    List Patch → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun P _ ih t =>
      starOk P &&
      (Nat.ble P.n lo || Nat.blt (Nat.succ hi) P.n || hit bad keep P (slot 144 t 0)) &&
      ih (Nat.shiftRight t 144))

theorem trim_sound {lo hi : ℕ} {bad keep candidates : List Patch} {t : ℕ}
    (ok : trim lo hi bad keep candidates t = true)
    {X : Family} {v : Fin 16} (avoid : Avoids X bad)
    (hl : lo ≤ degree X v) (hh : degree X v ≤ hi)
    (hr : Reaches X v candidates) : Reaches X v keep := by
  induction candidates generalizing t with
  | nil => simp [Reaches] at hr
  | cons P cs ih =>
    change (starOk P &&
      (Nat.ble P.n lo || Nat.blt (Nat.succ hi) P.n || hit bad keep P (slot 144 t 0)) &&
      trim lo hi bad keep cs (Nat.shiftRight t 144)) = true at ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    obtain ⟨Q,hq,p,rfl,hp⟩ := hr
    rcases List.mem_cons.mp hq with rfl | hq
    · have hsize := star_degree ok.1.1 hp
      rcases ok.1.2 with (he | he) | he
      · omega
      · omega
      · exact hit_sound he avoid rfl hp
    · exact ih ok.2 ⟨Q,hq,p,rfl,hp⟩

theorem exists_degree_le_five {X : Family} (h : ∑ i, degree X i ≤ 84) :
    ∃ i, degree X i ≤ 5 := by
  by_contra ht
  push Not at ht
  have hh : ∑ _i : Fin 16, (6:ℕ) ≤ ∑ i, degree X i :=
    sum_le_sum fun i _ => ht i
  simp at hh
  omega

#print axioms no_book
end N16.Graph
