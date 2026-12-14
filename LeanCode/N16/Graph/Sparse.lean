module
public import N16.Graph.TriangleBudget

/-! # Counts around vertices when every degree-four link has only one edge -/

@[expose] public section

namespace N16.Graph.Sparse
open N11.Circ N16.Cover Finset

def thinStar : Patch := ⟨5,587,1⟩
def leaves (P : Patch) := (range P.n).erase 0
def valency (P : Patch) (i : ℕ) :=
  ((leaves P).filter fun j => i ≠ j ∧ adjG P.edges i j = true).card
def countZero (P : Patch) := ((leaves P).filter fun i => valency P i = 0).card
def weight (d e : ℕ) : ℕ := if d = 4 then 1 else d - e / 2

def Shape (P : Patch) : Prop :=
  let d := P.n-1
  let e := linkCount P
  let w := weight d e
  starOk P = true ∧
  2 * (w + (if d=6 then 2 else 0)) + 20 + e = 6*d ∧
  (∀ i ∈ leaves P, valency P i ≤ 1 → 1 ≤ w) ∧
  (d = 4 → countZero P = 2 ∧ ∀ i ∈ leaves P, valency P i ≤ 1) ∧
  (d ≠ 4 → countZero P ≤ 1 ∧ (0 < countZero P → 2 ≤ w))

noncomputable def common (X : Family) (v w : Fin 16) := (neighbors X v ∩ neighbors X w).card
noncomputable def isolated (X : Family) (v : Fin 16) :=
  (neighbors X v).filter fun w => common X v w = 0
noncomputable def cost (X : Family) (v : Fin 16) :=
  weight (degree X v) (incident (contacts X) v)
noncomputable def six (X : Family) (v : Fin 16) := if degree X v = 6 then 2 else 0
noncomputable def active (X : Family) := univ.filter fun v => 0 < cost X v

structure Local (X : Family) (v : Fin 16) : Prop where
  balance : 2 * (cost X v + six X v) + 20 + incident (contacts X) v = 6 * degree X v
  paid : ∀ w ∈ neighbors X v, common X v w ≤ 1 → 1 ≤ cost X v
  low : degree X v = 4 → (isolated X v).card = 2 ∧ ∀ w ∈ neighbors X v, common X v w ≤ 1
  high : degree X v ≠ 4 → (isolated X v).card ≤ 1 ∧ (0 < (isolated X v).card → 2 ≤ cost X v)

variable {X : Family} {P : Patch} {p : ℕ → Fin 16}

theorem nbrs_image (hs : starOk P = true) (h : Fits X p P) :
    neighbors X (p 0) = (leaves P).image p := by
  unfold starOk at hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at hs
  obtain ⟨⟨hpos,hc⟩,he⟩ := hs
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
    | succ j => exact (every_iff _ _).mp he j (by rw [Nat.pred_eq_sub_one]; omega)

private theorem leaves_lt {i : ℕ} (hi : i ∈ leaves P) : i < P.n :=
  mem_range.mp (mem_erase.mp hi).2

theorem common_eq (hs : starOk P = true) (h : Fits X p P) {i : ℕ} (hi : i ∈ leaves P) :
    common X (p 0) (p i) = valency P i := by
  let T := (leaves P).filter fun j => i ≠ j ∧ adjG P.edges i j = true
  have he : neighbors X (p 0) ∩ neighbors X (p i) = T.image p := by
    rw [nbrs_image hs h]
    ext v
    rw [mem_inter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hv⟩
      have hv' := (mem_filter.mp hv).2
      have ne : i ≠ j := fun e => hv'.1 (congrArg p e)
      exact ⟨j,mem_filter.mpr ⟨hj,ne,(h.adj _ _ (leaves_lt hi) (leaves_lt hj) ne).mpr hv'.2⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj,ne,hadj⟩ := mem_filter.mp hj
      exact ⟨⟨j,hj,rfl⟩, mem_filter.mpr ⟨mem_univ _,
        fun e => ne (h.inj _ _ (leaves_lt hi) (leaves_lt hj) e),
        (h.adj _ _ (leaves_lt hi) (leaves_lt hj) ne).mp hadj⟩⟩
  have inj : Set.InjOn p (T : Set ℕ) := fun _ h₁ _ h₂ =>
    h.inj _ _ (leaves_lt (mem_filter.mp h₁).1) (leaves_lt (mem_filter.mp h₂).1)
  rw [common, he, card_image_of_injOn inj]
  rfl

theorem isolated_eq (hs : starOk P = true) (h : Fits X p P) :
    (isolated X (p 0)).card = countZero P := by
  let T := (leaves P).filter fun i => valency P i = 0
  have he : isolated X (p 0) = T.image p := by
    rw [isolated, nbrs_image hs h]
    ext v
    rw [mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hv⟩
      exact ⟨i,mem_filter.mpr ⟨hi,(common_eq hs h hi).symm.trans hv⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact ⟨⟨i,hi,rfl⟩,(common_eq hs h hi).trans hv⟩
  have inj : Set.InjOn p (T : Set ℕ) := fun _ h₁ _ h₂ =>
    h.inj _ _ (leaves_lt (mem_filter.mp h₁).1) (leaves_lt (mem_filter.mp h₂).1)
  rw [he,card_image_of_injOn inj]
  rfl

theorem shape_sound (hs : Shape P) (h : Fits X p P) : Local X (p 0) := by
  obtain ⟨hs,hbal,hpaid,hlow,hhigh⟩ := hs
  have hd : degree X (p 0) = P.n-1 := by have := star_degree hs h; omega
  have he := incident_link hs h
  have hz := isolated_eq hs h
  have hw : cost X (p 0) = weight (P.n-1) (linkCount P) := by rw [cost,hd,he]
  refine ⟨?_,?_,?_,?_⟩
  · rw [six,hw,hd,he]
    exact hbal
  · rw [nbrs_image hs h,hw]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [common_eq hs h hi]
    exact hpaid i hi
  · rw [hd,hz,nbrs_image hs h]
    intro eq
    refine ⟨(hlow eq).1,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [common_eq hs h hi]
    exact (hlow eq).2 i hi
  · rw [hd,hz,hw]
    exact hhigh

theorem budget (localInfo : ∀ v, Local X v) (hc : Aggregate (contacts X)) :
    (∑ v, cost X v) + (∑ v, six X v) ≤ 8 := by
  have hb : (∑ v, (2 * (cost X v + six X v) + 20 + incident (contacts X) v)) =
      ∑ v, 6 * degree X v := sum_congr rfl fun v _ => (localInfo v).balance
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at hb
  have ht : 6 * degreeSum (contacts X) ≤ orderedTriangles (contacts X) + 336 := by
    rcases hc.2.2 with h | h <;> omega
  simp only [degreeSum,deg_eq] at ht
  change _ ≤ (∑ v, incident (contacts X) v) + 336 at ht
  omega

end N16.Graph.Sparse
