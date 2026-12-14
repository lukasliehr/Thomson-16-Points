module
public import N16.Graph.Tail.Stats
public import N16.Graph.Tail.Arithmetic
public import N16.Graph.Sectors.Multiplicity

/-! # Edge and triangle counts under a choice of labels -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP Finset Sectors

def pairsBelow (B : Adj) (n : ℕ) :=
  ∑ j ∈ range n, ∑ i ∈ range j, one (B (Fin.ofNat 16 i) (Fin.ofNat 16 j))

def triplesBelow (B : Adj) (n : ℕ) :=
  ∑ k ∈ range n, ∑ j ∈ range k, ∑ i ∈ range j,
    one (B (Fin.ofNat 16 i) (Fin.ofNat 16 j) && B (Fin.ofNat 16 i) (Fin.ofNat 16 k) &&
      B (Fin.ofNat 16 j) (Fin.ofNat 16 k))

theorem below (f : Fin 16 → ℕ) (n : ℕ) (hn : n ≤ 16) :
    (∑ i ∈ range n, f (Fin.ofNat 16 i)) = ∑ i, if i.val < n then f i else 0 := by
  let g (i : ℕ) := if i < n then f (Fin.ofNat 16 i) else 0
  have he : (range 16).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hs := Fin.sum_univ_eq_sum_range g 16
  unfold g at hs
  simp only [Fin.ofNat_val_eq_self] at hs
  rw [← sum_filter (s := range 16),he] at hs
  exact hs.symm

def orderedPair (B : Adj) (i j : Fin 16) : ℕ := if i < j then one (B i j) else 0

def orderedTriple (B : Adj) (i j k : Fin 16) : ℕ :=
  if j < k then (if i < j then one (B i j && B i k && B j k) else 0) else 0

theorem pairs_sorted (B : Adj) : pairsBelow B 16 = ∑ j, ∑ i, orderedPair B i j := by
  unfold pairsBelow
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [Fin.ofNat_val_eq_self]
  exact below (fun i => one (B i j)) j (by omega)

theorem triples_sorted (B : Adj) :
    triplesBelow B 16 = ∑ k, ∑ j, ∑ i, orderedTriple B i j k := by
  unfold triplesBelow
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  simp only [Fin.ofNat_val_eq_self]
  calc
    _ = ∑ j ∈ range k.val, ∑ i : Fin 16,
        if i.val < j then one (B i (Fin.ofNat 16 j) && B i k && B (Fin.ofNat 16 j) k) else 0 := by
      exact sum_congr rfl fun j hj => below (fun i => one (B i (Fin.ofNat 16 j) && B i k && B (Fin.ofNat 16 j) k)) j (by have := mem_range.mp hj; omega)
    _ = ∑ j, ∑ i, orderedTriple B i j k := by
      have hh := below (fun j => ∑ i : Fin 16,
        if i.val < j.val then one (B i j && B i k && B j k) else 0) k (by omega)
      refine Eq.trans ?_ (hh.trans ?_)
      · refine sum_congr rfl fun j hj => ?_
        rw [show (Fin.ofNat 16 j).val = j from Nat.mod_eq_of_lt (by have := mem_range.mp hj; omega)]
      · refine sum_congr rfl fun j _ => ?_
        by_cases e : j < k
        · rw [if_pos (show j.val < k.val from e)]
          exact sum_congr rfl fun i _ => by rw [orderedTriple,if_pos e]; rfl
        · have e' : ¬ j.val < k.val := e
          simp [orderedTriple,e,e']

variable {B A : Adj}

theorem pairs_twice (s : Simple B) : degreeSum B = 2 * pairsBelow B 16 := by
  have row (i j : Fin 16) : one (B i j) = orderedPair B i j + orderedPair B j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [orderedPair,h,h.not_gt]
    · subst j; simp [orderedPair,s.diag,one]
    · simp [orderedPair,h,h.not_gt,s.sym j i]
  have he : degreeSum B = ∑ i, ∑ j, one (B i j) := by
    simp only [degreeSum,deg,adjacent,card_filter,one]
  rw [he,pairs_sorted,two_mul]
  simp only [row,sum_add_distrib]
  rw [sum_comm (f := fun i j => orderedPair B i j)]

theorem triples_six (s : Simple B) : orderedTriangles B = 6 * triplesBelow B 16 := by
  have h₁ : orderedTriangles B = 3 * ∑ i, ∑ j, ∑ k, firstTri B i j k := by
    unfold orderedTriangles
    simp only [rotateTri s,sum_add_distrib]
    rw [sum_rotate (firstTri B),sum_rotate (fun a b c => firstTri B b c a),sum_rotate (firstTri B)]
    ring
  have split (i j k : Fin 16) :
      firstTri B i j k = orderedTriple B i j k + orderedTriple B i k j := by
    simp only [firstTri,link,orderedTriple,one]
    rcases lt_trichotomy j k with a|a|a
    · rw [if_pos a,if_neg a.not_gt]
      by_cases h : i < j
      · simp [h,h.trans a]
      · simp [h]
    · subst k
      simp [s.diag]
    · rw [if_neg a.not_gt,if_pos a]
      by_cases h : i < k
      · simp [h,h.trans a,s.sym k j,Bool.and_comm (B i k) (B i j)]
      · simp [h]
  have eq : (∑ i, ∑ j, ∑ k, firstTri B i j k) = 2 * triplesBelow B 16 := by
    rw [triples_sorted,two_mul]
    simp only [split,sum_add_distrib]
    have rot := sum_rotate (fun k j i => orderedTriple B i j k)
    refine congrArg₂ Nat.add (Eq.trans ?_ rot) rot
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h₁,eq]
  ring

theorem deg_under {p : Equiv.Perm (Fin 16)} (h : ∀ i j, B i j = A (p i) (p j))
    (i : Fin 16) : deg B i = deg A (p i) := by
  simp only [deg,adjacent,card_filter,h]
  exact Equiv.sum_comp p (fun j => if A (p i) j then (1:ℕ) else 0)

theorem degree_under {p : Equiv.Perm (Fin 16)} (h : ∀ i j, B i j = A (p i) (p j)) :
    degreeSum B = degreeSum A := by
  unfold degreeSum
  simp only [deg_under h]
  exact Equiv.sum_comp p (deg A)

theorem triangles_under {p : Equiv.Perm (Fin 16)} (h : ∀ i j, B i j = A (p i) (p j)) :
    orderedTriangles B = orderedTriangles A := by
  unfold orderedTriangles
  exact Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j =>
    Fintype.sum_equiv p _ _ fun k => by simp only [h]

#print axioms triples_six
end N16.Graph.Tail
