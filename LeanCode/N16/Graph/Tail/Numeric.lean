module
public import N16.Graph.Tail.Identity

/-! # The lane screen accepts every eligible graph -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP Finset Sectors

variable {P : Patch} {a b : ℕ} {e : Bool}

private theorem of14 {i : ℕ} (hi : i < 14) : (Fin.ofNat 16 i).val = i :=
  Nat.mod_eq_of_lt (by omega)

theorem old {i j : ℕ} (hi : i < j) (hj : j < 14) :
    full P a b e (Fin.ofNat 16 i) (Fin.ofNat 16 j) = adjG P.edges i j := by
  have i14 := hi.trans hj
  have ne : Fin.ofNat 16 i ≠ Fin.ofNat 16 j := by
    intro h
    exact hi.ne ((of14 i14).symm.trans ((congrArg Fin.val h).trans (of14 hj)))
  simp only [full,ne,of14 i14,of14 hj,i14,hj,if_false,if_true]

theorem old_a {i : ℕ} (h : i < 14) :
    full P a b e (Fin.ofNat 16 i) 14 = tbit a i := by
  have hn : Fin.ofNat 16 i ≠ 14 := fun e => h.ne ((of14 h).symm.trans (congrArg Fin.val e))
  rw [full,if_neg hn,of14 h,if_pos h]
  rfl

theorem old_b {i : ℕ} (h : i < 14) :
    full P a b e (Fin.ofNat 16 i) 15 = tbit b i := by
  have hn : Fin.ofNat 16 i ≠ 15 := fun e =>
    (show i ≠ 15 by omega) ((of14 h).symm.trans (congrArg Fin.val e))
  rw [full,if_neg hn,of14 h,if_pos h]
  rfl

theorem two_edges (hp : P.n = 14) :
    pairsBelow (full P a b e) 16 = edges P + bits a + bits b + one e := by
  unfold pairsBelow
  rw [sum_range_succ,sum_range_succ _ 14,sum_range_succ _ 14,add_assoc _ (bits b)]
  unfold edges bits
  rw [hp]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) (congrArg₂ Nat.add ?_ rfl)
  · refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    rw [old (mem_range.mp hi) (mem_range.mp hj)]
    rfl
  · exact sum_congr rfl fun i hi => congrArg one (old_a (mem_range.mp hi))
  · exact sum_congr rfl fun i hi => congrArg one (old_b (mem_range.mp hi))

theorem two_triangles (hp : P.n = 14) :
    triplesBelow (full P a b e) 16 = triangles P + added P a b e := by
  unfold triplesBelow
  rw [sum_range_succ,sum_range_succ _ 14,sum_range_succ _ 14]
  unfold triangles added both
  rw [hp,add_assoc,add_assoc _ _ (shared a b e)]
  refine congrArg₂ Nat.add ?_ (congrArg₂ Nat.add ?_ (congrArg₂ Nat.add ?_ ?_))
  · refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    have h₃ := mem_range.mp hk
    rw [old h₁ (h₂.trans h₃),old (h₁.trans h₂) h₃,old h₂ h₃]
    rfl
  · refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    change one (full P a b e _ _ && full P a b e _ 14 && full P a b e _ 14) = _
    rw [old h₁ h₂,old_a (h₁.trans h₂),old_a h₂]
    cases adjG P.edges i j <;> simp [one]
  · refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    change one (full P a b e _ _ && full P a b e _ 15 && full P a b e _ 15) = _
    rw [old h₁ h₂,old_b (h₁.trans h₂),old_b h₂]
    cases adjG P.edges i j <;> simp [one]
  · change (∑ i ∈ range 14,
      one (full P a b e (Fin.ofNat 16 i) 14 && full P a b e (Fin.ofNat 16 i) 15 && e)) = _
    cases e with
    | false => simp [shared,one]
    | true =>
      simp only [shared,if_true,bits]
      refine sum_congr rfl fun i hi => ?_
      rw [old_a (mem_range.mp hi),old_b (mem_range.mp hi)]
      simp [tbit_eq_testBit]

theorem up_degree {B : Adj} (s : Simple B) (v : Fin 16) :
    deg B v = ∑ i ∈ range 16, one (B (Fin.ofNat 16 i) v) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [deg,adjacent,card_filter,one,Fin.ofNat_val_eq_self,s.sym v]

theorem hidden_degrees (s : Simple (full P a b e)) :
    deg (full P a b e) 14 = bits a + one e ∧ deg (full P a b e) 15 = bits b + one e := by
  rw [up_degree s,up_degree s,sum_range_succ,sum_range_succ _ 14,sum_range_succ _ 15,sum_range_succ _ 14]
  change ((∑ i ∈ range 14, one (full P a b e (Fin.ofNat 16 i) 14)) + 0 + one e = _) ∧
    ((∑ i ∈ range 14, one (full P a b e (Fin.ofNat 16 i) 15)) + one e + 0 = _)
  rw [add_zero,add_zero]
  exact ⟨congrArg (· + one e) (sum_congr rfl fun i hi => congrArg one (old_a (mem_range.mp hi))),
    congrArg (· + one e) (sum_congr rfl fun i hi => congrArg one (old_b (mem_range.mp hi)))⟩

variable {A : Adj} {p : Equiv.Perm (Fin 16)} {R M T : ℕ} {stars bad : List Patch}

theorem numeric (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad) (h : ∀ i j, full P a b e i j = A (p i) (p j)) :
    Numeric P a b M T e := by
  obtain ⟨_,rfl,rfl⟩ := hs
  have s : Simple (full P a b e) := ⟨fun i => (h i i).trans (ok.diag _),
    fun i j => (h i j).trans ((ok.comm _ _).trans (h j i).symm)⟩
  have d := hidden_degrees s
  rw [deg_under h,deg_under h] at d
  have edgeEq := (degree_under h).symm.trans ((pairs_twice s).trans (congrArg _ (two_edges hp)))
  have triEq := (triangles_under h).symm.trans ((triples_six s).trans (congrArg _ (two_triangles hp)))
  have facts := ok.counts
  unfold Aggregate at facts
  dsimp only at facts
  refine ⟨d.1 ▸ ok.degrees (p 14),d.2 ▸ ok.degrees (p 15),by omega,?_⟩
  rcases facts.2.2 with g|g <;> omega

#print axioms numeric
end N16.Graph.Tail
