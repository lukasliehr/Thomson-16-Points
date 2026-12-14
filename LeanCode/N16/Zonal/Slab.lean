module
public import N16.Zonal.LinkSound

/-! # The ten slab subdomains

On a closed threshold an edge designation can be ambiguous. A common
contact is always certified by a lower bound. If a third point is
unmarked at either endpoint, the corresponding inner product is at
most 3/10, exactly the weak inequality in the gap hypothesis.
-/
@[expose] public section
namespace N16.Zonal
open N16.Graph N16.Cover
open scoped RealInnerProductSpace

theorem decoded_bounds {W k B : ℕ} (h : slab W k B = true) {x : Points}
    (inside : InBox W x) (i j : Index) (ij : i < j) :
    edge k i j = edge k j i ∧
    (edge k i j = true → 3/10 ≤ ⟪x i,x j⟫) ∧ (edge k i j = false → ⟪x i,x j⟫ ≤ 3/10) ∧
    ((tag B i j < 9 ∧ tag B i j = expected k i j) ∨
     (tag B i j = 9 ∧ 3/10 ≤ ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ ≤ 2/5) ∨
     (tag B i j = 10 ∧ 2/5 ≤ ⟪x i,x j⟫)) := by
  have t := (every_iff _ _).mp ((every_iff _ _).mp h j j.isLt) i ij
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at t
  obtain ⟨⟨he,hs⟩,ht⟩ := t
  have eq : edge k i j = edge k j i := by
    cases e1 : edge k i j <;> cases e2 : edge k j i <;> simp_all only [Bool.toNat_true,Bool.toNat_false,zero_ne_one,one_ne_zero]
  have lt : edge k i j = true → 3/10 ≤ ⟪x i,x j⟫ := by
    intro ht
    unfold markBox at he
    rw [ht, cond_true, Nat.ble_eq] at he
    exact (show (3:ℝ)/10 ≤ decode 13000 by norm_num [decode]).trans
      ((decode_mono he).trans (inside i j ij).1)
  have gt : edge k i j = false → ⟪x i,x j⟫ ≤ 3/10 := by
    intro hf
    unfold markBox at he
    rw [hf, cond_false, Nat.ble_eq] at he
    exact (inside i j ij).2.trans ((decode_mono he).trans (by norm_num [decode]))
  refine ⟨eq,lt,gt,?_⟩
  cases h9 : Nat.beq (tag B i j) 9
  · rw [h9,cond_false] at ht
    cases h10 : Nat.beq (tag B i j) 10
    · rw [h10,cond_false,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ht
      exact .inl ht
    · rw [h10,cond_true,Nat.ble_eq] at ht
      exact .inr (.inr ⟨Nat.eq_of_beq_eq_true h10,
        (show (2:ℝ)/5 ≤ decode 14000 by norm_num [decode]).trans
          ((decode_mono ht).trans (inside i j ij).1)⟩)
  · rw [h9,cond_true,Bool.and_eq_true,Nat.ble_eq] at ht
    exact .inr (.inl ⟨Nat.eq_of_beq_eq_true h9,lt ht.1,
      (inside i j ij).2.trans ((decode_mono ht.2).trans (by norm_num [decode]))⟩)

theorem ProvedSlab.excludes {W : ℕ} (proof : ProvedSlab grid W) {x : Points}
    (hx : Minimum x) (gap : Gap x) (inside : InBox W x) : U₀ < energy x := by
  obtain ⟨k,B,h,hc⟩ := proof
  have mark : Marked k x := by
    intro i j ij
    rcases lt_or_gt_of_ne ij with lt | gt
    · have h' := decoded_bounds h inside i j lt
      exact ⟨h'.2.1,h'.2.2.1⟩
    · have h' := decoded_bounds h inside j i gt
      rw [← h'.1,real_inner_comm]
      exact ⟨h'.2.1,h'.2.2.1⟩
  refine complete hc hx fun i j ij => ?_
  rcases (decoded_bounds h inside i j ij).2.2.2 with ⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩
  · exact ⟨by omega,marked_bounds hx gap mark i j ij.ne _ a b⟩
  · rw [a]
    exact ⟨by decide,b,c⟩
  · rw [a]
    exact ⟨by decide,b,(hx.cap i j ij.ne).le⟩

end N16.Zonal
