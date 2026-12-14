module
public import N16.Separation.Net.Transfer

/-! # Sound degree reduction by coefficientwise comparison after elevation -/
@[expose] public section
namespace N16.Separation.Net.Elevate

variable {P Q : Params} {x y : ℕ}

theorem pointwise (hd : Q.d ≤ P.d) (hb : P.b = Q.b)
    {g : Bool} (h : leAt P Q x y g = true)
    (u v t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    net Q y g u v t ≤ net P x g u v t := by
  let w := width P Q
  have hw : w = max P.w Q.w + 3*P.d + 2 := rfl
  have h₁ : ∑ p ∈ cells P.d, mass P x g p < 2^(w-1) := by
    refine lt_of_le_of_lt (mass_le P x g) ?_
    rw [←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h₂ : ∑ p ∈ moreCells P Q, extended P Q y g p < 2^(w-1) := by
    rw [ext_mass]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (mass_le Q y g)) ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h₃ : ∀ p ∈ moreCells P Q, (cellIndex P ∘ sumCell) p < P.count := by
    rintro ⟨p,q⟩ hp
    obtain ⟨h₄,h₅⟩ := Finset.mem_product.mp hp
    exact cell_lt (sum_mem hd h₄ h₅)
  have h₄ : ∀ p, 0 ≤ evalAt P u v t p := by
    intro p
    have hu'' : 0 ≤ 1-u := by linarith
    have hv'' : 0 ≤ 1-v := by linarith
    have ht'' : 0 ≤ 1-t := by linarith
    unfold evalAt atom
    positivity
  have h₅ : ∀ p ∈ cells P.d, cellIndex P p < P.count := fun p hp => cell_lt hp
  have e : P.bias = Q.bias := by rw [Params.bias_eq,Params.bias_eq,hb]
  have hi := compare _ _ _ _ _ _ w P.count (by omega) h₅ h₃ h₁ h₂
  rw [lift_code,← array_eq] at hi
  unfold leAt at h
  simp only [Bool.and_eq_true,Nat.blt_eq] at h
  have a := hi (h.1.trans_eq (Nat.one_shiftLeft (w * P.count))) h.2 _ h₄
  rw [lifted hd, basic,e] at a
  exact le_of_add_le_add_right a

theorem transfer (h : le P Q x y = true) (hy : Good Q y) : Good P x := by
  simp only [le,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨hd,hb⟩,hp⟩,hg⟩ := h
  intro u v t hu hu' hv hv' ht ht' e
  have e' := pointwise hd hb hg u v t hu hu' hv hv' ht ht'
  exact (hy u v t hu hu' hv hv' ht ht' (e'.trans e)).trans
    (pointwise hd hb hp u v t hu hu' hv hv' ht ht')

/-- info: 'N16.Separation.Net.Elevate.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer

end N16.Separation.Net.Elevate
