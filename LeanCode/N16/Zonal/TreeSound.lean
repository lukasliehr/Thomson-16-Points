module
public import N16.Zonal.Tree
public import N16.Zonal.LeafSound

/-! # A binary chord split covers the parent's domain -/
@[expose] public section
namespace N16.Zonal
open CAP
theorem slot_edit (B : ℕ) (j v k : ℕ) (hv : v < 2 ^ 5) :
    slot 5 (edit B j v) k = if k = j then v else slot 5 B k := by
  change slot 5 ((B &&& mask (5 * j)) +
      ((v + ((B >>> (5 * (j + 1))) <<< 5)) <<< (5 * j))) k = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h := Nat.mod_lt B (Nat.two_pow_pos (5 * j))
  rcases lt_trichotomy k j with hk | hk | hk
  · rw [slot_add_mul_lo _ _ _ _ _ h hk, slot_mod _ _ _ _ hk, if_neg hk.ne]
  · subst k
    rw [if_pos rfl]
    exact (slot_add_mul_hi _ _ _ _ 0 h).trans (slot_cons_zero _ _ _ hv)
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, k = j + (r + 1) := ⟨k-j-1, by omega⟩
    rw [if_neg hk.ne', hr, slot_add_mul_hi _ _ _ _ _ h, slot_cons_succ _ _ _ _ hv, slot_div]
    congr 1
    omega

private theorem pos_eq (a b : ℕ) : toPair a b = b * (b - 1) / 2 + a := rfl

private theorem pos_lt {a b c d : ℕ} (hab : a < b) (hbd : b < d) :
    toPair a b < toPair c d := by
  have hm : (b + 1) * b ≤ d * (d - 1) := Nat.mul_le_mul hbd (by omega)
  have he : b * (b - 1) + 2 * b = (b + 1) * b := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, b = k+1 := ⟨b-1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  rw [pos_eq, pos_eq]
  omega

private theorem pos_injective {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : toPair a b = toPair c d) : a = c ∧ b = d := by
  rcases lt_trichotomy b d with h' | h' | h'
  · exact False.elim ((pos_lt (c := c) hab h').ne h)
  · subst d
    rw [pos_eq, pos_eq] at h
    omega
  · exact False.elim ((pos_lt (c := a) hcd h').ne h.symm)

theorem split_range {T : ℕ → Table} {B R : ℕ} {x : Points}
    {i j c : ℕ} (h : i < j ∧ j < 16 ∧ 0 < c ∧ c < 32)
    (hx : InRange T B R x) :
    InRange T B (leftChild R i j c) x ∨ InRange T B (rightChild R i j c) x := by
  let a : Index := ⟨i, by omega⟩
  let b : Index := ⟨j, h.2.1⟩
  rcases le_total ((D:ℝ) * ‖x a - x b‖) (endpoint (T (tag B a b)) c : ℝ) with hL | hR
  · left
    intro u v huv
    have old := hx u v huv
    change (endpoint _ (slot 5 (edit R (2*toPair i j+1) (c-1)) (2*toPair u v)) : ℝ) ≤ _ ∧
      _ ≤ (endpoint _ (slot 5 (edit R (2*toPair i j+1) (c-1)) (2*toPair u v+1)+1) : ℝ)
    rw [slot_edit _ _ _ _ (by omega), slot_edit _ _ _ _ (by omega), if_neg (by omega)]
    refine ⟨old.1, ?_⟩
    split
    · next he =>
        obtain ⟨h₁,h₂⟩ := pos_injective (a:=u) (b:=v) huv h.1 (by omega)
        rw [show u = a from Fin.ext h₁, show v = b from Fin.ext h₂, Nat.sub_add_cancel h.2.2.1]
        exact hL
    · exact old.2
  · right
    intro u v huv
    have old := hx u v huv
    change (endpoint _ (slot 5 (edit R (2*toPair i j) c) (2*toPair u v)) : ℝ) ≤ _ ∧
      _ ≤ (endpoint _ (slot 5 (edit R (2*toPair i j) c) (2*toPair u v+1)+1) : ℝ)
    rw [slot_edit _ _ _ _ (by omega), slot_edit _ _ _ _ (by omega)]
    rw [if_neg (by omega : 2*toPair u v+1 ≠ 2*toPair i j)]
    refine ⟨?_, old.2⟩
    split
    · next he =>
        obtain ⟨h₁,h₂⟩ := pos_injective (a:=u) (b:=v) huv h.1 (by omega)
        rw [show u = a from Fin.ext h₁, show v = b from Fin.ext h₂]
        exact hR
    · exact old.1

theorem Closed.sound {T : ℕ → Table} (ht : ∀ t, tableOK (T t) = true) {B R : ℕ}
    (h : Closed T B R) {x : Points} (hx : ∀ i, ‖x i‖ = 1) (hi : Function.Injective x)
    (hr : InRange T B R x) : 92911655303 / 10^9 < energy x := by
  induction h with
  | leaf _ _ _ ok => exact leaf_sound ht ok hx hi hr
  | split _ _ _ _ hv _ _ lhs rhs =>
    exact (split_range hv hr).elim lhs rhs
end N16.Zonal
