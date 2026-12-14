module
public import N16.Separation.Net.Digits

/-!
# The independent averages and the leaf comparison

A spare bit per digit prevents carry in the addition. After a shift by
one, the high bits picked up from the next digit are discarded.
-/
@[expose] public section
namespace N16.Separation.Net.Params
open CAP

variable {P : Params} {x a : ℕ}

theorem fit_all (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    (i : ℕ) : slot P.w x i < 2^(P.b+1) := by
  by_cases hi : i < P.total
  · exact fit_at hw hf hi
  have he : x &&& P.cap = x := Nat.eq_of_beq_eq_true hf
  have small : P.cap < 2^(P.w*P.total) := by
    have h : 2^(P.b+1)-1 < 2^P.w :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (by omega))
    change mask (P.b+1) * ones P.w P.total < _
    rw [mask_eq,ones_eq _ _ (by omega),← packSum_const]
    exact packSum_lt _ _ _ (fun j _ => h)
  have xs : x < 2^(P.w*i) := by
    have e : x ≤ P.cap := he ▸ (show x &&& P.cap ≤ P.cap from Nat.and_le_right)
    exact lt_of_le_of_lt e (small.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by omega))))
  rw [slot_eq,Nat.div_eq_of_lt xs,Nat.zero_mod]
  exact Nat.two_pow_pos _

def neighbor (P : Params) (a : ℕ) (left : Bool) (x : ℕ) : ℕ :=
  cond left (x <<< P.step a) (x >>> P.step a)

theorem neighbor_small (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    (a : ℕ) (left : Bool) (j : ℕ) :
    slot P.w (P.neighbor a left x) j < 2^(P.b+1) := by
  cases left
  · change slot P.w (x >>> (P.w * P.stride a)) j < _
    rw [slot_rsh]; exact fit_all hw hf _
  · change slot P.w (x <<< (P.w * P.stride a)) j < _
    rcases lt_or_ge j (P.stride a) with h | h
    · rw [slot_lsh_z _ _ _ _ h]
      exact Nat.two_pow_pos _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [slot_lsh]; exact fit_all hw hf _

theorem slot_blur (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true) (a : ℕ) (left : Bool)
    {i : ℕ} (hi : i < P.total) :
    slot P.w (P.blur a left x) i =
      (slot P.w x i + slot P.w (P.neighbor a left x) i) / 2 := by
  let y := P.neighbor a left x
  have h (j : ℕ) : slot P.w x j + slot P.w y j < 2^(P.b+2) := by
    rw [pow_succ]
    have h1 := fit_all hw hf j
    have h2 : slot P.w y j < 2^(P.b+1) := neighbor_small hw hf a left j
    omega
  have hadd : slot P.w (x+y) i = slot P.w x i + slot P.w y i := by
    have h'
      (j) (_ : j < P.total) : 1 * slot P.w x j + 1 * slot P.w y j + 0 < 2^P.w := by
      simpa using (h j).trans_le (Nat.pow_le_pow_right (by decide) hw)
    simpa using (slot_linear P.w P.total x y 1 1 0 (by omega) h' hi)
  change slot P.w (((x+y) >>> 1) &&& P.cap) i = _
  rw [slot_and,slot_cap hw hi,Nat.and_two_pow_sub_one_eq_mod,slot_half _ _ _ _ hw,hadd]
  have hi' := h i
  rw [pow_succ] at hi'
  exact Nat.mod_eq_of_lt (by omega)

theorem leaf_digits (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    {c e : ℕ} (hg : P.ge x c e = true) :
    0 < c ∧ ∀ i < P.count, (c+e)*P.bias ≤ c*slot P.w x i + e*slot P.w x (P.count+i) := by
  let off := (c+e)*P.bias
  let a := x &&& mask P.bits
  let b := x >>> P.bits
  let z := c*a+e*b+(P.top-off)*ones P.w P.count
  let m := P.top*ones P.w P.count
  have hc : (0 < c ∧ off ≤ P.top) ∧ z &&& m = m := by
    simp only [ge,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hg
    exact hg
  refine ⟨hc.1.1, ?_⟩
  have eqA (j) (hj : j < P.count) : slot P.w a j = slot P.w x j := by
    change slot P.w (x &&& mask (P.w*P.count)) j = _
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,slot_mod _ _ _ _ hj]
  have eqB (j) : slot P.w b j = slot P.w x (P.count+j) := slot_rsh _ _ _ _
  have half := top_twice hw
  have hz (j) (hj : j < P.count) :
      c * slot P.w a j + e * slot P.w b j + (P.top-off) < 2^P.w := by
    have h₀ (s) : slot P.w x s < P.bias*2 := by
      rw [bias_eq,←pow_succ]; exact fit_all hw hf s
    rw [eqA j hj,eqB]
    have h₁ := Nat.mul_lt_mul_of_pos_left (h₀ j) hc.1.1
    have h₂ := Nat.mul_le_mul_left e (h₀ (P.count+j)).le
    have he : c*(P.bias*2) + e*(P.bias*2) = 2*off := by unfold off; ring
    omega
  intro i hi
  have eq : slot P.w z i = c*slot P.w a i + e*slot P.w b i + (P.top-off) :=
    slot_linear _ _ _ _ _ _ _ (by omega) hz hi
  have e1 : slot P.w m i = P.top := by
    unfold m
    rw [ones_eq _ _ (by omega),← packSum_const,slot_packSum _ _ _ _ _ hi]
    have := Nat.two_pow_pos P.w
    intro j _
    omega
  have e2 := congrArg (fun t => slot P.w t i) hc.2
  simp only [slot_and,e1] at e2
  have hh : P.top ≤ slot P.w z i := by
    calc P.top = slot P.w z i &&& P.top := e2.symm
      _ ≤ _ := Nat.and_le_left
  rw [eq,eqA i hi,eqB] at hh
  change off ≤ _
  omega

end N16.Separation.Net.Params
