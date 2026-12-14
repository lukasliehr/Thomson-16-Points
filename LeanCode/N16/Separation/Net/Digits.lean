module
public import N16.Separation.Net.Kernel
public import CAP.Core.PackedLemmas

/-! # Exact digit arithmetic for midpoint subdivision -/
@[expose] public section
namespace N16.Separation.Net
open CAP

theorem slot_and (w x y i : ℕ) :
    slot w (x &&& y) i = slot w x i &&& slot w y i := by
  rw [slot_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow, slot_eq, slot_eq]

theorem slot_or (w x y i : ℕ) :
    slot w (x ||| y) i = slot w x i ||| slot w y i := by
  rw [slot_eq, Nat.or_div_two_pow, Nat.or_mod_two_pow, slot_eq, slot_eq]

theorem slot_lsh (w x i k : ℕ) :
    slot w (x <<< (w*k)) (k+i) = slot w x i := by
  rw [Nat.shiftLeft_eq]
  simpa only [zero_add] using slot_add_mul_hi w k 0 x i (Nat.two_pow_pos _)

theorem slot_lsh_z (w x i k : ℕ) (h : i < k) :
    slot w (x <<< (w*k)) i = 0 := by
  rw [Nat.shiftLeft_eq]
  have e := slot_add_mul_lo w k 0 x i (Nat.two_pow_pos _) h
  rw [zero_add] at e
  rw [e,slot_eq]; simp

theorem slot_rsh (w x i k : ℕ) :
    slot w (x >>> (w*k)) i = slot w x (k+i) := by
  rw [Nat.shiftRight_eq_div_pow, slot_div]

theorem slot_linear (w m x y a b c : ℕ) (hw : 0 < w)
    (h : ∀ i < m, a * slot w x i + b * slot w y i + c < 2 ^ w)
    {i : ℕ} (hi : i < m) :
    slot w (a*x + b*y + c*ones w m) i = a * slot w x i + b * slot w y i + c := by
  have tr (z : ℕ) : packSum w m (slot w z) = z % 2^(w*m) := by
    refine Eq.trans ?_ (packSum_slot w m _ (Nat.mod_lt z (Nat.two_pow_pos (w*m))))
    exact packSum_congr _ _ fun j hj => (slot_mod _ _ _ _ hj).symm
  have eq := slot_packSum w m (fun j => a * slot w x j + b * slot w y j + c) h i hi
  rw [packSum_add_const,packSum_add,packSum_mul,packSum_mul,tr,tr,← ones_eq w m hw] at eq
  refine Eq.trans ?_ eq
  rw [← slot_mod w _ m i hi]
  conv_rhs => rw [← slot_mod w _ m i hi]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

theorem slot_half (w n x i : ℕ) (hn : n+1 ≤ w) :
    slot w (x >>> 1) i % 2^n = (slot w x i / 2) % 2^n := by
  rw [Nat.shiftRight_eq_div_pow,slot_eq,slot_eq,pow_one,Nat.div_div_eq_div_mul,
    Nat.mul_comm 2, ← Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show n ≤ w by omega))]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2^w = 2 * (2^n * 2^k) from by rw [hk,pow_add,pow_succ];ring]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

namespace Params

variable {P : Params} {x : ℕ}

theorem bias_eq (P : Params) : P.bias = 2^P.b := Nat.one_shiftLeft _
theorem top_eq (P : Params) : P.top = 2^(P.w-1) := Nat.one_shiftLeft _
theorem top_twice (hw : P.b + 2 ≤ P.w) : 2^P.w = 2 * P.top := by
  rw [top_eq]; exact two_pow_pred (by omega)

theorem slot_cap (hw : P.b + 2 ≤ P.w) {i : ℕ} (hi : i < P.total) :
    slot P.w P.cap i = 2^(P.b+1)-1 := by
  have h : 2^(P.b+1)-1 < 2^P.w :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold cap
  change slot P.w (mask (P.b+1) * ones P.w P.total) i = _
  rw [mask_eq,ones_eq _ _ (by omega),← packSum_const,slot_packSum _ _ _ (fun j _ => h) i hi]

theorem fit_at (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    {i : ℕ} (hi : i < P.total) : slot P.w x i < 2^(P.b+1) := by
  have he : x &&& P.cap = x := Nat.eq_of_beq_eq_true hf
  have e := congrArg (fun z => slot P.w z i) he
  simp only [slot_and,slot_cap hw hi,Nat.and_two_pow_sub_one_eq_mod] at e
  exact e ▸ Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fit_blur (P : Params) (a : ℕ) (left : Bool) (x : ℕ) :
    P.fits (P.blur a left x) = true := by
  apply Nat.beq_eq.mpr
  change (_ &&& P.cap) &&& P.cap = _ &&& P.cap
  rw [Nat.and_assoc,Nat.and_self]

end Params
end N16.Separation.Net
