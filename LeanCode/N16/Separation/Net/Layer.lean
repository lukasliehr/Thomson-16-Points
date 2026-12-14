module
public import N16.Separation.Net.Step

/-! # Masks selecting a coordinate of the cubic array -/
@[expose] public section
namespace N16.Separation.Net
open CAP

theorem slot_nest (w s x i j : ℕ) (hj : j < s) :
    slot w x (s*i+j) = slot w (slot (w*s) x i) j := by
  rw [slot_eq (w*s),Nat.mul_assoc,slot_mod _ _ _ _ hj,slot_div]

private theorem mask_rep (w n : ℕ) :
    mask (w*n) = packSum w n (fun _ => 2^w-1) := by
  induction n with
  | zero => simp [mask_eq]
  | succ n ih =>
    rw [packSum_succ,← ih,mask_eq,mask_eq,Nat.mul_succ,pow_add,Nat.mul_sub_one]
    rw [Nat.mul_comm (2^w)]
    have := Nat.two_pow_pos w
    have := Nat.le_mul_of_pos_left (2^w) (Nat.two_pow_pos (w*n))
    omega

private theorem slot_single (w i n : ℕ) :
    slot w (mask w <<< (w*n)) i = if i=n then mask w else 0 := by
  have sm : mask w < 2^w := by rw [mask_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  rcases lt_or_ge i n with h|h
  · rw [slot_lsh_z _ _ _ _ h,if_neg h.ne]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slot_lsh]
  cases k with
  | zero => simp [slot_zero_of_lt _ _ sm]
  | succ k =>
    have sm' : mask w < 2^(w*(k+1)) :=
      sm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    rw [slot_eq,Nat.div_eq_of_lt sm',Nat.zero_mod,if_neg (by omega)]

theorem slab (w s n m r i j l : ℕ) (hw : 0 < w) (hr : r < m)
    (hi : i < n) (hj : j < s) (hl : l < n) :
    slot w ((mask (w*s) * ones (w*s*n) m) <<< (w*s*l))
      ((s*n)*r + (s*i+j)) = if i=l then 2^w-1 else 0 := by
  have hpos : 0 < w*s*n := Nat.mul_pos (Nat.mul_pos hw (by omega)) (by omega)
  have hd : s*i+j < s*n := by
    calc s*i+j < s*i+s := by omega
      _ = s*(i+1) := by ring
      _ ≤ s*n := Nat.mul_le_mul_left _ hi
  have hc : (mask (w*s) <<< (w*s*l)) < 2^(w*s*n) := by
    rw [Nat.shiftLeft_eq,mask_eq]
    calc
      _ < 2^(w*s)*2^(w*s*l) := Nat.mul_lt_mul_of_pos_right
        (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.two_pow_pos _)
      _ = 2^(w*s*(l+1)) := by rw [←pow_add];congr 1;ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl)
  have he : (mask (w*s) * ones (w*s*n) m) <<< (w*s*l) =
      packSum (w*s*n) m (fun _ => mask (w*s) <<< (w*s*l)) := by
    rw [packSum_const,←ones_eq _ _ hpos,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    ring
  rw [he,slot_nest _ _ _ _ _ hd,←Nat.mul_assoc,
    slot_packSum _ _ _ (fun j _ => hc) r hr,slot_nest _ _ _ _ _ hj,slot_single]
  split
  · rw [mask_rep,slot_packSum _ _ _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) j hj]
  · simp [slot_eq]

namespace Params

def atPos (P : Params) (a r j i : ℕ) : ℕ :=
  (P.stride a * P.size) * r + (P.stride a*i + j)

def coord (P : Params) (left : Bool) (i : ℕ) := cond left (P.d-i) i

variable {P : Params} {a r i j n : ℕ}

theorem size_pos (P : Params) : 0 < P.size := Nat.succ_pos _

theorem stride_pos (P : Params) (a : ℕ) : 0 < P.stride a := by
  cases a with
  | zero => exact Nat.one_pos
  | succ a =>
    cases a
    · exact P.size_pos
    · exact Nat.mul_pos P.size_pos P.size_pos

theorem coord_le (P : Params) (left : Bool) (hi : i ≤ P.d) :
    P.coord left i ≤ P.d := by cases left <;> simp [coord,hi]

theorem atPos_lt (hr : r < P.total/(P.stride a * P.size))
    (hj : j < P.stride a) (hi : i ≤ P.d) :
    P.atPos a r j i < P.total := by
  have hi' : i+1 ≤ P.size := Nat.succ_le_succ hi
  have h1 := Nat.mul_le_mul_left (P.stride a) hi'
  have h2 := Nat.mul_le_mul_left (P.stride a*P.size) hr
  have h3 := Nat.mul_div_le P.total (P.stride a*P.size)
  unfold atPos
  rw [Nat.mul_succ] at h1 h2
  omega

theorem slot_layer (hw : P.b + 2 ≤ P.w) (hr : r < P.total/(P.stride a * P.size))
    (hj : j < P.stride a) (left : Bool) (hn : n ≤ P.d) (hi : i ≤ P.d) :
    slot P.w (P.layer a left n) (P.atPos a r j (P.coord left i)) =
      if i=n then 2^P.w-1 else 0 := by
  have h := slab P.w (P.stride a) P.size _ _ _ _ (P.coord left n) (by omega)
    hr (Nat.lt_succ_iff.mpr (P.coord_le left hi)) hj (Nat.lt_succ_iff.mpr (P.coord_le left hn))
  have eq : P.coord left i = P.coord left n ↔ i=n := by
    cases left <;> simp only [coord,cond_true,cond_false] <;> omega
  rw [if_congr eq rfl rfl] at h
  exact h

theorem slot_neighbor (P : Params) (x a r j : ℕ) (left : Bool) (hi : i < P.d) :
    slot P.w (P.neighbor a left x) (P.atPos a r j (P.coord left i)) =
      slot P.w x (P.atPos a r j (P.coord left (i+1))) := by
  cases left
  · change slot P.w (x >>> (P.w * P.stride a)) (P.atPos a r j i) =
      slot P.w x (P.atPos a r j (i+1))
    rw [slot_rsh];congr 1;unfold atPos;ring
  · change slot P.w (x <<< (P.w * P.stride a)) (P.atPos a r j (P.d-i)) =
      slot P.w x (P.atPos a r j (P.d-(i+1)))
    have eq : P.atPos a r j (P.d-i) = P.stride a + P.atPos a r j (P.d-(i+1)) := by
      unfold atPos
      rw [show P.d-i=P.d-(i+1)+1 by omega];ring
    rw [eq,slot_lsh]

end Params
end N16.Separation.Net
