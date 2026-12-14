module
public import N16.Graph.Tail.Card

/-! # The two unlabelled vertices may be ordered by their projections -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def swapped (p : Equiv.Perm (Fin 16)) := (Equiv.swap 14 15).trans p

theorem swap_low (p : Equiv.Perm (Fin 16)) (i : Fin 16) (hi : i.val < 14) : swapped p i = p i := by
  rw [swapped,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

variable {A : Adj} {P : Patch} {p : Equiv.Perm (Fin 16)} {n m : ℕ}

theorem swap_present (hp : P.n = 14) (h : Present A p P n m) : Present A (swapped p) P n m := by
  unfold Present at h ⊢
  rw [hp] at h ⊢
  constructor
  · intro i j hi hj ne
    rw [swap_low p i hi,swap_low p j hj]
    exact h.1 i j hi hj ne
  · intro j hj
    have hu : 14 ≤ (Equiv.swap (14 : Fin 16) 15 j).val := by
      rcases (show j = 14 ∨ j = 15 by omega) with rfl|rfl <;> simp
    obtain ⟨k,hk,hv⟩ := h.2 _ hu
    exact ⟨k,hk,fun i hi => by rw [swap_low p i hi]; exact hv i hi⟩

theorem clean_ext {a b : ℕ} (h : ∀ i < 14, tbit a i = tbit b i) : clean a = clean b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [clean_bit,clean_bit]
  by_cases hi : i < 14
  · rw [h i hi]
  · simp [hi]

theorem sorted_completion (diag : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i)
    (h : Present A p P n m) (hp : P.n = 14) :
    ∃ k < size n, clean (slot 16 (left n m) k) ≤ clean (slot 16 (right n m) k) ∧
      ∃ (e : Bool) (q : Equiv.Perm (Fin 16)), ∀ i j,
        full P (slot 16 (left n m) k) (slot 16 (right n m) k) e i j = A (q i) (q j) := by
  obtain ⟨k,hk,e,hf⟩ := completion diag sym h hp
  rcases le_total (clean (slot 16 (left n m) k)) (clean (slot 16 (right n m) k)) with le|le
  · exact ⟨k,hk,le,e,p,hf⟩
  obtain ⟨j,hj,e',hg⟩ := completion diag sym (swap_present hp h) hp
  refine ⟨j,hj,?_,e',swapped p,hg⟩
  have ha : clean (slot 16 (left n m) j) = clean (slot 16 (right n m) k) := by
    apply clean_ext
    intro i hi
    have hi' : (Fin.ofNat 16 i).val < 14 := by change i % 16 < 14;omega
    rw [← old_a (P := P) (e := e') (b := slot 16 (right n m) j) hi,
      ← old_b (P := P) (e := e) (a := slot 16 (left n m) k) hi,
      hg,hf,swap_low p _ hi',swapped,Equiv.trans_apply,Equiv.swap_apply_left]
  have hb : clean (slot 16 (right n m) j) = clean (slot 16 (left n m) k) := by
    apply clean_ext
    intro i hi
    have hi' : (Fin.ofNat 16 i).val < 14 := by change i % 16 < 14;omega
    rw [← old_b (P := P) (e := e') (a := slot 16 (left n m) j) hi,
      ← old_a (P := P) (e := e) (b := slot 16 (right n m) k) hi,
      hg,hf,swap_low p _ hi',swapped,Equiv.trans_apply,Equiv.swap_apply_right]
  rwa [ha,hb]

def cropped (m x : ℕ) := Nat.land x (scale m 16383)

theorem cropped_eq (m x : ℕ) :
    cropped m x = packSum 16 m (fun i => clean (slot 16 x i)) := by
  have h : cropped m x < 2^(16*m) := by
    apply lt_of_le_of_lt Nat.and_le_right
    change 16383 * ones 16 m < _
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => by decide)
  refine (packSum_slot _ _ _ h).symm.trans ?_
  apply packSum_congr
  intro i hi
  change slot 16 (x &&& scale m 16383) i = _
  rw [slot_and,read_scale (by decide) hi]
  rfl

def compareRows (m x y : ℕ) :=
  tap m (Nat.sub (Nat.add (cropped m y) (scale m 16384)) (cropped m x)) 14

theorem compare_at {x y i : ℕ} (hi : i < m) (hle : clean (slot 16 x i) ≤ clean (slot 16 y i)) :
    slot 16 (compareRows m x y) i = 1 := by
  let f (j : ℕ) := clean (slot 16 y j) + 16384 - clean (slot 16 x j)
  have hc (j : ℕ) : f j < 2^15 := by
    unfold f
    have := clean_small (slot 16 y j)
    omega
  have eq : cropped m y + scale m 16384 - cropped m x = packSum 16 m f := by
    rw [cropped_eq,cropped_eq]
    change _ + 16384 * ones 16 m - _ = _
    rw [ones_eq _ _ (by decide),← packSum_add_const,packSum_sub]
    · intro j _
      have := clean_small (slot 16 x j)
      omega
  change slot 16 (tap m (cropped m y + scale m 16384 - cropped m x) 14) i = 1
  rw [eq,(tap_lanes _ _ (by decide : 14 < 16)).read hi]
  simp only [one,tbit_eq_testBit,slot_packSum 16 m f
    (fun j _ => (hc j).trans (by decide)) i hi,Nat.testBit_eq_decide_div_mod_eq]
  have hh : 16384 ≤ f i := by unfold f; omega
  have := hc i
  norm_num
  omega

#print axioms sorted_completion
end N16.Graph.Tail
