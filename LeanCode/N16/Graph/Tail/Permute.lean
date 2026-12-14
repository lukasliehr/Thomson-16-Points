module
public import N16.Graph.Tail.Wire

/-! # Transport of a packed adjacency matrix through a switching stage -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP

variable {d r i j : ℕ}

theorem shift_rows (hr : r < 2^15) (hi : i < 16) (hj : j < 16) :
    (rows r <<< (16*d)).testBit (16*i+j) = (r <<< d).testBit i := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h : d ≤ i
  · rw [decide_eq_true h,decide_eq_true (by omega : 16*i+j ≥ 16*d),
      show 16*i+j-16*d=16*(i-d)+j by omega,row_wire hr (by omega) hj]
  · rw [decide_eq_false h,decide_eq_false (by omega : ¬16*i+j ≥ 16*d)]
    simp

theorem shift_cols (h : good d r = true) (hd : 0 < d) (hi : i < 16) (hj : j < 16) :
    (cols r <<< d).testBit (16*i+j) = (r <<< d).testBit j := by
  have hr := low_small h hd
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases a : d ≤ j
  · rw [decide_eq_true a,decide_eq_true (by omega : 16*i+j ≥ d),
      show 16*i+j-d=16*i+(j-d) by omega,col_wire hr hi (by omega)]
  · rw [decide_eq_false a,Bool.false_and]
    by_cases b : d ≤ 16*i+j
    · have hq : (16*i+j-d)%16+d ≥ 16 := by omega
      generalize ht : 16*i+j-d = t at *
      rw [show t = 16*(t/16) + t%16 from (Nat.div_add_mod _ _).symm,
        col_wire hr (by omega) (by omega)]
      rw [Bool.and_eq_false_iff]
      exact Or.inr (Bool.eq_false_iff.mpr (fun hh => (rise h hh).not_ge hq))
    · rw [decide_eq_false b,Bool.false_and]

theorem switch_rows (x : ℕ) (h : good d r = true) (hd : 0 < d)
    (hi : i < 16) (hj : j < 16) :
    (swap x (rows r) (16*d)).testBit (16*i+j) = x.testBit (16*step d r i+j) := by
  have hr := low_small h hd
  have sep : (rows r).testBit (16*i+j) = true → (rows r <<< (16*d)).testBit (16*i+j) = false := by
    rw [row_wire hr hi hj,shift_rows hr hi hj]
    exact apart h _
  rw [swap_bit x _ _ _ sep,step,step,row_wire hr hi hj,shift_rows hr hi hj]
  split_ifs with a b
  · congr 1; omega
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at b
    congr 1; omega
  · rfl

theorem switch_cols (x : ℕ) (h : good d r = true) (hd : 0 < d)
    (hi : i < 16) (hj : j < 16) :
    (swap x (cols r) d).testBit (16*i+j) = x.testBit (16*i+step d r j) := by
  have hr := low_small h hd
  have sep : (cols r).testBit (16*i+j) = true → (cols r <<< d).testBit (16*i+j) = false := by
    rw [col_wire hr hi hj,shift_cols h hd hi hj]
    exact apart h _
  rw [swap_bit x _ _ _ sep,step,step,col_wire hr hi hj,shift_cols h hd hi hj]
  split_ifs with a b
  · congr 1; omega
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at b
    congr 1; omega
  · rfl

/-- Evaluate a packed value once before passing it on. -/
def hold (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => f n) (Nat.add x 1)

theorem hold_eq (x : ℕ) (f : ℕ → ℕ) : hold x f = f x := rfl

def switch (x d r : ℕ) :=
  hold r fun q => hold (swap x (rows q) (Nat.mul 16 d)) fun v => swap v (cols q) d

def bit (x : ℕ) (i j : Fin 16) := tbit (slot 16 x i) j

theorem switch_sound (x : ℕ) (h : good d r = true) (hd : 0 < d) (i j : Fin 16) :
    bit (switch x d r) i j = bit x (switchPerm h i) (switchPerm h j) := by
  simp only [bit,tbit_eq_testBit,test_slot _ _ (Fin.isLt _),switch,hold_eq]
  rw [switch_cols _ h hd i.isLt j.isLt]
  exact switch_rows _ h hd i.isLt (step_lt h j.isLt)

def Transport (x y : ℕ) := ∃ σ : Equiv.Perm (Fin 16), ∀ i j, bit y i j = bit x (σ i) (σ j)

theorem Transport.refl (x : ℕ) : Transport x x := ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem Transport.step {x y : ℕ} (ht : Transport x y) (h : good d r = true) (hd : 0 < d) :
    Transport x (switch y d r) := by
  obtain ⟨σ,hσ⟩ := ht
  exact ⟨(switchPerm h).trans σ,fun i j => (switch_sound y h hd i j).trans (hσ _ _)⟩

end N16.Graph.Tail

