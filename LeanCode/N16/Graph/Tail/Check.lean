module
public import N16.Graph.Tail.Common

/-!
# A kernel-checkable covering of all completions of a 14-label patch

Each 96-bit ticket consists of seven switch layers (56 bits), a
17-bit card number, the last-edge bit, and a 22-bit lane index.
A ticket covers its lane only after the transported adjacency matrix
has passed the card check.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def code (k : ℕ) (e : Bool) := Nat.add (Nat.mul 16 k) (cond e 1 0)

def index (t : ℕ) := Nat.land (Nat.shiftRight t 56) 131071
def lastEdge (t : ℕ) := tbit t 73
def lane (t : ℕ) := Nat.shiftRight t 74

def winning (lib : Library) (R x y t : ℕ) :=
  accepts (lib (index t))
    (network (board R (slot 16 x (lane t)) (slot 16 y (lane t)) (lastEdge t)) t)

def reward (lib : Library) (R x y t : ℕ) :=
  cond (winning lib R x y t) (Nat.shiftLeft 1 (code (lane t) (lastEdge t))) 0

def paid (lib : Library) (R x y data : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Nat.lor z (hold (slot 96 data i) (reward lib R x y)))

theorem code_inj {i j : ℕ} {a b : Bool} (h : code i a = code j b) : i = j ∧ a=b := by
  cases a <;> cases b <;>
    simp only [code,cond_true,cond_false,Nat.mul_eq,Nat.add_eq] at h <;> first | omega | simp_all

theorem paid_at {lib : Library} {R x y data count k : ℕ} {e : Bool}
    (h : (paid lib R x y data count).testBit (code k e) = true) :
    ∃ t, winning lib R x y t = true ∧ lane t = k ∧ lastEdge t = e := by
  induction count with
  | zero =>
    change Nat.testBit 0 _ = true at h
    simp at h
  | succ n ih =>
    change (paid lib R x y data n ||| hold (slot 96 data n) (reward lib R x y)).testBit _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,hold_eq] at h
    rcases h with h|h
    · exact ih h
    · generalize slot 96 data n = t at h
      rw [reward] at h
      cases w : winning lib R x y t with
      | false => simp [w] at h
      | true =>
        rw [w,cond_true] at h
        change (1 <<< code (lane t) (lastEdge t) : ℕ).testBit _ = true at h
        rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_iff] at h
        exact ⟨t,w,code_inj h⟩

def live (P : Patch) (R M T m x y : ℕ) (e : Bool) :=
  Nat.land (Nat.land (Nat.land (oldScreen m R x y) (compareRows m x y)) (localScreen P m x y M T e))
    (stronger P R M T m x y e)

def targets (P : Patch) (R M T m x y : ℕ) :=
  Nat.lor (live P R M T m x y false) (Nat.shiftLeft (live P R M T m x y true) 1)

def check (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :=
  let x := left n masks
  let y := right n masks
  let z := targets P R M T (size n) x y
  Nat.beq (Nat.land z (paid lib R x y data count)) z

variable {A : Adj} {P : Patch} {R M T n masks count data m x y k : ℕ}
variable {p : Equiv.Perm (Fin 16)} {stars bad : List Patch} {catalogue : List ℕ}
variable {e : Bool} {lib : Library}

theorem target_at (_hk : k < m) (hl : (slot 16 (live P R M T m x y e) k).testBit 0 = true) :
    (targets P R M T m x y).testBit (code k e) = true := by
  change (live P R M T m x y false ||| (live P R M T m x y true <<< 1)).testBit _ = _
  rw [Nat.testBit_or,Bool.or_eq_true]
  cases e with
  | false =>
    left
    change (live P R M T m x y false).testBit (16*k+0) = true
    rw [← test_slot _ _ (by decide : 0 < 16),hl]
  | true =>
    right
    change (_ <<< 1 : ℕ).testBit (16*k+1) = true
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 16*k+1 ≥ 1),Bool.true_and,
      Nat.add_sub_cancel,←Nat.add_zero (16*k),←test_slot _ _ (by decide : 0 < 16),hl]

theorem check_sound (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad) (hd : Present A p P n masks)
    (valid : Valid A catalogue lib) (hc : check lib P R M T n masks count data = true) :
    InCatalogue A catalogue := by
  let x := left n masks
  let y := right n masks
  obtain ⟨k,hk,hord,e,q,h⟩ := sorted_completion ok.diag ok.comm hd hp
  have hh : (slot 16 (live P R M T (size n) x y e) k).testBit 0 = true := by
    change (slot 16 (((oldScreen (size n) R x y &&& compareRows (size n) x y) &&&
      localScreen P (size n) x y M T e) &&& stronger P R M T (size n) x y e) k).testBit 0 = true
    rw [slot_and,slot_and,slot_and,old_screen_at hk hp hs ok h,compare_at hk hord,
      screen_at hk (numeric hp hs ok h),Nat.testBit_and,stronger_at hk hp hs ok h]
    rfl
  have hit := target_at hk hh
  let z := targets P R M T (size n) x y
  have eq : z &&& paid lib R x y data count = z := Nat.eq_of_beq_eq_true hc
  have hz : z.testBit (code k e) = true := hit
  rw [← eq,Nat.testBit_and,Bool.and_eq_true] at hz
  obtain ⟨t,ht,htk,hte⟩ := paid_at hz.2
  rw [winning,htk,hte] at ht
  exact checked_card (p := q) valid (fun i j => (board_read hp hs i j).trans (h i j)) ht

#print axioms check_sound
end N16.Graph.Tail
