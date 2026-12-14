module
public import N16.Graph.Tail.Apply

/-!
# Shared tickets for multiple assignments to the final two labels

The low seven bytes of a ticket now encode transport from the card
to the host. The next 17 bits select the card as before. No lane
number is needed, since every matching lane is covered at once.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net

def relocate (lib : Library) (t : ℕ) :=
  hold (index t) fun i => hold (lib i) fun c => moved c t

def grant (lib : Library) (m x y R t : ℕ) :=
  hold (relocate lib t) (credit m x y R)

def total (lib : Library) (m x y R data : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Nat.lor z (hold (slot 73 data i) (grant lib m x y R)))

def force (x : ℕ) (f : ℕ → Bool) := Nat.rec (motive := fun _ => Bool) true (fun i _ => f i) (Nat.add x 1)
theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := rfl

def fastCheck (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :=
  force (size n) fun m => force (left n masks) fun x => force (right n masks) fun y =>
  force (targets P R M T m x y) fun z =>
  Nat.beq (Nat.land z (total lib m x y R data count)) z

variable {A : Adj} {P : Patch} {R M T n masks count data m x y k : ℕ}
variable {p : Equiv.Perm (Fin 16)} {stars bad : List Patch} {catalogue : List ℕ}
variable {e : Bool} {lib : Library}

theorem credit_at (h : (total lib m x y R data count).testBit (code k e) = true) :
    ∃ t, (credit m x y R (moved (lib (index t)) t)).testBit (code k e) = true := by
  induction count with
  | zero =>
    change Nat.testBit 0 _ = true at h
    simp at h
  | succ n ih =>
    change (total lib m x y R data n |||
      hold (slot 73 data n) (grant lib m x y R)).testBit _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,hold_eq] at h
    rcases h with h|h
    · exact ih h
    · rw [grant,hold_eq,relocate,hold_eq,hold_eq] at h
      exact ⟨_,h⟩

theorem fastCheck_sound (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad) (hd : Present A p P n masks)
    (valid : Valid A catalogue lib) (hc : fastCheck lib P R M T n masks count data = true) :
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
  rw [fastCheck,force_eq,force_eq,force_eq,force_eq] at hc
  have eq : z &&& total lib (size n) x y R data count = z := Nat.eq_of_beq_eq_true hc
  have hz : z.testBit (code k e) = true := hit
  rw [← eq,Nat.testBit_and,Bool.and_eq_true] at hz
  obtain ⟨t,ht⟩ := credit_at hz.2
  obtain ⟨hf,hv⟩ := credit_hit ht
  exact use_moved hp hs (move_safe (valid (index t)) t) hk h hf hv

#print axioms fastCheck_sound
end N16.Graph.Tail
