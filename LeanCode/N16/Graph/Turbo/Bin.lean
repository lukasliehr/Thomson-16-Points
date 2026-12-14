module
public import N16.Graph.Turbo.Routed
public import N16.Graph.Propagate.StrongPiece

/-! # Grouped projection obstructions using both board halves at once -/

@[expose] public section

namespace N16.Graph.Fan.Bin
open CAP N11.Circ Tail
set_option maxHeartbeats 1500000

def purchase (s : Snapshot) (rows entry : ℕ) :=
  let t := Nat.land entry (mask 73)
  hold (Nat.land (Nat.shiftRight entry 73) 16383) fun start =>
  hold (slot 14 rows start) fun b =>
  hold (Turbo.move blockers t) fun c =>
    cond (Prune.baseTest s c b)
      (hold (Prune.support c s.size) fun w => Prune.paidRows rows start w b (Nat.shiftRight entry 87))
      0

def batch (s : Snapshot) (rows entries : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i z =>
    Nat.lor z (hold (slot 101 entries i) (purchase s rows))

theorem purchase_eq (s : Snapshot) (rows : ℕ) : purchase s rows = Prune.purchase s rows := by
  have hf : Turbo.move blockers = relocate blockers := funext (Turbo.move_eq blockers)
  unfold purchase
  rw [hf]
  rfl

theorem batch_eq (s : Snapshot) (rows entries n : ℕ) :
    batch s rows entries n = Prune.batch s rows entries n := by
  unfold batch
  rw [purchase_eq]
  rfl

noncomputable def barred (P : Patch) (R w : ℕ) : Bool :=
  strict (Turbo.move blockers w) fun c =>
  accepts c R && subset (care c) (knownMask P)

variable {X : Family} {p : ℕ → Fin 16} {s : Snapshot} {r : ℕ} {keys : List ℕ}
    (ctx : Context X r keys blockers complete) (h : s.Holds X p r)

include ctx h in
theorem barred_false (w : ℕ) (hit : barred s.patch s.matrix w = true) : False := by
  rw [barred,strict_eq,Turbo.move_eq,relocate,hold_eq,hold_eq,Bool.and_eq_true] at hit
  exact partial_safe (partial_board h.fits.fits h.accurate.matrix h.pad h.small h.closed)
    (move_safe (ctx.short (index w)) w) hit.2 hit.1

noncomputable def single (strong : Bool) (r : Nat) (s : Snapshot) (m hint : Nat) :=
  cond (Nat.beq hint 0) (!(rowOk r s.size s.matrix m))
    (cond (Nat.blt hint 16777216)
      (cond strong (strongInvalid s.patch s.matrix m hint) (invalid s.patch s.matrix m hint))
      (Nat.blt s.size 14 && barred (s.patch.add m) (insert s.size s.matrix m) hint))

noncomputable def remove (strong : Bool) (r : Nat) (s : Snapshot) (payload : Nat) : Nat → Nat :=
  Nat.rec 0 fun i a => Nat.lor a (hold (slot 88 payload i) fun z =>
    hold (Nat.land z 16383) fun m => hold (Nat.shiftRight z 14) fun h =>
      cond (single strong r s m h) (pow m) 0)

include ctx h in
theorem single_false (strong : Bool) {y : Fin 16} (hy : ¬Labelled p s.size y) (t : ℕ) :
    single strong r s (maskOf X p s.size y) t = false := by
  unfold single
  cases Nat.beq t 0
  · rw [cond_false]
    cases Nat.blt t 16777216
    · rw [cond_false,Bool.eq_false_iff]
      intro hit
      rw [Bool.and_eq_true,Nat.blt_eq] at hit
      exact barred_false ctx (h.extend hit.1 hy) t hit.2
    · rw [cond_true]
      cases strong with
      | false =>
        exact invalid_false ctx.minimal h.fits.fits h.accurate.matrix h.blank.clean
          h.small h.graph h.closed hy t
      | true =>
        exact strongInvalid_false ctx.minimal h.fits.fits h.accurate.matrix h.blank.clean
          h.small h.graph h.closed hy t
  · rw [cond_true,Bool.not_eq_false']
    exact row_ok ctx.minimal ctx.rank ctx.avoid h.fits.fits h.accurate.matrix h.small hy

include ctx h in
theorem remove_false (strong : Bool) {y : Fin 16} (hy : ¬Labelled p s.size y)
    (payload n : ℕ) : tbit (remove strong r s payload n) (maskOf X p s.size y) = false := by
  induction n with
  | zero => simp [remove,tbit_eq_testBit]
  | succ n ih =>
    let z := slot 88 payload n
    change tbit (remove strong r s payload n |||
      cond (single strong r s (Nat.land z 16383) (Nat.shiftRight z 14))
        (pow (Nat.land z 16383)) 0) _ = false
    rw [tbit_eq_testBit,Nat.testBit_or,←tbit_eq_testBit,ih,Bool.false_or]
    cases e : single strong r s (Nat.land z 16383) (Nat.shiftRight z 14)
    · rw [cond_false,Nat.zero_testBit]
    · rw [cond_true,pow_eq,Nat.testBit_two_pow,decide_eq_false_iff_not]
      intro eq
      rw [eq,single_false ctx h strong hy] at e
      contradiction

end N16.Graph.Fan.Bin
