module
public import N16.Graph.Propagate.Strong
public import N16.Graph.Fan.Piece

/-!
# Replay of the stronger common-neighbour exclusions

Only the common-neighbour tickets and the row removal step have changed.
All other continuations use the original verification theorems.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Tail
set_option maxHeartbeats 1500000

namespace Tight
noncomputable def deleted (lib : Tail.Library) (r : Nat) (s : Snapshot) (m hint : Nat) : Bool :=
  cond (Nat.beq hint 0) (!(rowOk r s.size s.matrix m))
    (cond (Nat.blt hint 16777216) (strongInvalid s.patch s.matrix m hint)
      (Nat.blt s.size 14 && rejects lib (s.patch.add m) (insert s.size s.matrix m) hint))

noncomputable def eraseWord (lib : Tail.Library) (r : Nat) (s : Snapshot) (z : Nat) : Nat :=
  let m := Nat.land z 16383
  cond (deleted lib r s m (Nat.shiftRight z 14)) (pow m) 0

noncomputable def erasures (lib : Tail.Library) (r : Nat) (s : Snapshot) (payload : Nat) : Nat → Nat :=
  Nat.rec 0 fun i a => Nat.lor a (eraseWord lib r s (slot 88 payload i))

variable {x : Family} {r : ℕ} {catalogue : List ℕ} {lib last : Tail.Library}
    {s : Snapshot} {p : ℕ → Fin 16}

theorem deleted_false (ctx : Context x r catalogue lib last) (h : s.Holds x p r)
    {y} (fresh : ¬Labelled p s.size y) (hint : ℕ) :
    deleted lib r s (maskOf x p s.size y) hint = false := by
  unfold deleted
  cases Nat.beq hint 0
  · rw [cond_false]
    cases Nat.blt hint 16777216
    · rw [cond_false,Bool.eq_false_iff]
      intro hit
      rw [Bool.and_eq_true,Nat.blt_eq] at hit
      have ha := h.extend hit.1 fresh
      exact rejects_sound ctx.short ha.fits.fits ha.accurate.matrix ha.pad ha.small ha.closed hit.2
    · exact strongInvalid_false ctx.minimal h.fits.fits h.accurate.matrix h.blank.clean h.small
        h.graph h.closed fresh hint
  · rw [cond_true]
    have ok : rowOk r s.size s.matrix (maskOf x p s.size y) = true :=
      row_ok ctx.minimal ctx.rank ctx.avoid h.fits.fits h.accurate.matrix h.small fresh
    rw [ok]
    rfl

theorem erased_false (ctx : Context x r catalogue lib last) (h : s.Holds x p r)
    {y} (fresh : ¬Labelled p s.size y) (payload cnt : ℕ) :
    tbit (erasures lib r s payload cnt) (maskOf x p s.size y) = false := by
  induction cnt with
  | zero => simp [erasures,tbit_eq_testBit]
  | succ n ih =>
    let z := slot 88 payload n
    change tbit (erasures lib r s payload n ||| eraseWord lib r s z) _ = false
    rw [tbit_eq_testBit,Nat.testBit_or,←tbit_eq_testBit,ih,Bool.false_or,eraseWord]
    cases e : deleted lib r s (Nat.land z 16383) (Nat.shiftRight z 14)
    · rw [cond_false,Nat.zero_testBit]
    · rw [cond_true,pow_eq,Nat.testBit_two_pow,decide_eq_false_iff_not]
      intro eq
      rw [eq,deleted_false ctx h fresh] at e
      contradiction

noncomputable def gone (lib : Library) (r : Nat) (s : Snapshot) (m hint : Nat) : Bool :=
  cond (Nat.beq hint 0) (!(rowOk r s.size s.matrix m))
    (cond (Nat.blt hint 16777216) (strongInvalid s.patch s.matrix m hint)
      (Nat.blt s.size 14 && denied lib (s.patch.add m) (insert s.size s.matrix m) hint))

noncomputable def removals (lib : Library) (r : Nat) (s : Snapshot) (payload : Nat) : Nat → Nat :=
  Nat.rec 0 fun i a => Nat.lor a (hold (slot 88 payload i) fun z =>
    hold (Nat.land z 16383) fun m => hold (Nat.shiftRight z 14) fun h =>
      cond (gone lib r s m h) (pow m) 0)

theorem removals_eq (lib : Library) (r : Nat) (s : Snapshot) (payload k : Nat) :
    removals lib r s payload k = erasures lib r s payload k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.lor (removals lib r s payload k) _ = _
    rw [ih]
    rfl


theorem prune (n data : ℕ) (h : Cleared r (s.trim (removals blockers r s data n))) :
    Cleared r s := by
  rw [removals_eq] at h
  intro X p keys ctx st
  apply h ctx (p := p)
  exact st.trim fun _ hy e => Bool.false_ne_true ((erased_false ctx st hy data n).symm.trans e)

noncomputable def leaf (r : Nat) (s : Snapshot) (p : Proof) : Bool :=
  match p with
  | .forbid t => strongInvalidNow s.patch s.matrix t
  | _ => rapid blockers complete r p s

private theorem ordinary {t : Proof} (h : rapid blockers complete r t s = true) : Cleared r s :=
  Cleared.replay t h

theorem leaf_sound (p : Proof) (h : leaf r s p = true) : Cleared r s := by
  cases p with
  | forbid t =>
    intro X p keys ctx st
    have e := strongInvalidNow_false ctx.minimal st.fits.fits st.accurate.matrix t
    change strongInvalidNow s.patch s.facts.rows t = true at h
    exact (Bool.false_ne_true (e.symm.trans h)).elim
  | _ => simp only [leaf] at h; exact ordinary h

end Tight

inductive StrongPiece (r : Nat) where
  | proven (s : Snapshot) (h : Cleared r s)
  | leaf (proof : Proof)
  | finish (n masks count data : ℕ)
  | lone (next : StrongPiece r)
  | propagate (next : StrongPiece r)
  | filter (next : StrongPiece r)
  | prune (cnt entries : Nat) (next : StrongPiece r)
  | close (w : Nat) (next : StrongPiece r)
  | split (w m : Nat) (take leave : StrongPiece r)

namespace StrongPiece
variable {r : ℕ}

noncomputable def check : StrongPiece r → Snapshot → Bool
  | .proven u _, s => equal s u
  | .leaf p, s => Tight.leaf r s p
  | .finish n masks count data, s => Nat.beq s.size 14 && subset s.rows (rowSet masks n) &&
      fastCheck complete s.patch s.matrix s.facts.edges s.facts.tri n masks count data
  | .lone next, s => Nat.blt s.size 14 && Nat.beq s.rows 1 && freeze (s.extend 0) next.check
  | .propagate next, s => freeze (s.next r) next.check
  | .filter next, s => freeze (s.keepRows (screen r s)) next.check
  | .prune n data next, s => freeze (s.trim (Tight.removals blockers r s data n)) next.check
  | .close w next, s => Nat.blt w s.size && Nat.beq (s.hits w) 0 && freeze (s.shut w) next.check
  | .split w m take leave, s => cut s w m && freeze (s.extend m) take.check &&
      freeze (s.trim (pow m)) leave.check

theorem sound (p : StrongPiece r) {s : Snapshot} (h : p.check s = true) : Cleared r s := by
  induction p generalizing s with
  | proven u hu =>
    rw [check] at h
    exact Cleared.join (u:=u) (@hu) h
  | leaf p =>
    rw [check] at h
    exact Tight.leaf_sound p h
  | finish n rows count data =>
    intro X p keys ctx st
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨σ,_,pres⟩ := st.fits.terminal
      (lt_of_lt_of_le (by decide : 0<11) st.large)
      (st.small.trans (by decide)) h.1.2
    obtain ⟨_,ok⟩ := ctx.eligible
    exact Tail.fastCheck_sound h.1.1 st.accurate.stats ok pres ctx.full h.2
  | lone p ih =>
    rw [check,Bool.and_eq_true,freeze_eq] at h
    exact Cleared.lone h.1 (ih h.2)
  | propagate p ih =>
    rw [check,freeze_eq] at h
    exact Cleared.propagate (ih h)
  | filter p ih =>
    rw [check,freeze_eq] at h
    exact Cleared.filter (ih h)
  | prune n payload p ih =>
    rw [check,freeze_eq] at h
    exact Tight.prune n payload (ih h)
  | close w p ih =>
    rw [check,Bool.and_eq_true,freeze_eq] at h
    exact Cleared.close w h.1 (ih h.2)
  | split w m l u hl hu =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,freeze_eq,freeze_eq] at h
    exact Cleared.split w m h.1.1 (hl h.1.2) (hu h.2)

theorem discharge {P : Patch} (R : ℕ) (p : StrongPiece r)
    (h : (startOk P R && freeze (initial P R) p.check) = true) : Excluded r P := by
  rw [Bool.and_eq_true,freeze_eq] at h
  exact Excluded.start R h.1 (p.sound h.2)

/-- info: 'N16.Graph.Fan.StrongPiece.discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms discharge
end StrongPiece
end N16.Graph.Fan
