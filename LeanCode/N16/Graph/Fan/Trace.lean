module
public import N16.Graph.Fan.Engine
public import N16.Graph.Propagate.K23
/-!
# A finite language for replaying the projection search

All masks and indices in an input are untrusted. A branch either proves
a contradiction, covers all remaining rows, or supplies proofs for both
cases of a split.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP
set_option maxHeartbeats 1500000

/-- A row is excluded by a partial link, a five-point obstruction,
or a reindexed obstruction from the energy certificates. -/
noncomputable def deleted (lib : Tail.Library) (r : Nat) (s : Snapshot) (m hint : Nat) : Bool :=
  cond (Nat.beq hint 0) (!(rowOk r s.size s.matrix m))
    (cond (Nat.blt hint 16777216) (invalid s.patch s.matrix m hint)
      (Nat.blt s.size 14 && rejects lib (s.patch.add m) (insert s.size s.matrix m) hint))

noncomputable def eraseWord (lib : Tail.Library) (r : Nat) (s : Snapshot) (z : Nat) : Nat :=
  let m := Nat.land z 16383
  cond (deleted lib r s m (Nat.shiftRight z 14)) (pow m) 0

noncomputable def erasures (lib : Tail.Library) (r : Nat) (s : Snapshot) (payload : Nat) : Nat → Nat :=
  Nat.rec 0 fun i a => Nat.lor a (eraseWord lib r s (slot 88 payload i))

inductive Proof
  | impossible
  | block (ticket : Nat)
  | forbid (witness : Nat)
  | empty
  | lone (next : Proof)
  | propagate (next : Proof)
  | filter (next : Proof)
  | prune (cnt entries : Nat) (next : Proof)
  | close (w : Nat) (next : Proof)
  | split (w m : Nat) (take leave : Proof)
  | finish (n masks count tickets : Nat)

def cut (s : Snapshot) (w m : Nat) : Bool :=
  Nat.blt s.size 14 && Nat.blt w s.size && Nat.blt m (pow s.size) &&
  Nat.blt (s.hits w) (pow (Nat.succ m))

noncomputable def verify (lib last : Tail.Library) (r : Nat) : Proof → Snapshot → Bool
  | .impossible, s => !(valid r s.patch s.facts)
  | .block t, s => rejects lib s.patch s.matrix t
  | .forbid t, s => invalidNow s.patch s.matrix t
  | .empty, s => Nat.beq s.rows 0
  | .lone next, s => Nat.blt s.size 14 && Nat.beq s.rows 1 && verify lib last r next (s.extend 0)
  | .propagate next, s => verify lib last r next (s.next r)
  | .filter next, s => verify lib last r next (s.keepRows (s.gate r))
  | .prune n data next, s => verify lib last r next (s.trim (erasures lib r s data n))
  | .close w next, s => Nat.blt w s.size && Nat.beq (s.hits w) 0 &&
      verify lib last r next (s.shut w)
  | .split w m take leave, s => cut s w m && verify lib last r take (s.extend m) &&
      verify lib last r leave (s.trim (pow m))
  | .finish n masks count data, s => Nat.beq s.size 14 && subset s.rows (rowSet masks n) &&
      Tail.check last s.patch s.matrix s.facts.edges s.facts.tri n masks count data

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
    · exact invalid_false ctx.minimal h.fits.fits h.accurate.matrix h.blank.clean h.small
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

theorem fresh (h : s.Holds x p r) : ∃ y, ¬Labelled p s.size y := by
      by_contra! h'
      have e : (Finset.univ : Finset (Fin 16)) ⊆ (Finset.range s.size).image p := by
        intro y _
        obtain ⟨i,hi,hy⟩ := h' y
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,hy⟩
      have u := (Finset.card_le_card e).trans Finset.card_image_le
      rw [Finset.card_range,Finset.card_univ,Fintype.card_fin] at u
      exact (by decide : ¬16 ≤ 14) (u.trans h.small)

theorem verify_sound (ctx : Context x r catalogue lib last) (pr : Proof)
    (h : s.Holds x p r) (ht : verify lib last r pr s = true) :
    InCatalogue (contacts x) catalogue := by
  induction pr generalizing s p with
  | impossible =>
    rw [verify,(h.propagate_ok ctx).1] at ht
    contradiction
  | block ticket =>
    rw [verify] at ht
    exact (rejects_sound ctx.short h.fits.fits h.accurate.matrix h.pad h.small h.closed ht).elim
  | forbid cert =>
    rw [verify,Snapshot.matrix,invalidNow_false ctx.minimal h.fits.fits h.accurate.matrix] at ht
    contradiction
  | empty =>
    rw [verify,Nat.beq_eq] at ht
    obtain ⟨y,hy⟩ := fresh h
    have bad := h.fits.admits y hy
    rw [ht,tbit_eq_testBit,Nat.zero_testBit] at bad
    contradiction
  | lone _ ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ht
    obtain ⟨y,hy⟩ := fresh h
    have eq := h.fits.admits y hy
    rw [ht.1.2,tbit_eq_testBit,show (1:ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_iff] at eq
    have hd := h.extend ht.1.1 hy
    change 0 = maskOf x p s.size y at eq
    rw [←eq] at hd
    exact ih hd ht.2
  | propagate _ ih =>
    rw [verify] at ht
    exact ih (h.propagate_ok ctx).2.1 ht
  | filter _ ih =>
    rw [verify] at ht
    exact ih (h.propagate_ok ctx).2.2 ht
  | prune n payload _ ih =>
    rw [verify] at ht
    exact ih (h.trim fun y hy e => Bool.false_ne_true ((erased_false ctx h hy payload n).symm.trans e)) ht
  | close w _ ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ht
    exact ih (h.close ht.1.1 ht.1.2) ht.2
  | split w m l u hl hu =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ht
    have hcut := ht.1.1
    simp only [cut,Bool.and_eq_true,Nat.blt_eq] at hcut
    by_cases occ : ∃ y, ¬Labelled p s.size y ∧ maskOf x p s.size y = m
    · obtain ⟨y,hy,e⟩ := occ
      have hh := h.extend hcut.1.1.1 hy
      rw [e] at hh
      exact hl hh ht.1.2
    · refine hu (p:=p) ?_ ht.2
      refine h.trim fun y hy e => occ ⟨y,hy,?_⟩
      rw [tbit_eq_testBit,pow_eq,Nat.testBit_two_pow,decide_eq_true_iff] at e
      exact e.symm
  | finish n rows count data =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at ht
    have hsm := h.small
    have hn := h.large
    obtain ⟨σ,_,pres⟩ := h.fits.terminal (by omega) (by omega) ht.1.2
    obtain ⟨_,ok⟩ := ctx.eligible
    exact Tail.check_sound ht.1.1 h.accurate.stats ok pres ctx.full ht.2

#print axioms verify_sound
end N16.Graph.Fan
