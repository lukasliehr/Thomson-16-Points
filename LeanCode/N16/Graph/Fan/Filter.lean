module
public import N16.Graph.Fan.Lift
public import N16.Graph.LinkTable.Sound
public import N16.Graph.Star
/-!
# Filtering all possible incoming rows simultaneously

An active bit can only be removed by a proved condition. An unknown
vertex must obey every current link and all previously closed rows.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset
set_option maxHeartbeats 1500000

def padded (P : Patch) (R : ℕ) := ∀ i < P.n, slot 16 R i < 2^P.n

def keep (n w closed need D : ℕ) :=
  cond (tbit closed w) (without D (stripe w n))
    (cond (tbit need w) (Nat.land D (stripe w n)) D)

noncomputable def amend (r : ℕ) (P : Patch) (R need w D : ℕ) :=
  cond (tbit P.closed w) (without D (stripe w P.n))
    (Nat.land (keep P.n w P.closed need D) (allowed r P R w))

noncomputable def pass (r : ℕ) (P : Patch) (R need D : ℕ) : ℕ → ℕ :=
  Nat.rec D (fun w z => amend r P R need w z)

def Targets (X : Family) (p : ℕ → Fin 16) (P : Patch) (need : ℕ) :=
  ∀ y, ¬Labelled p P.n y → ∀ i < P.n, tbit need i = true → tbit (maskOf X p P.n y) i = true

variable {X : Family} {p : ℕ → Fin 16} {P : Patch} {D r R need : ℕ}

theorem keep_true (hp : Fits X p P) (h : Targets X p P need)
    {w : ℕ} (hw : w < P.n) {y : Fin 16} (hy : ¬Labelled p P.n y)
    (ht : tbit D (maskOf X p P.n y) = true) :
    tbit (keep P.n w P.closed need D) (maskOf X p P.n y) = true := by
  have he := stripe_spec w P.n _ hw (bit_row (x := X) (p := p) y _)
  unfold keep
  cases hc : tbit P.closed w
  · rw [cond_false]
    cases ha : tbit need w
    · exact ht
    · change tbit (D &&& stripe w P.n) _ = true
      rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,
        he,h _ hy _ hw ha,ht]
      rfl
  · rw [cond_true,without_bit,he]
    exact ⟨ht,Bool.eq_false_iff.mpr fun e => hy (hp.closed w hw hc y ((maskOf_spec hw).mp e))⟩

theorem State.pass {k : ℕ} (st : State X p P D) (hr : r ≤ 5) (ha : Avoids X (LinkTable.earlier r))
    (hl : ∀ v, Reaches X v links) (hR : Matrix P R) (pd : padded P R) (hn : P.n ≤ 14)
    (ht : Targets X p P need) (hk : k ≤ P.n) :
    State X p P (Fan.pass r P R need D k) := by
  induction k with
  | zero => exact st
  | succ w ih =>
    have hw : w < P.n := hk
    have old := ih hw.le
    let V := Fan.pass r P R need D w
    refine ⟨st.fits,?_⟩
    intro y hy
    change tbit (amend r P R need w V) (maskOf X p P.n y) = true
    have e := keep_true st.fits ht hw hy (old.admits _ hy)
    unfold amend
    cases hc : tbit P.closed w
    · rw [cond_false]
      let s := slot 16 R w
      have hs := pd w hw
      have hp := partial_link st.fits hR hw hs
        (directory (hs.trans_le (Nat.pow_le_pow_right (by decide) hn)))
      have q := LinkTable.sound hr (hl (p w)) ha hp
      have ee := allowed_bit (r := r) st.fits hw hn hs q hy
      change tbit (keep P.n w P.closed need V &&& allowed r P R w) _ = true
      rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,e,ee]
      rfl
    · unfold keep at e
      rw [hc,cond_true] at e
      exact e

/-- A list of rows can overapproximate the current domain. Only the
direction from an active bit to its presence in the list is used. -/
noncomputable def rowSet (rows : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun j a => Nat.lor a (pow (slot 16 rows j))

theorem row_mem {rows cnt i : ℕ} (h : tbit (rowSet rows cnt) i = true) :
    ∃ k < cnt, slot 16 rows k = i := by
  induction cnt with
  | zero => simp [rowSet,tbit_eq_testBit] at h
  | succ n ih =>
    change tbit (rowSet rows n ||| pow (slot 16 rows n)) i = true at h
    rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true,←tbit_eq_testBit,pow_eq,Nat.testBit_two_pow,
      decide_eq_true_iff] at h
    rcases h with e|e
    · obtain ⟨k,hk,h'⟩ := ih e
      exact ⟨k,by omega,h'⟩
    · exact ⟨n,by omega,e⟩

def subset (D E : ℕ) : Bool := Nat.beq (Nat.land D E) D

theorem subset_bit {D E : ℕ} (h : subset D E = true) {i : ℕ} (hD : tbit D i = true) :
    tbit E i = true := by
  have eq : D &&& E = D := Nat.eq_of_beq_eq_true h
  have e := congrArg (fun x : ℕ => tbit x i) eq
  rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,hD,Bool.true_and] at e
  exact e

theorem State.terminal (st : State X p P D) (hn : 0 < P.n) (hn' : P.n ≤ 16)
    {cnt rows : ℕ} (h : subset D (rowSet rows cnt) = true) :
    ∃ σ : Equiv.Perm (Fin 16), σ 0 = p 0 ∧ Tail.Present (contacts X) σ P cnt rows :=
  present st hn hn' fun _ _ ht => row_mem (subset_bit h ht)

end N16.Graph.Fan
