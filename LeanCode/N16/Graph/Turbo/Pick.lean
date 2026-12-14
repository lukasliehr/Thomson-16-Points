module
public import N16.Graph.Fan.Piece

/-!
# Selective propagation and filtering

Each selected update is necessary for any valid completion. Omitted
rows can only enlarge the search domain. Thus the hints used to select
rows, including the greedy set cover in the generator, require no trust.
-/

@[expose] public section

namespace N16.Graph.Fan.Pick
open N11.Circ CAP Tail
set_option maxHeartbeats 1500000

def width (z : ℕ) := Nat.land z 15
def body (z : ℕ) := Nat.shiftRight z 4

noncomputable def addClosed (r : ℕ) (s : Snapshot) (data : ℕ) : ℕ → ℕ :=
  Nat.rec s.patch.closed (fun i z =>
    hold (dig data i) fun w => cond (Nat.blt w s.size && fullRow r s.patch s.facts w)
      (Nat.lor z (pow w)) z)

noncomputable def narrow (r : ℕ) (s : Snapshot) (code : ℕ) : Snapshot :=
  ⟨{s.patch with closed := addClosed r s (body code) (width code)},s.facts,s.rows⟩

variable {X : Family} {p : ℕ → Fin 16} {s : Snapshot} {r : ℕ} {keys : List ℕ}
    (ctx : Context X r keys blockers complete) (h : s.Holds X p r)

include ctx h in
theorem sound_close (data k : ℕ) :
    addClosed r s data k < 2 ^ s.patch.n ∧
    ∀ i < s.patch.n, tbit (addClosed r s data k) i = true → FullAt X p s.patch.n i := by
  induction k with
  | zero => exact ⟨h.closed,h.fits.fits.closed⟩
  | succ k ih =>
    let w := dig data k
    let z := addClosed r s data k
    rw [show addClosed r s data (k+1) =
      cond (Nat.blt w s.size && fullRow r s.patch s.facts w)
        (z ||| pow w) z from rfl]
    cases hw : Nat.blt w s.size && fullRow r s.patch s.facts w
    · exact ih
    rw [Bool.and_eq_true,Nat.blt_eq] at hw
    rw [cond_true]
    refine ⟨Nat.or_lt_two_pow ih.1 (by rw [pow_eq];exact Nat.pow_lt_pow_right (by decide) hw.1),?_⟩
    intro i hi he
    rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true,← tbit_eq_testBit,pow_eq,
      Nat.testBit_two_pow,decide_eq_true_iff] at he
    rcases he with e|e
    · exact ih.2 i hi e
    · have hforced : tbit (forced r s.patch s.facts) i = true := by
        rw [forced,LinkTable.bit_bits _ hi,←e]
        exact hw.2
      exact (h.propagate_ok ctx).2.1.fits.fits.closed i hi hforced

include ctx h in
theorem narrow_sound (code : ℕ) : (narrow r s code).Holds X p r := by
  obtain ⟨ht,hc⟩ := sound_close ctx h (body code) (width code)
  refine ⟨⟨⟨h.fits.fits.inj,h.fits.fits.adj,hc⟩,h.fits.admits⟩,h.best,h.large,h.small,
    ⟨h.accurate.clean,h.accurate.matrix,h.accurate.edges,h.accurate.triangles⟩,h.blank,h.graph,ht⟩

/-- Each token carries a label and flags for the two optional tests. -/
noncomputable def applyRow (r : ℕ) (s : Snapshot) (token D : ℕ) :=
  hold (width token) fun w =>
    cond (Nat.blt w s.size)
      (hold s.size fun n =>
      hold (stripe w n) fun col =>
        cond (tbit s.patch.closed w) (without D col)
        (let d := cond (tbit token 4 && allNeeded r s.patch s.facts w) (Nat.land D col) D
         cond (tbit token 5) (Nat.land d
          (Nat.lor (without (all n) col)
            (rolled n (slot 16 s.matrix w) (LinkTable.next (query r s.patch s.matrix w))))) d))
      D

noncomputable def applyRows (r : ℕ) (s : Snapshot) (data : ℕ) : ℕ → ℕ :=
  Nat.rec (Nat.land s.rows (room s.size)) fun i z =>
    hold z fun D => hold (slot 6 data i) fun t => applyRow r s t D

noncomputable def filter (r : ℕ) (s : Snapshot) (code : ℕ) :=
  applyRows r s (body code) (width code)

include ctx h in
theorem oneRow (token D : ℕ) (hd : Admits X p s.size D) :
    Admits X p s.size (applyRow r s token D) := by
  intro y hy
  have holdD := hd y hy
  rw [applyRow,hold_eq,hold_eq,hold_eq]
  let w := width token
  cases hw : Nat.blt (width token) s.size with
  | false => exact holdD
  | true =>
    rw [cond_true]
    have hn : w < s.patch.n := Nat.blt_eq.mp hw
    have equiv := stripe_spec w s.size _ hn (bit_row (x := X) (p := p) y _)
    cases e : tbit s.patch.closed (width token) with
    | true =>
      rw [cond_true,without_bit,equiv]
      exact ⟨holdD,Bool.eq_false_iff.mpr fun a => hy (h.fits.fits.closed w hn e y ((maskOf_spec hn).mp a))⟩
    | false =>
      rw [cond_false]
      let d := cond (tbit token 4 && allNeeded r s.patch s.facts w) (Nat.land D (stripe w s.size)) D
      have hd' : tbit d (maskOf X p s.size y) = true := by
        unfold d
        cases hh : tbit token 4 && allNeeded r s.patch s.facts w with
        | false => exact holdD
        | true =>
          rw [Bool.and_eq_true] at hh
          have hm : tbit (mandatory r s.patch s.facts) w = true := by
            rw [mandatory,LinkTable.bit_bits _ hn]; exact hh.2
          have a : Inputs X p s.patch r s.facts :=
            ⟨ctx.minimal,ctx.rank,ctx.avoid,h.fits.fits,h.accurate,h.pad,h.small⟩
          change tbit (D &&& stripe w s.size) _ = true
          rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,
            holdD,equiv,Bool.true_and]
          exact a.requires hy hn hm
      cases ht : tbit token 5 with
      | false => exact hd'
      | true =>
        have a : Inputs X p s.patch r s.facts :=
          ⟨ctx.minimal,ctx.rank,ctx.avoid,h.fits.fits,h.accurate,h.pad,h.small⟩
        have ha := allowed_bit (r := r) h.fits.fits hn h.small (h.pad w hn) (a.query hn) hy
        change tbit (d &&& allowed r s.patch s.matrix w) _ = true
        rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,hd',Bool.true_and]
        exact ha

include ctx h in
theorem filter_sound (code : ℕ) : (s.keepRows (filter r s code)).Holds X p r := by
  apply h.smaller
  unfold filter
  generalize width code = k
  induction k with
  | zero =>
    intro y hy
    change tbit (s.rows &&& room s.size) _ = true
    have hp := projected h.fits.fits h.accurate.matrix h.small hy
    have hg := projected_max h.fits.fits h.small hy
    have hr := ctx.minimal.degrees y
    have ht := room_accept h.large h.small (bit_row (x := X) (p := p) y _)
      (hp.le.trans hr.2) (by omega)
    rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,Bool.and_eq_true]
    exact ⟨h.fits.admits _ hy,ht⟩
  | succ k ih =>
    exact oneRow ctx h (slot 6 (body code) k) _ ih

end N16.Graph.Fan.Pick
