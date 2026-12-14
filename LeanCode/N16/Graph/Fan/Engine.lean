module
public import N16.Graph.Fan.Cards
public import Certificates.Fan.Population
public import N16.Graph.Propagate.Sound

/-!
# Replay of a continuation from an exposed patch

A certificate may discard a partial assignment with a masked board,
propagate degree constraints, filter rows using the link tables, remove
a row with a witness, close a point, or consider one possible incoming
row. The last two labels are handled by a separate simultaneous test.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP N16.Cover Tail
set_option maxHeartbeats 1500000

structure Context (x : Family) (r : ℕ) (catalogue : List ℕ) (lib last : Library) : Prop where
  minimal : Minimum x
  rank : r ≤ 5
  avoid : Avoids x (LinkTable.earlier r)
  short : Tail.Valid (contacts x) [] lib
  full : Tail.Valid (contacts x) catalogue last
  eligible : ∃ bad, Eligible (contacts x) links bad

structure Snapshot where
  patch : Patch
  facts : Record
  rows : Nat

namespace Snapshot

def size (s : Snapshot) := s.patch.n
def matrix (s : Snapshot) := s.facts.rows

structure Holds (s : Snapshot) (x : Family) (p : ℕ → Fin 16) (r : ℕ) : Prop where
  fits : State x p s.patch s.rows
  best : Best x (LinkTable.root r) (p 0)
  large : 11 ≤ s.patch.n
  small : s.patch.n ≤ 14
  accurate : Accurate s.patch s.facts
  blank : Blank s.patch.n s.facts.rows
  graph : s.patch.edges < 2^pairs s.patch.n
  closed : s.patch.closed < 2^s.patch.n

def trim (s : Snapshot) (D : Nat) : Snapshot := {s with rows := without s.rows D}
def keepRows (s : Snapshot) (D : Nat) : Snapshot := {s with rows := D}

noncomputable def extend (s : Snapshot) (m : Nat) : Snapshot :=
  ⟨s.patch.add m,s.facts.push s.patch m,double s.size s.rows⟩

noncomputable def gate (r : Nat) (s : Snapshot) :=
  pass r s.patch s.matrix (mandatory r s.patch s.facts)
    (Nat.land s.rows (room s.size)) s.size

noncomputable def next (r : Nat) (s : Snapshot) : Snapshot :=
  ⟨refined r s.patch s.facts,s.facts,s.rows⟩

def shut (s : Snapshot) (w : Nat) : Snapshot := {s with patch := s.patch.close w}
def hits (s : Snapshot) (w : Nat) := Nat.land s.rows (stripe w s.size)

end Snapshot

variable {x : Family} {r : ℕ} {catalogue : List ℕ} {lib last : Library}
    {s : Snapshot} {p : ℕ → Fin 16}

namespace Snapshot.Holds
theorem pad (h : s.Holds x p r) : padded s.patch s.matrix :=
  fun _ hi => h.blank.pad (h.small.trans (by decide)) hi

theorem smaller (h : s.Holds x p r) {D : ℕ} (a : Admits x p s.size D) :
    (s.keepRows D).Holds x p r := ⟨⟨h.fits.fits,a⟩,h.best,h.large,h.small,h.accurate,h.blank,h.graph,h.closed⟩

theorem trim (h : s.Holds x p r) {D : ℕ}
    (drop : ∀ y, ¬Labelled p s.size y → tbit D (maskOf x p s.size y) = true → False) :
    (s.trim D).Holds x p r := by
  refine h.smaller (D := without s.rows D) fun y hy => ?_
  rw [without_bit]
  exact ⟨h.fits.admits y hy,Bool.eq_false_iff.mpr (drop y hy)⟩

theorem extend (h : s.Holds x p r) (hn : s.size < 14) {y : Fin 16}
    (hy : ¬Labelled p s.size y) :
    (s.extend (maskOf x p s.size y)).Holds x (pushLabel p s.size y) r := by
  have sm : s.patch.n < 14 := hn
  have big := h.large
  have hi : maskOf x p s.size y < 2^s.patch.n := nbCode_lt _ _
  refine ⟨h.fits.append hy h.graph h.closed,?_,?_,?_,h.accurate.push (by omega) h.graph hi,
    h.blank.inserted (by omega) hi,?_,?_⟩
  · rw [pushLabel,if_pos (show 0 < s.size from lt_of_lt_of_le (by decide) big)]
    exact h.best
  · change 11 ≤ s.patch.n+1
    omega
  · exact sm
  · change s.patch.edges + (maskOf x p s.size y <<< pairs s.patch.n) < 2 ^ pairs (s.patch.n+1)
    rw [Nat.shiftLeft_eq,pairs_succ,pow_add,mul_comm (2^pairs s.patch.n)]
    have e := Nat.mul_le_mul_right (2^pairs s.patch.n) hi
    rw [Nat.succ_mul] at e
    have := h.graph
    omega
  · exact h.closed.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem close (h : s.Holds x p r) {w : ℕ} (hw : w < s.size) (hz : s.hits w = 0) :
    (s.shut w).Holds x p r := by
  have full : FullAt x p s.patch.n w := by
    intro y he
    by_contra hy
    have t := (h.fits.admits y hy)
    have e : tbit (s.hits w) (maskOf x p s.size y) = true := by
      change tbit (s.rows &&& stripe w s.size) _ = true
      rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,
        stripe_spec _ _ _ hw (bit_row _ _),(maskOf_spec hw).mpr he,Bool.and_true]
      exact t
    rw [hz,tbit_eq_testBit,Nat.zero_testBit] at e
    contradiction
  refine ⟨⟨h.fits.fits.close full,h.fits.admits⟩,h.best,h.large,h.small,h.accurate.close w,
    h.blank,h.graph,?_⟩
  change s.patch.closed ||| (1 <<< w) < 2 ^ s.patch.n
  rw [Nat.one_shiftLeft]
  exact Nat.or_lt_two_pow h.closed (Nat.pow_lt_pow_right (by decide) hw)

theorem propagate_ok (ctx : Context x r catalogue lib last) (h : s.Holds x p r) :
    valid r s.patch s.facts = true ∧ (s.next r).Holds x p r ∧
      (s.keepRows (s.gate r)).Holds x p r := by
  obtain ⟨ok,f,mandatory⟩ := propagate ctx.minimal ctx.rank ctx.avoid h.best h.fits.fits h.accurate h.pad h.small
  refine ⟨ok,⟨⟨f,h.fits.admits⟩,h.best,h.large,h.small,h.accurate.refined _,h.blank,h.graph,?_⟩,?_⟩
  · exact forced_lt _ _ _
  have sub : State x p s.patch (s.rows &&& room s.patch.n) := by
    refine ⟨h.fits.fits,fun y hy => ?_⟩
    have hp := projected h.fits.fits h.accurate.matrix h.small hy
    have hg := projected_max h.fits.fits h.small hy
    have hr := ctx.minimal.degrees y
    have ht := room_accept h.large h.small (bit_row y s.patch.n) (hp.le.trans hr.2) (by omega)
    rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,h.fits.admits y hy,ht]
    rfl
  exact h.smaller (sub.pass ctx.rank ctx.avoid (reached_link ctx.minimal) h.accurate.matrix
    h.pad h.small mandatory le_rfl).admits

end Snapshot.Holds
end N16.Graph.Fan
