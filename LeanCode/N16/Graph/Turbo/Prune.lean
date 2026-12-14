module
public import N16.Graph.Turbo.Part

/-!
# Pruning groups of projections with one card

After transport, the card restricts a row and a column at the new
label. A single representative can therefore justify every requested
deletion with the same bits at those positions.
-/

@[expose] public section

namespace N16.Graph.Fan.Prune
open CAP N11.Circ Tail
set_option maxHeartbeats 1500000

def support (c d : ℕ) :=
  Nat.lor (row14 (care c) d) (column (care c) d)

def agrees (a b m : ℕ) := Nat.beq (Nat.land a m) (Nat.land b m)

def paidRows (rows start mask target : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i z =>
    hold (slot 14 rows (Nat.add start i)) fun x =>
      cond (agrees x target mask) (Nat.lor z (pow x)) z

theorem row_paid {a rows start mask target n : ℕ}
    (h : tbit (paidRows rows start mask target n) a = true) :
    agrees a target mask = true := by
  induction n with
  | zero => simp [paidRows,tbit_eq_testBit] at h
  | succ n ih =>
    let x := slot 14 rows (start+n)
    let z := paidRows rows start mask target n
    change tbit (cond (agrees x target mask) (z ||| pow x) z) a = true at h
    cases ex : agrees x target mask with
    | false => rw [ex,cond_false] at h; exact ih h
    | true =>
      rw [ex,cond_true,tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true,
        ←tbit_eq_testBit,pow_eq,Nat.testBit_two_pow,decide_eq_true_iff] at h
      exact h.elim ih (fun e => by rw [←e];exact ex)

variable {a b d c R : ℕ}

theorem bit_agrees {w : ℕ} (h : agrees a b w = true) {i : ℕ} (hi : w.testBit i = true) :
    tbit a i = tbit b i := by
  have he : a &&& w = b &&& w := Nat.eq_of_beq_eq_true h
  have v := congrArg (fun z => z.testBit i) he
  simpa only [Nat.testBit_and,hi,Bool.and_true,tbit_eq_testBit] using v

theorem insert_same (hd : d < 14) (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (agree : agrees a b (support c d) = true) {i j : Fin 16} (hi : i.val < 15)
    (seen : bit (care c) i j = true) :
    bit (insert d R b) i j = bit (insert d R a) i j := by
  have ha' := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 15))
  have hb' := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 15))
  rw [bit,bit,insert_bit R b _ _ _ hb' hi j.isLt (by omega),
    insert_bit R a _ _ _ ha' hi j.isLt (by omega)]
  have hv : (decide (i.val = d) && tbit b j) = (decide (i.val = d) && tbit a j) := by
    by_cases h : i.val = d
    · have eq : tbit a j = tbit b j := by
        by_cases hj : j.val < 14
        · apply bit_agrees agree
          change (row14 (care c) d ||| column (care c) d).testBit _ = true
          rw [←h,Nat.testBit_or,row14_bit _ _ _ hj,seen,Bool.true_or]
        · rw [tbit_eq_testBit,tbit_eq_testBit,Nat.testBit_lt_two_pow
            (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ j.val))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ j.val)))]
      rw [eq]
    · rw [decide_eq_false h,Bool.false_and,Bool.false_and]
  rw [hv]
  all_goals
    by_cases h' : j.val = d
    · have eq : tbit a i = tbit b i := by
        by_cases hl : i.val < 14
        · apply bit_agrees agree
          change (row14 (care c) d ||| column (care c) d).testBit _ = true
          rw [←h',Nat.testBit_or,Tail.column_bit _ _ _ hl,seen,Bool.or_true]
        · rw [tbit_eq_testBit,tbit_eq_testBit,Nat.testBit_lt_two_pow
            (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ i.val))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ i.val)))]
      rw [eq]
    · rw [decide_eq_false h',Bool.false_and,Bool.false_and]

def baseTest (s : Snapshot) (c b : ℕ) :=
  Nat.blt s.size 14 && Nat.blt b (pow s.size) &&
  accepts c (insert s.size s.matrix b) && subset (care c) (knownMask (s.patch.add b))

variable {X : Family} {p : ℕ → Fin 16} {s : Snapshot} {r : ℕ} {keys : List ℕ}
    (ctx : Context X r keys blockers complete) (h : s.Holds X p r)

include h in
theorem impossible (safe : Safe (contacts X) [] c) (ok : baseTest s c b = true)
    {y : Fin 16} (hy : ¬Labelled p s.size y)
    (same : agrees (maskOf X p s.size y) b (support c s.size) = true) : False := by
  simp only [baseTest,Bool.and_eq_true,Nat.blt_eq,pow_eq] at ok
  obtain ⟨⟨⟨hn,hb⟩,acc⟩,sub⟩ := ok
  have child := h.extend hn hy
  obtain ⟨σ,hσ⟩ := partial_board child.fits.fits child.accurate.matrix child.pad child.small child.closed
  refine partial_safe (R := insert s.size s.matrix b) (V := care c) ?_ safe (Nat.beq_eq.mpr (Nat.and_self (care c))) acc
  · refine ⟨σ,?_⟩
    intro i j seen
    have ho : bit (knownMask (s.patch.add b)) i j = true := by
      rw [bit_test,← tbit_eq_testBit] at seen ⊢
      exact subset_bit sub seen
    have cl : (s.patch.add b).closed < 2^(s.patch.add b).n :=
      h.closed.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hi := (known_at (by change s.size+1 ≤ 14;omega) cl ho).1
    change i.val < s.size+1 at hi
    exact (insert_same hn (nbCode_lt _ _) hb same (by omega) seen).trans (hσ _ _ ho)

def purchase (s : Snapshot) (rows entry : ℕ) :=
  let t := Nat.land entry (mask 73)
  hold (Nat.land (Nat.shiftRight entry 73) 16383) fun start =>
  hold (slot 14 rows start) fun b =>
  hold (relocate blockers t) fun c =>
    cond (baseTest s c b)
      (hold (support c s.size) fun w => paidRows rows start w b (Nat.shiftRight entry 87))
      0

def batch (s : Snapshot) (rows entries : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i z =>
    Nat.lor z (hold (slot 101 entries i) (purchase s rows))

include h ctx in
theorem never_paid {y : Fin 16} (hy : ¬Labelled p s.size y) (rows entries n : ℕ)
    (he : tbit (batch s rows entries n) (maskOf X p s.size y) = true) : False := by
  induction n with
  | zero => simp [batch,tbit_eq_testBit] at he
  | succ n ih =>
    change tbit (batch s rows entries n ||| hold (slot 101 entries n) (purchase s rows)) _ = true at he
    rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true,← tbit_eq_testBit,← tbit_eq_testBit,hold_eq] at he
    rcases he with he|he
    · exact ih he
    · generalize slot 101 entries n = j at he
      simp only [purchase,hold_eq] at he
      generalize Nat.land j (mask 73) = t at he
      generalize Nat.land (Nat.shiftRight j 73) 16383 = u at he
      cases hb : baseTest s (relocate blockers t) (slot 14 rows u) with
      | false => simp [hb,tbit_eq_testBit] at he
      | true =>
        rw [hb,cond_true] at he
        exact impossible h (move_safe (ctx.short (index t)) t) hb hy (row_paid he)

end N16.Graph.Fan.Prune
