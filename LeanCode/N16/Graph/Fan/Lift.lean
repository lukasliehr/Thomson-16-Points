module
public import N16.Graph.Fan.Spread
public import N16.Graph.Propagate.Kernel
/-! # A single bitset operation for all possible extensions of a link -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP
set_option maxHeartbeats 1500000

def periodic (n d t : ℕ) := Tail.tile (pow d) (pow (n-d)) t

theorem periodic_bit (t : ℕ) {n d r : ℕ} (hd : d ≤ n) (hr : r < pow n) :
    tbit (periodic n d t) r = tbit t (r % pow d) := by
  let w := pow d
  let m := pow (n-d)
  have hw : 0 < w := by unfold w;rw [pow_eq]; positivity
  have hn : pow n = m*w := by unfold w m; rw [pow_eq,pow_eq,pow_eq,←pow_add,Nat.sub_add_cancel hd]
  have lt : r/w < m := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [←hn])
  have low := Nat.mod_lt r hw
  have e : slot w (periodic n d t) (r/w) = t % 2^w := by
    change slot w ((t &&& mask w) * ones w m) (r/w) = _
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,ones_eq _ _ hw,←packSum_const]
    exact slot_packSum _ _ _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) _ lt
  have h := Tail.test_slot (periodic n d t) (r/w) low
  rw [e,Nat.testBit_mod_two_pow,decide_eq_true low,Bool.true_and,Nat.div_add_mod] at h
  rw [tbit_eq_testBit,tbit_eq_testBit]
  exact h.symm

noncomputable def steps (n d ids t : ℕ) : ℕ → ℕ :=
  Nat.rec (periodic n d t) fun j prev =>
    let i := d-1-j
    copy n i (dig ids i) prev

noncomputable def spread (n s t : ℕ) :=
  steps n (count s) (positions s) t (count s)

theorem steps_ok {n s : ℕ} (hn : n ≤ 14) (hs : s < pow n) (t : ℕ) (k : ℕ) (hk : k ≤ count s)
    (r y : ℕ) (hr : r < pow n) (hy : y < pow (count s))
    (ok : tbit t y = true)
    (lo : ∀ i < count s-k, tbit r i = tbit y i)
    (hi : ∀ i, count s-k ≤ i → i < count s → tbit r (dig (positions s) i) = tbit y i) :
    tbit (steps n (count s) (positions s) t k) r = true := by
  have hs' : s < 2^14 := hs.trans_le (by rw [pow_eq];exact Nat.pow_le_pow_right (by decide) hn)
  have hlo (i : ℕ) (h : i < count s) : dig (positions s) i < n :=
    (directory hs').lt (by rwa [←pow_eq]) h
  have hd : count s ≤ n := by
    by_contra! h
    exact (hlo n h).not_ge (count_le_id hs' h)
  induction k generalizing r with
  | zero =>
    rw [show steps n (count s) (positions s) t 0 = periodic n (count s) t from rfl,periodic_bit _ hd hr]
    have eq : r % pow (count s) = y := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [pow_eq,Nat.testBit_mod_two_pow]
      by_cases hl : i < count s
      · rw [decide_eq_true hl,Bool.true_and,←tbit_eq_testBit,←tbit_eq_testBit]
        exact lo i hl
      · have lt : y < 2^i := hy.trans_le (by rw [pow_eq]; exact Nat.pow_le_pow_right (by decide) (le_of_not_gt hl))
        rw [decide_eq_false hl,Bool.false_and,Nat.testBit_lt_two_pow lt]
    rw [eq]
    exact ok
  | succ k ih =>
    let i := count s-1-k
    have hi' : i < count s := by unfold i;omega
    have id := hlo i hi'
    have lt : i<n := hi'.trans_le hd
    change tbit (copy n i (dig (positions s) i) (steps n (count s) (positions s) t k)) r = true
    apply copied lt id hr
    refine ih (by omega) _ (replace_lt hr lt _) ?_ ?_
    · intro j hj
      rw [replace_bit]
      split
      · subst j
        exact hi i (by unfold i;omega) hi'
      · exact lo j (by unfold i at *;omega)
    · intro j hj hj'
      have h := count_le_id hs' hj'
      rw [replace_bit,if_neg (by unfold i;omega)]
      exact hi j (by omega) hj'

theorem spread_ok {n s r t : ℕ} (hn : n ≤ 14) (hs : s < pow n) (hr : r < pow n)
    (ok : tbit t (gather r (positions s) (count s)) = true) :
    tbit (spread n s t) r = true := by
  refine steps_ok hn hs t _ le_rfl _ _ hr (by rw [pow_eq]; exact gather_lt _ _ _) ok ?_ ?_
  · intro i hi
    omega
  · intro i _ hi
    rw [gather_bit _ _ hi]

/-- At w only the rows containing w have an attachment to check. -/
noncomputable def allowed (r : Nat) (P : Patch) (R w : Nat) :=
  let s := slot 16 R w
  let t := LinkTable.next (qrow r P R w)
  Nat.lor (without (all P.n) (stripe w P.n)) (spread P.n s t)

theorem allowed_bit {X : Family} {p : ℕ → Fin 16} {r : ℕ} {P : Patch} {R w : ℕ}
    (h : Fits X p P) (hw : w < P.n) (hn : P.n ≤ 14) (hs : slot 16 R w < 2^P.n)
    (hq : LinkTable.Result X (p w) (count (slot 16 R w))
      (fun i => p (dig (positions (slot 16 R w)) i)) (qrow r P R w))
    {y} (fresh : ¬Labelled p P.n y) :
    tbit (allowed r P R w) (maskOf X p P.n y) = true := by
  have hr := bit_row (x := X) (p := p) y P.n
  let s := slot 16 R w
  let t := LinkTable.next (qrow r P R w)
  change tbit (without (all P.n) (stripe w P.n) ||| spread P.n s t) _ = true
  rw [tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true,←tbit_eq_testBit,←tbit_eq_testBit]
  cases a : tbit (maskOf X p P.n y) w
  · left
    rw [without_bit,stripe_spec _ _ _ hw hr,a]
    exact ⟨(State.start h).admits y fresh,rfl⟩
  · have hs' := hs.trans_le (Nat.pow_le_pow_right (by decide) hn)
    exact .inr (spread_ok hn (by rw [pow_eq];exact hs) hr
      (next_link h hw hs (directory hs') hq fresh a))

end N16.Graph.Fan
