module
public import N16.Separation.Net.Layer
public import N16.Separation.Net.Bernstein

/-! # A packed subdivision gives a lower bound on each half interval -/
set_option maxHeartbeats 900000
@[expose] public section
namespace N16.Separation.Net.Params
open CAP
noncomputable section

def line (P : Params) (x a r j i : ℕ) : ℝ :=
  (slot P.w x (P.atPos a r j i) : ℝ) - P.bias

variable {P : Params} {a r i j n x : ℕ} (hw : P.b + 2 ≤ P.w)
  (hr : r < P.total/(P.stride a * P.size)) (hj : j < P.stride a) (left : Bool)

include hw hr hj

private theorem slot_select (x : ℕ) (hn : n ≤ P.d) (hi : i ≤ P.d) :
    slot P.w (x &&& P.layer a left n) (P.atPos a r j (P.coord left i)) =
      if i=n then slot P.w x (P.atPos a r j (P.coord left i)) else 0 := by
  rw [slot_and, slot_layer hw hr hj left hn hi]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (slot_lt _ _ _)]
  · exact Nat.and_zero _

private theorem beyond (hn : n < i) (hi : i ≤ P.d) (x : ℕ) :
    slot P.w (P.run a left n x) (P.atPos a r j (P.coord left i)) = 0 := by
  induction n generalizing x with
  | zero =>
    change slot P.w (x &&& P.layer a left 0) _ = _
    rw [slot_select hw hr hj left x (by omega) hi, if_neg (by omega)]
  | succ n ih =>
    change slot P.w ((x &&& P.layer a left (n+1)) ||| P.run a left n (P.blur a left x)) _ = _
    rw [slot_or,slot_select hw hr hj left x (by omega) hi,if_neg (by omega),
      ih (by omega),Nat.or_zero]

private theorem at_end (hn : n ≤ P.d) (x : ℕ) :
    P.line (P.run a left n x) a r j (P.coord left n) =
      P.line x a r j (P.coord left n) := by
  unfold line
  cases n with
  | zero =>
    change (slot P.w (x &&& P.layer a left 0) _ : ℝ) - _ = _
    rw [slot_select hw hr hj left x hn hn,if_pos rfl]
  | succ n =>
    change (slot P.w ((x &&& P.layer a left (n+1)) ||| P.run a left n (P.blur a left x)) _ : ℝ) - _ = _
    rw [slot_or,slot_select hw hr hj left x hn hn,if_pos rfl,
      beyond hw hr hj left (Nat.lt_succ_self _) hn,Nat.or_zero]

private theorem blur_line (hf : P.fits x = true) (hi : i < P.d) :
    P.line (P.blur a left x) a r j (P.coord left i) ≤
      (P.line x a r j (P.coord left i) + P.line x a r j (P.coord left (i+1)))/2 := by
  unfold line
  rw [slot_blur hw hf _ _ (atPos_lt hr hj (P.coord_le left hi.le)),
    slot_neighbor _ _ _ _ _ _ hi]
  generalize slot P.w x (P.atPos a r j (P.coord left i)) = u
  generalize slot P.w x (P.atPos a r j (P.coord left (i+1))) = v
  have e : (2:ℝ)*↑((u+v)/2) ≤ (u:ℝ)+v := by
    exact_mod_cast (show 2*((u+v)/2) ≤ u+v by omega)
  linarith

theorem run_bound (hf : P.fits x = true) (hn : n ≤ P.d) (hi : i ≤ n) :
    P.line (P.run a left n x) a r j (P.coord left i) ≤
      right n (fun k => P.line x a r j (P.coord left k)) i := by
  induction n generalizing x with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [at_end hw hr hj left hn]
    simp [right]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · subst i
      rw [at_end hw hr hj left hn]
      simp [right]
    have h₁ : i ≤ n := by omega
    have eq : P.line (P.run a left (n+1) x) a r j (P.coord left i) =
        P.line (P.run a left n (P.blur a left x)) a r j (P.coord left i) := by
      unfold line
      change (slot P.w ((x &&& P.layer a left (n+1)) ||| P.run a left n (P.blur a left x)) _ : ℝ) - _ = _
      rw [slot_or,slot_select hw hr hj left x hn (by omega),if_neg hlt.ne,Nat.zero_or]
    rw [eq]
    refine le_trans (ih (P.fit_blur a left x) (by omega) h₁) ?_
    unfold right
    rw [show n+1-i=n-i+1 by omega,← bern_avg]
    refine bern_mono (by norm_num) (by norm_num) fun k hk => ?_
    rw [← Nat.add_assoc]
    exact blur_line hw hr hj left hf (by omega)

theorem line_right (hf : P.fits x = true) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    bern P.d t (P.line (P.split a false x) a r j) ≤
      bern P.d ((1+t)/2) (P.line x a r j) := by
  rw [← bern_right]
  exact bern_mono ht ht' fun i hi => run_bound hw hr hj false hf le_rfl hi

theorem line_left (hf : P.fits x = true) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    bern P.d t (P.line (P.split a true x) a r j) ≤
      bern P.d (t/2) (P.line x a r j) := by
  have e : bern P.d (1-t) (fun i => P.line (P.split a true x) a r j (P.d-i)) ≤
      bern P.d ((1+(1-t))/2) (fun i => P.line x a r j (P.d-i)) := by
    rw [←bern_right]
    exact bern_mono (by linarith) (by linarith) fun i hi => run_bound hw hr hj true hf le_rfl hi
  rw [bern_rev,bern_rev,show 1-(1-t)=t by ring, show 1-(1+(1-t))/2=t/2 by ring] at e
  exact e

end
end N16.Separation.Net.Params
