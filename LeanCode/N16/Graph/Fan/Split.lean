module
public import N16.Graph.Fan.State
/-!
# Closing a label or extending at its largest incoming row
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset
set_option maxHeartbeats 1500000

def without (D V : ℕ) := Nat.xor D (Nat.land D V)

theorem without_bit (D V i : ℕ) :
    tbit (without D V) i = true ↔ tbit D i = true ∧ tbit V i = false := by
  change tbit (D ^^^ (D &&& V)) i = true ↔ _
  simp only [tbit_eq_testBit,Nat.testBit_xor,Nat.testBit_and]
  cases D.testBit i <;> cases V.testBit i <;> decide

/-- All projections on n labels that have an edge to w. -/
def stripe (w : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => cond (Nat.beq n w) (Nat.shiftLeft (all n) (pow n))
     (double n (stripe w n))

theorem stripe_lt (w n : ℕ) : stripe w n < pow (pow n) := by
  induction n with
  | zero => rw [stripe]; simp only [pow_eq]; norm_num
  | succ n ih =>
    have step : pow (n+1) = pow n + pow n := by rw [pow_eq,pow_eq,pow_succ];omega
    have e : pow (pow (n+1)) = pow (pow n)*pow (pow n) := by simp only [step,pow_eq,pow_add]
    rw [stripe,e]
    cases Nat.beq n w
    · rw [cond_false]
      let v := stripe w n
      change v ||| (v <<< pow n) < _
      rw [show pow (pow n) * pow (pow n) = 2^(pow n+pow n) by rw [pow_eq,pow_add]]
      apply Nat.or_lt_two_pow
      · exact ih.trans_le (by rw [pow_eq];exact Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq,pow_add]
        exact Nat.mul_lt_mul_of_pos_right (by rw [pow_eq (pow n)] at ih;exact ih) (by positivity)
    · rw [cond_true]
      change (all n <<< pow n) < _
      rw [Nat.shiftLeft_eq,all,mask_eq,pow_eq (pow n)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)

theorem stripe_spec (w n r : ℕ) (hw : w < n) (hr : r < pow n) :
    tbit (stripe w n) r = tbit r w := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    have step : pow (n+1) = pow n + pow n := by rw [pow_eq,pow_eq,pow_succ];omega
    rw [step] at hr
    rw [stripe]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with hl | heq
    · have hne : Nat.beq n w = false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
      rw [hne,cond_false,tbit_eq_testBit]
      change (stripe w n ||| (stripe w n <<< pow n)).testBit r = _
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases lt : r < pow n
      · rw [decide_eq_false (not_le.mpr lt),Bool.false_and,Bool.or_false,← tbit_eq_testBit]
        exact ih r hl lt
      have le := not_lt.mp lt
      have e : (stripe w n).testBit r = false :=
        Nat.testBit_lt_two_pow ((stripe_lt w n).trans_le (by rw [pow_eq]; exact Nat.pow_le_pow_right (by decide) le))
      rw [e, Bool.false_or, decide_eq_true le, Bool.true_and,← tbit_eq_testBit,ih _ hl (by omega)]
      rw [←Nat.mod_eq_of_lt (by omega : r-pow n<pow n),←Nat.mod_eq_sub_mod le,
        pow_eq,tbit_eq_testBit,tbit_eq_testBit,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and]
    · subst w
      rw [Nat.beq_refl,cond_true,tbit_eq_testBit,tbit_eq_testBit]
      change (all n <<< pow n).testBit r = _
      rw [Nat.testBit_shiftLeft,all,mask_eq,Nat.testBit_two_pow_sub_one,
        decide_eq_true (by omega : r-pow n < pow n),Bool.and_true]
      by_cases lt : r < pow n
      · rw [decide_eq_false (not_le.mpr lt), Nat.testBit_lt_two_pow (by rwa [←pow_eq])]
      have le := not_lt.mp lt
      have hh : r-pow n < 2^n := by rw [←pow_eq]; omega
      have ef : r = (r-pow n) + 1 * 2^n := by rw [←pow_eq,one_mul];omega
      have b := tbit_ext_hi (S := 1) hh 0
      rw [decide_eq_true le,← tbit_eq_testBit]
      rw [←ef] at b
      exact b.symm

def restrict (n w D s : ℕ) :=
  without D (without (stripe w n) (mask (Nat.succ s)))

theorem restrict_bit {n w D s r : ℕ} (hw : w < n) (hr : r < pow n) (hd : tbit D r = true)
    (h : tbit r w = true → r ≤ s) : tbit (restrict n w D s) r = true := by
  rw [restrict,without_bit]
  refine ⟨hd,?_⟩
  rw [Bool.eq_false_iff,Ne,without_bit,stripe_spec w n r hw hr]
  rintro ⟨he,hf⟩
  rw [tbit_eq_testBit,mask_eq,Nat.testBit_two_pow_sub_one,
    decide_eq_true (Nat.lt_succ_of_le (h he))] at hf
  contradiction

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {D : ℕ}

theorem State.close {w : ℕ} (st : State x p P D) (hw : w < P.n) (h : FullAt x p P.n w) :
    State x p (P.close w) (without D (stripe w P.n)) := by
  refine ⟨st.fits.close h,fun y hy => ?_⟩
  change tbit (without D (stripe w P.n)) (maskOf x p P.n y) = true
  rw [without_bit,stripe_spec _ _ _ hw (bit_row _ _)]
  exact ⟨st.admits y hy,Bool.eq_false_iff.mpr fun hh => hy (h y ((maskOf_spec hw).mp hh))⟩

theorem State.branch {w : ℕ} (st : State x p P D) (hw : w < P.n)
    (he : P.edges < 2^pairs P.n) (hc : P.closed < 2^P.n) :
    State x p (P.close w) (without D (stripe w P.n)) ∨
    ∃ r < pow P.n, tbit D r = true ∧ tbit r w = true ∧ ∃ y,
      State x (pushLabel p P.n y) (P.add r) (double P.n (restrict P.n w D r)) := by
  classical
  by_cases done : FullAt x p P.n w
  · exact .inl (st.close hw done)
  unfold FullAt at done
  push Not at done
  let c := univ.filter (fun y => 3/10 ≤ inner ℝ (x (p w)) (x y) ∧ ¬Labelled p P.n y)
  have hn : c.Nonempty := by
    obtain ⟨y,a,b⟩ := done
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,a,b⟩⟩
  obtain ⟨y,hy,hymax⟩ := exists_max_image c (maskOf x p P.n) hn
  obtain ⟨hwy,fresh⟩ := (mem_filter.mp hy).2
  refine .inr ⟨_,bit_row y P.n,st.admits y fresh,(maskOf_spec hw).mpr hwy,y,?_⟩
  apply State.append _ fresh he hc
  refine ⟨st.fits,fun z hz => restrict_bit hw (bit_row _ _) (st.admits z hz) ?_⟩
  exact fun h => hymax z (mem_filter.mpr ⟨mem_univ _,(maskOf_spec hw).mp h,hz⟩)

end N16.Graph.Fan
