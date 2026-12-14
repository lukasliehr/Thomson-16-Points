module
public import N16.Graph.Tail.Present
public import N16.Graph.Masked
/-!
# Projection rows of an induced contact patch

A bit in D at position r permits the row r for every still unlabelled
point. At an extension we choose a largest row incident with the selected
label. The two halves of the next set correspond to the edge to the new
label being absent or present. No arbitrary order on physical points is used.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset
set_option maxHeartbeats 1500000

def pow (n : ℕ) := Nat.shiftLeft 1 n
def all (n : ℕ) := mask (pow n)

theorem pow_eq (n : ℕ) : pow n = 2^n := Nat.one_shiftLeft n

def Admits (x : Family) (p : ℕ → Fin 16) (n D : ℕ) : Prop :=
  ∀ y, ¬Labelled p n y → tbit D (maskOf x p n y) = true

structure State (x : Family) (p : ℕ → Fin 16) (P : Patch) (D : ℕ) : Prop where
  fits : Fits x p P
  admits : Admits x p P.n D

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {D : ℕ}

theorem bit_row (y : Fin 16) (n : ℕ) : maskOf x p n y < pow n := by
  rw [pow_eq]
  exact nbCode_lt _ _

theorem State.start (h : Fits x p P) : State x p P (all P.n) := by
  refine ⟨h,fun y _ => ?_⟩
  rw [tbit_eq_testBit,all,mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
  exact bit_row _ _

theorem split_perm {n : ℕ} (hn : n ≤ 16) (h : InjOn' p n) :
    ∃ σ : Equiv.Perm (Fin 16), ∀ i : Fin 16, i.val < n → σ i = p i := by
  induction n with
  | zero => exact ⟨Equiv.refl _,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨σ,hs⟩ := ih (by omega) fun i j hi hj => h i j (by omega) (by omega)
    let k : Fin 16 := ⟨n,by omega⟩
    refine ⟨σ.trans (Equiv.swap (σ k) (p n)),fun i hi => ?_⟩
    rw [Equiv.trans_apply]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | e
    · have h1 : σ i ≠ σ k := σ.injective.ne (by exact fun eq => l.ne (congrArg Fin.val eq))
      have h2 : σ i ≠ p n := by
        rw [hs i l]
        exact fun eq => l.ne (h _ _ hi (by omega) eq)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2,hs i l]
    · have he : i = k := Fin.ext e
      rw [he,Equiv.swap_apply_left]

theorem present {cnt rows : ℕ} (h : State x p P D) (hn : 0 < P.n) (hn' : P.n ≤ 16)
    (hr : ∀ r < pow P.n, tbit D r = true → ∃ k < cnt, slot 16 rows k = r) :
    ∃ σ : Equiv.Perm (Fin 16), σ 0 = p 0 ∧ Tail.Present (contacts x) σ P cnt rows := by
  obtain ⟨σ,hs⟩ := split_perm hn' h.fits.inj
  refine ⟨σ,hs 0 hn,?_,?_⟩
  · intro i j hi hj ne
    rw [hs i hi,hs j hj]
    have hn' : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have hne : p i ≠ p j := fun e => hn' (h.fits.inj _ _ hi hj e)
    apply Bool.eq_iff_iff.mpr
    rw [contacts_iff,and_iff_right hne]
    exact h.fits.adj i j hi hj hn'
  · intro j hj
    have fresh : ¬Labelled p P.n (σ j) := by
      rintro ⟨a,ha,e⟩
      let i : Fin 16 := ⟨a,by omega⟩
      have ei := σ.injective ((hs i ha).trans e)
      have := congrArg Fin.val ei
      change a = j.val at this
      omega
    obtain ⟨k,hk,hk'⟩ := hr _ (bit_row _ _) (h.admits _ fresh)
    refine ⟨k,hk,fun i hi => ?_⟩
    rw [hk',hs i hi]
    apply Bool.eq_iff_iff.mpr
    rw [contacts_iff,and_iff_right (show p i ≠ σ j from fun e => fresh ⟨i,hi,e⟩)]
    exact maskOf_spec hi

/-- After appending y, the row of z restricted to the old labels is unchanged. -/
theorem mask_add (x : Family) (p : ℕ → Fin 16) (n : ℕ) (y z : Fin 16) :
    maskOf x (pushLabel p n y) (n+1) z % pow n = maskOf x p n z := by
  rw [pow_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · rw [decide_eq_true hi,Bool.true_and,←tbit_eq_testBit,←tbit_eq_testBit]
    apply Bool.eq_iff_iff.mpr
    rw [maskOf_spec (by omega : i < n+1),maskOf_spec hi,pushLabel,if_pos hi]
  · have hl : maskOf x p n z < 2 ^ n := nbCode_lt _ _
    rw [decide_eq_false hi,Bool.false_and,Nat.testBit_lt_two_pow
      (hl.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))]

def double (n D : Nat) := Nat.lor D (Nat.shiftLeft D (pow n))

theorem double_bit {n r : ℕ} (hr : r < pow (n+1)) (h : tbit D (r % pow n) = true) :
    tbit (double n D) r = true := by
  rw [tbit_eq_testBit]
  change (D ||| (D <<< pow n)).testBit r = true
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [tbit_eq_testBit] at h
  by_cases lt : r < pow n
  · rw [Nat.mod_eq_of_lt lt] at h
    simp [h]
  · have step : pow (n+1) = pow n*2 := by rw [pow_eq,pow_eq,pow_succ]
    rw [Nat.mod_eq_sub_mod (not_lt.mp lt),Nat.mod_eq_of_lt (by omega : r-pow n<pow n)] at h
    rw [decide_eq_true (not_lt.mp lt),h]
    simp

theorem State.append {y : Fin 16} (st : State x p P D) (fresh : ¬Labelled p P.n y)
    (he : P.edges < 2^pairs P.n) (hc : P.closed < 2^P.n) :
    State x (pushLabel p P.n y) (P.add (maskOf x p P.n y)) (double P.n D) := by
  refine ⟨st.fits.add fresh he hc,?_⟩
  intro z hz
  have hn : ¬Labelled p P.n z := by
    rintro ⟨i,hi,e⟩
    exact hz ⟨i,Nat.lt_succ_of_lt hi,by rw [pushLabel,if_pos hi,e]⟩
  apply double_bit (bit_row z (P.n+1))
  rw [mask_add]
  exact st.admits _ hn

end N16.Graph.Fan
