module
public import N16.Graph.LinkTable.Scan
public import N11.ParallelResearch1.Circ.Enum

/-! # Exact control over triangular graph codes and packed neighbour masks -/
@[expose] public section
namespace N16.Graph.LinkTable
open N11.Circ CAP.Wsos

private theorem eq_bits {m n d : ℕ} (hm : m < 2^d) (hn : n < 2^d)
    (h : ∀ i < d, tbit m i = tbit n i) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i d with hi|hi
  · rw [← tbit_eq_testBit,← tbit_eq_testBit]; exact h i hi
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    rw [Nat.testBit_lt_two_pow (hm.trans_le le),Nat.testBit_lt_two_pow (hn.trans_le le)]

private theorem bits_eq (b : ℕ → Bool) (d : ℕ) :
    bits b d = nbCode (fun i => b i = true) d := by
  classical
  induction d with
  | zero => rfl
  | succ d ih =>
    change bits b d + (cond (b d) (1 <<< d) 0) = _
    rw [ih,nbCode,Nat.one_shiftLeft]
    cases b d <;> simp [add_comm]

theorem bits_lt (b : ℕ → Bool) (d : ℕ) : bits b d < 2^d := by
  rw [bits_eq]; exact nbCode_lt _ _

theorem bit_bits (b : ℕ → Bool) {i d : ℕ} (hi : i < d) :
    tbit (bits b d) i = b i := by
  rw [bits_eq]
  exact Bool.eq_iff_iff.mpr (nbCode_bit _ _ _ hi)

theorem attachment_eq {m g v d : ℕ} {f : ℕ → ℕ} (hm : m < 2^d)
    (he : ∀ i < d, tbit m i = leafEdge g (f i) v) :
    attachment g f d v = m := by
  refine eq_bits (bits_lt _ _) hm fun i hi => ?_
  rw [attachment,bit_bits _ hi,he i hi]

theorem induced_succ (g : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    induced g f (n+1) = induced g f n + attachment g f n (f n) * 2^pairs n := by
  change induced g f n + (attachment g f n (f n) <<< pairs n) = _
  rw [Nat.shiftLeft_eq]

theorem induced_lt (g : ℕ) (f : ℕ → ℕ) (d : ℕ) : induced g f d < 2^pairs d := by
  induction d with
  | zero => exact Nat.two_pow_pos _
  | succ d ih =>
    have h : attachment g f d (f d) < 2^d := bits_lt _ _
    rw [induced_succ,pairs_succ,pow_add,mul_comm (2^pairs d)]
    calc _ < 2^pairs d + attachment g f d (f d) * 2^pairs d := by omega
      _ = (attachment g f d (f d)+1)*2^pairs d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h

theorem induced_bit (g : ℕ) (f : ℕ → ℕ) {i j d : ℕ} (ij : i < j) (hj : j < d) :
    tbit (induced g f d) (pairs j+i) = leafEdge g (f i) (f j) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [induced_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [tbit_ext_hi (induced_lt _ _ _),attachment,bit_bits _ ij]
    · rw [tbit_ext_lo (induced_lt _ _ _) (pairs_add_lt ij lt)]
      exact ih lt

private theorem pair_exists {k d : ℕ} (hk : k < pairs d) :
    ∃ i j, i < j ∧ j < d ∧ pairs j+i = k := by
  induction d with
  | zero => exact absurd hk (show ¬ k < 0 by omega)
  | succ d ih =>
    by_cases h : k < pairs d
    · obtain ⟨i,j,hij,hj,rfl⟩ := ih h
      exact ⟨i,j,hij,hj.trans (Nat.lt_succ_self _),rfl⟩
    rw [pairs_succ] at hk
    exact ⟨k-pairs d,d,by omega,Nat.lt_succ_self _,by omega⟩

theorem induced_eq {G g d : ℕ} {f : ℕ → ℕ} (hG : G < 2^pairs d)
    (he : ∀ i j, i < j → j < d → adjG G i j = leafEdge g (f i) (f j)) :
    induced g f d = G := by
  refine eq_bits (induced_lt _ _ _) hG fun p hp => ?_
  obtain ⟨i,j,hij,hj,rfl⟩ := pair_exists hp
  rw [induced_bit _ _ hij hj,← adjG_lt hij,he i j hij hj]

theorem unused_iff {d v : ℕ} {f : ℕ → ℕ} :
    unused f d v = true ↔ ∀ i < d, f i ≠ v := by
  simp only [unused,allN_iff,Bool.not_eq_true',Bool.eq_false_iff,Nat.beq_eq,Ne]

theorem closable_ok {f : ℕ → ℕ} {Z g d D : ℕ}
    (hZ : Z < 2^d)
    (hc : ∀ i < d, tbit Z i = true → ∀ v < D, unused f d v = true →
      leafEdge g (f i) v = false) :
    Nat.beq (Nat.land (closable g f D d) Z) Z = true := by
  apply Nat.beq_eq.mpr
  change closable g f D d &&& Z = Z
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases Nat.lt_or_ge i d with hi|hi
  · rw [← tbit_eq_testBit,← tbit_eq_testBit,closable,bit_bits _ hi]
    cases e : tbit Z i
    · exact Bool.and_false _
    rw [Bool.and_true]
    refine (allN_iff _ _).mpr fun v hv => ?_
    cases u : unused f d v
    · rfl
    · rw [hc i hi e v hv u];rfl
  · rw [Nat.testBit_lt_two_pow (hZ.trans_le (Nat.pow_le_pow_right (by decide) hi)),Bool.and_false]

theorem required_bit {g d D v : ℕ} {f : ℕ → ℕ} (hv : v < D) (hu : unused f d v = true) :
    tbit (required g f d D) (attachment g f d v) = true := by
  rw [tbit_eq_testBit]
  induction D with
  | zero => omega
  | succ D ih =>
    change (required g f d D |||
      cond (unused f d D) (1 <<< attachment g f d D) 0).testBit _ = true
    rw [Nat.testBit_or]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with rfl|lt
    · rw [hu,cond_true,Nat.one_shiftLeft,Nat.testBit_two_pow];simp
    · rw [ih lt];rfl

theorem included {a b k : ℕ} (h : Nat.beq (Nat.land a b) a = true)
    (ha : tbit a k = true) : tbit b k = true := by
  have he : a &&& b = a := Nat.eq_of_beq_eq_true h
  have e := congrArg (fun q => tbit q k) he
  rw [tbit_eq_testBit] at ha ⊢
  simp only [tbit_eq_testBit,Nat.testBit_and,ha,Bool.true_and] at e
  exact e

end N16.Graph.LinkTable
