module
public import N16.NetLink.Kron

/-! # Bounds for the reconstruction of a control tensor -/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos Finset MvPolynomial
set_option maxHeartbeats 1500000
noncomputable section

def sizeBound (Q : Net) (K : ℕ) (R : Lift) :=
  R.A*K*(2^Q.w+Q.bias)+2^R.bits

theorem integer_bound {Q : Net} {x : ℕ} {g : Bool} {K : ℕ} {R : Lift} (i j k : ℕ) :
    |integer Q x g K R i j k| ≤ (sizeBound Q K R : ℤ) := by
  have hd : digit Q x g i j k < 2^Q.w := slot_lt _ _ _
  have hs := slot_lt R.bits R.rem (Separation.Net.index Q i j k)
  have he : |(digit Q x g i j k:ℤ)-Q.bias| ≤ ((2^Q.w+Q.bias:ℕ):ℤ) := by
    rw [abs_le]
    omega
  unfold integer sizeBound
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R.A:ℤ)*K),abs_of_nonneg (by positivity : 0 ≤ ((slot R.bits R.rem _ : ℕ):ℤ))]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (by exact_mod_cast hs.le)

theorem bound_sum {a : ℕ → Poly} {B d n : ℕ} (h : ∀ i < n, Bd (a i) B d) :
    Bd (∑ i ∈ range n, a i) (n * B) d := by
  induction n with
  | zero =>
    rw [sum_range_zero, zero_mul]
    exact Bd.zero.mono le_rfl (Nat.zero_le _)
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem bound_basis (s : Fin 3) (d i : ℕ) (hi : i ≤ d) :
    Bd (basisV d i (X s)) (2^(2*d)) d := by
  have hc : Bd (1 : Poly) 1 1 := Bd.one.mono le_rfl (by decide)
  have h₁ := (hc.add (Bd.X s)).pow i
  have h₂ := (hc.sub (Bd.X s)).pow (d-i)
  have h := (Bd.natCast (d.choose i)).mul h₁ |>.mul h₂
  rw [C_natCast'] at h
  refine h.mono ?_ (by omega)
  calc
    _ ≤ 2^d * 2^i * 2^(d-i) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega

theorem bound_form (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) :
    Bd (form Q x g K R) (Q.count * sizeBound Q K R * 2^(6*Q.d)) (3*Q.d) := by
  let B := sizeBound Q K R
  let s := Q.d+1
  let v := 2^(2*Q.d)
  have he : Q.count*B*2^(6*Q.d) = s*(v*(s*(v*(s*(v*B))))) := by
    unfold v
    rw [show 6*Q.d=2*Q.d+2*Q.d+2*Q.d by omega,pow_add,pow_add]
    change s*s*s*B*_ = _
    ring
  unfold form
  rw [he,show 3*Q.d = Q.d+(Q.d+(Q.d+0)) by omega]
  refine bound_sum fun k hk => (bound_basis _ _ _ (by omega)).mul ?_
  refine bound_sum fun j hj => (bound_basis _ _ _ (by omega)).mul ?_
  refine bound_sum fun i hi => (bound_basis _ _ _ (by omega)).mul ?_
  exact Bd.C (integer_bound i j k)

theorem degree_basis (s a : Fin 3) (d i : ℕ) (hi : i ≤ d) :
    degreeOf s (basisV d i (X a) : Poly) ≤ if s=a then d else 0 := by
  unfold basisV
  refine (degreeOf_mul_le _ _ _).trans ?_
  refine (add_le_add (degreeOf_mul_le _ _ _) (degreeOf_pow_le _ _ _)).trans ?_
  refine (add_le_add (add_le_add le_rfl (degreeOf_pow_le _ _ _)) le_rfl).trans ?_
  have p := degreeOf_add_le s (1:Poly) (X a)
  have n := degreeOf_sub_le s (1:Poly) (X a)
  rw [←C_natCast',degreeOf_C]
  refine (add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ p)) (Nat.mul_le_mul_left _ n)).trans ?_
  by_cases e : s=a
  · simp [e,degreeOf_X,Nat.add_sub_of_le hi]
  · simp [e,degreeOf_X]

theorem degree_form (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) (a : Fin 3) :
    degreeOf a (form Q x g K R) ≤ Q.d := by
  unfold form
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  refine (add_le_add (degree_basis _ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    (degreeOf_sum_le _ _ _)).trans ?_
  rw [←Nat.le_sub_iff_add_le',Finset.sup_le_iff]
  intro j hj
  refine (degreeOf_mul_le _ _ _).trans ?_
  refine (add_le_add (degree_basis _ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    (degreeOf_sum_le _ _ _)).trans ?_
  rw [←Nat.le_sub_iff_add_le',Finset.sup_le_iff]
  intro i hi
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,add_zero]
  refine (degree_basis _ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans ?_
  all_goals fin_cases a <;> simp

end
end N16.NetLink
