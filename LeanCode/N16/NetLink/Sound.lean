module
public import N16.NetLink.Bounds

/-!
# Correctness of the lower control net

The polynomial is evaluated in the original coordinates [-1,1].
We certify its exact integer lift of the proposed control net and add
back the nonnegative remainder before comparing on the entire cube.
-/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos Finset MvPolynomial
open N16.Separation.Net (bern weight coeff net bern_mono bern_swap)
set_option maxHeartbeats 1500000
noncomputable section

variable {P : Params} {Q : Net} {x f N K : ℕ} {R : Lift} {g : Bool} {F : Poly}

private theorem mod_of_check (a b w : ℕ)
    (h : Nat.beq (Nat.land a (mask w)) (Nat.land b (mask w)) = true) :
    (a:ℤ) ≡ b [ZMOD (2:ℤ)^w] := by
  rw [Nat.beq_eq,mask_eq] at h
  change a &&& (2^w-1) = b &&& (2^w-1) at h
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod] at h
  have ht : a ≡ b [MOD 2^w] := h
  rw [←Int.natCast_modEq_iff] at ht
  exact_mod_cast ht

private theorem identity {d : ℕ} (hf : Rep P f F) (hn : Bd F N d)
    (hdeg : ∀ a, degreeOf a F ≤ P.D)
    (hb : bridge P Q x g f N K R = true) :
    C ((R.A * 2^(3*Q.d) : ℕ):ℤ) * F = form Q x g K R := by
  simp only [bridge,Bool.and_eq_true,Nat.blt_eq] at hb
  obtain ⟨⟨⟨⟨hL,hA⟩,hw⟩,hB⟩,he⟩ := hb
  have hD := (axes hL).1
  let c := R.A * 2^(3*Q.d)
  have heq : Rep P (Nat.shiftLeft (Nat.mul R.A f) (3*Q.d)) (C (c:ℤ)*F) := by
    refine Rep.congr ((hf.smul R.A).shiftLeft (3*Q.d)) ?_
    unfold c
    rw [←mul_assoc, ←map_mul]
    push_cast
    rw [mul_comm ((2:ℤ)^(3*Q.d))]
  have hm := mod_of_check _ _ (Mb P) he
  rw [Nat.add_eq,Nat.cast_add] at hm
  have hrep : ev P (C (c:ℤ)*F - form Q x g K R) ≡ 0 [ZMOD (2:ℤ)^Mb P] := by
    let y := cube P Q x g K R
    have hu : (y.1:ℤ) ≡ (y.2:ℤ)+ev P (C (c:ℤ)*F) [ZMOD (2:ℤ)^Mb P] :=
      hm.trans (Int.ModEq.add_left _ heq)
    rw [map_sub,ev_form]
    change ev P (C (c:ℤ)*F) - ((y.1:ℤ)-(y.2:ℤ)) ≡ 0 [ZMOD (2:ℤ)^Mb P]
    rw [show ev P (C (c:ℤ)*F) - ((y.1:ℤ)-(y.2:ℤ)) = (y.2:ℤ)+ev P (C (c:ℤ)*F) - y.1 by ring]
    exact Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hu)
  have b := ((hn.smul c).mono le_rfl (le_max_left d (3*Q.d))).sub
    ((bound_form Q x g K R).mono le_rfl (le_max_right d (3*Q.d)))
  have hW : c * N + Q.count * sizeBound Q K R * 2^(6*Q.d) < 2^(P.W-1) := by
    unfold bound at hB
    have sh (i s : ℕ) : Nat.shiftLeft i s = i * 2^s := Nat.shiftLeft_eq i s
    simp only [sh, Nat.mul_eq, Nat.add_eq, Nat.pred_eq_sub_one,one_mul] at hB
    unfold sizeBound c
    rw [mul_right_comm R.A]
    exact hB
  refine sub_eq_zero.mp (kron hL b ?_ hW hrep)
  intro a
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (degree_form _ _ _ _ _ _))
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add]
  exact (hdeg a).trans hD.le

theorem weight_center (d i : ℕ) (u : ℝ) (hi : i ≤ d) :
    basisV d i (2*u-1) = (2:ℝ)^d * weight d u i := by
  unfold basisV weight
  rw [show 1+(2*u-1)=2*u by ring, show 1-(2*u-1)=2*(1-u) by ring,mul_pow,mul_pow]
  conv_rhs => lhs; rw [←Nat.add_sub_of_le hi,pow_add]
  ring

theorem form_value (Q : Net) (x : ℕ) (g : Bool) (K : ℕ) (R : Lift) (u v t : ℝ) :
    rv (2*u-1) (2*v-1) (2*t-1) (form Q x g K R) =
      (2:ℝ)^(3*Q.d) * bern Q.d t (fun k => bern Q.d v fun j =>
        bern Q.d u fun i => (integer Q x g K R i j k:ℝ)) := by
  have evb (a : Fin 3) (z : ℝ)
      (e : rv (2*u-1) (2*v-1) (2*t-1) (X a) = 2*z-1) (i : ℕ) (hi : i ≤ Q.d) :
      rv (2*u-1) (2*v-1) (2*t-1) (basisV Q.d i (X a)) = (2:ℝ)^Q.d * weight Q.d z i := by
    rw [←weight_center _ _ _ hi]
    simp only [basisV,map_mul,map_add,map_natCast,map_sub,map_one,map_pow,e]
  simp only [form,map_sum,map_mul,bern,mul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [evb 2 t (rv_X2 _ _ _) _ (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    evb 1 v (rv_X1 _ _ _) _ (Nat.lt_succ_iff.mp (mem_range.mp hj)),
    evb 0 u (rv_X0 _ _ _) _ (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [show ∀ z : ℤ, rv (2*u-1) (2*v-1) (2*t-1) (C z) = z from fun z => by simp [rv]]
  rw [mul_comm 3 Q.d,pow_mul]
  ring

private theorem bern_scale (d : ℕ) (u a : ℝ) (y : ℕ → ℝ) :
    a * bern d u y = bern d u (fun i => a*y i) := by
  unfold bern
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem reverse (Q : Net) (x : ℕ) (g : Bool) (u v t : ℝ) :
    net Q x g u v t = bern Q.d t (fun k => bern Q.d v fun j =>
      bern Q.d u fun i => coeff Q x g i j k) := by
  unfold net
  rw [bern_swap Q.d u v]
  trans bern Q.d v fun j => bern Q.d t fun k =>
    bern Q.d u fun i => Separation.Net.coeff Q x g i j k
  · apply Separation.Net.bern_congr
    intro j _
    exact bern_swap Q.d u t (fun i k => Separation.Net.coeff Q x g i j k)
  · exact bern_swap Q.d v t (fun j k => bern Q.d u fun i => Separation.Net.coeff Q x g i j k)

theorem bridge_coord {d : ℕ} (hf : Rep P f F) (hn : Bd F N d)
    (hdeg : ∀ a, degreeOf a F ≤ P.D)
    (hb : bridge P Q x g f N K R = true)
    (u v t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (K:ℝ) * net Q x g u v t ≤ rv (2*u-1) (2*v-1) (2*t-1) F := by
  have e := congrArg (rv (2*u-1) (2*v-1) (2*t-1)) (identity hf hn hdeg hb)
  rw [map_mul,rv_natC,form_value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (R.A:ℝ),mul_assoc] at e
  have eq := mul_left_cancel₀ (by positivity : (2:ℝ)^(3*Q.d) ≠ 0) e
  have hp : (0:ℝ) < R.A := by
    simp only [bridge,Bool.and_eq_true,Nat.blt_eq] at hb
    exact Nat.cast_pos.mpr hb.1.1.1.2
  apply le_of_mul_le_mul_left _ hp
  rw [eq,←mul_assoc,reverse,bern_scale]
  refine bern_mono ht ht' fun k _ => ?_
  rw [bern_scale]
  refine bern_mono hv hv' fun j _ => ?_
  rw [bern_scale]
  refine bern_mono hu hu' fun i _ => ?_
  unfold integer Separation.Net.coeff digit
  push_cast
  exact le_add_of_nonneg_right (by positivity)

theorem bridge_sound (hf : Rep P f F) (hn : Bd F N P.D)
    (hb : bridge P Q x g f N K R = true)
    (u v t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (K:ℝ) * net Q x g u v t ≤ rv (2*u-1) (2*v-1) (2*t-1) F :=
  bridge_coord hf hn (fun a => (degreeOf_le_totalDegree _ a).trans hn.totalDegree_le) hb u v t hu hu' hv hv' ht ht'

#print axioms bridge_sound
end
end N16.NetLink
