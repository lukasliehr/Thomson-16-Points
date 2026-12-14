module
public import N16.Precision.Kernel
public import N11.ParallelResearch1.Circ.Upper
public import N16.Analytic.Main
/-!
# Certified inverse distances and inverse cubes

For the common input tuple we enclose every chord in consecutive
multiples of 2⁻³⁸⁰. Lower bounds on both reciprocals and inverse cubes
are integer divisions. The inverse cubes are used at a 200-bit scale.
-/
@[expose] public section
namespace N16.Precision
open CAP CAP.Wsos N11.Circ Finset
set_option maxHeartbeats 1500000
abbrev I := Fin 16

theorem pair_bounds {p q : Pt} {r : ℕ} (hp : unitOk p = true) (hq : unitOk q = true)
    (h : enough p q r = true) :
    (price r : ℝ) / lengthScale ≤ 1 / ‖p.vec-q.vec‖ ∧
    |(forceScale:ℝ) / ‖p.vec-q.vec‖^3 - weight r| ≤ 1 := by
  simp only [enough,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨he,h1⟩,h2⟩ := h
  obtain ⟨hr,hl,_⟩ := pairOk_sound hp hq he
  have hp' : 0 < p.d := by simp only [unitOk,Bool.and_eq_true,Nat.blt_eq] at hp;exact hp.1
  have hq' : 0 < q.d := by simp only [unitOk,Bool.and_eq_true,Nat.blt_eq] at hq;exact hq.1
  let d := ‖p.vec-q.vec‖
  let L : ℝ := lengthScale
  let B : ℝ := forceScale
  have Lp : 0 < L := by unfold L;exact_mod_cast (show 0<lengthScale by decide)
  have Bp : 0 < B := by unfold B;exact_mod_cast (show 0<forceScale by decide)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have le : (r:ℝ) ≤ L*d := by
    change (r:ℝ) / 2^380 ≤ d at hl
    have e : L = (2:ℝ)^380 := by unfold L lengthScale;push_cast;rfl
    rw [e,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  have dp : 0 < d := pos_of_mul_pos_right (hr'.trans_le le) Lp.le
  have hi : L*d ≤ (r:ℝ)+1 := by
    have den : (0:ℝ)< (p.d:ℝ)*q.d := by positivity
    have e := one_sub_inner hp' hq'
    rw [eq_div_iff den.ne'] at e
    have ed : d^2 = 2*(1-inner ℝ p.vec q.vec) := by
      unfold d
      rw [norm_sub_sq_real,unitOk_sound hp,unitOk_sound hq]
      ring
    have he : 2*L^2*(wPos p q:ℝ) ≤ 2*L^2*(wNeg p q:ℝ)+((r:ℝ)+1)^2*((p.d:ℝ)*q.d) := by
      unfold L
      exact_mod_cast (show (2*lengthScale^2)*wPos p q ≤ (2*lengthScale^2)*wNeg p q +
        (r+1)^2*(p.d*q.d) from h1)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,ed]
    apply le_of_mul_le_mul_right _ den
    linarith only [he,congrArg (fun a : ℝ => 2*L^2*a) e]
  have pc : price r * (r+1) ≤ lengthScale^2 := Nat.div_mul_le_self _ _
  have pc' : (price r : ℝ)*((r:ℝ)+1) ≤ L^2 := by unfold L;exact_mod_cast pc
  have pricele : (price r:ℝ)/L ≤ 1/d := by
    have h := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (price r))).trans pc'
    field_simp
    apply le_of_mul_le_mul_right _ Lp
    linarith
  have wc : weight r * (r+1)^3 ≤ cubeScale := Nat.div_mul_le_self _ _
  have wc' : (weight r:ℝ)*((r:ℝ)+1)^3 ≤ B*L^3 := by
    unfold B L
    exact_mod_cast (show weight r * (r+1)^3 ≤ forceScale * lengthScale^3 from wc)
  have wup : B * L^3 ≤ ((weight r:ℝ)+1)*(r:ℝ)^3 := by
    unfold B L
    exact_mod_cast (show forceScale*lengthScale^3 ≤ (weight r+1)*r^3 from h2)
  change _ ∧ |B/d^3-weight r| ≤ 1
  refine ⟨pricele,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3)
      (Nat.cast_nonneg (weight r))).trans wc'
    rw [mul_pow] at h
    have low : (weight r:ℝ) ≤ B/d^3 := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<L^3 by positivity)
      linarith
    linarith
  · have h := wup.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le le 3) (by positivity))
    rw [mul_pow] at h
    have up : B / d^3 ≤ (weight r:ℝ)+1 := by
      rw [div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<L^3 by positivity)
      linarith
    linarith

end N16.Precision
