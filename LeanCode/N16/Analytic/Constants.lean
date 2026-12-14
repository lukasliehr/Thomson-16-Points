module
public import N16.Analytic.Rigid
public import N16.Analytic.Critical

/-! # Constants for the comparison of nearby critical configurations

The Hessian estimate is for the quadratic term (one half of the Hessian).
The reference is dyadic, so a rescaling by its individual norms is included.
The norm estimates are adapted from N13.Analytic.Expand and N13.Analytic.Close.
-/
@[expose] public section
namespace N16.Analytic
open Finset N16.Local

structure CK (K : Consts) : Prop where
  eps0 : 0 ≤ K.eps
  eps1 : K.eps ≤ 1 / 10 ^ 18
  nu0 : 0 ≤ K.nu
  nu1 : K.nu ≤ 1 / 10 ^ 17
  tmax : K.tmax ≤ 2 / 3
  kappa : 1 / 8 ≤ K.kappa
  penQ0 : 0 ≤ K.penQ
  penQ1 : K.penQ ≤ 16384
  sigma2 : 4 ≤ K.sigma2
  penR0 : 2 ≤ K.penR
  penR1 : K.penR ≤ 64

section Ref

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

theorem norm_lo (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 16) : 99 / 100 ≤ dot (p i) (p i) := by
  have h := abs_le.mp (G.norm i hi)
  have := hK.nu1
  linarith [h.1]

theorem norm_hi (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 16) : dot (p i) (p i) ≤ 101 / 100 := by
  have h := abs_le.mp (G.norm i hi)
  have := hK.nu1
  linarith [h.2]

theorem norm_nu (G : G7 p a b c K) {i : ℕ} (hi : i < 16) : |dot (p i) (p i) - 1| ≤ K.nu := G.norm i hi

theorem t_abs (G : G7 p a b c K) (hK : CK K) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    |dot (p i) (p j)| ≤ 101 / 100 := by
  have h1 := dot_sq_le (p i) (p j)
  have h2 := norm_hi G hK hi
  have h3 := norm_hi G hK hj
  have h4 : 0 ≤ dot (p i) (p i) := dot_self_nonneg _
  have h5 : dot (p i) (p j) ^ 2 ≤ (101 / 100) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq h5 (by norm_num)

/-- The coefficients of a pair are positive, and `b ≥ (7/100) c`. -/
theorem coef_facts (G : G7 p a b c K) (hK : CK K) {i j : ℕ} (hij : i < j) (hj : j < 16) :
    0 ≤ a i j ∧ 0 ≤ b i j ∧ 0 ≤ c i j ∧ 7 / 100 * c i j ≤ b i j := by
  have ht1 : dot (p i) (p j) ≤ 2 / 3 := le_trans (G.top i j hij hj) hK.tmax
  have ht0 : -11 / 10 ≤ dot (p i) (p j) := by
    have := (abs_le.mp (t_abs G hK (show i < 16 by omega) hj)).1
    linarith
  have hlt : dot (p i) (p j) < 1 := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = fpot (dot (p i) (p j)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact fpot_pos hlt
  have hwsq : w ^ 2 * (2 - 2 * dot (p i) (p j)) = 1 := by rw [hw]; exact fpot_sq hlt
  have hwlo : 2 / 5 ≤ w := by rw [hw]; exact fpot_ge ht0 hlt
  have hw2 : w ^ 2 ≤ 3 / 2 := by
    have h2 : 2 / 3 ≤ 2 - 2 * dot (p i) (p j) := by linarith
    nlinarith
  obtain ⟨ha, hb, hc⟩ := G.enc i j hij hj w hw0 hwsq
  have he0 := hK.eps0
  have he1 := hK.eps1
  have hw3 : (2 / 5) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hwlo 3
  have hw5 : (2 / 5) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) hwlo 5
  have hw7 : w ^ 7 ≤ 3 / 2 * w ^ 5 := by
    have : w ^ 7 = w ^ 5 * w ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hw0 5]
  have ha' := (abs_le.mp ha).1
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hw7' : 0 ≤ w ^ 7 := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
end Ref

theorem D_le_nsq (d : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < 16) : dot (d i) (d i) ≤ nsq d := by
  unfold nsq
  exact single_le_sum (f := fun i => dot (d i) (d i)) (fun i _ => dot_self_nonneg _) (mem_range.mpr hi)

/-- The norm of a point of the reference configuration. -/
noncomputable def nrm (p : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := Real.sqrt (dot (p i) (p i))

/-- The points `|p_i| z_i`. -/
noncomputable def scl (p z : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun i k => nrm p i * z i k

/-- The normalized reference configuration. -/
noncomputable def phat (p : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun i k => p i k / nrm p i

theorem dot_smul_smul (s s' : ℝ) (u w : ℕ → ℝ) : dot (fun k => s * u k) (fun k => s' * w k) = s * s' * dot u w := by
  simp only [dot_eq]
  ring

theorem dot_div_div (s s' : ℝ) (u w : ℕ → ℝ) : dot (fun k => u k / s) (fun k => w k / s') = dot u w / (s * s') := by
  simp only [dot_eq]
  ring

theorem dot_add_self_le (A B : ℕ → ℝ) :
    dot (fun k => A k + B k) (fun k => A k + B k) ≤ 2 * dot A A + 2 * dot B B := by
  simp only [dot_eq]
  nlinarith [sq_nonneg (A 0 - B 0), sq_nonneg (A 1 - B 1), sq_nonneg (A 2 - B 2)]

theorem sqrt_sub_one_le {m : ℝ} (hm : 0 ≤ m) : |Real.sqrt m - 1| ≤ |m - 1| := by
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt m := ⟨_, rfl⟩
  rw [← hs_def]
  have hs : 0 ≤ s := by rw [hs_def]; exact Real.sqrt_nonneg m
  have hs2 : s ^ 2 = m := by rw [hs_def]; exact Real.sq_sqrt hm
  have e : |m - 1| = |s - 1| * (s + 1) := by
    rw [← hs2, show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < s + 1)]
  rw [e]
  have := abs_nonneg (s - 1)
  nlinarith

section Ref

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

theorem nrm_sq (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 16) : nrm p i ^ 2 = dot (p i) (p i) := by
  unfold nrm
  exact Real.sq_sqrt (by linarith [norm_lo G hK hi])

theorem nrm_pos (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 16) : 0 < nrm p i := by
  unfold nrm
  exact Real.sqrt_pos.mpr (by linarith [norm_lo G hK hi])

theorem nrm_sub_one (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 16) : |nrm p i - 1| ≤ K.nu := by
  have h := sqrt_sub_one_le (m := dot (p i) (p i)) (by linarith [norm_lo G hK hi])
  exact le_trans h (norm_nu G hi)

/-- The product of the norms of two points. -/
theorem m_close (G : G7 p a b c K) (hK : CK K) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    |nrm p i * nrm p j - 1| ≤ 3 * K.nu := by
  have h1 := nrm_sub_one G hK hi
  have h2 := nrm_sub_one G hK hj
  have hnu := hK.nu1
  have hnu0 := hK.nu0
  have e : nrm p i * nrm p j - 1 = (nrm p i - 1) * nrm p j + (nrm p j - 1) := by ring
  rw [e]
  have hj1 : nrm p j ≤ 2 := by linarith [(abs_le.mp h2).2]
  have hj0 := nrm_pos G hK hj
  calc |(nrm p i - 1) * nrm p j + (nrm p j - 1)| ≤ |(nrm p i - 1) * nrm p j| + |nrm p j - 1| := abs_add_le _ _
    _ = |nrm p i - 1| * nrm p j + |nrm p j - 1| := by rw [abs_mul, abs_of_pos hj0]
    _ ≤ K.nu * 2 + K.nu := by
        have := mul_le_mul h1 hj1 hj0.le hnu0
        linarith
    _ = 3 * K.nu := by ring

end Ref
end N16.Analytic
