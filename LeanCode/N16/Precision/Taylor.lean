module
public import N16.Analytic.Confine

/-!
# Quantitative local comparison at an approximate critical point

The proof follows the stationary comparison, retaining the exact
first-order remainder. The squared residual bounds the possible gain
in energy even when the base configuration is not critical.
-/
@[expose] public section
namespace N16.Analytic
open Finset N16.Local
set_option maxHeartbeats 2400000

def ResidualBound (Z : ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ i, i < 16 → ∀ u : ℕ → ℝ,
  |dot (frc Z (alpha Z) i) u - dot (frc Z (alpha Z) i) (Z i) * dot (Z i) u|
    ≤ δ * Real.sqrt (dot u u)

private theorem young {v d δ : ℝ} (hd : 0 ≤ d)
    (h : |v| ≤ δ * Real.sqrt d) : -(d/16 + 4*δ^2) ≤ v := by
  have hh := (abs_le.mp h).1
  nlinarith [Real.sq_sqrt hd,sq_nonneg (Real.sqrt d / 4 - 2*δ)]

theorem residual_first_order {Z e : ℕ → ℕ → ℝ} {δ : ℝ}
    (he : ∀ i, i < 16 → 2 * dot (Z i) (e i) + dot (e i) (e i) = 0)
    (hcrit : ResidualBound Z δ) :
    sumP (fun i j => alpha Z i j * psif Z e i j) - nsq e / 16 - 64*δ^2 ≤
    sumP (fun i j => alpha Z i j * (Lf Z e i j + dot (e i) (e j))) := by
  have hsym : ∀ i j, i < j → j < 16 → alpha Z i j = alpha Z j i := fun i j _ _ => alpha_symm Z i j
  have h1 : sumP (fun i j => alpha Z i j * (Lf Z e i j + dot (e i) (e j)))
      = sumP (fun i j => alpha Z i j * Lf Z e i j) + sumP (fun i j => alpha Z i j * dot (e i) (e j)) := by
    rw [← sumP_add]
    exact sumP_congr fun i j _ _ => by ring
  have h2 : ∑ i ∈ range 16, (dot (e i) (e i) *
      (-(1/2) * rowS (fun i j => alpha Z i j * dot (Z i) (Z j)) i) - dot (e i) (e i)/16 - 4*δ^2)
      ≤ sumP (fun i j => alpha Z i j * Lf Z e i j) := by
    rw [sumP_lin (alpha Z) Z e hsym]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hc := young (dot_self_nonneg (e i)) (hcrit i hi' (e i))
    have hl : dot (frc Z (alpha Z) i) (Z i) = rowS (fun i j => alpha Z i j * dot (Z i) (Z j)) i := by
      rw [dot_frc]
      unfold rowS
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, dot_comm]
    rw [hl,show dot (Z i) (e i) = -dot (e i) (e i)/2 by linarith [he i hi']] at hc
    linarith
  have h3 : ∑ i ∈ range 16, dot (e i) (e i) * (-(1 / 2) * rowS (fun i j => alpha Z i j * dot (Z i) (Z j)) i)
      = -(1 / 2) * sumP (fun i j => alpha Z i j * dot (Z i) (Z j) * (dot (e i) (e i) + dot (e j) (e j))) := by
    rw [sumP_rows _ _ fun i j _ _ => by rw [alpha_symm, dot_comm], Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_sub_distrib,sum_sub_distrib,←sum_div,sum_const,card_range,nsmul_eq_mul,h3] at h2
  have heq : sumP (fun i j => alpha Z i j * psif Z e i j) =
      -(1 / 2) * sumP (fun i j => alpha Z i j * dot (Z i) (Z j) * (dot (e i) (e i) + dot (e j) (e j))) +
      sumP (fun i j => alpha Z i j * dot (e i) (e j)) := by
    rw [←sumP_mul,←sumP_add]
    refine sumP_congr fun i j _ _ => ?_
    unfold psif
    ring
  rw [heq,h1]
  unfold nsq
  push_cast at h2
  linarith

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

theorem quantitative (G : G7 p a b c K) (hK : CK K) {Z Z' : ℕ → ℕ → ℝ}
    {δ : ℝ} (hN : NearP p Z) (hN' : NearP p Z') (hcrit : ResidualBound Z δ) :
    En Z + nsq (dsub Z' Z) / 100 - 64*δ^2 ≤ En Z' := by
  set e := dsub Z' Z with he
  -- `|e_i|² ≤ 4 ζ²`
  have hE : ∀ i, i < 16 → dot (e i) (e i) ≤ 100 / 10 ^ 12 := by
    intro i hi
    have h := dot_add_self_le (fun k => Z' i k - p i k) (fun k => p i k - Z i k)
    have e1 : (fun k => Z' i k - p i k + (p i k - Z i k)) = e i := by
      funext k
      rw [he]
      unfold dsub
      ring
    have e2 : dot (fun k => p i k - Z i k) (fun k => p i k - Z i k)
        = dot (fun k => Z i k - p i k) (fun k => Z i k - p i k) := by
      simp only [dot_eq]
      ring
    rw [e1, e2] at h
    linarith [hN.close i hi, hN'.close i hi]
  have hdiag : ∀ i, i < 16 → 2 * dot (Z i) (e i) + dot (e i) (e i) = 0 := by
    intro i hi
    have a1 := hN.sph i hi
    have a2 := hN'.sph i hi
    rw [he]
    unfold dsub
    simp only [dot_eq] at a1 a2 ⊢
    linarith
  -- the energy difference, by the Taylor polynomial at `Z`
  have hpair : ∀ i j, i < j → j < 16 →
      alpha Z i j * (Lf Z e i j + dot (e i) (e j))
          + (3 / 2 * fpot (dot (Z i) (Z j)) ^ 5 * (Lf Z e i j + dot (e i) (e j)) ^ 2
            + 5 / 2 * fpot (dot (Z i) (Z j)) ^ 7 * (Lf Z e i j + dot (e i) (e j)) ^ 3)
        ≤ fpot (dot (Z' i) (Z' j)) - fpot (dot (Z i) (Z j)) := by
    intro i j hij hj
    have ht := hN.t_top G hK hij hj
    have ht' := hN'.t_top G hK hij hj
    have hT := taylor3 (t0 := dot (Z i) (Z j)) (t := dot (Z' i) (Z' j)) (by linarith) (by linarith)
    have hd : dot (Z' i) (Z' j) - dot (Z i) (Z j) = Lf Z e i j + dot (e i) (e j) := by
      rw [he]
      unfold Lf dsub
      simp only [dot_eq]
      ring
    rw [hd] at hT
    unfold alpha
    linarith
  have hsum := sumP_le hpair
  rw [sumP_add,sumP_sub] at hsum
  have hfirst := residual_first_order hdiag hcrit
  have hEdiff : sumP (fun i j => fpot (dot (Z' i) (Z' j))) - sumP (fun i j => fpot (dot (Z i) (Z j)))
      = En Z' - En Z := rfl
  rw [hEdiff] at hsum
  -- the lower bound by the forms at `p`
  have hstep := sumP_le (fun i j hij hj => pair_step G hK hN hN' hE hij hj)
  rw [← he] at hstep
  have hLs : sumP (fun i j => a i j * psif p e i j + b i j * Lf p e i j ^ 2
        - (3 / 10 ^ 3 + 6 * K.eps) * (dot (e i) (e i) + dot (e j) (e j)))
      = Qf p a b e - (3 / 10 ^ 3 + 6 * K.eps) * (15 * nsq e) := by
    rw [sumP_sub, sumP_mul, sumP_sum_pts]
    rfl
  have hRs := sumP_add (fun i j => alpha Z i j * psif Z e i j)
    (fun i j => 3 / 2 * fpot (dot (Z i) (Z j)) ^ 5 * (Lf Z e i j + dot (e i) (e j)) ^ 2
      + 5 / 2 * fpot (dot (Z i) (Z j)) ^ 7 * (Lf Z e i j + dot (e i) (e j)) ^ 3)
  rw [hLs, hRs] at hstep
  -- the quadratic form and the penalty
  have hhess := G.hess e
  have hpen := penf_small G hK hN.sph hN'.sph hN.close hN.gauge hN'.gauge hE
  rw [← he] at hpen
  have hQ0 := nsq_nonneg e
  have hk := hK.kappa
  have hpQ := hK.penQ1
  have hpQ0 := hK.penQ0
  have he1 := hK.eps1
  have he0 := hK.eps0
  have hnu := hK.nu1
  have hnu0 := hK.nu0
  have h1 : K.penQ * penf p e ≤ 16384 * ((100 / 10 ^ 12 + 200 * (1 / 10 ^ 17) ^ 2) * nsq e) := by
    have a1 : K.nu ^ 2 ≤ (1 / 10 ^ 17) ^ 2 := pow_le_pow_left₀ hnu0 hnu 2
    have a2 : (100 / 10 ^ 12 + 200 * K.nu ^ 2) * nsq e ≤ (100 / 10 ^ 12 + 200 * (1 / 10 ^ 17) ^ 2) * nsq e :=
      mul_le_mul_of_nonneg_right (by linarith) hQ0
    have a3 : 0 ≤ penf p e := by
      have := G.hess e
      unfold penf
      rw [gauge_term]
      have b1 : 0 ≤ ∑ i ∈ range 16, dot (p i) (e i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have b2 : 0 ≤ ∑ k ∈ range 3, ∑ l ∈ range 3,
          (∑ i ∈ range 16, e i k * p i l - ∑ i ∈ range 16, e i l * p i k) ^ 2 :=
        sum_nonneg fun k _ => sum_nonneg fun l _ => sq_nonneg _
      linarith
    calc K.penQ * penf p e ≤ 16384 * penf p e := mul_le_mul_of_nonneg_right hpQ a3
      _ ≤ 16384 * ((100 / 10 ^ 12 + 200 * (1 / 10 ^ 17) ^ 2) * nsq e) :=
          mul_le_mul_of_nonneg_left (le_trans hpen a2) (by norm_num)
  have h2 : (3 / 10 ^ 3 + 6 * K.eps) * (15 * nsq e) ≤ (3 / 10 ^ 3 + 6 * (1 / 10 ^ 18)) * (15 * nsq e) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : K.kappa * nsq e ≥ 1 / 8 * nsq e := mul_le_mul_of_nonneg_right hk hQ0
  linarith

end N16.Analytic
