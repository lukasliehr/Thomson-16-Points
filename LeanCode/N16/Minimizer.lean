module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Existence and equilibrium for sixteen charges

The unit sphere is compact, but distinctness is an open condition. A reference
energy gives a uniform positive separation on its sublevel. Restricting to this
compact set proves existence without any convention for colliding charges.
For equilibrium, move one charge along a normalized tangent line and apply
Fermat's theorem to its interaction with the other fifteen charges.
-/

@[expose] public section

namespace N16

open Finset Filter
open scoped Topology RealInnerProductSpace

noncomputable abbrev energy (x : Fin 16 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "Config₁₆" => Fin 16 → V₃

theorem energy_nonneg (x : Config₁₆) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

/-- Each interaction is bounded by the energy counted once per unordered pair. -/
theorem pair_le_energy (x : Config₁₆) {i j : Fin 16} (hne : i ≠ j) :
    1 / ‖x i - x j‖ ≤ energy x := by
  have aux (a b : Fin 16) (hab : a < b) : 1 / ‖x a - x b‖ ≤ energy x := by
    refine le_trans ?_ (single_le_sum
      (f := fun u => ∑ v ∈ univ.filter (fun v => u < v), 1 / ‖x u - x v‖)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ a))
    exact single_le_sum (f := fun v => 1 / ‖x a - x v‖) (fun _ _ => by positivity)
      (mem_filter.mpr ⟨mem_univ b, hab⟩)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux i j h
  · rw [norm_sub_rev]
    exact aux j i h

private def separated (δ : ℝ) : Set (Config₁₆) :=
  {x | (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖}

private theorem compact_separated (δ : ℝ) : IsCompact (separated δ) := by
  have box : IsCompact (Set.pi Set.univ (fun _ : Fin 16 => Metric.sphere (0 : V₃) 1)) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  refine box.of_isClosed_subset ?_ ?_
  · have eq : separated δ =
        (⋂ i, {x : Config₁₆ | ‖x i‖ = 1}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Config₁₆ | δ ≤ ‖x i - x j‖} := by
      ext x
      simp only [separated, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq]
    exact IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
  · intro x hx
    exact Set.mem_pi.mpr fun i _ => Metric.mem_sphere.mpr (by simpa using hx.1 i)

private theorem injective_separated {δ : ℝ} (hd : 0 < δ) {x : Config₁₆}
    (hx : x ∈ separated δ) : Function.Injective x := by
  intro i j e
  by_contra hne
  have h := hd.trans_le (hx.2 i j hne)
  simp [e] at h

private theorem continuousOn_separated {δ : ℝ} (hd : 0 < δ) :
    ContinuousOn energy (separated δ) := by
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
  exact fun _ hx => (hd.trans_le (hx.2 i j (ne_of_lt (mem_filter.mp hj).2))).ne'

/-- Global existence. A single admissible reference supplies a positive separation
radius for the entire energy sublevel, even though collisions are excluded. -/
theorem exists_minimizer {x₀ : Config₁₆} (h₀ : ∀ i, ‖x₀ i‖ = 1)
    (hi₀ : Function.Injective x₀) :
    ∃ x : Config₁₆, (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ energy x ≤ energy x₀ ∧
      ∀ y : Config₁₆, (∀ i, ‖y i‖ = 1) → Function.Injective y → energy x ≤ energy y := by
  let δ := 1 / (energy x₀ + 1)
  have hd : 0 < δ := one_div_pos.mpr (add_pos_of_nonneg_of_pos (energy_nonneg x₀) one_pos)
  have sublevel (y : Config₁₆) (hy : ∀ i, ‖y i‖ = 1) (hi : Function.Injective y)
      (h : energy y ≤ energy x₀) : y ∈ separated δ := by
    refine ⟨hy, fun i j hij => ?_⟩
    have d : 0 < ‖y i - y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hij))
    have h' : 1 / ‖y i - y j‖ ≤ energy x₀ + 1 :=
      ((pair_le_energy y hij).trans h).trans (le_add_of_nonneg_right zero_le_one)
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr d) h'
  have ref := sublevel x₀ h₀ hi₀ le_rfl
  obtain ⟨x, hx, hm⟩ := (compact_separated δ).exists_isMinOn ⟨x₀, ref⟩ (continuousOn_separated hd)
  have hmin := isMinOn_iff.mp hm
  have hle := hmin x₀ ref
  refine ⟨x, hx.1, injective_separated hd hx, hle, fun y hy hi => ?_⟩
  rcases le_total (energy y) (energy x₀) with h | h
  · exact hmin y (sublevel y hy hi h)
  · exact hle.trans h

/-- If only charge i is moved, all changes in the unordered sum come
from the one row containing that charge. -/
private theorem affected_pairs (i : Fin 16) (d : Fin 16 → Fin 16 → ℝ)
    (sym : ∀ a b, d b a = d a b) (off : ∀ a b, a ≠ i → b ≠ i → d a b = 0) :
    (∑ a, ∑ b ∈ univ.filter (fun b => a < b), d a b) =
    ∑ j ∈ univ.filter (fun j => j ≠ i), d i j := by
  let f (a b : Fin 16) := if a < b then d a b else 0
  have split (a b : Fin 16) :
      f a b = (if a = i then f i b else 0) + (if b = i then f a i else 0) := by
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [f]
      · simp [hb]
    · by_cases hb : b = i
      · subst b
        simp [ha]
      · simp [f, ha, hb, off a b ha hb]
  simp only [sum_filter]
  change (∑ a, ∑ b, f a b) = _
  calc
    _ = ∑ a, ∑ b, ((if a = i then f i b else 0) + (if b = i then f a i else 0)) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => split a b
    _ = (∑ b, f i b) + ∑ a, f a i := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun a b => if a = i then f i b else 0)]
      simp
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [f, h, h.ne', not_lt.mpr h.le]
      · subst j
        simp [f]
      · simp [f, h, h.ne, not_lt.mpr h.le, sym i j]

private theorem inverse_norm_deriv {c : ℝ → V₃} {v : V₃}
    (hc : HasDerivAt c v 0) (hn : ‖c 0‖ ≠ 0) :
    HasDerivAt (fun t => 1 / ‖c t‖) (-inner ℝ (c 0) v / ‖c 0‖ ^ 3) 0 := by
  have hs := hc.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hi := hs.inv hn
  simp only [one_div]
  refine hi.congr_deriv ?_
  field_simp

private noncomputable def slide (p v : V₃) (t : ℝ) : V₃ :=
  (1 / ‖p + t • v‖) • (p + t • v)

private theorem slide_zero {p : V₃} (hp : ‖p‖ = 1) (v : V₃) :
    slide p v 0 = p := by simp [slide, hp]

private theorem slide_deriv {p v : V₃} (hp : ‖p‖ = 1) (hv : inner ℝ p v = 0) :
    HasDerivAt (slide p v) v 0 := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
  have hn : ‖p + (0 : ℝ) • v‖ ≠ 0 := by simp [hp]
  have hi := inverse_norm_deriv h hn
  refine (hi.smul h).congr_deriv ?_
  simp [hp,hv]

private theorem slide_unit {p v : V₃} (hp : ‖p‖ = 1) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖slide p v t‖ = 1 := by
  have h : ContinuousAt (fun t : ℝ => p + t • v) 0 := by fun_prop
  filter_upwards [h.eventually_ne (y := 0) (by simp [← norm_ne_zero_iff, hp])] with t ht
  change p + t • v ≠ 0 at ht
  rw [slide, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]

private def move (x : Config₁₆) (i : Fin 16) (p : V₃) : Config₁₆ :=
  fun j => if j = i then p else x j

private theorem move_injective {x : Config₁₆} {i : Fin 16} {p : V₃}
    (hi : Function.Injective x) (hp : ∀ j, j ≠ i → p ≠ x j) :
    Function.Injective (move x i p) := by
  intro j k h
  by_cases hj : j = i
  · subst j
    by_contra hne
    exact hp k (Ne.symm hne) (by simpa [move, Ne.symm hne] using h)
  · by_cases hk : k = i
    · subst k
      exact False.elim (hp j hj (by simpa [move, hj] using h.symm))
    · exact hi (by simpa [move, hj, hk] using h)

private noncomputable def row (x : Config₁₆) (i : Fin 16) (p : V₃) : ℝ :=
  ∑ j ∈ univ.filter (fun j => j ≠ i), 1 / ‖p - x j‖

private theorem energy_move (x : Config₁₆) (i : Fin 16) (p : V₃) :
    energy (move x i p) - energy x = row x i p - row x i (x i) := by
  let d := fun a b => 1 / ‖move x i p a - move x i p b‖ - 1 / ‖x a - x b‖
  have sym (a b) : d b a = d a b := by
    dsimp [d]
    rw [norm_sub_rev (x b), norm_sub_rev (move x i p b)]
  have off (a b) (ha : a ≠ i) (hb : b ≠ i) : d a b = 0 := by
    simp [d, move, ha, hb]
  unfold energy row
  rw [← sum_sub_distrib, ← sum_sub_distrib (s := univ.filter (fun j => j ≠ i))]
  calc
    _ = ∑ a, ∑ b ∈ univ.filter (fun b => a < b), d a b :=
      sum_congr rfl fun _ _ => by rw [← sum_sub_distrib]
    _ = _ := by
      rw [affected_pairs i d sym off]
      refine sum_congr rfl fun j hj => ?_
      simp [d, move, (mem_filter.mp hj).2]

/-- At a global minimizer the derivative with respect to a tangent
displacement of a single charge vanishes. -/
theorem stationarity_tangent {x : Config₁₆}
    (hu : ∀ i, ‖x i‖ = 1) (hi : Function.Injective x)
    (hmin : ∀ y : Config₁₆, (∀ i, ‖y i‖ = 1) → Function.Injective y → energy x ≤ energy y)
    (i : Fin 16) (v : V₃) (hv : inner ℝ (x i) v = 0) :
    ∑ j : Fin 16 with j ≠ i, inner ℝ v (x j) / ‖x i - x j‖ ^ 3 = 0 := by
  let c := slide (x i) v
  have h0 : c 0 = x i := slide_zero (hu i) v
  have hc : HasDerivAt c v 0 := slide_deriv (hu i) hv
  have avoid : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, j ≠ i → c t ≠ x j := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : j = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have hne : c 0 ≠ x j := by rw [h0]; exact hi.ne (Ne.symm h)
      exact (hc.continuousAt.eventually_ne hne).mono fun _ ht _ => ht
  have hrow : IsLocalMin (fun t => row x i (c t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), row x i (c 0) ≤ row x i (c t)
    filter_upwards [avoid, slide_unit (v := v) (hu i)] with t havoid ht
    have unit : ∀ j, ‖move x i (c t) j‖ = 1 := by
      intro j
      by_cases hj : j = i
      · simpa [move, hj, c] using ht
      · simpa [move, hj] using hu j
    have le := hmin _ unit (move_injective hi havoid)
    rw [h0, ← sub_nonneg, ← energy_move]
    exact sub_nonneg.mpr le
  apply hrow.hasDerivAt_eq_zero
  unfold row
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hji : j ≠ i := (mem_filter.mp hj).2
  have hn : ‖c 0 - x j‖ ≠ 0 := by
    rw [h0]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.ne hji.symm))
  refine (inverse_norm_deriv (hc.sub_const (x j)) hn).congr_deriv ?_
  simp only [h0, inner_sub_left, hv, zero_sub, neg_neg, real_inner_comm v (x j)]

/-- Scalar form of equilibrium, tested against an arbitrary vector. -/
theorem stationarity_inner {x : Config₁₆}
    (hu : ∀ i, ‖x i‖ = 1) (hi : Function.Injective x)
    (hmin : ∀ y : Config₁₆, (∀ i, ‖y i‖ = 1) → Function.Injective y → energy x ≤ energy y)
    (i : Fin 16) (w : V₃) :
    ∑ j : Fin 16 with j ≠ i,
      (inner ℝ w (x j) - inner ℝ w (x i) * inner ℝ (x i) (x j)) / ‖x i - x j‖ ^ 3 = 0 := by
  have hv : inner ℝ (x i) (w - inner ℝ w (x i) • x i) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu i,
      real_inner_comm w (x i)]
    ring
  simpa only [inner_sub_left, real_inner_smul_left] using
    stationarity_tangent hu hi hmin i _ hv

/-- The tangential Coulomb force at each charge vanishes. -/
theorem stationarity {x : Config₁₆}
    (hu : ∀ i, ‖x i‖ = 1) (hi : Function.Injective x)
    (hmin : ∀ y : Config₁₆, (∀ i, ‖y i‖ = 1) → Function.Injective y → energy x ≤ energy y)
    (i : Fin 16) :
    ∑ j : Fin 16 with j ≠ i,
      (‖x i - x j‖ ^ 3)⁻¹ • (x j - inner ℝ (x i) (x j) • x i) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [inner_sum, inner_zero_right]
  refine Eq.trans ?_ (stationarity_inner hu hi hmin i w)
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, div_eq_mul_inv]
  ring

/-- Equivalently, the ambient repulsive force is radial with magnitude
half the potential of the other fifteen charges. -/
theorem stationarity_radial {x : Config₁₆}
    (hu : ∀ i, ‖x i‖ = 1) (hi : Function.Injective x)
    (hmin : ∀ y : Config₁₆, (∀ i, ‖y i‖ = 1) → Function.Injective y → energy x ≤ energy y)
    (i : Fin 16) :
    (∑ j : Fin 16 with j ≠ i, (‖x i - x j‖ ^ 3)⁻¹ • (x i - x j)) =
      ((∑ j : Fin 16 with j ≠ i, 1 / ‖x i - x j‖) / 2) • x i := by
  calc
    _ = (∑ j : Fin 16 with j ≠ i, (‖x i - x j‖ ^ 3)⁻¹ • (x i - x j)) +
        ∑ j : Fin 16 with j ≠ i,
          (‖x i - x j‖ ^ 3)⁻¹ • (x j - inner ℝ (x i) (x j) • x i) := by
      rw [stationarity hu hi hmin i, add_zero]
    _ = _ := by
      rw [← sum_add_distrib, Finset.sum_div, Finset.sum_smul]
      refine sum_congr rfl fun j hj => ?_
      have hn : ‖x i - x j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.ne (Ne.symm (mem_filter.mp hj).2)))
      have hs : 1 - inner ℝ (x i) (x j) = ‖x i - x j‖ ^ 2 / 2 := by
        rw [norm_sub_sq_real, hu i, hu j]
        ring
      rw [← smul_add, sub_add_sub_cancel,
        show x i - inner ℝ (x i) (x j) • x i =
          (1 - inner ℝ (x i) (x j)) • x i by rw [sub_smul, one_smul],
        smul_smul, hs]
      congr 1
      field_simp

#print axioms exists_minimizer
#print axioms stationarity_tangent
#print axioms stationarity_inner
#print axioms stationarity
#print axioms stationarity_radial
end N16
