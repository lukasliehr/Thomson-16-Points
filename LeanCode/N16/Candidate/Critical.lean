module
public import N16.Candidate.Cell

/-! # The cell minimum is stationary in the full product of spheres -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Candidate
open Cover Finset Analytic LData Local

theorem CellMin.variations {x y : Family} (hx : CellMin x) (hu : ∀ i, ‖y i‖ = 1)
    (h : ∀ i, ‖y i - x i‖ ≤ 1/40) : y ∈ domain := by
  refine ⟨hu,fun i j ij => ?_⟩
  have a := abs_real_inner_le_norm (y i - x i) (y j)
  have b := abs_real_inner_le_norm (x i) (y j - x j)
  rw [inner_sub_left,hu j,mul_one] at a
  rw [inner_sub_right,hx.1.1 i,one_mul] at b
  obtain ⟨c,d⟩ := hx.interior _ _ ij
  rw [abs_le] at a b
  constructor <;> linarith [h i,h j]

theorem CellMin.critical {Z : Rows} (hx : CellMin (toE Z))
    (hN : NearP (rp dat) (toN Z)) : CriticalPoint Z := by
  have hz := (onSphere_iff_dot Z).mpr hN.sph
  refine Analytic.critical hN.sph (δ2 := 1/2) (by norm_num) ?_
    (r := 1/40) (by norm_num) ?_
  · intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · linarith [hN.t_top quadratic constants h hj]
    · rw [dot_comm]
      linarith [hN.t_top quadratic constants h hi]
  · intro y hy hd hn
    obtain ⟨h1,_⟩ := ofN_valid hy hd
    rw [← energy_eq_En Z hz, ← energy_ofN y h1, ←energy_toE, ←energy_toE]
    refine hx.2 _ (hx.variations (norm_toE _ h1) ?_)
    intro i
    have hi := hn i i.isLt
    have h2 : ‖toE (ofN y) i - toE Z i‖ ^ 2 ≤ ((1:ℝ)/40)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ k : Fin 3, (y i k - Z i k)^2 ≤ (1/40:ℝ)^2
      simp only [Fin.sum_univ_three,pow_two]
      simp only [dot_eq,pow_two] at hi
      rw [← toN_apply Z i 0, ← toN_apply Z i 1, ← toN_apply Z i 2]
      exact hi
    exact le_of_sq_le_sq h2 (by norm_num)

theorem CellMin.comparison {Z : Rows} (hx : CellMin (toE Z))
    (hN : NearP (rp dat) (toN Z)) {y : Family} (hy : Valid y)
    (hE : energy y ≤ energy (toE Z)) (ht : InTube y) : Congruent y (toE Z) := by
  obtain ⟨z,hz,hn⟩ := near_of_relabel quadratic constants centers hy ht
  have sx := (onSphere_iff_dot Z).mpr hN.sph
  have sy := (onSphere_iff_dot z).mpr hn.sph
  have le : En (toN z) ≤ En (toN Z) := by
    rw [← energy_eq_En z sy, ← energy_eq_En Z sx, ←energy_toE, ←energy_toE, congruent_energy hz]
    exact hE
  have eq := unique quadratic constants hN hn (hx.critical hN) le
  have ez : z = Z := by
    funext i k
    have e := eq i i.isLt k k.isLt
    rw [toN_apply, toN_apply] at e
    exact e
  rw [ez] at hz
  exact common_image ⟨LinearIsometryEquiv.refl ℝ Point,Equiv.refl _,fun _ => rfl⟩ hz

/-- No hypothesis about the contact graph of a global minimizer is needed
for existence, stationarity and comparison on the Gram neighbourhood. -/
theorem local_root :
    ∃ a b c : ℝ, CellMin (tetra a b c) ∧ L < energy (tetra a b c) ∧
      energy (tetra a b c) ≤ U ∧
      (∀ i k, |tetra a b c i k - rp dat i k| ≤ 5 / 10 ^ 6) ∧
      ∀ y, Valid y → InTube y → energy y ≤ energy (tetra a b c) →
        Congruent y (tetra a b c) := by
  obtain ⟨x,hx⟩ := attained
  obtain ⟨Z,hZ,hN⟩ := hx.aligned
  have e := Orbit.identify_critical hN (hZ.critical hN)
  refine ⟨Z 5 0,Z 5 1,Z 5 2,?_⟩
  rw [←e]
  exact ⟨hZ,hZ.lower,hZ.energy_le,Orbit.close hN,
    fun _ hy ht he => hZ.comparison hN hy he ht⟩

#print axioms local_root
end N16.Candidate
