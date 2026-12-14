module
public import N16.Analytic.Confine
public import N16.Minimizer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The Euclidean statement and the rotation slice

The interface between Euclidean space and the coordinate representation
is adapted from Thomson-13-Points.
-/

@[expose] public section
namespace N16
abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Family := Fin 16 → Point

def Valid (X : Family) : Prop := (∀ i, ‖X i‖ = 1) ∧ Function.Injective X
def Minimum (X : Family) : Prop := Valid X ∧ ∀ Y, Valid Y → energy X ≤ energy Y

def Congruent (Y X : Family) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)), ∀ i, Y i = U (X (σ i))

namespace Analytic
open Finset N16.Local

noncomputable def toE (x : Fin 16 → Fin 3 → ℝ) (i : Fin 16) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (x i)

theorem inner_toE (x : Fin 16 → Fin 3 → ℝ) (i j : Fin 16) : inner ℝ (toE x i) (toE x j) = ∑ k, x i k * x j k := by
  unfold toE
  simp [PiLp.inner_apply, mul_comm]

theorem norm_toE_sq (x : Fin 16 → Fin 3 → ℝ) (i : Fin 16) : ‖toE x i‖ ^ 2 = ∑ k, x i k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_toE_sub_sq (x : Fin 16 → Fin 3 → ℝ) (i j : Fin 16) :
    ‖toE x i - toE x j‖ ^ 2 = ∑ k, (x i k - x j k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_toE (x : Fin 16 → Fin 3 → ℝ) (hx : OnSphere x) (i : Fin 16) : ‖toE x i‖ = 1 := by
  have h := norm_toE_sq x i
  rw [hx i] at h
  have h0 := norm_nonneg (toE x i)
  nlinarith [sq_nonneg (‖toE x i‖ - 1)]

theorem onSphere_of_norm (x : Fin 16 → Fin 3 → ℝ) (h : ∀ i, ‖toE x i‖ = 1) : OnSphere x := by
  intro i
  rw [← norm_toE_sq, h i]
  norm_num

theorem injective_toE (x : Fin 16 → Fin 3 → ℝ) (hx : Function.Injective x) : Function.Injective (toE x) := by
  intro i j hij
  exact hx (WithLp.toLp_injective 2 hij)

theorem energy_toE (x : Fin 16 → Fin 3 → ℝ) : N16.energy (toE x) = coordEnergy x := by
  unfold N16.energy coordEnergy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← norm_toE_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The configuration of the statement with the coordinates of points of Euclidean space. -/
noncomputable def ofE (x : Fin 16 → EuclideanSpace ℝ (Fin 3)) : Fin 16 → Fin 3 → ℝ := fun i k => x i k

theorem toE_ofE (x : Fin 16 → EuclideanSpace ℝ (Fin 3)) : toE (ofE x) = x := by
  funext i
  unfold toE ofE
  rfl

/-- The orthogonal transformation with a given orthogonal matrix. -/
noncomputable def isometryOfMatrix (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨Matrix.toEuclideanLin U, fun v => by
      have h := N16.Analytic.dot_mulVec U hU v.ofLp v.ofLp
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simpa [sq] using h⟩ rfl

theorem isometryOfMatrix_apply (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Point) :
    isometryOfMatrix U hU v = WithLp.toLp 2 (U.mulVec v.ofLp) := rfl

theorem ofE_sph {x : Family} (hx : Valid x) : OnSphere (ofE x) :=
  onSphere_of_norm _ (by rw [toE_ofE]; exact hx.1)

theorem aligned_image (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : Family) (i : Fin 16) : toE (alignC U (ofE x)) i = isometryOfMatrix U hU (x i) := rfl

theorem congruent_energy {Y X : Family} (h : Congruent Y X) : energy Y = energy X := by
  obtain ⟨U, σ, hY⟩ := h
  have hd : ∀ i j, ‖Y i - Y j‖ = ‖X (σ i) - X (σ j)‖ := fun i j => by
    rw [hY i, hY j, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [energy, hd]
  exact pairsum_comp_perm (fun i j => 1 / ‖X i - X j‖)
    (fun i j => by rw [norm_sub_rev]) (fun i => by simp) σ

theorem minimum_congr {Y X : Family} (h : Congruent Y X) (hX : Minimum X) : Minimum Y := by
  refine ⟨?_, fun z hz => (congruent_energy h).le.trans (hX.2 z hz)⟩
  obtain ⟨U, σ, hY⟩ := h
  exact ⟨fun i => by rw [hY, LinearIsometryEquiv.norm_map, hX.1.1],
    fun i j e => σ.injective (hX.1.2 (U.injective (by rw [← hY, ← hY]; exact e)))⟩

theorem ofE_min {x : Fin 16 → Fin 3 → ℝ} (h : Minimum (toE x)) :
    ∀ y : Fin 16 → Fin 3 → ℝ, OnSphere y → Function.Injective y → coordEnergy x ≤ coordEnergy y := by
  intro y hy inj
  rw [← energy_toE, ← energy_toE]
  exact h.2 (toE y) ⟨norm_toE y hy, injective_toE y inj⟩

noncomputable def gramError (τ : ℕ → ℕ → ℝ) (x : Family) : ℝ :=
  ∑ i : Fin 16, ∑ j : Fin 16 with i < j, (inner ℝ (x i) (x j) - τ i j) ^ 2

theorem confined_of_error {τ : ℕ → ℕ → ℝ} {x : Family}
    (h : gramError τ x < 74 / 10 ^ 12) : Confined τ (ofE x) := by
  unfold Confined
  rw [← sumP_eq_fin]
  convert h using 1
  unfold gramError
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dot_toN, ← inner_toE, toE_ofE]

theorem near_of_relabel {p a b c : ℕ → ℕ → ℝ} {K : Consts} {τ : ℕ → ℕ → ℝ}
    (G : G7 p a b c K) (hK : CK K)
    (link : sumP (fun i j => (dot (p i) (p j) - τ i j) ^ 2) ≤ 1 / 2 ^ 70)
    {x : Family} (hx : Valid x) (h : ∃ σ : Equiv.Perm (Fin 16), gramError τ (x ∘ σ) < 74 / 10 ^ 12) :
    ∃ z : Fin 16 → Fin 3 → ℝ, Congruent (toE z) x ∧ NearP p (toN z) := by
  obtain ⟨σ,hs⟩ := h
  have hv : Valid (x ∘ σ) := ⟨fun i => hx.1 (σ i), hx.2.comp σ.injective⟩
  obtain ⟨U,hu,hN⟩ := aligned_near G hK link (ofE_sph hv) (confined_of_error hs)
  exact ⟨_, ⟨isometryOfMatrix U hu, σ, aligned_image U hu (x ∘ σ)⟩, hN⟩

theorem common_image {X Y Z : Family} (hX : Congruent Z X) (hY : Congruent Z Y) : Congruent Y X := by
  obtain ⟨U,σ,hu⟩ := hX
  obtain ⟨V,ρ,hv⟩ := hY
  refine ⟨U.trans V.symm, ρ.symm.trans σ, fun i => ?_⟩
  change Y i = V.symm (U (X (σ (ρ.symm i))))
  rw [← hu, hv, Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Every two minimizing configurations that can be put in this Gram ball
are congruent, including when their initial labelings are different. -/
theorem rigidity_of_error {p a b c : ℕ → ℕ → ℝ} {K : Consts} {τ : ℕ → ℕ → ℝ}
    (G : G7 p a b c K) (hK : CK K)
    (link : sumP (fun i j => (dot (p i) (p j) - τ i j) ^ 2) ≤ 1 / 2 ^ 70)
    {x y : Family} (hx : Minimum x) (hy : Valid y) (hle : energy y ≤ energy x)
    (hx' : ∃ σ : Equiv.Perm (Fin 16), gramError τ (x ∘ σ) < 74 / 10 ^ 12)
    (hy' : ∃ σ : Equiv.Perm (Fin 16), gramError τ (y ∘ σ) < 74 / 10 ^ 12) :
    Congruent y x := by
  obtain ⟨w,hw,hn⟩ := near_of_relabel G hK link hx.1 hx'
  obtain ⟨z,hz,hn'⟩ := near_of_relabel G hK link hy hy'
  have hm := minimum_congr hw hx
  have sw := (onSphere_iff_dot w).mpr hn.sph
  have sz := (onSphere_iff_dot z).mpr hn'.sph
  have crit := critical_global G hK sw (ofE_min hm) hn
  have le : En (toN z) ≤ En (toN w) := by
    rw [← energy_eq_En z sz, ← energy_eq_En w sw, ← energy_toE, ← energy_toE,
        congruent_energy hz, congruent_energy hw]
    exact hle
  have eq := unique G hK hn hn' crit le
  have zw : z = w := by
    funext i k
    have := eq i i.isLt k k.isLt
    rw [toN_apply, toN_apply] at this
    exact this
  rw [zw] at hz
  exact common_image hw hz

end Analytic
end N16
