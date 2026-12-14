module
public import N16.Symmetry.Row

/-!
# The full symmetry group

An isometry preserving the tuple must take label 5 into the twelve-point
orbit. After a cyclic signed permutation realises that image, distances
from label 5 identify the four tetrahedron vertices. Their linear span
is all of three-space.
-/
@[expose] public section
noncomputable section
namespace N16.Symmetry
open Analytic Finset
set_option maxHeartbeats 1500000

variable {a b c : ℝ}

theorem anchor_partner {i : I} (hi : anchor i) :
    ∃ j, inner ℝ (tetra a b c i) (tetra a b c j) = -(1/3) := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
  let d := Real.sqrt (1/3)
  change d^2 = 1/3 at sq
  rcases hi with rfl|rfl|rfl|rfl
  · use 3
    rw [tetra,inner_toE,Fin.sum_univ_three]
    change d*d+d*(-d)+d*(-d) = _
    nlinarith
  · use 2
    rw [tetra,inner_toE,Fin.sum_univ_three]
    change d*d+(-d)*d+(-d)*d = _
    nlinarith
  · use 2
    rw [tetra,inner_toE,Fin.sum_univ_three]
    change (-d)*d+(-d)*d+d*d = _
    nlinarith
  · use 2
    rw [tetra,inner_toE,Fin.sum_univ_three]
    change (-d)*d+d*d+(-d)*d = _
    nlinarith

theorem anchors_determine (a b c : ℝ) (x y : Point)
    (h : ∀ i, anchor i → inner ℝ (tetra a b c i) x = inner ℝ (tetra a b c i) y) :
    x = y := by
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e14 := h 14 (by decide)
  let d := Real.sqrt (1/3)
  have hd : d ≠ 0 := by unfold d; positivity
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] at e2 e3 e4 e14
  change d * x 0 + d * x 1 + d * x 2 = d * y 0 + d * y 1 + d * y 2 at e2
  change d * x 0 + -d * x 1 + -d * x 2 = d * y 0 + -d * y 1 + -d * y 2 at e3
  change -d * x 0 + -d * x 1 + d * x 2 = -d * y 0 + -d * y 1 + d * y 2 at e4
  change -d * x 0 + d * x 1 + -d * x 2 = -d * y 0 + d * y 1 + -d * y 2 at e14
  apply PiLp.ext
  intro k
  apply mul_left_cancel₀ hd
  fin_cases k
  · change d*x 0 = d*y 0
    linarith only [e2,e3]
  · change d*x 1 = d*y 1
    linarith only [e2,e14]
  · change d*x 2 = d*y 2
    linarith only [e2,e4]

theorem group (h : Precision.Precise (tetra a b c)) : HasGroup (tetra a b c) := by
  let X := tetra a b c
  intro U
  constructor
  · rintro ⟨σ,he⟩
    have no : ¬anchor (σ 5) := by
      intro hi
      obtain ⟨j,hj⟩ := anchor_partner (a := a) (b := b) (c := c) hi
      obtain ⟨l,rfl⟩ := σ.surjective j
      rw [←he,←he,U.inner_map_map] at hj
      exact no_partner h l hj
    obtain ⟨s,k,hs⟩ := transit _ no
    have e5 : U (X 5) = act s k (X 5) := by
      rw [image,hs]
      exact he 5
    have each (i : I) (hi : anchor i) : U (X i) = act s k (X i) := by
      obtain ⟨j,hj⟩ := σ.surjective (label s k i)
      have e : U (X j) = act s k (X i) := by
        rw [image,←hj]
        exact he j
      have eq : i = j := by
        apply separates h hi
        change inner ℝ (X 5) (X i) = inner ℝ (X 5) (X j)
        rw [←U.inner_map_map (X 5) (X j),e5,e,act_inner]
      exact eq.symm ▸ e
    refine ⟨s,k,fun x i => ?_⟩
    have all : U.symm (act s k x) = x := by
      apply anchors_determine a b c
      intro j hj
      rw [←U.inner_map_map (X j) (U.symm _),U.apply_symm_apply,each j hj,act_inner]
    have eq := congrArg U all.symm
    rw [U.apply_symm_apply] at eq
    exact congrArg (fun z : Point => z i) eq
  · rintro ⟨s,k,he⟩
    refine ⟨perm s k,fun i => ?_⟩
    have hact : U (X i) = act s k (X i) := PiLp.ext fun r => he _ r
    exact hact.trans (image a b c s k i)

end N16.Symmetry
