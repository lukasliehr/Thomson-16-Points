module
public import N16.Graph.Sectors.Segment
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# An auxiliary pole and affine coordinates in its triangular sectors
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors
open scoped RealInnerProductSpace

abbrev P := EuclideanSpace ℝ (Fin 3)

def det (x u v : P) : ℝ :=
  (u 1 * v 2 - u 2 * v 1) * x 0 + (u 2 * v 0 - u 0 * v 2) * x 1 +
  (u 0 * v 1 - u 1 * v 0) * x 2

@[simp] theorem det11 (x y : P) : det x x y = 0 := by unfold det; ring
@[simp] theorem det13 (x y : P) : det x y x = 0 := by unfold det; ring
@[simp] theorem det23 (x y : P) : det x y y = 0 := by unfold det; ring

theorem det_swap (x y z : P) : det x y z = -det x z y := by unfold det; ring
theorem det_rotate (x y z : P) : det x y z = det z x y := by unfold det; ring

theorem det_mix (x y u v : P) (p q : ℝ) :
    det (p • x + q • y) u v = p * det x u v + q * det y u v := by
  simp [det]; ring

theorem det_mix2 (x y u v : P) (p q : ℝ) :
    det u (p • x + q • y) v = p * det u x v + q * det u y v := by
  simp [det]; ring

theorem det_mix3 (x y u v : P) (p q : ℝ) :
    det u v (p • x + q • y) = p * det u v x + q * det u v y := by
  simp [det]; ring

def form (u v : P) : Module.Dual ℝ P where
  toFun x := det x u v
  map_add' x y := by simpa using det_mix x y u v 1 1
  map_smul' c x := by simpa using det_mix x x u v c 0

def Generic (X : Family) (r : P) : Prop :=
  ∀ i j, (∃ w, det w (X i) (X j) ≠ 0) → det r (X i) (X j) ≠ 0

theorem pole (X : Family) : ∃ r : P, Generic X r := by
  let I := {ij : V × V // ∃ w, det w (X ij.1) (X ij.2) ≠ 0}
  obtain ⟨r,h⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun ij : I => form (X ij.val.1) (X ij.val.2)) (fun ij => ij.property)
  exact ⟨r,fun i j hne => h ⟨(i,j),hne⟩⟩

def normal (x y : P) : P :=
  WithLp.toLp 2 ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

theorem det_normal (x y : P) :
    det (normal x y) x y = ⟪x,x⟫ * ⟪y,y⟫ - ⟪x,y⟫ ^ 2 := by
  have coord (a b : P) : ⟪a,b⟫ = a 0*b 0 + a 1*b 1 + a 2*b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  simp only [coord]
  simp [det,normal]
  ring

variable {X : Family} {r : P}

theorem generic_edge (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    {i j : V} (he : contacts X i j = true) : det r (X i) (X j) ≠ 0 := by
  obtain ⟨hne,hlo⟩ := contacts_iff.mp he
  refine hg i j ⟨normal (X i) (X j),?_⟩
  rw [det_normal,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hu]
  nlinarith [ht _ _ hne]

theorem no_pole (hg : Generic X r) {i j : V} {a b : ℝ}
    (hne : ∃ v, det r (X i) v ≠ 0) (ha : 0 < a) (h : X j = a • r + b • X i) : False := by
  obtain ⟨v,hv⟩ := hne
  have w : det v (X i) r ≠ 0 := by
    rw [det_rotate,det_swap]
    exact neg_ne_zero.mpr hv
  have hb : det v (X i) (X j) ≠ 0 := by
    rw [h,det_mix3,det23,mul_zero,add_zero]
    exact mul_ne_zero ha.ne' w
  have hh := hg i j ⟨v,hb⟩
  rw [h,det_mix3,det13,det23] at hh
  simp at hh

def frame (r u v x : P) : Coord :=
  ⟨det x u v / det r u v, det r x v / det r u v, det r u x / det r u v⟩

variable {u v x y : P}

theorem frame_left (h : det r u v ≠ 0) : frame r u v u = ⟨0,1,0⟩ := by
  simp [frame,h]

theorem frame_right (h : det r u v ≠ 0) : frame r u v v = ⟨0,0,1⟩ := by
  simp [frame,h]

theorem frame_flip (r u v x : P) : frame r v u x = (frame r u v x).flip := by
  simp only [frame, Coord.flip,det_swap x v u,det_swap r v u,det_swap r x u,det_swap r v x,
    neg_div_neg_eq]

theorem frame_mix (r u v x y : P) (p q : ℝ) :
    frame r u v (p • x + q • y) =
      ⟨p*(frame r u v x).a + q*(frame r u v y).a,
       p*(frame r u v x).b + q*(frame r u v y).b,
       p*(frame r u v x).c + q*(frame r u v y).c⟩ := by
  simp only [frame,det_mix,det_mix2,det_mix3,add_div,mul_div_assoc]

theorem frame_pole (h : det r u v ≠ 0) : frame r u v r = ⟨1,0,0⟩ := by
  simp [frame,h]

set_option maxHeartbeats 1000000 in
theorem reconstruct (h : det r u v ≠ 0) (x : P) :
    (frame r u v x).a • r + (frame r u v x).b • u + (frame r u v x).c • v = x := by
  ext i
  simp [frame]
  field_simp
  fin_cases i <;> simp [det] <;> ring

theorem frame_det (h : det r u v ≠ 0) (hxy : det r x y ≠ 0) :
    (frame r u v x).b * (frame r u v y).c - (frame r u v x).c * (frame r u v y).b ≠ 0 := by
  have e : det r x y = det r u v *
      ((frame r u v x).b * (frame r u v y).c - (frame r u v x).c * (frame r u v y).b) := by
    conv => lhs; rw [← reconstruct h x, ← reconstruct h y]
    generalize frame r u v x = f
    generalize frame r u v y = g
    simp [det]
    ring
  exact right_ne_zero_of_mul (e ▸ hxy)

end N16.Graph.Sectors
