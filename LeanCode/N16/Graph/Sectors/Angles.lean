module
public import N16.Graph.Sectors.Arc
public import Mathlib.Data.Prod.Lex

/-!
# Ordering the rays from each vertex

Use the half-plane of the pole direction first, and a slope within
that half-plane. Any reference neighbor supplies a linear coordinate
that equals one at the pole and zero at the vertex.
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors

abbrev Angle := ℕ ×ₗ ℝ

def slope (r u z x : P) := -(det x u z / det r u z) / det r u x

def angle (r u z x : P) : Angle :=
  toLex (if 0 < det r u x then 0 else 1, slope r u z x)

variable {r u v z x : P}

theorem slope_diff (hv : det r u v ≠ 0) (hz : det r u z ≠ 0) (hx : det r u x ≠ 0) :
    (frame r u v x).a = (slope r u z v - slope r u z x) * det r u x := by
  have eq : det x u z = (frame r u v x).a * det r u z + (frame r u v x).c * det v u z := by
    conv => lhs; rw [← reconstruct hv x]
    generalize frame r u v x = w
    simp [det]
    ring
  unfold slope
  rw [eq]
  change _ = (_ - -((_ + det r u x / det r u v * _) / _) / _) * _
  field_simp
  ring

theorem angle_interior (hv : det r u v ≠ 0) (hz : det r u z ≠ 0) (hx : det r u x ≠ 0) :
    (if 0 < det r u v then angle r u z x < angle r u z v else angle r u z v < angle r u z x) ↔
      0 < (frame r u v x).a ∧ 0 < (frame r u v x).c := by
  rw [slope_diff hv hz hx]
  change _ ↔ 0 < _ ∧ 0 < det r u x / det r u v
  rcases hv.lt_or_gt with hv'|hv' <;> rcases hx.lt_or_gt with hx'|hx' <;>
    simp [angle,Prod.Lex.toLex_lt_toLex,div_pos_iff,mul_pos_iff,
      hv',hv'.not_gt,hx',hx'.not_gt,sub_pos,sub_neg]

theorem angle_tie (hv : det r u v ≠ 0) (hz : det r u z ≠ 0) (hx : det r u x ≠ 0)
    (eq : angle r u z x = angle r u z v) :
    (frame r u v x).a = 0 ∧ 0 < (frame r u v x).c := by
  have ee : (if 0 < det r u x then 0 else 1,slope r u z x) =
      ((if 0 < det r u v then 0 else 1 : ℕ),slope r u z v) := congrArg ofLex eq
  have h := Prod.mk.inj ee
  rw [slope_diff hv hz hx,h.2,sub_self,zero_mul]
  refine ⟨rfl,?_⟩
  change 0 < det r u x / det r u v
  rcases hv.lt_or_gt with hv'|hv' <;> rcases hx.lt_or_gt with hx'|hx' <;>
    simp [hv',hv'.not_gt,hx',hx'.not_gt,div_pos_iff] at h ⊢

variable {X : Family} {k : V → P}

theorem angle_unique (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    {i j l : V} (hj : contacts X i j = true) (hl : contacts X i l = true)
    (hz : det r (X i) z ≠ 0) (eq : angle r (X i) z (X l) = angle r (X i) z (X j)) :
    l = j := by
  have hv := generic_edge hu ht hg hj
  obtain ⟨h₁,h₂⟩ := angle_tie hv hz (generic_edge hu ht hg hl) eq
  have e := reconstruct hv (X l)
  rw [h₁,zero_smul,zero_add] at e
  generalize (frame r (X i) (X j) (X l)).b = b at e
  generalize (frame r (X i) (X j) (X l)).c = c at e h₂
  rcases le_total 0 b with hb|hb
  · have eq' : (1:ℝ) • X l = b • X i + c • X j := by rw [one_smul,e]
    exact (in_arc hu ht hj hb h₂.le zero_lt_one eq').resolve_left (contacts_iff.mp hl).1.symm
  · have eq' : c • X j = (-b) • X i + (1:ℝ) • X l := by
      rw [one_smul,neg_smul,← e,neg_add_cancel_left]
    exact ((in_arc hu ht hl (neg_nonneg.mpr hb) zero_le_one h₂ eq').resolve_left
      (contacts_iff.mp hj).1.symm).symm

def angular (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    (hk : ∀ i, det r (X i) (k i) ≠ 0) : Ranking (contacts X) Angle where
  key i j := angle r (X i) (k i) (X j)
  inj i := by
    intro l hl j hj eq
    exact angle_unique hu ht hg (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2 (hk i) eq

def orient (X : Family) (r : P) (i j : V) := decide (0 < det r (X i) (X j))

theorem opposite (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    (i j : V) (hj : contacts X i j = true) : orient X r i j ≠ orient X r j i := by
  have hn := generic_edge hu ht hg hj
  unfold orient
  rw [det_swap r (X j) (X i)]
  rcases hn.lt_or_gt with h|h <;> simp [h,h.not_gt]

theorem geometric_wedge (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    (hk : ∀ i, det r (X i) (k i) ≠ 0) {i j l : V}
    (hj : contacts X i j = true) (hl : contacts X i l = true) :
    wedge (angular hu ht hg hk) (orient X r) i j l =
      flag (0 < (frame r (X i) (X j) (X l)).a ∧ 0 < (frame r (X i) (X j) (X l)).c) := by
  rw [← angle_interior (generic_edge hu ht hg hj) (hk i) (generic_edge hu ht hg hl)]
  unfold wedge lowerArc orient flag
  by_cases h : 0 < det r (X i) (X j) <;> simp [h,angular] <;> congr 1

#print axioms geometric_wedge
end N16.Graph.Sectors
