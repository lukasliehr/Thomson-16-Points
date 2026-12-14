module
public import N16.Crossing.Evaluation
public import Certificates.Estimates.Crossing.IdentitySSD
public import Certificates.Estimates.Crossing.IdentitySXX
public import Certificates.Estimates.Crossing.IdentityDXX
public import Certificates.Estimates.Crossing.IdentityXXY
public import Certificates.Estimates.Crossing.IdentityYYY

/-! # All five estimates for a marked quadrilateral -/
@[expose] public section
namespace N16.Estimates.Crossing
open N16.Triples N16.Crossing
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem checkedSSD : Checked .ssd := by
  intro u v t hh
  change compatible (true,true,true,.side,.side,.diagonal) u v t at hh
  simp only [compatible] at hh
  obtain ⟨hu,hv,ht,hd⟩ := hh
  change 0 ≤ balance (true,true,true,.side,.side,.diagonal) .ssd u v t
  rw [← form_eval]
  exact ready_nonneg BoxSSD.valid (fun h => BoxSSD.positive h hu hv ht hd)

theorem checkedSXX : Checked .sxx := by
  intro u v t hh
  change compatible (true,true,false,.side,.mixed,.mixed) u v t at hh
  simp only [compatible] at hh
  obtain ⟨hu,hv,ht,hd⟩ := hh
  change 0 ≤ balance (true,true,false,.side,.mixed,.mixed) .sxx u v t
  rw [← form_eval]
  exact ready_nonneg BoxSXX.valid (fun h => BoxSXX.positive h hu hv ht hd)

theorem checkedDXX : Checked .dxx := by
  intro u v t hh
  change compatible (true,true,false,.diagonal,.mixed,.mixed) u v t at hh
  simp only [compatible] at hh
  obtain ⟨hu,hv,ht,hd⟩ := hh
  change 0 ≤ balance (true,true,false,.diagonal,.mixed,.mixed) .dxx u v t
  rw [← form_eval]
  exact ready_nonneg BoxDXX.valid (fun h => BoxDXX.positive h hu hv ht hd)

theorem checkedXXY : Checked .xxy := by
  intro u v t hh
  change compatible (true,false,false,.mixed,.mixed,.outside) u v t at hh
  simp only [compatible] at hh
  obtain ⟨hu,hv,ht,hd⟩ := hh
  change 0 ≤ balance (true,false,false,.mixed,.mixed,.outside) .xxy u v t
  rw [← form_eval]
  exact ready_nonneg BoxXXY.valid (fun h => BoxXXY.positive h hu hv ht hd)

theorem checkedYYY : Checked .yyy := by
  intro u v t hh
  change compatible (false,false,false,.outside,.outside,.outside) u v t at hh
  simp only [compatible] at hh
  obtain ⟨hu,hv,ht,hd⟩ := hh
  change 0 ≤ balance (false,false,false,.outside,.outside,.outside) .yyy u v t
  rw [← form_eval]
  exact ready_nonneg BoxYYY.valid (fun h => BoxYYY.positive h hu hv ht hd)

theorem all_checked : ∀ c, Checked c
  | .ssd => checkedSSD
  | .sxx => checkedSXX
  | .dxx => checkedDXX
  | .xxy => checkedXXY
  | .yyy => checkedYYY

end N16.Estimates.Crossing
