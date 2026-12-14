module
public import N16.Separation.Gap
public import N16.Zonal.Slab

/-! # Restrictions shared by the graph and energy arguments -/
@[expose] public section
namespace N16

theorem Minimum.gap {X : Family} (hx : Minimum X) : Zonal.Gap X :=
  Separation.noCommonGap hx.1.1 hx.1.2 hx.balanced hx.sublevel

theorem Minimum.capped {X : Family} (hx : Minimum X) : Graph.Capped X := by
  intro i j ij
  exact (hx.cap i j ij).le.trans (by norm_num)

namespace Zonal

theorem marked_of_slab {W k B : ℕ} (h : slab W k B = true) {x : Family}
    (inside : Cover.InBox W x) : Marked k x := by
  intro i j ij
  rcases lt_or_gt_of_ne ij with lt | gt
  · have h' := decoded_bounds h inside i j lt
    exact ⟨h'.2.1,h'.2.2.1⟩
  · have h' := decoded_bounds h inside j i gt
    rw [← h'.1,real_inner_comm]
    exact ⟨h'.2.1,h'.2.2.1⟩

end Zonal
end N16
