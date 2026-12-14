module
public import N16.Graph.Sectors.Angles

/-!
# The contact graph triangle bound

The lower bound uses the rotation of the contact edges around each
point. A pole chosen off the finitely many proper planes allows one
to compute parities and construct face potentials by linear algebra.
No connectedness, nondegeneracy of noncontacts, or planarity theorem
is needed.
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors

variable {X : Family} {k : V → P} {r : P} {u v x y : V}

theorem corner (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hg : Generic X r)
    (hk : ∀ i, det r (X i) (k i) ≠ 0)
    (e : contacts X u v = true) (f : contacts X x y = true) :
    flag (Coord.next (frame r (X u) (X v) (X x)) (frame r (X u) (X v) (X y))) =
      flag (frame r (X u) (X v) (X x)).strict +
      (if x = u then wedge (angular hu ht hg hk) (orient X r) u v y else 0) +
      (if x = v then wedge (angular hu ht hg hk) (orient X r) v u y else 0) := by
  have hn := generic_edge hu ht hg e
  have hne := (contacts_iff.mp e).1
  by_cases a : x = u
  · subst x
    rw [if_pos rfl,if_neg hne,geometric_wedge hu ht hg hk e f,frame_left hn]
    simp [Coord.next,NextPos,Coord.strict]
  by_cases b : x = v
  · subst x
    rw [if_pos rfl,if_neg hne.symm,geometric_wedge hu ht hg hk (contacts_rev e) f,
      frame_flip r (X u) (X v),frame_right hn]
    simp [Coord.next,NextPos,Coord.strict,Coord.flip]
  rw [if_neg a,if_neg b,add_zero,add_zero,off_base hu ht hg e a b rfl]

def contactRegions (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (hg : Generic X r) (hk : ∀ i, det r (X i) (k i) ≠ 0) : Regions (contacts X) Angle where
  ranks := angular hu ht hg hk
  side := orient X r
  opposite := opposite hu ht hg
  cross i d := flag (Intersect r (X i) (X (start d)) (X (stop d)))
  inside i j l := flag (frame r (X i) (X j) (X l)).strict
  law := by
    intro i j e d
    have f : contacts X (start d) (stop d) = true := d.val.property
    rw [arc_law hu ht hq hg e f, corner hu ht hg hk e f,
      corner hu ht hg hk e (contacts_rev f)]
    unfold endpoint
    ac_rfl

theorem simple_contacts (X : Family) : Simple (contacts X) := by
  refine ⟨fun i => by simp [contacts], fun i j => Bool.eq_iff_iff.mpr ⟨contacts_rev,contacts_rev⟩⟩

/-- With m contact edges there are at least 2m − 56 triangles. -/
theorem contact_lower (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (large : ∀ i, 3 ≤ deg (contacts X) i) :
    6 * degreeSum (contacts X) ≤ orderedTriangles (contacts X) + 336 := by
  obtain ⟨r,hg⟩ := pole X
  have aux (i : V) : ∃ w : P, det r (X i) w ≠ 0 := by
    have nonempty : (adjacent (contacts X) i).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (large i))
    obtain ⟨j,hj⟩ := nonempty
    exact ⟨X j,generic_edge hu ht hg (Finset.mem_filter.mp hj).2⟩
  choose z hz using aux
  exact regions_lower (simple_contacts X) (contactRegions hu ht hq hg hz) large

#print axioms contact_lower
end N16.Graph.Sectors

