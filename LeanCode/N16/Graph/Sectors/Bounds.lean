module
public import N16.Graph.Sectors.Multiplicity
public import N16.Triples.Cuts
public import Certificates.Cones.Degree
public import N16.Zonal.Geometry

/-! # The finite count table from six cuts and the no-clique bound -/

@[expose] public section

namespace N16
open Graph Graph.Sectors

theorem Minimum.aggregate_of_cuts {X : Family} (hx : Minimum X) (hq : ¬ Realizes X clique4)
    (hc : Triples.Cuts ((degreeSum (contacts X) : ℝ)/2) ((orderedTriangles (contacts X) : ℝ)/6)
      (degreeFour (contacts X))) : Aggregate (contacts X) := by
  have ht : SharpCap X := fun i j hn => (hx.cap i j hn).le
  have large (i : Fin 16) : 3 ≤ deg (contacts X) i := by
    rw [deg_eq]
    exact (hx.degree_range i).1
  have lower := contact_lower hx.1.1 ht hq large
  obtain ⟨upper,none⟩ := page_budget (simple_contacts X) (fun _ _ => common_limit hx.1.1 ht hq)
  obtain ⟨m,hm⟩ := even_degree (simple_contacts X)
  obtain ⟨t,he⟩ := six_triangles (simple_contacts X)
  apply Triples.counts_of_cuts m t hm he (by omega) (by omega) (by omega)
  rw [hm,he] at hc
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hc
  rwa [show (2 : ℝ)*m/2 = m by ring, show (6 : ℝ)*t/6 = t by ring] at hc

#print axioms Minimum.aggregate_of_cuts
end N16

