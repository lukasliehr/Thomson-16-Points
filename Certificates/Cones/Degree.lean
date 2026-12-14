module
public import Certificates.Cones.All
public import N16.Graph.Star
public import N16.Separation.Degree7

/-! # The degrees still possible after the cone and seven-neighbour exclusions -/
set_option maxHeartbeats 0
@[expose] public section
namespace N16
open Graph

private theorem listed : ∀ P ∈ completeStars, starOk P = true ∧ 4 ≤ P.n ∧ P.n ≤ 8 := by
  have h : completeStars.all (fun p => starOk p && Nat.ble 4 p.n && Nat.ble p.n 8) = true := by
    decide +kernel
  intro P hp
  have e := List.all_eq_true.mp h P hp
  simp only [Bool.and_eq_true,Nat.ble_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem Minimum.degree_range {x : Family} (hx : Minimum x) (v : Fin 16) :
    3 ≤ degree x v ∧ degree x v ≤ 6 := by
  obtain ⟨P,hP,p,e,hf⟩ := hx.cone v
  obtain ⟨hst,hlo,hhi⟩ := listed P hP
  have hd := star_degree hst hf
  rw [e] at hd
  have h7 := hx.not_seven v
  omega

#print axioms Minimum.degree_range
end N16
