module
public import N16.Separation.Star
public import N16.Separation.Star3Signs
public import N16.Separation.Star3Bridge
public import Certificates.Separation.Degree3.Link011
public import Certificates.Separation.Degree3.Link012
public import Certificates.Separation.Degree3.Link022
public import Certificates.Separation.Degree3.Link111
public import Certificates.Separation.Degree3.Link112
public import Certificates.Separation.Degree3.Link122
public import Certificates.Separation.Degree3.Link222

/-!
# No vertex of degree three in a minimizing configuration

Each residual polynomial is checked on its whole box subject to the
Gram determinant constraint. A single partition covers every link graph.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16
namespace Separation.Star3
open N11.Circ

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 3 cert X) := by
  unfold xs
  simp only [List.forall_mem_cons]
  exact ⟨ty T011.slack_ok T011.det_ok rfl T011.root_ok,
    ty T012.slack_ok T012.det_ok rfl T012.root_ok,
    ty T022.slack_ok T022.det_ok rfl T022.root_ok,
    ty T111.slack_ok T111.det_ok rfl T111.root_ok,
    ty T112.slack_ok T112.det_ok rfl T112.root_ok,
    ty T122.slack_ok T122.det_ok rfl T122.root_ok,
    ty T222.slack_ok T222.det_ok rfl T222.root_ok, by simp⟩

theorem holds : CertHolds2 params 3 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall

end Separation.Star3
open Separation.Star3 N11.Circ

theorem Minimum.not_three {x : Family} (hx : Minimum x) (v : Fin 16) :
    Graph.degree x v ≠ 3 := by
  intro eq
  have hS : InSource2 params.q cert dom (Separation.starClass x v) x :=
    Separation.star_source hx v rfl rfl (by rw [eq]; rfl) (by rw [eq]; rfl)
      rfl rfl rfl rfl rfl rfl rfl
  exact (recover_energy holds dom_ok signs_ok (boundOk3_imp holds bound_ok) target_ok hS
    blocks_ok).not_ge hx.sublevel

/-- info: 'N16.Minimum.not_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.not_three

end N16
