module
public import N16.Triples.Conclude
public import N16.Triples.Radial.Estimates
public import Certificates.Estimates.Edges.Checked
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Estimates.Edges
open N16.Triples N16.Graph

theorem approved : s.Approved false :=
  ⟨checked,z_ok,by decide +kernel,valid0,valid1,by
    intro a b
    cases a <;> cases b <;> decide +kernel⟩

private theorem trace :
    Legendre.kernel s.Z 0 0 1 = 16365402852581249720658 := by
  rw [← Legendre.diag_value (show Legendre.ok s.Z 1 = true from z_ok) (by decide : 0 < 1)]
  have he : CAP.Wsos.sumN (fun k => Nat.sub (Legendre.digit s.Z 0 0 k) (Legendre.bias s.Z)) 12 =
      16365402852581249720658 := by decide +kernel
  rw [he]
  norm_num

theorem cut {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4)
    (m t f : ℝ) (hm : m = (degreeSum (contacts x):ℝ)/2)
    (ht : t = (orderedTriangles (contacts x):ℝ)/6)
    (hf : f = degreeFour (contacts x)) :
    (230046569405855655523633295191 / 2475880078570760549798248448) - (1030416060017 / 70368744177664)*m - (0 / 1)*t - (0 / 1)*(f+10*m-240) - (-36064562100595 / 70368744177664) ≤ U₀ := by
  have he : s.gain - unit s.A*m - unit s.B*t - unit s.G*(f+10*m-240) - unit s.D ≤ U₀ := by
    rw [hm,ht,hf]
    exact Statistics.affine approved hx hq
  rw [Statistics.gain, trace,
    show s.C = (46702264169149,0) from by decide +kernel,
    show s.A = (4121664240068,0) from by decide +kernel,
    show s.B = (0,0) from by decide +kernel,
    show s.G = (0,0) from by decide +kernel,
    show s.D = (0,144258248402380) from by decide +kernel ] at he
  norm_num [unit,num] at he ⊢
  linarith only [he]

#print axioms cut
end N16.Estimates.Edges
