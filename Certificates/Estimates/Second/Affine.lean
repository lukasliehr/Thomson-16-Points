module
public import N16.Triples.Conclude
public import N16.Triples.Radial.Estimates
public import Certificates.Estimates.Second.Checked
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Estimates.Second
open N16.Triples N16.Graph

theorem approved : s.Approved true :=
  ⟨checked,z_ok,by decide +kernel,valid0,valid1,by
    intro a b
    cases a <;> cases b <;> decide +kernel⟩

private theorem trace :
    Legendre.kernel s.Z 0 0 1 = 6184683388829462983028655 := by
  rw [← Legendre.diag_value (show Legendre.ok s.Z 1 = true from z_ok) (by decide : 0 < 1)]
  have he : CAP.Wsos.sumN (fun k => Nat.sub (Legendre.digit s.Z 0 0 k) (Legendre.bias s.Z)) 12 =
      6184683388829462983028655 := by decide +kernel
  rw [he]
  norm_num

theorem cut {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4)
    (m t f : ℝ) (hm : m = (degreeSum (contacts x):ℝ)/2)
    (ht : t = (orderedTriangles (contacts x):ℝ)/6)
    (hf : f = degreeFour (contacts x)) :
    (460083114662565412191215079505 / 4951760157141521099596496896) - (4174598506697 / 35184372088832)*m - (-6953109997461 / 281474976710656)*t - (-2151119332239 / 281474976710656)*(f+10*m-240) - (-806978588318577 / 281474976710656) ≤ U₀ := by
  have he : s.gain - unit s.A*m - unit s.B*t - unit s.G*(f+10*m-240) - unit s.D ≤ U₀ := by
    rw [hm,ht,hf]
    exact Statistics.affine approved hx hq
  rw [Statistics.gain, trace,
    show s.C = (46701872778746,0) from by decide +kernel,
    show s.A = (33396788053576,0) from by decide +kernel,
    show s.B = (0,6953109997461) from by decide +kernel,
    show s.G = (0,2151119332239) from by decide +kernel,
    show s.D = (0,806978588318577) from by decide +kernel ] at he
  norm_num [unit,num] at he ⊢
  linarith only [he]

#print axioms cut
end N16.Estimates.Second
