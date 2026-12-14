module
public import N16.Triples.Conclude
public import N16.Triples.Radial.Estimates
public import Certificates.Estimates.First.Checked
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Estimates.First
open N16.Triples N16.Graph

theorem approved : s.Approved true :=
  ⟨checked,z_ok,by decide +kernel,valid0,valid1,by
    intro a b
    cases a <;> cases b <;> decide +kernel⟩

private theorem trace :
    Legendre.kernel s.Z 0 0 1 = 5548775534703580033924745 := by
  rw [← Legendre.diag_value (show Legendre.ok s.Z 1 = true from z_ok) (by decide : 0 < 1)]
  have he : CAP.Wsos.sumN (fun k => Nat.sub (Legendre.digit s.Z 0 0 k) (Legendre.bias s.Z)) 12 =
      5548775534703580033924745 := by decide +kernel
  rw [he]
  norm_num

theorem cut {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4)
    (m t f : ℝ) (hm : m = (degreeSum (contacts x):ℝ)/2)
    (ht : t = (orderedTriangles (contacts x):ℝ)/6)
    (hf : f = degreeFour (contacts x)) :
    (460079153322189977848252907895 / 4951760157141521099596496896) - (9160944563375 / 140737488355328)*m - (-6151583890055 / 281474976710656)*t - (-124015863719 / 70368744177664)*(f+10*m-240) - (-493069110460693 / 281474976710656) ≤ U₀ := by
  have he : s.gain - unit s.A*m - unit s.B*t - unit s.G*(f+10*m-240) - unit s.D ≤ U₀ := by
    rw [hm,ht,hf]
    exact Statistics.affine approved hx hq
  rw [Statistics.gain, trace,
    show s.C = (46701406129984,0) from by decide +kernel,
    show s.A = (18321889126750,0) from by decide +kernel,
    show s.B = (0,6151583890055) from by decide +kernel,
    show s.G = (0,496063454876) from by decide +kernel,
    show s.D = (0,493069110460693) from by decide +kernel ] at he
  norm_num [unit,num] at he ⊢
  linarith only [he]

#print axioms cut
end N16.Estimates.First
