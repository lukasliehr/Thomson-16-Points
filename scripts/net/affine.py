"""Check the exact constants and assemble the six inequalities."""
from counts import groups,labels,src,dest
import sys,json
sys.path.append(str(dest.parent.parent/'scripts/typed'))
import cuts

def signed(c):
    return '('+str(max(c,0))+','+str(max(-c,0))+')'

def generate(i):
    name=labels[i]
    file=src/(groups[i]+'.json')
    j=json.loads(file.read_text())
    t='true' if i>=3 else 'false'
    Z=sum(z*z for z in j['zonal'])
    gain,cf=cuts.data(groups[i])
    line=cuts.expr(groups[i])
    s=f'''module
public import N16.Triples.Conclude
public import N16.Triples.Radial.Estimates
public import Certificates.Estimates.{name}.Checked
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Estimates.{name}
open N16.Triples N16.Graph

theorem approved : s.Approved {t} :=
  ⟨checked,z_ok,by decide +kernel,valid0,valid1,by
    intro a b
    cases a <;> cases b <;> decide +kernel⟩

private theorem trace :
    Legendre.kernel s.Z 0 0 1 = {Z} := by
  rw [← Legendre.diag_value (show Legendre.ok s.Z 1 = true from z_ok) (by decide : 0 < 1)]
  have he : CAP.Wsos.sumN (fun k => Nat.sub (Legendre.digit s.Z 0 0 k) (Legendre.bias s.Z)) 12 =
      {Z} := by decide +kernel
  rw [he]
  norm_num

theorem cut {{x : Family}} (hx : Minimum x) (hq : ¬ Realizes x clique4)
    (m t f : ℝ) (hm : m = (degreeSum (contacts x):ℝ)/2)
    (ht : t = (orderedTriangles (contacts x):ℝ)/6)
    (hf : f = degreeFour (contacts x)) :
    {line} ≤ U₀ := by
  have he : s.gain - unit s.A*m - unit s.B*t - unit s.G*(f+10*m-240) - unit s.D ≤ U₀ := by
    rw [hm,ht,hf]
    exact Statistics.affine approved hx hq
  rw [Statistics.gain, trace,
'''
    s+=',\n'.join(f'    show s.{a} = {signed(n)} from by decide +kernel' for a,n in zip('CABGD',[j['constant']]+j['linear']))
    s+=''' ] at he
  norm_num [unit,num] at he ⊢
  linarith only [he]

#print axioms cut
end N16.Estimates.'''+name+'\n'
    (dest/name/'Affine.lean').write_text(s)
for i in range(6):generate(i)
s='module\n'+''.join(f'public import Certificates.Estimates.{name}.Affine\n'for name in labels[:6])+'''
/-! # All count inequalities under the four-clique exclusion -/
@[expose] public section
namespace N16
open N16.Graph N16.Estimates

theorem Minimum.affine_cuts {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4) :
    Triples.Cuts ((degreeSum (contacts x):ℝ)/2) ((orderedTriangles (contacts x):ℝ)/6)
      (degreeFour (contacts x)) :=
  ⟨'''+',\n   '.join(f'{name}.cut hx hq _ _ _ rfl rfl rfl'for name in labels[:6])+'''⟩

theorem Minimum.counts {x : Family} (hx : Minimum x) (hq : ¬ Realizes x clique4) :
    Aggregate (contacts x) := hx.aggregate_of_cuts hq (hx.affine_cuts hq)

/-- info: 'N16.Minimum.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minimum.counts
end N16
'''
(dest/'Counts.lean').write_text(s)
