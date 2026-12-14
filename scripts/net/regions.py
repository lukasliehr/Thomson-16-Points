"""Generate the spherical domain implication for the exact net inputs."""
from counts import types,labels,dest
for i,label in enumerate(labels):
    out=[]
    proofs=[]
    for t in types(i):
        p=f'Box{t}'
        out.extend(f'public import Certificates.Estimates.{label}.{p}{end}\n'for end in ['Constraint','Residual'])
        if i<6:zones=['far']*(3-t)+[('tight' if i>=3 else 'edge')]*t
        else:zones=['edge'if a in 'SD'else 'free'for a in t]
        a,b,c=zones
        proofs.append(f'''
namespace {p}

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .{a} .{b} .{c}) = true := by decide +kernel

theorem positive {{e : Separation.Expr}} (h : W.matchesExpr e = true)
    {{x y z : ℝ}} (hx : Zone.{a}.Contains x) (hy : Zone.{b}.Contains y)
    (hz : Zone.{c}.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.{a}.norm x) (Zone.{b}.norm y) (Zone.{c}.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end {p}
''')
    s='module\npublic import N16.Triples.Region\n'+''.join(out)+f'''
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.{label}
open N16.Triples
'''+''.join(proofs)+f'end N16.Estimates.{label}\n'
    (dest/label/'Regions.lean').write_text(s)
