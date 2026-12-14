"""Generate the small radial-force witness at the upper competitor."""
from competitor import *
from fractions import Fraction as Q
X=[stereo(p)for p in reference()]
D=prod(p[3]for p in X)
q=[D//p[3] for p in X]
pts=[[p[k]*qj-D for k in range(3)] for p,qj in zip(X,q)]
V=1<<200
F=[[sum((a-b)**2 for a,b in zip(x,y))for y in pts]for x in pts]
r=[[isqrt((d<<760)//(D*D))for d in row]for row in F]
w=[[((V<<1140)//(d+1)**3 if d else 0)for d in row]for row in r]
A=[[sum(v*y[k]for v,y in zip(row,pts))for k in range(3)]for row in w]
lam=[round(Q(sum(y*z for y,z in zip(x,a)),D*D))for x,a in zip(pts,A)]
res=max(abs(y-l*z)for l,a,x in zip(lam,A,pts)for y,z in zip(a,x))
E=sum((1<<760)//(r[i][j]+1)for j in range(16)for i in range(j))
assert res<=8*D and all(v>=0 for v in lam)
assert Q(E,1<<380)-Q(numerator-1,denominator)>Q(1,10**104)
print('absolute coordinate residual <',float(Q(8,V)),'energy excess',float(Q(E,1<<380)-Q(numerator-1,denominator)))
(ROOT/'Certificates/Precision/Data.lean').write_text(f'''module
public import Certificates.Upper.Check
public import N16.Precision.Kernel
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Precision
noncomputable def data : Data :=
  ⟨Upper.pts,Upper.rs,{hexn(D)},
    [{', '.join(map(hexn,q))}],
    [{', '.join(map(hexn,lam))}]⟩

theorem checked : data.check = true := by decide +kernel
theorem total : data.total = {E} := by decide +kernel
end N16.Precision
''')
