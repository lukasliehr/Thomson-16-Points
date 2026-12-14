"""Rebase the crossing features from the dot product to the box coordinate."""
from forms import *
folder=dest/'Crossing'
data=json.loads((src/'no-crossing.json').read_text())
modes={}
for rc,label in [('A','SD'),('B','X')]:
    M=[]
    K=len(data['roots'][rc])-1
    assert K==10
    for k,matrix in enumerate(data['roots'][rc]):
        for col in zip(*matrix):
            if not any(col):continue
            table=[]
            for p in 'SDXY':
                lo,hi=crossing.BOX[p]
                t=(lo+hi)/2+(hi-lo)*ck.X/2
                y=sum((v*r for v,r in zip(col[:K+1-k],ck.cheb(t,K-k))),ck.X*0)
                if k<=1 and p in label:y+=col[K+1-k+label.index(p)]*(ck.X if k==0 else 1)
                table.append(coeffs(y*(2000**(10-k))))
            term=''.join(f'if t={n} then {table[n]} else 'for n in range(3))+table[3]
            M.append(f'⟨{k},fun t => {term}⟩')
    modes[rc]='['+',\n  '.join(M)+']'
(folder/'Features.lean').write_text(f'''module
public import Certificates.Estimates.Crossing.Parameters
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Crossing
open N16.Triples

noncomputable def bundleA : Basis :=
  {modes['A']}

noncomputable def bundleB : Basis :=
  {modes['B']}

end N16.Estimates.Crossing
''')
