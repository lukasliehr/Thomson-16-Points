"""Generate the crossing witness in directed pair coordinates."""
from forms import *
def gen():
    i=6
    folder=dest/labels[i]
    data=json.loads((src/'no-crossing.json').read_text())
    assert data['scale']==48
    modes={}
    for rootclass,label in [('A','SD'),('B','X')]:
        M=[]
        K=len(data['roots'][rootclass])-1
        for k,matrix in enumerate(data['roots'][rootclass]):
            for col in zip(*matrix):
                if not any(col):continue
                q=cheb(col[:K+1-k])
                table=[]
                for p in 'SDXY':
                    y=q
                    if k<=1 and p in label:y+=col[K+1-k+label.index(p)]*(ck.X if k==0 else 1)
                    table.append(coeffs(y))
                term=''.join(f'if t={n} then {table[n]} else 'for n in range(3))+table[3]
                M.append(f'⟨{k},fun t => {term}⟩')
        modes[rootclass]='['+',\n  '.join(M)+']'
    rad=[]
    for p,r in ['SA','DA','XA','XB','YB']:
        st=data['st'][p+r];d=data['approx'][p]
        h=series((cheb(d['h'])-d['ep'])/2**48)
        q=series(cheb(d['q'])/2**48)
        v='⟨'+','.join([h,q,hx(d['er']),coeffs(cheb(st)),hx(sum(map(abs,st)))])+'⟩'
        rad.append(f'noncomputable def r{p}{r} : Radial := {v}\n')
    s='''module
public import N16.Triples.Form
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Crossing
open N16.Triples

'''+''.join(rad)+f'''
noncomputable def modesA : Basis :=
  {modes['A']}

noncomputable def modesB : Basis :=
  {modes['B']}

noncomputable def z : Legendre.Blocks := {zblock.emit({i+1:m for i,m in enumerate(data['zonal'])})}
theorem z_ok : Legendre.ok z 2 = true := by decide +kernel

noncomputable def D : ℕ := {hx(unit(6))}
noncomputable def mu : ℕ := {hx(data['mu'])}
''' + ''.join(f'noncomputable def c{t} : Nat × Nat := {digits(v)}\n'for t,v in data['C'].items())+''.join(f'noncomputable def sh{t} : Series := {series(cheb([0]+a)/2**48)}\n' for t,a in data['h'].items())+'''
end N16.Estimates.Crossing
'''
    (folder/'Parameters.lean').write_text(s)
if __name__=='__main__':gen()
