"""Express the energy polynomials as rational combinations of verified modes."""
from counts import *
from emit import unit, hx
import zblock
def digits(x):
    return '('+hx(max(int(x),0))+','+hx(max(-int(x),0))+')'
def listing(it):
    return '['+', '.join(it)+']'
def coeffs(p):
    z=p.to_dict()
    assert all(not(j or k)and y.denominator==1 for (i,j,k),y in z.items())
    return listing(digits(z.get((i,0,0),0))for i in range(max((i for i,j,k in z),default=-1)+1))
def cheb(c):
    return sum((v*r for v,r in zip(c,ck.cheb(ck.X,len(c)))),ck.X*0)
def series(p):
    den=math.lcm(*(int(y.denominator)for y in p.to_dict().values()))
    return f'⟨{coeffs(p*den)},{hx(den-1)}⟩'
def columns(matrix):
    return [coeffs(cheb(v))for v in zip(*matrix)if any(v)]
def multipliers(data,key):
    return '(fun t => if t=0 then '+listing(columns(data['factors'].get('0'+key,[])))+' else '+listing(columns(data['factors'].get('1'+key,[])))+')'
def radial(data,j):
    if 'approx'not in data:
        lo,hi=ck.box((0,1)if j else(0,2))
        pol=ck.f((lo+hi)/2+(hi-lo)*ck.X/2)
        return '⟨'+series(pol)+',⟨[],0⟩,0,[],0⟩'
    r=data['approx'][j]
    st=data['st'][j]
    H=(cheb(r['h'])-r['ep'])/2**48
    G=cheb(r['q'])/2**48
    return '⟨'+','.join([series(H),series(G),hx(r['er']),coeffs(cheb(st)),hx(sum(map(abs,st)))])+'⟩'
def generate(i):
    dir=dest/labels[i]
    ns='N16.Estimates.'+labels[i]
    data=json.loads((src/(groups[i]+'.json')).read_text())
    assert data['scale']==48
    z=zblock.emit({i+1:[[v]] for i,v in enumerate(data['zonal'])})
    modes=[]
    for k,(A,n) in enumerate(zip(data['roots'],data['noncontact'])):
        for col in zip(*A):
            if not any(col):continue
            u,v=coeffs(cheb(col[:n])),coeffs(cheb(col[n:]))
            modes.append(f'⟨{k},fun t => if t=0 then {u} else {v}⟩')
    s='''module
public import N16.Triples.Form
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace '''+ns+'''
open N16.Triples

noncomputable def modes : Basis :=
  ['''+',\n   '.join(modes)+''']

noncomputable def z : Legendre.Blocks := '''+z+'''

noncomputable def r0 : Radial := '''+radial(data,0)+'''
noncomputable def r1 : Radial := '''+radial(data,1)+'''

noncomputable def s : Statistics :=
  ⟨modes,z,(fun t => if t=0 then r0 else r1),
    '''+',\n    '.join(multipliers(data,k)if 'factors' in data else '(fun _ => [])'for k in ['min','max','common'])+',\n    '+', '.join(digits(y)for y in [data['constant']]+data['linear'])+'''⟩

noncomputable def D : ℕ := '''+hx(unit(i))+'''
theorem z_ok : Legendre.ok z 1 = true := by decide +kernel

end '''+ns+'\n'
    (dir/'Parameters.lean').write_text(s)
    for j in range(4):
        t='true' if i>=3 else 'false'
        text=f'''module
public import Certificates.Estimates.{labels[i]}.Regions
public import Certificates.Estimates.{labels[i]}.Parameters
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace {ns}.Box{j}
open N16.Triples

theorem valid : ready W D (s.residual {t} {j}) = true := by decide +kernel
end {ns}.Box{j}
'''
        (dir/f'Identity{j}.lean').write_text(text)
if __name__=='__main__':
    for i in range(6):generate(i)
