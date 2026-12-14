"""Generate small exact Legendre expansions through order 16."""
from pathlib import Path
from fractions import Fraction as Q
import math
BASE=Path(__file__).resolve().parents[2]
SCALE=2**30
def signed(x):
    assert Q(x).denominator==1
    return f'({max(0,int(x))}, {max(0,-int(x))})'
def digits(p):
    return '['+', '.join(map(signed,p))+']'
def generate():
    P=[[Q(1)],[Q(0),Q(1)]]
    for k in range(1,16):
        P.append([Q((2*k+1)*u-k*v,k+1)for u,v in zip([0]+P[k],P[k-1]+[0,0])])
    rows=[];polys=[]
    for n,p in enumerate(P):
        polys.append(f'  | {n} => {digits([x*SCALE for x in p])}')
        D=p
        terms=[]
        for m in range(n+1):
            den=math.lcm(*(x.denominator for x in D))
            g=math.gcd(*(int(v*den)for v in D))
            f=Q(g,den); G=[v/f for v in D]
            gamma=Q((1+int(m>0))*math.factorial(n-m),math.factorial(n+m))
            w=SCALE*gamma*f*f
            assert w.denominator==1 and w>0
            terms.append(f'⟨{w}, {digits(G)}, {m}⟩')
            D=[i*v for i,v in enumerate(D)if i]
        rows.append(f'  | {n} => ['+',\n     '.join(terms)+']')
    prefix='''module

public import N16.Separation.Encoding

/-!
# Exact spherical harmonic expansions

The ordinary coefficients and the weights of the circular features
both use a common denominator of 2^30. The generation script is
`scripts/separation/legendre.py`. Each identity is checked in Lean.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

@[expose] public section

namespace N16.Legendre
open N16.Separation

def denom : Nat := 1073741824

def basis : Nat → List (Nat × Nat)
'''
    prefix+='\n'.join(polys)+'\n  | _ => []\n\n'
    prefix+='def modes : Nat → List Feature\n'+'\n'.join(rows)+'\n  | _ => []\n\n'
    prefix+='''def modeCheck (k : Nat) : Bool :=
  (difference (basis k) 0 (modes k)).check

def polyForm (k : Nat) : Expr := .horner .t (basis k)

def recurrence (n : Nat) : Bool :=
  Expr.check (.minus (.times (.num (n+2)) (polyForm (n+2)))
    (.minus (.times (.times (.num (2*n+3)) .t) (polyForm (n+1)))
      (.times (.num (n+1)) (polyForm n))))

theorem recurrence_ok : (List.range 15).all recurrence = true := by decide +kernel

'''
    for n in range(17):
        prefix+=f'theorem m{n}_ok : modeCheck {n} = true := by decide +kernel\n'
    prefix+='\ntheorem modes_ok : (List.range 17).all modeCheck = true := by\n'
    prefix+=f'  change {list(range(17))}.all modeCheck = true\n'
    prefix+='  simp only [List.all_cons, List.all_nil, '+', '.join(f'm{n}_ok'for n in range(17))+']\n  rfl\n\nend N16.Legendre\n'
    (BASE/'LeanCode/N16/Legendre/Data.lean').write_text(prefix)
if __name__=="__main__":generate()
