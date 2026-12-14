"""Generate one NetLink witness for each of the 29 trivariate estimates.

The exact polynomial and the orientation of its axes are taken from the
reference verifier. Lean checks the supplied remainder and evaluates the
polynomial at the Kronecker point. All packing decisions are untrusted.
"""
import math,json,sys
from pathlib import Path
from counts import ck,crossing,stats,faces,groups,labels,types,polys,net,dest
from bridge import witness
from netproof import encode
import numpy as np
from itertools import chain
import gmpy2 as gm

def monomials(p):
    u,v,w=ck.X,ck.Y,ck.Z
    return p.compose((1+u)/2,(1+v)/2,(1+w)/2).to_dict()
def unit(i):
    base=2**108*2000**24
    if i<3:
        den=[int(a.denominator)for a in ck.f(ck.X).to_dict().values()]
        base=math.lcm(base,2000**24*math.lcm(*den))
    return 2**12*3**3*5*7*11*base
def hx(v):return f'(hex% "{int(v):x}")'

def make(p,base,power,x,g):
    vals=monomials(p)
    m=[]
    for e,a in vals.items():
        v=a*base
        assert int(v.denominator)==1,(e,v,base)
        m.append((*map(int,e),int(v)))
    K=base>>power
    assert (K<<power)==base
    A,r,z=witness(m,24,K,x,80,61,g)
    B=sum(abs(v)for i,j,k,v in m)
    N=base<<160
    assert B<=N
    W=((base.bit_length()+423)//32)*32
    assert W>=base.bit_length()+390
    f=sum(gm.mpz(v)<<(W*(i+25*(j+25*k)))for i,j,k,v in m)&((gm.mpz(1)<<(W*15625))-1)
    return W,K,A,r,z,N,f
def render(part,ns,q,g,result):
    W,K,A,r,z,N,f=result
    flag='true' if g else 'false'
    return f'''module
public import Certificates.Estimates.{part}
public import N16.NetLink.Kernel
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace {ns}.{q}
open N16.NetLink
noncomputable def params : CAP.Wsos.Params := ⟨{W},25,625,15625,24,0,0,0,0,0,0,0,0,0,0⟩
noncomputable def K : Nat := {hx(K)}
noncomputable def N : Nat := {hx(N)}
noncomputable def R : Lift := ⟨{A},{r},{hx(z)}⟩
noncomputable def f : Nat := {hx(f)}
theorem checked : bridge params full root {flag} f N K R = true := by decide +kernel
end {ns}.{q}
'''
def run(i):
    folder=dest/labels[i]
    for t,P,G in polys(i):
        A,e=net(P)
        B,b=net(-G)
        f=encode(np.stack([A,B],-1))
        ident='Box'+str(t)
        part=labels[i]+'.'+ident
        ns='N16.Estimates.'+part
        for g,label,p,D,powr in [(True,'Constraint',-G,2000**3*2**60,b),(False,'Residual',P,unit(i),e)]:
            data=make(p,D,powr,f,g)
            src=render(part,ns,label,g,data)
            (folder/(ident+label+'.lean')).write_text(src)
            print(part,label,data[0],D.bit_length(),len(src),flush=True)

if __name__=='__main__':run(int(sys.argv[1]))
