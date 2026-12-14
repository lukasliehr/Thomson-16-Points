"""Rebase the marked degree-three witness and generate the checked Bernstein trees.

The archived rational factors provide the trial data. Neither the conversion
nor the subdivision search is in the verification boundary.
"""
from pathlib import Path
import math
import os
import sys
import json
from fractions import Fraction as Q
import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
REFERENCE=ROOT/'Certificates/Reference/reduction'
sys.path[:0]=[str(REFERENCE/'degree'),str(HERE.parent),str(HERE.parent/'typed'),str(HERE.parent/'net')]
import check as ck
import bridge
import nf
import emit
import zblock
from netproof import Search,generate,encode

K,L,R2=nf.K,nf.L,nf.R2
F=ck.Q
D=24
d=12
mb=int(os.getenv("MBOX","28"))
W=mb*D+472
sp=108
scale=1<<sp
total=sp+mb*D
e=49
q=4
folder=ROOT/'Certificates/Separation/Degree3'
folder.mkdir(exist_ok=True)
data=json.loads((REFERENCE/'certs/d3.json').read_text())
chk=ck.Check(data)
sizes=chk.sizes+[0]
z={k:r for k,r in enumerate(data['zonal'],1)}
trace=sum(x*x*sizes[a]*4096 for r in z.values() for a,row in enumerate(r) for x in row)
target=(92911655303*scale+trace*10**9,scale*10**9)
assert data['scale']==48
assert len(z)==12
assert D==ck.dlim

def qrat(x):
    return Q(int(x.numerator),int(x.denominator))

def poly(p):
    terms=p.to_dict()
    assert all(j+k==0 and i<=D for i,j,k in terms)
    return [qrat(terms.get((j,0,0),0)) for j in range(D+1)]

def dyad(p):
    return [round(x*scale) for x in poly(p)]

def univar(v,x):
    return sum(F(c,scale)*x**j for j,c in enumerate(v) if c)

def boxes():
    out={}
    for pair in chk.P:
        lo,hi=map(qrat,ck.box(pair))
        hi=min(hi,Q(717,1000))
        rho,cc=nf.B.box_of(nf._Q(lo),nf._Q(hi),mb)
        out[pair]=lo,hi,rho,cc
    return out

boxes=boxes()
H={}
shares={}
minor=dyad(ck.f(ck.X))
for i,j in chk.P:
    zpol=sum(2*g[i][j]*p for g,p in zip(chk.Z,ck.leg(ck.X,12)[1:],strict=True))
    zp=dyad(zpol)
    assert univar(zp,ck.X)==zpol
    H[i,j]=[a-b for a,b in zip(minor,zp)]
    lo,hi=ck.box((i,j))
    w=(2*ck.X-lo-hi)/(hi-lo)
    for k in range(2):
        t=tuple(sorted((i,j,k)))
        if t in chk.h[i,j]:
            co=chk.h[i,j][t]
            shares[i,j,k]=dyad(sum(a*p for a,p in zip(co,ck.cheb(w,len(co))[1:],strict=True)))

def share(pair,t,x):
    i,j=pair
    k=sum(t)-i-j
    if k!=2:
        return univar(shares[i,j,k],x)
    f=univar(H[pair],x)
    for h in range(2):
        if (i,j,h) in shares:
            f-=(sizes[h]-pair.count(h))*univar(shares[i,j,h],x)
    f-=sum(2*chk.S(a,ck.one,x,x)+chk.S(a,x,x,ck.one)for a in pair)
    return f*F(1,sizes[2]-pair.count(2))

def mult(t):
    return math.prod(sizes[2]-pair.count(2) for pair in ck.slots(t) if sum(t)-sum(pair)==2)

def mono(poly,scale):
    rows=[]
    for p,a in poly.to_dict().items():
        v=a*scale
        assert v.denominator==1
        rows.append([*map(int,p),int(v)])
    return rows

def polys(t):
    u,v,w=[(boxes[pair][2]*x+boxes[pair][3])*F(1,1<<mb)
           for x,pair in zip([ck.X,ck.Y,ck.Z],ck.slots(t),strict=True)]
    p=sum(share(pair,t,x)for x,pair in zip([u,v,w],ck.slots(t),strict=True))
    p-=2*(chk.S(t[0],u,v,w)+chk.S(t[1],u,w,v)+chk.S(t[2],v,w,u))
    p-=chk.C[t]
    g=1-u*u-v*v-w*w+2*u*v*w
    return mono(p,mult(t)<<total),mono(-g,1<<(3*mb))

def inputs(t):
    mon=polys(t)
    factors=(mult(t)<<(total-e),1<<(3*mb-e))
    grids=[]
    for m,f in zip(mon,factors,strict=True):
        a,b=bridge.tensor(m,D)
        grids.append(np.array([c//(b*f)for c in a],dtype=np.int64).reshape((D+1,)*3,order='F'))
    A=np.stack(grids,-1)
    assert -(1<<61)<=A.min() and A.max()<(1<<61)
    return A,mon,factors

def net(t,exe):
    name='T'+ck.key(t)
    A,mon,factors=inputs(t)
    print(t,A.min(),A.max(),flush=True)
    path=folder/(name+'.lean')
    ns='N16.Separation.Star3.'+name
    generate(A,path,ns,Search(exe),chunk=96)
    return A,mon,factors

def roots(a,k):
    blocks=data["roots"][int(a!=0)]
    U=blocks[k]if k<len(blocks) else []
    T=nf.cheb_mono(Q(-1),Q(1),d-k)
    r=len(U)
    y=[[sum(U[h][j]*T[h][i].numerator for h in range(i,r))for j in range(r)]for i in range(d-k+1)]
    return y*q

def body():
    Y={(a,k):roots(a,k)for a in range(3)for k in range(d+1)}
    rb=max(abs(x).bit_length()for r in Y.values()for row in r for x in row)+1
    wg=2*rb-1+(d+1).bit_length()
    pk=lambda l,w:L.pack_digits(l,w,1<<(w-1))
    ys=[];grams=[]
    for a in range(3):
        y=[];zraw=[]
        for k in range(d+1):
            B=Y[a,k]
            y.append([pk(col,rb)for col in zip(*B)])
            zraw.append(pk([sum(x*y for x,y in zip(row,col))for row in B for col in B],wg))
        ys.append(y);grams.append(zraw)
    grams.append([])
    wp=max(abs(x).bit_length()for co in list(H.values())+list(shares.values())for x in co)+1
    P=K.Params(W,25,625,15625,D,d,mb,q,rb,wg,wp,1,1,0,sp-2*data["scale"])
    print('params',P,flush=True)
    matrix=lambda val:[[val]*q for i in range(q)]
    cube=lambda:[matrix(0)for i in range(q)]
    tabs=dict(n=sizes,box=matrix(K.Box(0,0,0)),H=matrix(0),last=matrix(2),p=cube(),
              iv=matrix(K.Ival(0,0,0,0,0,0)),cP=cube(),cN=cube())
    signs=matrix(R2.NOSIGN)
    for (a,b),(lo,hi,r,c) in boxes.items():
        tabs['box'][a][b]=K.Box(r,max(c,0),max(-c,0))
        tabs['iv'][a][b]=nf.ival(lo,hi)
        tabs['H'][a][b]=pk(H[a,b],wp)
        signs[a][b]=nf.make_sign(P,sp,minor,None,lo,hi,depth=43)
        print('signs',a,b,len(signs[a][b].cuts),flush=True)
    for (a,b,c),co in shares.items():
        tabs['p'][a][b][c]=pk(co,wp)
    C=R2.certOfRows(sizes,tabs['box'],tabs['H'],tabs['p'],grams,tabs['last'])
    xs=[];groups=[]
    for t in chk.T:
        a,b,c=t
        raw=int(chk.C[t]*(mult(t)<<total))
        cp,cn=max(raw,0),max(-raw,0)
        tabs['cP'][a][b][c]=cp;tabs['cN'][a][b][c]=cn
        xs.append(K.TyX(a,b,c,[],cp,cn,0,0))
        name=ck.key(t)
        groups.append(f'noncomputable def x{name} : CAP.Wsos.TyX := ⟨{a},{b},{c},[domainWeight],{emit.hx(cp)},{emit.hx(cn)},0,0⟩')
    M=math.lcm(*(mult(t)for t in chk.T))
    val=R2.boundValue2(P,C,xs,sp,M)
    assert Q(*target)<val
    assert val-Q(*target)==qrat(chk.constant()-ck.TARGET)
    print("margin",float(val-Q(*target)),flush=True)
    ns='N16.Separation.Star3'
    dummy=dict(P=P,Q=3,tables=tabs,sP=sp,M=M,pens_zero=True,roots=ys,grams=grams,
               groups=[[]],signs=signs,plans={i:('dot',None)for i in range(d+1)},
               mons={i:[]for i in range(d+1)},Bn={i:0 for i in range(d+1)})
    out=emit.body_of(dummy,target,ns)
    out=out[:out.index('noncomputable def bn0')]+out[out.index('/-- The domain of the certificate'):]
    out=out[:out.index('/-- The eight weights')]+'\n'.join(groups)+'\n\n'+out[out.index('/-- The triple types of the certificate'):]
    out=out.replace(':= tg0',':= ['+', '.join('x'+ck.key(t)for t in chk.T)+']')
    out=out.replace('theorem signs_ok : N11.Circ.signsOk2 params cert dom sP',f'''noncomputable def blocks : N16.Legendre.Blocks := {zblock.emit(z,q=4)}

theorem blocks_ok : N16.Legendre.ok blocks params.q = true := by decide +kernel

theorem signs_ok : signSOk params cert dom blocks sP'''.replace('signSOk','signsOk'))
    out=out.replace('end '+ns,'''theorem target_ok : N16.Typed.targetOk blocks params.q cert.n sP tp tq = true := by decide +kernel

end '''+ns)
    out=emit.module_text([out],'# Star with three neighbours')
    out=out.replace('import CAP.Transport.Hex','public import N16.Separation.Star3Kernel\nimport CAPNumeral.Hex').replace('python N11/ParallelResearch1/cert/emit.py','python scripts/separation/degree3.py').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false')
    (folder/'Base.lean').write_text(out)

def lift(t):
    A,mon,factors=inputs(t)
    raw=encode(A);name=ck.key(t)
    p,g=[bridge.witness(m,D,k,raw,80,61,g=bool(i))for i,(m,k) in enumerate(zip(mon,factors))]
    def lit(b):
        return f'⟨{b[0]},{b[1]},hex% "{b[2]:x}"⟩'
    path=folder/('Link'+name+'.lean')
    path.write_text(f'''module
public import Certificates.Separation.Degree3.T{name}
public import Certificates.Separation.Degree3.Base
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Separation.Star3.T{name}

noncomputable def A : N16.NetLink.Lift := {lit(p)}
noncomputable def B : N16.NetLink.Lift := {lit(g)}
noncomputable def typeData := N11.Circ.tyOf2 3 cert N16.Separation.Star3.x{name}

theorem det_ok : detOk params typeData full root ({emit.hx(factors[1])}) B = true :=
  by decide +kernel

theorem slack_ok : slackOk params typeData full root ({emit.hx(factors[0])}) A = true :=
  by decide +kernel

end N16.Separation.Star3.T{name}
''')
    print(path,path.stat().st_size,flush=True)

if __name__=='__main__':
    if sys.argv[1]=='base':body()
    elif sys.argv[1]=='link':
        for t in chk.T:
            if not sys.argv[2:] or ck.key(t)in sys.argv[2:]:lift(t)
    else:
        for t in chk.T:
            if not sys.argv[2:] or ck.key(t)in sys.argv[2:]:net(t,sys.argv[1])
