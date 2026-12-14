"""Rebase a typed two-sphere witness from exact Chebyshev factors.
Uses the Lean4CAP normal form. All rounding and conversion is untrusted.
"""
from pathlib import Path
import math,sys,os,itertools,time,json,gzip
from fractions import Fraction as Q
import gmpy2 as gm
root=Path(__file__).resolve().parents[2]
base=root if (root/'exact').exists()else root/'Certificates/Reference'
sys.path[:0]=[str(root/'scripts'),str(base/'exact')]
import check16 as ck
import nf, emit
from nf import K,B
ck.use_gmpy2()
gm.get_context().precision=320
F=gm.mpfr
def rr(x,b):return int(gm.rint(x*2**b))
def mp(q):return F(int(q.numerator))/int(q.denominator)
def tri(L,fac,scale):
    # Reverse Cholesky on the Gram in the new basis. A minute diagonal
    # regularization handles rank-deficiency. Certificate validation is exact.
    n=len(L)
    G=[[sum(x*y for x,y in zip(L[i],L[j]))*fac for j in range(i+1)]for i in range(n)]
    U=[None]*n
    for j in reversed(range(n)):
        v=gm.sqrt(G[j][j]+F(2)**-155)
        col=[G[j][i]/v for i in range(j)]+[v]
        U[j]=[rr(e,scale)for e in col]
        for r in range(j):
            for c in range(r+1):G[r][c]-=col[r]*col[c]
    return U
def comb(u,v):return [a+b for a,b in itertools.zip_longest(u,v,fillvalue=0)]
def make(ct,mb=23,sP=100,sF=90,fBits=90,eps=78,D=6):
    C=ct.C; d=D//2; q=C+1
    n=ct.sizes+[0]; A0=max(sP,2*sF)
    k1,k2,slots=B.layout(D)
    mon={i:B.monomials(i,k1,k2) for i in range(d+1)}
    Kpoly={};shares={};bounds={};last={};Y={};box={};pen={}
    Tm={};tt={}
    for e in ct.edges:
        a,b=e
        p=ct.pair[e]
        lo,hi=bounds[e]=tuple(ck.as_fraction(p[k])for k in ('lo','hi'))
        rho,cc=box[e]=B.box_of(nf._Q(lo),nf._Q(hi),mb)
        loss=ck.minorant_loss(ct,a,b,ck.pair_poly(ct,a,b))[0]
        saved=ct.zon
        ct.zon={}
        K0=ck.pair_poly(ct,a,b)
        ct.zon=saved
        if p['extra']:
            neg_c,t1,t2=p['extra']
            tau=-t1/(2*t2)
            assert neg_c==t2*tau*tau
            pen[e]=(ck.as_fraction(-t2),ck.as_fraction(tau))
        else:pen[e]=None
        K0=ck.uadd(K0,ck.ucompose(p['extra'],[p['mid'],p['rad']]))
        K0[0]-=loss+gm.mpq(1,1<<eps)
        lin=[-p['mid']/p['rad'],1/p['rad']]
        coef=ck.ucompose(K0,lin)
        assert not any(coef[D+1:])
        Kpoly[e]=[round(ck.as_fraction(x)*(1<<sP))for x in coef[:D+1]]
        av=[k for k in range(C)if ct.mult(a,b,k)]
        last[e]=av[-1]
        for k in av[:-1]:
            val=ck.ucompose(p['shares'].get(k,[]),lin)
            shares[a,b,k]=[round(ck.as_fraction(x)*(1<<sP))for x in val]
        Tm[e]=nf.cheb_mono(lo,hi,d)
        tt[e]=[[mp(c)for c in ck.ucompose(row,[Q(cc,1<<mb),Q(rho,1<<mb)])] for row in Tm[e]]
    for a in range(C):
        for k in range(d+1):
            if (a,k) not in raw:
                Y[a,k]=[[0]for z in range(q*(d-k+1))]
                continue
            block=raw[a,k]
            feats=block['feats'];Y0=block['Y'];U=Y0['m'];r=len(U[0]);y=[[F(0)]*r for z in range(q*(d-k+1))]
            den=F(2)**Y0['e']
            for f,line in zip(feats,U,strict=True):
                if f==['g']:
                    choices=[(b,[1])for b in range(q)if b==C or ct.edge(a,b)in ct.edges]
                else:
                    b,i=f
                    choices=[(b,Tm[ct.edge(a,b)][i])]
                for b,T in choices:
                    for m,val in enumerate(T):
                        if not val:continue
                        assert m<=d-k
                        dst=y[b*(d-k+1)+m]
                        for j,num in enumerate(line):dst[j]+=num*mp(val)/den
            Y[a,k]=[[rr(z,sF)for z in row]for row in y]
    print('roots prepared',time.time()-t0,flush=True)
    types=[];mw=1
    for tr in ct.triples:
        a,b,c=tr
        ed=[(a,b),(a,c),(b,c)]
        MT=math.prod(ct.mult(u,v,f)for ((u,v),f)in zip(ed,[c,b,a])if last[u,v]==f)
        ww=[]
        blocks={w:(z,U,e) for w,z,U,e in ct.sos[tr]}
        for w in ['one','lo0','hi0','lo1','hi1','lo2','hi2','det']:
            if w=='one':deg=0;gens=[];fac=F(1)
            elif w=='det':deg=3;gens=[K.detGen];fac=F(1)
            else:
                deg=1;num=int(w[2]);l,h=bounds[ed[num]]
                I=nf.ival(l,h)
                low=w.startswith('lo')
                gens=[(K.loGen if low else K.hiGen)(I,*nf.VARS[num])]
                fac=mp(2/((h-l)*(I.ld if low else I.hd)))
            z=(D-deg)//2
            old,U,scale=blocks.get(w,(z,[[0]]*len(mon[z]),0))
            assert old==z
            ids={v:j for j,v in enumerate(mon[z])}
            L=[[F(0)]*len(U[0]) for _ in range(len(mon[z]))]
            for (i,j,k),line in zip(ck.mexps(z),U,strict=True):
                for i0,x in enumerate(tt[ed[0]][i]):
                    for j0,y in enumerate(tt[ed[1]][j]):
                        for k0,v in enumerate(tt[ed[2]][k]):
                            dest=L[ids[i0,j0,k0]]
                            t=x*y*v
                            if t:
                                for r,u in enumerate(line):dest[r]+=t*u
            cols=tri(L,fac/(1<<(2*scale)),fBits)
            mw=max(mw,max(abs(x).bit_length()+1 for col in cols for x in col))
            ww.append(dict(kind=w,gens=gens,deg=deg,delta=z,s=fBits,cols=cols))
        types.append(dict(type=tr,triples=ct.ntriples(tr),MT=MT,weights=ww))
    rb=max(abs(x).bit_length()+1 for rows in Y.values()for row in rows for x in row)
    print('forms prepared',mw,rb,time.time()-t0,flush=True)
    return dict(name='inner',n=n,C=C,q=q,D=D,d=d,m=mb,bits=mw,root_bits=rb,k1=k1,k2=k2,slots=slots,sF=sF,sP=sP,A0=A0,K=mb*D+A0,Y=Y,Kpoly=Kpoly,shares=shares,last=last,box=box,bounds=bounds,pen=pen,types=types)
def run():
    global raw,t0
    t0=time.time()
    file=base/'exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz'
    obj=json.loads(gzip.decompress(file.read_bytes()))
    ct=ck.Cert(obj);raw={(x['a'],x['k']):x for x in obj['roots']}
    form=make(ct)
    sign=nf.make_sign
    nf.make_sign=lambda *args:sign(*args,depth=90)
    d=nf.build(form,group=16)
    target=9291165530254478,10**14
    diff=d['bound']-Q(*target)
    print('exact',float(diff),d['P'],d['sign_pieces'],time.time()-t0,flush=True)
    assert diff>0
    out=root/'Certificates/Inner'
    out.mkdir(parents=True,exist_ok=True)
    s=emit.module_text([emit.body_of(d,target,'N16.Inner')],'# The penalized inner certificate')
    s=s.replace('CAP.Transport.Hex','CAPNumeral.Hex').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false').replace('python N11/ParallelResearch1/cert/emit.py','python scripts/typed/inner.py')
    (out/'Data.lean').write_text(s)
    (out/'Statements.lean').write_text('''module
public import N11.ParallelResearch1.Circ.Cell
public import N11.ParallelResearch1.Circ.Layout
public import Certificates.Inner.Data
public import Certificates.Local.Centres
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Inner
open CAP.Wsos N11.Circ

''' +emit.holds_text(emit.entry_of(d,'Data',target,N=16))+'''
theorem ones_ok : onesOk 16 params.q cert dom = true := by decide +kernel
theorem pens_are : pensAre 16 3 1000 40 N16.LData.taus sP signs = true := by decide +kernel
end N16.Inner
''')
    print(len(s),'bytes',flush=True)
if __name__=='__main__':run()
