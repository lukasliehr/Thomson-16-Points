"""Numerical sharp-face preparation for the exact N16 tetrahedral family.

Face ranks and resulting SDP data remain numerical proposals. Three exact
row dependencies are expected: candidate evaluation and its two derivatives.
"""
import argparse,itertools,json,pickle,time
from types import SimpleNamespace
import numpy as np
import scipy.linalg as la
import mpmath as mp
import pipeline2 as P2
import cand_common as CC
from tp_core import Problem,WEIGHTS
import tetra_model as model

ap=argparse.ArgumentParser();ap.add_argument('D',type=int);ap.add_argument('root');ap.add_argument('output')
ap.add_argument('--ranks-only',action='store_true')
ap.add_argument('--enforce-three-dependencies',action='store_true')
args=ap.parse_args();mp.mp.dps=120;t0=time.time()
root=json.load(open(args.root));u=mp.mpf(root['u']);v=mp.mpf(root['v'])
P=model.points(mp.sqrt,u,v);vals=model.node_values(mp.sqrt,u,v);E=model.energy(mp.sqrt,u,v)
table=model.label_table();triangles=sorted({(table[i][j],table[i][k],table[j][k]) for i,j,k in itertools.permutations(range(16),3)})
prob=Problem(16,args.D);mu=2*args.D+1-2*len(vals);assert mu>=1
hc=P2.hermite_coeffs([(mp.mpf(-1),mu)]+[(vals[l],2) for l in model.LABELS],2*args.D)
b=np.array(prob.target_rows([float(x) for x in hc],float(E/120)))
mod=SimpleNamespace(N=16,LABELS=model.LABELS,MINUS_ONE=None,label_table=lambda:table)
mats=[];meta=[]
print('N16 D',args.D,'contacts',len(vals),'ordered triangle types',len(triangles),'endpoint multiplicity',mu,flush=True)
for B in prob.blocks:
    vecs=[]
    if B.kind=='moment':
        k=int(B.name[1:])
        for index in (0,4):
            if index==0 and k%3:continue
            x=P[index];axis=[mp.mpf(1),mp.mpf(0),mp.mpf(0)]
            if abs(x[0])>mp.mpf('.9'):axis=[mp.mpf(0),mp.mpf(1),mp.mpf(0)]
            alpha=sum(a*c for a,c in zip(axis,x));e1=[a-alpha*c for a,c in zip(axis,x)]
            norm=mp.sqrt(sum(a*a for a in e1));e1=[a/norm for a in e1]
            e2=[x[1]*e1[2]-x[2]*e1[1],x[2]*e1[0]-x[0]*e1[2],x[0]*e1[1]-x[1]*e1[0]]
            us=[sum(a*b for a,b in zip(x,y)) for y in P]
            zs=[sum(a*b for a,b in zip(e1,y))+1j*sum(a*b for a,b in zip(e2,y)) for y in P]
            vv=[sum(uu**i*zz**k for uu,zz in zip(us,zs)) for i in range(B.order)]
            vecs.append([float(z.real) for z in vv])
            if k:vecs.append([float(z.imag) for z in vv])
    else:
        for tau in triangles:
            uvw=[vals[l] for l in tau]
            g=CC.poly_eval(WEIGHTS[B.weight][0],*uvw,P2.CTX)
            if abs(g)<mp.mpf('1e-100'):continue
            vecs.append([float(CC.poly_eval(q,*uvw,P2.CTX)) for q in B.basis])
    V=np.array(vecs).reshape(-1,B.order).T
    U,s,_=la.svd(V,full_matrices=True);rank=int(sum(s>max(1.,s[0] if len(s) else 0)*1e-10))
    Z=U[:,rank:];nf=Z.shape[1]
    row={'name':B.name,'order':B.order,'rank':rank,'face':nf}
    print(row,'rank boundary',s[max(0,rank-1):rank+1],flush=True)
    if nf==0:continue
    meta.append(row)
    if args.ranks_only:continue
    G=Z.T@P2.sample_gram(mod,B,nconf=160)@Z;ev,Q=la.eigh((G+G.T)/2)
    ev=np.maximum(ev,ev.max()*1e-12);Z=Z@(Q/np.sqrt(ev))
    iu=(np.array([i for j in range(nf) for i in range(j+1)]),np.array([j for j in range(nf) for i in range(j+1)]))
    fac=np.where(iu[0]==iu[1],1.,np.sqrt(2.));A=np.zeros((len(b),len(fac)))
    for r,Ar in P2.dense_rows(B).items():A[r]=(Z.T@Ar@Z)[iu]*fac
    mats.append((A,nf,iu,fac,Z))
report={'N':16,'D':args.D,'weights':['1','1-u2','det'],'rows':len(b),'blocks':meta,
        'expected_dependencies':3,'contact_count':len(vals),'ordered_triangle_types':len(triangles),
        'gram_coordinates':sum(r['face']*(r['face']+1)//2 for r in meta)}
if not args.ranks_only:
    A=np.hstack([m[0] for m in mats]);rs=np.maximum(la.norm(A,axis=1),1e-100)
    U,s,V=la.svd(A/rs[:,None],full_matrices=False)
    rank=int(sum(s>s[0]*1e-12));br=b/rs
    if args.enforce_three_dependencies:
        report['default_threshold_rank']=rank
        rank=len(b)-3
        assert s[rank-1]>100*s[rank], 'Expected three-dependency rank has no clear gap'
        report['expected_rank']=rank
    report.update(rank=rank,range_residual=float(la.norm(br-U[:,:rank]@(U[:,:rank].T@br))),
                  singular_tail=s[-12:].tolist())
    print('coefficient map',A.shape,'rank',rank,'tail',s[-12:],'range residual',report['range_residual'],flush=True)
    pickle.dump({'report':report,'mats':mats,'b':b,'parameters':[root['u'],root['v']]},open(args.output,'wb'))
else:json.dump(report,open(args.output,'w'),indent=2)
print(json.dumps(report,indent=2),'elapsed',time.time()-t0,flush=True)
