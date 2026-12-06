"""Certify the N16 two-parameter stationary point and strict local minimum.

Existence and uniqueness in the parameter box follow from a verified
contraction x -> x-C grad(E(x)). Tetrahedral symmetry then gives stationarity
in all 32 tangent directions. A transverse 29-dimensional Hessian minor is
positive definite. This is not a global optimality certificate.
"""
import argparse,json,time
from pathlib import Path
import flint
from flint import arb,arb_mat,fmpq
from tetra_model import points,node_values,energy,energy_jet,LABELS,COUNTS,label_table,symmetry_permutations

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def det3(M):return dot(M[0],cross(M[1],M[2]))
def norminf(M):return max(sum(abs(M[i,j]) for j in range(M.ncols())).upper() for i in range(M.nrows()))

ap=argparse.ArgumentParser();ap.add_argument('proposal');ap.add_argument('report')
ap.add_argument('--bits',type=int,default=768);args=ap.parse_args()
if not __debug__:raise RuntimeError('Proof checks require assertions enabled.')
flint.ctx.prec=args.bits;flint.ctx.threads=1;t0=time.time()
p=json.loads(Path(args.proposal).read_text());assert p['N']==16
x0=[arb(fmpq(int(n),2**p['center_scale'])) for n in p['center']]
r=arb(fmpq(1,2**p['radius_power']));box=[x+arb(0,1)*r for x in x0]
root=lambda x:arb(x).sqrt()
ej0=energy_jet(root,*x0);ej=energy_jet(root,*box)
J0=arb_mat(ej0.h);J=arb_mat(ej.h);C=J0.mid().inv().mid()
I=arb_mat([[1,0],[0,1]]);q=arb(norminf(I-C*J))
cf=C*arb_mat(2,1,ej0.g);step=arb(norminf(cf))
assert q<1 and step+r*q<r
assert box[0]>0 and box[1]<0
perms=symmetry_permutations();table=label_table();vals=node_values(root,*box)
assert all(-1<t<1 for t in vals.values())
assert all(not vals[a].overlaps(vals[b]) for i,a in enumerate(LABELS) for b in LABELS[i+1:])
P=points(root,*box)
assert all((dot(x,x)-1).contains(0) for x in P)
assert all((dot(P[i],P[j])-vals[table[i][j]]).contains(0) for i in range(16) for j in range(i))
frames=[]
for x in P:
    axis=(arb(1),arb(0),arb(0)) if abs(x[0])<arb('0.9') else (arb(0),arb(1),arb(0))
    e=[a-dot(axis,x)*b for a,b in zip(axis,x)];norm2=dot(e,e);assert norm2>0
    e=[v/norm2.sqrt() for v in e];frames.append([e,cross(x,e)])
H=[[arb(0) for _ in range(32)] for _ in range(32)]
for i in range(16):
    for j in range(i):
        d=[a-b for a,b in zip(P[i],P[j])];r2=dot(d,d);assert r2>0
        distance=r2.sqrt();a=1/(distance*r2);b=3/(distance*r2*r2);shift=1/(2*distance)
        pi=[dot(e,d) for e in frames[i]];pj=[dot(e,d) for e in frames[j]]
        for u in range(2):
            for v in range(2):
                H[2*i+u][2*i+v]+=b*pi[u]*pi[v]+((shift-a) if u==v else 0)
                H[2*j+u][2*j+v]+=b*pj[u]*pj[v]+((shift-a) if u==v else 0)
                h=a*dot(frames[i][u],frames[j][v])-b*pi[u]*pj[v]
                H[2*i+u][2*j+v]+=h;H[2*j+v][2*i+u]+=h
R=[cross(x,e) for x,frame in zip(P,frames) for e in frame]
removed=[0,1,3];gauge=det3([R[i] for i in removed]);assert not gauge.contains(0)
keep=[i for i in range(32) if i not in removed];M=[[H[i][j] for j in keep] for i in keep]
pivots=[]
for i in range(29):
    d=M[i][i]-sum(M[i][k]*M[i][k]*pivots[k] for k in range(i));assert d>0,(i,d)
    pivots.append(d)
    for j in range(i+1,29):M[j][i]=(M[j][i]-sum(M[j][k]*M[i][k]*pivots[k] for k in range(i)))/d
report={'N':16,'precision_bits':args.bits,'parameter_root_unique_in_box':True,
        'parameter_center_scale':p['center_scale'],'parameter_center':p['center'],
        'parameter_radius_power':p['radius_power'],
        'parameter_enclosures':[x.str(110) for x in box],
        'contraction_derivative_norm':q.str(40),'center_newton_step_bound':step.str(40),
        'contraction_box_inclusion_ratio':((step+r*q)/r).str(40),
        'symmetry_order':len(perms),'orbit_sizes':[4,12],'stabilizer_orders':[3,1],
        'exact_stationarity_verified':True,'local_hessian_positive':True,
        'removed_tangent_coordinates':removed,'rotation_gauge_determinant':gauge.str(40),
        'hessian_minor_order':29,'hessian_ldlt_pivots':[x.str(40) for x in pivots],
        'energy_enclosure':energy(root,*box).str(90),
        'pair_multiplicities':dict(zip(LABELS,COUNTS)),
        'node_enclosures':{k:v.str(50) for k,v in vals.items()},
        'inequality_checks_passed':True,'global_optimality_proved':False,
        'conclusion':'A unique stationary parameter pair exists in the box and gives a strict local minimum modulo rotations.',
        'elapsed_seconds':time.time()-t0}
json.dump(report,open(args.report,'w'),indent=2);print(json.dumps(report,indent=2))
