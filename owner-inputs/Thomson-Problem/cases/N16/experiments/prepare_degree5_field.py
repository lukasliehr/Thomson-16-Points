"""N16 D15 columns from g=t^4-(2/3)t^2, with independent controls.

The tangent-speed bound is checked exactly. Coefficients, stationary values
and derivative controls are numerical proposals for later exact recovery.
"""
import argparse
from fractions import Fraction as F
import hashlib, json, math, pickle, time
from pathlib import Path
import mpmath as mp
import numpy as np
import tetra_model as model
from tp_core import ONE, U, V, T, padd, pmul, pscale, sorted_triples, sym_rows
from probe_stationary_coulomb import derivative_interpolant
from prepare_stationary_coulomb import functionals, triangle_counts, antiprism


def exact_speed_bound():
    # 1/100-z²(z-2/3)²(1-z), where z=t².
    polynomial = [F(1,100), F(0), -F(4,9), F(16,9), -F(7,3), F(1)]
    n = len(polynomial)-1
    initial = [sum(polynomial[j]*F(math.comb(i,j),math.comb(n,j))
                   for j in range(i+1)) for i in range(n+1)]
    stack = [(F(0),F(1),initial,0)]; leaves=[]
    while stack:
        lo,hi,coeff,depth = stack.pop()
        if min(coeff)>0:
            leaves.append({'interval':[str(lo),str(hi)],'lower':str(min(coeff))});continue
        assert depth<30
        cur=coeff;left=[cur[0]];right=[cur[-1]]
        while len(cur)>1:
            cur=[(a+b)/2 for a,b in zip(cur[:-1],cur[1:])]
            left.append(cur[0]);right.append(cur[-1])
        mid=(lo+hi)/2
        stack.extend([(mid,hi,right[::-1],depth+1),(lo,mid,left,depth+1)])
    return leaves


def evaluate(poly, point):
    return mp.fsum(c*mp.fprod(x**e for x,e in zip(point,exponent))
                   for exponent,c in poly.items())


def univariate(coeff,axis):
    return {tuple(k if j==axis else 0 for j in range(3)):value
            for k,value in enumerate(coeff) if value}


def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output')
    ap.add_argument('--baseline');args=ap.parse_args();started=time.time();mp.mp.dps=120
    speed=exact_speed_bound()
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf('1e-105'))
    nodes=model.node_values(mp.sqrt,u,v);cap=mp.mpf(89)/100
    assert len(nodes)==12 and all(-1<x<cap for x in nodes.values())
    base=[(x,2) for x in nodes.values()]
    lower=derivative_interpolant(base+[(mp.mpf(-1),1)])
    upper=derivative_interpolant(base+[(cap,1)])
    assert len(lower)==len(upper)==25
    g=lambda x:padd(pmul(pmul(x,x),pmul(x,x)),pscale(pmul(x,x),F(2,3)),-1)
    A=padd(pmul(g(U),padd(V,pmul(U,T),-1)),pmul(g(V),padd(U,pmul(V,T),-1)))
    P=padd(pscale(ONE,F(1,10)),pscale(A,F(1,2)))
    Q=padd(pscale(ONE,F(1,10)),pscale(A,F(1,2)),-1)
    square=pmul(U,U);sphere=padd(ONE,square,-1)
    hp=pmul(pmul(square,square),sphere);hq=pscale(pmul(square,sphere),F(2,3))
    Ut,Lt=univariate(upper,2),univariate(lower,2)
    Uu,Lu=univariate(upper,0),univariate(lower,0)
    rows=sorted_triples(30)
    ju=model.Jet(u,[mp.mpf(1),mp.mpf(0)]);jv=model.Jet(v,[mp.mpf(0),mp.mpf(1)])
    jetnodes=model.node_values(lambda x:x.sqrt(mp.sqrt),ju,jv)
    ell=functionals(jetnodes,triangle_counts(model.label_table()),rows,True)
    h,othernodes,othercounts,stationarity=antiprism()
    assert max(othernodes.values())<cap
    other=functionals(othernodes,othercounts,rows)[0]
    mats=[];metadata=[];checks=[];export=[]
    tests=[(mp.mpf(a),mp.mpf(b),mp.mpf(c)) for a,b,c in
           (('.1','.2','.3'),('-.7','-.4','.76'),('.6','-.2','-.3'))]
    for sign in (1,-1):
        positive,negative=(P,Q) if sign==1 else (Q,P)
        anchorp,anchorq=(hp,hq) if sign==1 else (hq,hp)
        off=padd(pmul(Ut,positive),pmul(Lt,negative),-1)
        anchor=padd(pmul(Uu,anchorp),pmul(Lu,anchorq),-1)
        poly=padd(off,pscale(anchor,F(1,7)));degree=max(map(sum,poly));assert degree<=30
        symmetric=sym_rows(poly);column=[symmetric.get(e,mp.mpf(0)) for e in rows]
        residuals=[abs(mp.fsum(a*b for a,b in zip(L,column))) for L in ell]
        assert max(residuals)<mp.mpf('1e-85')
        direct=[]
        for point in tests:
            av=evaluate(A,point);p=mp.mpf('.1')+sign*av/2;q=mp.mpf('.1')-sign*av/2
            x=point[0];pv=x**4*(1-x*x);qv=mp.mpf(2)/3*x*x*(1-x*x)
            if sign<0:pv,qv=qv,pv
            value=mp.polyval(upper[::-1],point[2])*p-mp.polyval(lower[::-1],point[2])*q
            value+=(mp.polyval(upper[::-1],x)*pv-mp.polyval(lower[::-1],x)*qv)/7
            discrepancy=abs(evaluate(poly,point)-value);assert discrepancy<mp.mpf('1e-90')
            direct.append(str(discrepancy))
        aggregate=mp.fsum(a*b for a,b in zip(other,column));assert aggregate>0
        mat=np.array([[float(c)] for c in column]);iu=(np.array([0]),np.array([0]))
        mats.append((mat,1,iu,np.ones(1),np.eye(1)))
        meta={'name':f'stationary-degree5-{sign}','order':1,'face':1,'margin_weight':0.,
              'field':'t^4-(2/3)t^2','sign':sign,'stationary_only':True,
              'normalization':'ordered triple average; anchor factor1/7','column_scale':1.}
        metadata.append(meta)
        checks.append(dict(meta,degree=degree,candidate_value_gradient_residuals=list(map(str,residuals)),
                           direct_coordinate_discrepancies=direct,antiprism_aggregate=str(aggregate)))
        export.append(list(map(str,column)))
    report={'N':16,'D':15,'exact_tangent_speed_less_than':'1/10','exact_speed_cover':speed,
            'envelope_degree':24,'upper_endpoint':'89/100','lower_endpoint':'-1',
            'contact_multiplicity':2,'rows':len(rows),'blocks':metadata,'checks':checks,
            'antiprism_height':str(h),'antiprism_stationarity_residual':str(stationarity),
            'columns':export,'global_optimality_proved':False,'elapsed_seconds':time.time()-started}
    if args.baseline:
        with open(args.baseline,'rb') as f:baseline=pickle.load(f)
        assert baseline['report']['N']==16 and baseline['report']['D']==15
        assert baseline['report']['rank']==len(rows)-3
        baseline['mats']=list(baseline['mats'])+mats
        baseline['report']=dict(baseline['report'],blocks=baseline['report']['blocks']+metadata,
                                expected_rank=len(rows)-3,ordinary_faces_unchanged=True,
                                degree5_metadata={k:v for k,v in report.items() if k!='columns'})
        baseline['report']['gram_coordinates']=sum(len(m[3]) for m in baseline['mats'])
        with open(args.output,'wb') as f:pickle.dump(baseline,f)
    sources=[Path(__file__),rootpath,Path('cases/N16/experiments/tetra_model.py'),
             Path('cases/N16/experiments/probe_stationary_coulomb.py'),
             Path('cases/N16/experiments/prepare_stationary_coulomb.py'),Path('numerics/tp_core.py')]
    if args.baseline:sources.append(Path(args.baseline))
    report['source_sha256']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    reportpath=Path(args.output+'.report.json') if args.baseline else Path(args.output)
    reportpath.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='columns'},indent=2),flush=True)


if __name__=='__main__':main()
