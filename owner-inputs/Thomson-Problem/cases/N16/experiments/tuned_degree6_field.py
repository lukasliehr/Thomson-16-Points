"""Candidate-tuned N16 stationary field g=t^5-alpha*t^3-beta*t^2.

Arb verifies the tuning denominator and coefficient signs on the isolating
box. The coefficient and dual screens are numerical proposals, not proofs.
"""
import argparse, hashlib, json, time
from fractions import Fraction as F
from pathlib import Path
import flint
from flint import arb, fmpq
import mpmath as mp
import tetra_model as model
from tp_core import ONE, U, V, T, padd, pmul, pscale, sorted_triples, sym_rows
from pipeline2 import hermite_coeffs
from probe_stationary_coulomb import derivative_interpolant
from prepare_stationary_coulomb import functionals, triangle_counts, antiprism


def tune(sqrt,u,v):
    points=model.points(sqrt,u,v);x=points[4]
    dot=lambda a,b:sum(aa*bb for aa,bb in zip(a,b))
    fields={p:[sum(dot(x,z)**p*(z[j]-dot(x,z)*x[j]) for z in points)
               for j in range(3)] for p in (2,3,5)}
    a,b,c=fields[3],fields[2],fields[5]
    determinant=a[1]*b[2]-a[2]*b[1]
    alpha=(c[1]*b[2]-c[2]*b[1])/determinant
    beta=(a[1]*c[2]-a[2]*c[1])/determinant
    return alpha,beta,determinant,fields,x


def power(x,n):
    result=ONE
    for _ in range(n):result=pmul(result,x)
    return result


def eval_poly(poly,point):
    return mp.fsum(c*mp.fprod(x**k for x,k in zip(point,e)) for e,c in poly.items())


def univariate(coeff,axis):
    return {tuple(k if j==axis else 0 for j in range(3)):c for k,c in enumerate(coeff) if c}


def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('functional');ap.add_argument('output')
    args=ap.parse_args();started=time.time();mp.mp.dps=140;flint.ctx.prec=512;flint.ctx.threads=1
    data=json.loads(Path(args.functional).read_text());assert data['N']==16 and data['D']==15
    rows=sorted_triples(30);y=dict(zip(rows,map(mp.mpf,data['functional'])));assert len(rows)==len(y)
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    radius=arb(fmpq(1,2**root['radius_power']))
    box=[arb(fmpq(int(n),2**root['center_scale']))+arb(0,1)*radius for n in root['center']]
    aa,bb,dd,_,xx=tune(lambda z:arb(z).sqrt(),*box)
    assert not dd.contains(0) and xx[0]>0
    assert (aa>0 or aa<0) and (bb>0 or bb<0)
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf('1e-125'))
    alpha,beta,det,fields,_=tune(mp.sqrt,u,v)
    field_residual=max(abs(fields[5][j]-alpha*fields[3][j]-beta*fields[2][j]) for j in range(3))
    assert field_residual<mp.mpf('1e-115')
    nodes=list(model.node_values(mp.sqrt,u,v).values());cap=mp.mpf(89)/100
    assert all(-1<t<cap for t in nodes)
    base=[(t,2) for t in nodes]
    extras=list(map(mp.mpf,('-.99','-.9','-.7','-.5','-.3','-.1','.1','.3','.5','.65','.75','.85','.93','.97')))
    envelopes={}
    for p,degree in ((5,24),(3,26),(2,27)):
        records=[]
        for eta in ([None] if p==5 else extras):
            extra=[] if eta is None else [(eta,2)]
            lowernodes=base+[(mp.mpf(-1),2 if p==2 else 1)]+extra
            uppernodes=base+([(mp.mpf(-1),1)] if p==2 else [])+[(cap,1)]+extra
            L=hermite_coeffs(lowernodes,degree);Uphi=hermite_coeffs(uppernodes,degree)
            Ld=derivative_interpolant(lowernodes);Ud=derivative_interpolant(uppernodes)
            records.append({'eta':None if eta is None else str(eta),'L':L,'U':Uphi,
                            'Ls':[2*d-c/2 for d,c in zip(Ld,L)],
                            'Us':[2*d-c/2 for d,c in zip(Ud,Uphi)]})
        envelopes[p]=records
    zero={};w=padd(U,V);d=padd(U,V,-1);d2=pmul(d,d)
    maps={}
    for p in (5,3,2):
      for sign in (1,-1):
        if p%2:
            cp=pscale(pmul(w,padd(power(U,p),power(V,p))),F(1,4))
            cm=pscale(pmul(d,padd(power(U,p),power(V,p),-1)),F(1,2))
            hp=pscale(pmul(power(U,p-1),power(padd(ONE,U),2)),F(1,4))
            hq=pscale(pmul(power(U,p-1),padd(ONE,power(U,2),-1)),F(1,4))
            if sign==1:parts={'U':(cp,hp),'L':(zero,pscale(hq,-1)),'Us':(zero,zero),'Ls':(pscale(cm,-1),zero)}
            else:parts={'U':(zero,hq),'L':(pscale(cp,-1),pscale(hp,-1)),'Us':(cm,zero),'Ls':(zero,zero)}
        else:
            S=padd(power(U,2),power(V,2));center=pscale(padd(pscale(ONE,3),T),F(1,4))
            wp=padd(center,pscale(w,F(sign,2)));wm=padd(center,pscale(w,F(-sign,2)))
            anchor=pscale(pmul(power(U,2),padd(ONE,U)),F(1,2))
            parts={'U':(pscale(pmul(S,wp),F(1,4)),anchor if sign==1 else zero),
                   'L':(pscale(pmul(S,wm),F(-1,4)),pscale(anchor,-1) if sign==-1 else zero),
                   'Us':(pscale(pmul(d2,wm),F(1,2)),zero),'Ls':(pscale(pmul(d2,wp),F(-1,2)),zero)}
        maps[p,sign]=parts
    pair=lambda poly:mp.fsum(c*y[e] for e,c in sym_rows(poly).items())
    weights={}
    for key,parts in maps.items():
        degree={5:24,3:26,2:27}[key[0]]
        weights[key]={name:[pair(padd(pmul(univariate([0]*j+[1],2),off),
                                     pscale(pmul(univariate([0]*j+[1],0),anchor),F(1,7))))
                           for j in range(degree+1)] for name,(off,anchor) in parts.items()}
    best={}
    for key,parts in maps.items():
        p,sign=key;options=[]
        for hi in envelopes[p]:
          for lo in envelopes[p]:
            chosen={'U':hi['U'],'Us':hi['Us'],'L':lo['L'],'Ls':lo['Ls']}
            pairing=mp.fsum(mp.fsum(a*b for a,b in zip(chosen[name],ww)) for name,ww in weights[key].items())
            options.append((pairing,hi,lo))
        best[key]=min(options,key=lambda a:a[0])
    ju=model.Jet(u,[mp.mpf(1),mp.mpf(0)]);jv=model.Jet(v,[mp.mpf(0),mp.mpf(1)])
    ell=functionals(model.node_values(lambda z:z.sqrt(mp.sqrt),ju,jv),triangle_counts(model.label_table()),rows,True)
    _,othernodes,counts,_=antiprism();other=functionals(othernodes,counts,rows)[0]
    output=[]
    for sign in (1,-1):
        polynomial={};expected=mp.mpf(0);selected=[];off_total={};anchor_total={}
        for p,coefficient in ((5,mp.mpf(1)),(3,-alpha),(2,-beta)):
            choice=sign*(1 if coefficient>0 else -1);factor=abs(coefficient)
            value,hi,lo=best[p,choice];expected+=factor*value
            selected.append({'power':p,'signed_coefficient':str(sign*coefficient),'bound_sign':choice,
                             'upper_extra':hi['eta'],'lower_extra':lo['eta'],'unscaled_pairing':str(value)})
            chosen={'U':hi['U'],'Us':hi['Us'],'L':lo['L'],'Ls':lo['Ls']}
            off={};anchor={}
            for name,(o,a) in maps[p,choice].items():
                off=padd(off,pmul(univariate(chosen[name],2),o))
                anchor=padd(anchor,pmul(univariate(chosen[name],0),a))
            off_total=padd(off_total,pscale(off,factor));anchor_total=padd(anchor_total,pscale(anchor,factor))
        polynomial=padd(off_total,pscale(anchor_total,F(1,7)))
        assert max(map(sum,polynomial))<=30
        sym=sym_rows(polynomial);column=[sym.get(e,mp.mpf(0)) for e in rows]
        direct=mp.fsum(c*y[e] for c,e in zip(column,rows));assert abs(direct-expected)<mp.mpf('1e-105')
        residuals=[abs(mp.fsum(a*b for a,b in zip(L,column))) for L in ell]
        assert max(residuals)<mp.mpf('1e-105')
        aggregate=mp.fsum(a*b for a,b in zip(other,column));assert aggregate>0
        controls=[]
        for strings in (('.1','.2','.3'),('-.7','-.4','.76'),('.6','-.2','-.3')):
            a,b,t=map(mp.mpf,strings)
            g=lambda z:z**5-alpha*z**3-beta*z*z
            actual=(2-2*t)**mp.mpf('-1.5')*(g(a)*(b-a*t)+g(b)*(a-b*t))
            anchoractual=(2-2*a)**mp.mpf('-.5')*g(a)*(1+a)/2
            offgap=eval_poly(off_total,(a,b,t))-sign*actual
            anchorgap=eval_poly(anchor_total,(a,b,t))-sign*anchoractual
            assert offgap>0 and anchorgap>0
            controls.append({'point':list(strings),'off_gap':str(offgap),'anchor_gap':str(anchorgap)})
        output.append({'sign':sign,'dual_pairing':str(direct),'selected_parts':selected,
                       'candidate_value_gradient_residuals':list(map(str,residuals)),
                       'direct_pairing_discrepancy':str(abs(direct-expected)),
                       'antiprism_aggregate':str(aggregate),'pointwise_controls':controls,
                       'column':list(map(str,column))})
    paths=[Path(__file__),Path(args.functional),rootpath,Path('cases/N16/experiments/tetra_model.py'),
           Path('cases/N16/experiments/probe_stationary_coulomb.py'),
           Path('cases/N16/experiments/prepare_stationary_coulomb.py'),Path('numerics/tp_core.py'),Path('numerics/pipeline2.py')]
    report={'N':16,'D':15,'alpha':str(alpha),'beta':str(beta),'determinant':str(det),
            'tuning_determinant_enclosure':str(dd),'alpha_enclosure':str(aa),'beta_enclosure':str(bb),
            'tuning_denominator_and_signs_verified':True,'tuned_field_residual':str(field_residual),
            'field':'t^5-alpha*t^3-beta*t^2','threshold':'89/100','results':output,
            'global_optimality_proved':False,'numerical_diagnostic_only':True,'elapsed_seconds':time.time()-started,
            'source_sha256':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}
    Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(report,results=[{k:v for k,v in row.items() if k!='column'} for row in output]),indent=2),flush=True)


if __name__=='__main__':main()
