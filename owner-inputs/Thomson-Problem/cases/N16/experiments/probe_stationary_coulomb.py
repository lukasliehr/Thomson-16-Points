"""Cheap maximal-degree Coulomb stationary-cut screen for the N16 D14 dual.

Twelve interior contacts, certified cap .89. Linear/joint envelopes have
degree26; constant-field envelopes have degree27. One extra double node
in each envelope is scanned independently. No SDP is solved.
"""
import argparse,hashlib,json,time
from fractions import Fraction as F
from pathlib import Path
import mpmath as mp
from pipeline2 import hermite_coeffs,phi_derivs
from tp_core import ONE,U,V,T,padd,pmul,pscale,sorted_triples,sym_rows
import tetra_model as model


def mono(axis,k):return {tuple(k if j==axis else 0 for j in range(3)):F(1)}


def derivative_interpolant(nodes):
    n=sum(m for _,m in nodes);A=mp.matrix(n,n);rhs=mp.matrix(n,1);row=0
    for t,m in nodes:
        values=phi_derivs(t,m)
        for j in range(m):
            for k in range(j,n):A[row,k]=mp.ff(k,j)*t**(k-j)
            rhs[row]=values[j+1];row+=1
    return list(mp.lu_solve(A,rhs))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('functional');ap.add_argument('localization');ap.add_argument('output')
    ap.add_argument('--saved-margin',type=float)
    ap.add_argument('--extra-nodes',nargs='+')
    args=ap.parse_args();started=time.time();mp.mp.dps=120
    data=json.loads(Path(args.functional).read_text());loc=json.loads(Path(args.localization).read_text())
    assert data['N']==loc['N']==16 and data['D']==14
    assert loc['pair_localization_checks_passed'] and loc['lower_certificate_verified']
    r=F(loc['strict_pair_dot_upper_bound']);cap=mp.mpf(r.numerator)/r.denominator
    rows=sorted_triples(28);y=dict(zip(rows,map(mp.mpf,data['functional'])));assert len(y)==len(rows)
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf('1e-105'))
    contacts=list(model.node_values(mp.sqrt,u,v).values());assert len(contacts)==12
    assert all(-1<t<cap for t in contacts)
    base=[(t,2) for t in contacts]
    extras=list(map(mp.mpf,args.extra_nodes or ('-0.9','-0.7','-0.5','-0.3','-0.1','0.1','0.3','0.5','0.65','0.75','0.85','0.93','0.97')))
    # Squared extra factors preserve the remainder sign even outside[-1,r].
    assert all(-1<t<1 and t!=cap and all(t!=s for s in contacts) for t in extras)
    envelopes=[]
    for eta in extras:
        low26=base+[(mp.mpf(-1),1),(eta,2)];up26=base+[(cap,1),(eta,2)]
        low27=base+[(mp.mpf(-1),2),(eta,2)];up27=base+[(mp.mpf(-1),1),(cap,1),(eta,2)]
        envelopes.append({'eta':str(eta),'L':hermite_coeffs(low26,26),'U':hermite_coeffs(up26,26),
                          'Ld':derivative_interpolant(low26),'Ud':derivative_interpolant(up26),
                          'Lc':hermite_coeffs(low27,27),'Uc':hermite_coeffs(up27,27)})
    pair=lambda p:mp.fsum(c*y[e] for e,c in sym_rows(p).items())
    def weights(off,anchor,degree):
        return [pair(padd(pmul(mono(2,k),off),pscale(pmul(mono(0,k),anchor),F(1,7)))) for k in range(degree+1)]
    dot=lambda a,b:mp.fsum(x*z for x,z in zip(a,b))
    zero={};s=padd(U,V);d2=pmul(padd(U,V,-1),padd(U,V,-1))
    def joint_map(lam,sign,anchor):
        square=lambda p:pmul(p,p)
        if anchor=='domain':
            hp=pscale(square(padd(padd(ONE,U),pscale(ONE,lam))),F(1,4))
            hq=pscale(padd(padd(ONE,square(U),-1),pscale(ONE,lam*lam)),F(1,4))
        else:
            hp=pscale(square(padd(U,pscale(ONE,F(1,2)*(1+lam)))),F(1,2))
            hq=pscale(ONE,F(1,8)*(lam-1)**2)
        full=pscale(square(padd(s,pscale(ONE,lam))),F(1,4))
        correction=pscale(padd(d2,pscale(ONE,lam*lam),-1),F(1,4))
        if sign==1:
            parts={'U':(full,hp),'L':(correction,pscale(hq,-1)),'Ud':(zero,zero),'Ld':(pscale(d2,-1),zero)}
        else:
            parts={'U':(pscale(correction,-1),hq),'L':(pscale(full,-1),pscale(hp,-1)),
                   'Ud':(d2,zero),'Ld':(zero,zero)}
        return {name:weights(*polys,26) for name,polys in parts.items()}
    maps={(anchor,sign):[joint_map(F(lam),sign,anchor) for lam in (0,1,-1)]
          for anchor in ('domain','square') for sign in (1,-1)}
    alpha_weights=weights(ONE,zero,27);beta_weights=weights(padd(ONE,T),zero,27)
    constant_maps={sign:(weights(pscale(s,F(sign,2)),padd(ONE,U) if sign==1 else zero,27),
                         weights(pscale(s,F(sign,2)),pscale(padd(ONE,U),-1) if sign==-1 else zero,27))
                   for sign in (1,-1)}
    best={};screens=0
    for hi in envelopes:
      for lo in envelopes:
        chosen={'U':hi['U'],'Ud':hi['Ud'],'L':lo['L'],'Ld':lo['Ld']}
        meta={'upper_extra_node':hi['eta'],'lower_extra_node':lo['eta']}
        for (anchor,sign),triplet in maps.items():
            p0,pp,pm=[sum(dot(chosen[name],w) for name,w in m.items()) for m in triplet]
            c1=(pp-pm)/2;c2=(pp+pm)/2-p0
            key=f'joint-{anchor}-{sign}'
            value=(p0+c2-mp.sqrt((p0-c2)**2+c1*c1))/2
            assert c1!=0
            lam=2*(value-p0)/c1
            item=dict(meta,family='joint',anchor=anchor,sign=sign,envelope_degree=26,
                      normalized_matrix_eigenvalue=str(value),lambda_parameter=str(lam),
                      finite_ray_pairing=str(p0+c1*lam+c2*lam*lam),
                      quadratic_coefficients=list(map(str,(p0,c1,c2))),linear_pairing=str(p0),
                      quadratic_unbounded_below=bool(c2<0))
            if key not in best or value<best[key][0]:best[key]=(value,item)
            bounded_lambdas=[mp.mpf(-4),mp.mpf(0),mp.mpf(4)]
            if c2>0 and -4<-c1/(2*c2)<4:bounded_lambdas.append(-c1/(2*c2))
            bounded_lambda=min(bounded_lambdas,key=lambda x:p0+c1*x+c2*x*x)
            bounded_value=p0+c1*bounded_lambda+c2*bounded_lambda**2
            bounded_item=dict(meta,family='joint_bounded_lambda',anchor=anchor,sign=sign,envelope_degree=26,
                              lambda_parameter=str(bounded_lambda),dual_pairing=str(bounded_value))
            bounded_key=f'joint-bounded-{anchor}-{sign}'
            if bounded_key not in best or bounded_value<best[bounded_key][0]:best[bounded_key]=(bounded_value,bounded_item)
            linear_key=f'linear-{anchor}-{sign}'
            linear=dict(meta,family='linear',anchor=anchor,sign=sign,envelope_degree=26,dual_pairing=str(p0))
            if linear_key not in best or p0<best[linear_key][0]:best[linear_key]=(p0,linear)
            screens+=1
        difference=[a-b for a,b in zip(hi['Uc'],lo['Lc'])]
        alpha,beta=dot(difference,alpha_weights),dot(difference,beta_weights)
        for sign,(wu,wl) in constant_maps.items():
            key=f'constant-{sign}';basevalue=dot(hi['Uc'],wu)+dot(lo['Lc'],wl)
            scales=list(map(mp.mpf,('0.5','1','2','4')))
            if alpha>0 and beta>0:scales.append(mp.sqrt(2*beta/alpha))
            scale=min(scales,key=lambda z:basevalue+alpha*z/4+beta/(2*z))
            value=basevalue+alpha*scale/4+beta/(2*scale)
            item=dict(meta,family='constant',sign=sign,envelope_degree=27,
                      scale=str(scale),dual_pairing=str(value),alpha=str(alpha),beta=str(beta),
                      unbounded_scale=bool(alpha<0 or beta<0))
            if key not in best or value<best[key][0]:best[key]=(value,item)
            screens+=1
    output={key:item for key,(value,item) in best.items()}
    # Independently expand each retained finite proposal before pairing.
    # This checks the functional-weight shortcut and exports solver columns.
    univariate=lambda coeffs,axis:{tuple(k if j==axis else 0 for j in range(3)):c
                                  for k,c in enumerate(coeffs) if c}
    byeta={e['eta']:e for e in envelopes}
    def expanded_column(item,lambda_override=None):
        hi,lo=byeta[item['upper_extra_node']],byeta[item['lower_extra_node']]
        sign=item['sign'];constant=item['family']=='constant'
        up,lp=(hi['Uc'],lo['Lc']) if constant else (hi['U'],lo['L'])
        Ut,Lt=univariate(up,2),univariate(lp,2);Uu,Lu=univariate(up,0),univariate(lp,0)
        if constant:
            scale=mp.mpf(item['scale'])
            majorant=padd(pscale(ONE,scale/4),pscale(padd(ONE,T),1/(2*scale)))
            off=padd(pmul(padd(Ut,Lt,-1),majorant),pscale(pmul(padd(Ut,Lt),s),F(sign,2)))
            anchor=pmul(padd(ONE,U),Uu if sign==1 else pscale(Lu,-1))
        else:
            lam=mp.mpf(item.get('lambda_parameter','0')) if lambda_override is None else mp.mpf(lambda_override)
            S=pscale(pmul(padd(s,pscale(ONE,lam)),padd(s,pscale(ONE,lam))),F(1,4))
            if sign==1:
                psi=padd(pscale(univariate(lo['Ld'],2),2),pscale(Lt,F(1,2)),-1)
                off=padd(padd(pmul(Ut,S),pscale(Lt,lam*lam/4),-1),pscale(pmul(psi,d2),F(1,2)),-1)
            else:
                psi=padd(pscale(univariate(hi['Ud'],2),2),pscale(Ut,F(1,2)),-1)
                off=padd(padd(pscale(pmul(psi,d2),F(1,2)),pscale(Ut,lam*lam/4)),pmul(Lt,S),-1)
            if item['anchor']=='domain':
                term=padd(padd(ONE,U),pscale(ONE,lam));hp=pscale(pmul(term,term),F(1,4))
                hq=pscale(padd(padd(ONE,pmul(U,U),-1),pscale(ONE,lam*lam)),F(1,4))
            else:
                term=padd(U,pscale(ONE,(1+lam)/2));hp=pscale(pmul(term,term),F(1,2));hq=pscale(ONE,(lam-1)**2/8)
            anchor=padd(pmul(Uu,hp),pmul(Lu,hq),-1) if sign==1 else padd(pmul(Uu,hq),pmul(Lu,hp),-1)
        polynomial=sym_rows(padd(off,pscale(anchor,F(1,7))))
        assert max(map(sum,polynomial))<=28
        return [polynomial.get(e,mp.mpf(0)) for e in rows]
    for item in output.values():
        column=expanded_column(item)
        direct=mp.fsum(c*y[e] for c,e in zip(column,rows))
        expected=mp.mpf(item.get('dual_pairing',item.get('finite_ray_pairing')))
        discrepancy=abs(direct-expected);assert discrepancy<mp.mpf('1e-90')
        item.update(direct_expanded_pairing=str(direct),direct_pairing_discrepancy=str(discrepancy),
                    column=list(map(str,column)))
        if item['family']=='joint':
            z,p,m=[expanded_column(item,k) for k in (0,1,-1)]
            item['quadratic_columns']=[list(map(str,col)) for col in
                                       (z,[(a-b)/2 for a,b in zip(p,m)],
                                        [(a+b)/2-c for a,b,c in zip(p,m,z)])]
    sources=[args.functional,args.localization,str(rootpath),'cases/N16/experiments/probe_stationary_coulomb.py',
             'cases/N16/experiments/tetra_model.py','numerics/pipeline2.py','numerics/tp_core.py']
    report={'N':16,'D':14,'threshold':str(r),'decimal_precision':mp.mp.dps,
            'candidate_contact_count':12,'extra_node_grid':list(map(str,extras)),
            'screened_families':screens,'best':output,'saved_baseline_margin':data.get('saved_margin',args.saved_margin),
            'normalizations':{'constant':'twice the first variation','linear_joint':'first variation'},
            'source_sha256':{p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sources},
            'stationary_configurations_only':True,'global_optimality_proved':False,
            'rigorous_infeasibility_proved':False,'elapsed_seconds':time.time()-started}
    Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
    compact=dict(report,best={k:{a:b for a,b in item.items() if a not in ('column','quadratic_columns')} for k,item in output.items()})
    print(json.dumps(compact,indent=2))


if __name__=='__main__':main()
