"""Numerical Gauss--Radau response from an exported N16 dual functional.

For D>=13, sharp minorants have the form H23+W24*q_(2D-24). A positive
Radau rule with endpoint -1 and D-12 interior nodes gives the support bound,
attained by the corresponding Hermite minorant. No SDP or SVD is run here.
All conclusions are numerical diagnostics, not certified obstructions.
"""
import argparse, hashlib, json, time
from pathlib import Path
import mpmath as mp
import tetra_model as model
from pipeline2 import hermite_coeffs
from tp_core import sorted_triples


def mul(p,q):
    result=[mp.mpf(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):result[i+j]+=a*b
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('functional');ap.add_argument('output')
    ap.add_argument('--dps',type=int,default=140);args=ap.parse_args();started=time.time();mp.mp.dps=args.dps
    data=json.loads(Path(args.functional).read_text());D=data['D'];assert data['N']==16 and D>=13
    m=D-12;rows=sorted_triples(2*D);y=dict(zip(rows,map(mp.mpf,data['functional'])));assert len(y)==len(rows)
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf(10)**(-args.dps+15))
    contacts=list(model.node_values(mp.sqrt,u,v).values());assert len(contacts)==12
    energy=model.energy(mp.sqrt,u,v);H=hermite_coeffs([(t,2) for t in contacts],23)
    fixed=hermite_coeffs([(mp.mpf(-1),2*D+1-24)]+[(t,2) for t in contacts],2*D)
    W=[mp.mpf(1)]
    for t in contacts:W=mul(W,[t*t,-2*t,mp.mpf(1)])
    def functional(coeff,energy_term=False):
        out=y[(0,0,0)]*(coeff[0]-(energy/120 if energy_term else 0))
        return out+mp.fsum(y[(0,0,j)]*coeff[j]/3 for j in range(1,len(coeff)))
    moments=[functional([mp.mpf(0)]*j+W) for j in range(2*m+1)]
    nu=[moments[j]+moments[j+1] for j in range(2*m)]
    H0=mp.matrix([[nu[i+j] for j in range(m)] for i in range(m)])
    H1=mp.matrix([[nu[i+j+1] for j in range(m)] for i in range(m)])
    eigen=[list(mp.eigsy(H0-H1,eigvals_only=True)),list(mp.eigsy(H0+H1,eigvals_only=True))]
    report={'N':16,'D':D,'decimal_precision':args.dps,'radau_interior_node_count':m,
            'free_minorant_degree':2*m,'fixed_minorant_pairing':str(functional(fixed,True)),
            'moments':list(map(str,moments)),'radau_localizer_eigenvalues':[[str(x) for x in ev] for ev in eigen],
            'global_optimality_proved':False,'rigorous_infeasibility_proved':False,'numerical_diagnostic_only':True}
    if min(x for ev in eigen for x in ev)>0:
        L=mp.cholesky(H0);Li=L**-1;J=Li*H1*Li.T
        etas=list(mp.eigsy((J+J.T)/2,eigvals_only=True))
        assert all(-1<t<1 for t in etas)
        assert all(abs(t-s)>mp.mpf(10)**(-args.dps//2) for t in etas for s in contacts)
        vweights=list(mp.lu_solve(mp.matrix([[t**j for t in etas] for j in range(m)]),mp.matrix(nu[:m])))
        weights=[w/(1+t) for w,t in zip(vweights,etas)]
        nodes=[mp.mpf(-1)]+etas;weights=[moments[0]-sum(weights)]+weights
        report['radau_weights_positive']=bool(min(weights)>0)
        report.update(radau_nodes=list(map(str,nodes)),radau_weights=list(map(str,weights)))
        if min(weights)>0:
            error=max(abs(moments[j]-mp.fsum(w*t**j for w,t in zip(weights,nodes))) for j in range(2*m+1))
            evaluate=lambda c,t:mp.polyval(c[::-1],t)
            support=functional(H,True)+mp.fsum(w*((2-2*t)**mp.mpf('-.5')-evaluate(H,t))/evaluate(W,t)
                                               for w,t in zip(weights,nodes))
            best=hermite_coeffs([(mp.mpf(-1),1)]+[(t,2) for t in contacts+etas],2*D)
            attained=functional(best,True)
            report.update(radau_moment_residual=str(error),all_minorants_support_bound=str(support),
                          attaining_hermite_functional=str(attained),attainment_discrepancy=str(abs(attained-support)),
                          best_response_coefficients=list(map(str,best)))
    paths=[Path(__file__),Path(args.functional),rootpath,Path('cases/N16/experiments/tetra_model.py'),
           Path('numerics/pipeline2.py'),Path('numerics/tp_core.py')]
    report['source_sha256']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    report['elapsed_seconds']=time.time()-started
    Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='best_response_coefficients'},indent=2),flush=True)


if __name__=='__main__':main()
