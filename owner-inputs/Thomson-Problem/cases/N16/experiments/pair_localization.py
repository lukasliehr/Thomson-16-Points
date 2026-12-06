"""Exact N16 pair cutoff from the verified D8 lower certificate."""
import argparse,hashlib,json,subprocess,sys,tempfile,time
from fractions import Fraction as Q
from pathlib import Path
ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT/'numerics'), str(ROOT/'cases/N07/experiments')]
import flint
from flint import arb,fmpq
import tetra_model as model
from certificate_localization import mul,prove_positive


def main():
    if not __debug__:raise RuntimeError('Assertions must remain enabled')
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('report');args=ap.parse_args()
    start=time.time();flint.ctx.prec=384;flint.ctx.threads=1
    certpath=Path('cases/N16/certificates/lb_N16_D8.json');cert=json.loads(certpath.read_text())
    assert cert['N']==16 and cert['D']==8 and cert['format']=='Thomson-threepoint-lowerbound-v1'
    digest=hashlib.sha256(certpath.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix='n16-localization-') as tmp:
        report=Path(tmp)/'lower.json'
        subprocess.run([sys.executable,'numerics/lb_verify.py',str(certpath),str(report)],check=True)
        verified=json.loads(report.read_text())
        assert verified['inequality_checks_passed'] and verified['certificate_sha256']==digest
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    X=[arb(fmpq(int(n),2**root['center_scale'])) for n in root['center']]
    model.symmetry_permutations();nodes=model.node_values(lambda x:arb(x).sqrt(),*X)
    assert all(-1<t<1 for t in nodes.values())
    energy=model.energy(lambda x:arb(x).sqrt(),*X)
    upper=Q('92.911655303');assert energy<arb(fmpq(upper.numerator,upper.denominator))
    decode=lambda q:Q(int(q[0]),int(q[1]));H=list(map(decode,cert['H']))
    lower=120*decode(cert['c']);gap=upper-lower;assert gap>0
    K=list(H);K[0]+=gap;P=[-x for x in mul([Q(2),Q(-2)],mul(K,K))];P[0]+=1
    found=False
    for n in range(66,100):
        r=Q(n,100)
        if sum(c*r**k for k,c in enumerate(P))<=0:continue
        try:cells,splits,depth=prove_positive(P,r,Q(1))
        except ArithmeticError:continue
        found=True;break
    assert found
    sources=['cases/N16/experiments/pair_localization.py',str(certpath),str(rootpath),
             'cases/N16/experiments/tetra_model.py','cases/N07/experiments/certificate_localization.py',
             'numerics/lb_verify.py','numerics/tp_core.py']
    result={'N':16,'pair_localization_checks_passed':True,'lower_certificate_verified':True,
            'certificate_sha256':digest,'exact_upper_bound':str(upper),'exact_lower_bound':str(lower),
            'exact_defect_budget':str(gap),'witness_energy_enclosure':energy.str(100),
            'strict_pair_dot_upper_bound':str(r),'excluded_dot_interval':[str(r),'1'],
            'positive_cells':cells,'bernstein_subdivisions':splits,'maximum_depth':depth,
            'source_sha256':{p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sources},
            'global_optimality_proved':False,'elapsed_seconds':time.time()-start}
    Path(args.report).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))


if __name__=='__main__':main()
