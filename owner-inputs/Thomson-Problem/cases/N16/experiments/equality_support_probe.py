"""Bounded Arb support checks for a conditional N16 equality classification.

This does not establish the required sharp identity or full F0 kernel.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib,json
from pathlib import Path
import flint
from flint import arb,fmpq
import tetra_model as model


def main():
    if not __debug__:raise RuntimeError('Proof support checks require assertions enabled')
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('report');args=ap.parse_args()
    flint.ctx.prec=512;flint.ctx.threads=1
    path=Path('cases/N16/proofs/stationary-root.json');root=json.loads(path.read_text())
    radius=arb(fmpq(1,2**root['radius_power']))
    box=[arb(fmpq(int(n),2**root['center_scale']))+arb(0,1)*radius for n in root['center']]
    values=model.node_values(lambda x:arb(x).sqrt(),*box)
    assert all(-1<t<1 for t in values.values())
    assert all(not x.overlaps(y) for i,x in enumerate(values.values()) for y in list(values.values())[:i])
    table=model.label_table();profiles=[Counter(table[i][j] for j in range(16) if i!=j) for i in (0,4)]
    assert profiles[0]==dict(tet=3,**{f'cross{i}':3 for i in range(4)})
    assert profiles[1]==dict(**{f'cross{i}':1 for i in range(4)},**{f'half{i}':1 for i in range(3)},
                             **{f'third{i}':2 for i in range(4)})
    potentials=[sum(count/(2-2*values[label]).sqrt() for label,count in profile.items()) for profile in profiles]
    gap=potentials[1]-potentials[0];assert gap>arb(fmpq(1,10))
    points=model.points(lambda x:arb(x).sqrt(),*box)[4:]
    mirror=[(x,z,y) for x,y,z in points]
    undecided=[];separations=[]
    for i,x in enumerate(points):
      for j,y in enumerate(mirror):
        dot=sum(a*b for a,b in zip(x,y))
        assert dot<1
        for label,value in values.items():
            difference=dot-value
            if difference.contains(0):undecided.append([i,j,label,difference.str(40)])
            else:separations.append(abs(difference).lower())
    assert not undecided
    assert min(separations)>arb(fmpq(1,400))
    report={'N':16,'precision_bits':512,'candidate_profiles_verified':True,
            'profiles':[dict(p) for p in profiles],'vertex_potentials':list(map(lambda x:x.str(60),potentials)),
            'vertex_potential_gap':gap.str(60),'cross_chirality_pairs_checked':144,
            'all_cross_chirality_pair_dots_forbidden':not undecided,
            'undecided_comparisons':undecided,
            'minimum_proved_separation':min(separations).str(50),
            'strict_rational_potential_gap_lower_bound':'1/10',
            'strict_rational_cross_chirality_separation_lower_bound':'1/400',
            'conditional_on':'A sharp certificate with contact set12 and full two-profile F0 kernel',
            'global_optimality_proved':False,'uniqueness_proved':False,
            'source_sha256':{p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in
                             ('cases/N16/experiments/equality_support_probe.py','cases/N16/experiments/tetra_model.py',str(path))}}
    Path(args.report).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))


if __name__=='__main__':main()
