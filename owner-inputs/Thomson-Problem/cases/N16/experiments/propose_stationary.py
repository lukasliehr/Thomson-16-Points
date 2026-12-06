"""High precision stationary-root proposal; the separate verifier proves it."""
import argparse,json
import mpmath as mp
from tetra_model import energy_jet,energy,seed,node_values,LABELS,COUNTS

ap=argparse.ArgumentParser();ap.add_argument('output');args=ap.parse_args()
mp.mp.dps=120
f=lambda u,v:tuple(energy_jet(mp.sqrt,u,v).g)
u,v=mp.findroot(f,(mp.mpf('.368'),mp.mpf('-.267')),tol=mp.mpf('1e-110'))
scale=350;radius_power=300
center=[str(int(mp.nint(x*2**scale))) for x in (u,v)]
report={'N':16,'parameters':['u','v'],'center_scale':scale,'center':center,
        'radius_power':radius_power,'u':mp.nstr(u,110),'v':mp.nstr(v,110),
        'seed':[mp.nstr(x,100) for x in seed(mp.sqrt,u,v)],
        'energy':mp.nstr(energy(mp.sqrt,u,v),110),
        'nodes':{l:mp.nstr(t,60) for l,t in node_values(mp.sqrt,u,v).items()},
        'pair_multiplicities':dict(zip(LABELS,COUNTS)),'global_optimality_proved':False}
json.dump(report,open(args.output,'w'),indent=2);print(json.dumps(report,indent=2))
