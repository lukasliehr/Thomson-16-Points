"""Reproduce the two auxiliary three-point witnesses without solving any SDP."""
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE.parent),str(HERE.parent/'typed'),str(HERE.parent/'separation')]
import nf,ordinary,emit
from nf import K

def load(label):
    f=json.loads(gzip.decompress((HERE/f'{label}.json.gz').read_bytes()))
    for key in ['box','bounds','Kpoly','shares','Y']:
        f[key]={tuple(x): list(map(Q,y)) if key=='bounds' else y for x,y in f[key]}
    f['last']={p:f['C']-1 for p in f['box']}
    f['pen']={p:None for p in f['box']}
    for group in f['types']:
        a,b,c=group['type']
        pairs=[(a,b),(a,c),(b,c)]
        for w in group['weights']:
            kind=w['kind']
            if kind=='det':w['gens']=[K.detGen]
            elif kind=='one':w['gens']=[]
            else:
                j=int(kind[2])
                iv=nf.ival(*f['bounds'][pairs[j]])
                w['gens']=[(K.loGen if kind.startswith('lo')else K.hiGen)(iv,*nf.VARS[j])]
    return f,{int(k):v for k,v in f['z'].items()}

def generate(label,write):
    f,z=load(label)
    leg=ordinary.legendre()
    f['signDepth']=30
    f['signPoly']={}
    for (i,j),poly in f['Kpoly'].items():
        val=list(poly)
        for k,r in z.items():
            h=8192*sum(x*y for x,y in zip(r[i],r[j],strict=True))
            val=nf.padd(val,[h*x for x in leg[k]])
        assert all(Q(x).denominator==1 for x in val)
        f['signPoly'][i,j]=list(map(int,val))
    cost=sum(f['n'][i]*x*x*4096 for r in z.values() for i,row in enumerate(r) for x in row)
    sp=f['sP']
    target=(92911655303*(1<<sp)+cost*10**9,10**9*(1<<sp))
    d=nf.build(f,group=16)
    print(label,'margin',float(d['bound']-Q(*target)),d['P'],flush=True)
    assert d['bound']>Q(*target)
    ns='N16.Graph.Fan.'+label
    data=ordinary.ordinary_body(d,target,z,ns)
    text=emit.module_text([data],'# Typed exclusion '+label)
    text=text.replace('import CAP.Transport.Hex','public import N16.Typed.Weights\nimport CAPNumeral.Hex')
    text=text.replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false')
    text=text.replace('python N11/ParallelResearch1/cert/emit.py','scripts/linktable/typed.py')
    path=ROOT/'Certificates/LinkTable'/(label+'.lean')
    if write:path.write_text(text)
    else:assert path.read_text()==text
if __name__=='__main__':
    for label in ('FourCommon','Chain'): generate(label,'--write' in sys.argv)
