"""Generate certified control nets for the affine count and crossing estimates.

Requires the reference inputs, NumPy and python-flint. Pass the compiled
search proposer as the first argument. Control coefficients are rounded
down to the largest fitting common dyadic scale.
"""
from pathlib import Path
import math,sys,os,json
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
root=Path(__file__).resolve().parents[2]
hist=root/'Certificates/Reference'
sys.path[:0]=[str(root/'scripts/separation'),str(hist/'smaller/bounds'),str(hist/'reduction/degree')]
from netproof import Search,generate
import check as ck
import check_stats as stats
import check_cross as crossing
import check_faces as faces
from fractions import Fraction as Q
src=hist/'smaller/bounds/certs'
dest=root/'Certificates/Estimates'
groups=['m36','h1','m37h','quadrilaterals','pentagon-a','pentagon-b','no-crossing']
labels=['Edges','Excess','Pentagon','Quad','First','Second','Crossing']
def types(i):
    return range(4) if i<6 else list(crossing.COUNTS)
def polys(i):
    file=src/(groups[i]+'.json')
    cls=stats.Counts if i<3 else faces.Face if i<6 else crossing.Four
    obj=cls(file)
    for t in types(i):
        P,G=obj.polynomial(t)
        yield t,P,G
def net(p):
    cs,den=ck.tensor(p)
    e=52
    a=max(abs(z)for z in cs)
    while a<<e >= den<<61:e-=1
    return np.array([int((t<<e)//den) for t in cs],dtype=np.int64).reshape((25,)*3),e
def run(i,engine):
    search=Search(engine)
    out=dest/labels[i]
    out.mkdir(exist_ok=True,parents=True)
    for t,P,G in polys(i):
        ns='N16.Estimates.'+labels[i]+'.Box'+str(t)
        A,e=net(P)
        B,f=net(-G)
        print(ns,'scale',e,f,'peak',abs(A).max(),flush=True)
        data=np.stack([A,B],-1)
        p=generate(data,out/('Box'+str(t)+'.lean'),ns,search,chunk=60,max_depth=16)
        fpath=out/("Box"+str(t)+".lean")
        fpath.write_text(fpath.read_text().replace("\ndef ","\nnoncomputable def "))
if __name__=='__main__':
    run(int(sys.argv[2]),sys.argv[1])
