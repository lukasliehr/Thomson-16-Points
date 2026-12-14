"""Diagnostic graph-count screen under the existing zero-loss certificates.
Does not presume H nonnegative or an Euler upper bound on the edge count.
"""
from pathlib import Path
import json
from fractions import Fraction as Q
from paths import original


def table():
    d=original('smaller/bounds/certs')
    bounds=[]
    for name in ['quadrilaterals','pentagon-a','pentagon-b','m36','n4','h1','n4h','m37h','m43h']:
        j=json.loads((d/(name+'.json')).read_text())
        s=1<<j['scale']
        B=560*Q(j['constant'],s)-16*sum(Q(v*v,s*s)for v in j['zonal'])
        bounds.append((B,*[Q(v,s)for v in j['linear']]))
    target=Q('92.911655303')
    out={}
    for m in range(36,49):
        for h in range(-48,2):
            t=2*m-56+h
            if t<0 or 3*t>2*m:continue  # each edge is in at most two triangles
            ok=[]
            for n4 in range(17):
                n6=2*m-80+n4
                if n6<0 or n6+n4>16:continue
                if 3*t<n4+2*(16-n4-n6)+4*n6:continue
                w=n4+10*m-240
                if all(B-a*m-b*t-c*w-d<=target for B,a,b,c,d in bounds):ok.append(n4)
            if ok:out[m,h]=ok
    return out


if __name__=="__main__":
    q=table()
    print('H bounds',min(h for m,h in q),max(h for m,h in q))
    for m in range(36,49):
        print(m,'=>',[(j,max(v))for (i,j),v in q.items()if i==m])
