"""Generate the order checks joining the source patches to the verified frontier."""
import re
from small import *
from frontier import key
from generate import chosen
from collections import Counter
import math
folder=src/'Certificates/Fan'
def allkeys():
    k=chosen()
    idx=defaultdict(list)
    for i,name in enumerate(k):
        n,a,c=pat_of_key(name)
        idx[n,tri0(a),c].append(i)
    return idx
def tri0(a):return sum((r&((1<<j)-1))<<(j*(j-1)//2)for j,r in enumerate(a))
def tables(i):
    f=src/f'Certificates/Graph/Prefix11/R{i}/Data.lean'
    payload=f.read_text()
    keys={}
    for pos,n,v in re.findall(r'def b(\d+) : Bank := ⟨(\d+), hex% "([0-9a-f]+)"⟩',payload):
        rows=[];u=int(v,16)
        for k in range(int(n)):
            e=u&((1<<80)-1)
            rows.append((e&31,e>>21,(e>>5)&65535))
            u>>=80
        assert u==0
        keys[int(pos)]=rows
    return keys
if __name__=='__main__':
    d=allkeys();print(len(d),'keys',Counter(map(len,d.values())))
    for i in [0,1,2,3,5]:
        banks=tables(i)
        print(i,[(len(v),sum(x[0]==11 for x in v))for v in banks.values()])
        for v in banks.values():
            for n,g,c in v:
                if n==11:assert (n,g,c) in d
