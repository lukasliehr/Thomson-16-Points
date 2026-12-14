"""Compress witness sets by masking out all unused attachment labels."""
from pathlib import Path
import gzip,sys
import collections
from functools import lru_cache

here=Path(__file__).parent
def read(path):
    d=None
    with gzip.open(path,'rt')as f:
        for line in f:
            if line.startswith("S "):
                if d:yield d
                _,id,root=line.split()
                d=dict(id=int(id),root=root,layers={},bad={})
            elif line.startswith("L "):
                _,idx,n=map(str,line.split())
                rows=[]
                d['layers'][int(idx)]=rows
            elif line.startswith("B "):
                _,id,k=line.split()
                d['bad'][int(id)]=k
            else:
                x=line.split()
                n=int(x[0]); c=int(x[1])
                a=tuple(map(int,x[2:2+n]))
                witnesses=[]if x[-1]=="E"else list(zip(map(int,x[n+2::2]),map(int,x[n+3::2])))
                if witnesses:assert len(witnesses)==1+2**(n-c.bit_count()-1)
                rows.append((a,c,witnesses))
    if d:yield d

@lru_cache(None)
def cube(f,m,v):
    x=1<<v
    for j in range(f):
        if not m>>j&1:x|=x<<(1<<j)
    return x

@lru_cache(4096)
def exposed(f,perm):
    seen=0
    while perm:
        seen|=1<<(perm&15)
        perm>>=4
    return (seen>>2)&((1<<f)-1)

def compress(f,entries):
    full=(1<<f)-1
    seen={}
    for i,(tag,perm) in enumerate(entries):
        mask=exposed(f,perm) if tag<0 else full
        seen.setdefault((mask,mask&i),(tag,perm,i))
    groups=[]
    pending=(1<<(1<<f))-1
    items=[(cube(f,m,v),m,tag,perm,i) for (m,v),(tag,perm,i) in seen.items()]
    for sets,m,tag,perm,i in sorted(items,key=lambda q:q[1].bit_count()):
        if sets&pending:
            groups.append((sets&pending,m,tag,perm,i))
            pending&=~sets
    assert pending==0
    return groups

def main():
    stats=collections.Counter()
    for d in read(here/'front/trace11.gz'):
        c=collections.Counter()
        for level,rows in d['layers'].items():
            for a,b,w in rows:
                if not w:continue
                f=len(a)-b.bit_count()-1
                groups=compress(f,w[1:])
                c[len(a),'candidate']+=len(w)
                c[len(a),'compressed']+=len(groups)+1
                c[len(a),'parents']+=1
                c[len(a),'keep']+=sum(i>=0 for i,p in w)
        stats.update(c)
        print(d['id'],[(n,sum(v for (k,key),v in c.items()if key==n)) for n in ('parents','candidate','compressed','keep')],flush=True)
    for k in range(5,11):
        print(k,{n:stats[k,n]for n in ('parents','candidate','compressed','keep')})

if __name__=="__main__":main()
