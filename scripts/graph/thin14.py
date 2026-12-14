"""Greedy reduction of repeated card applications. 
The leaves of a terminal use only the orientations and rows that occur
in their original ticket list. The checker recomputes the complete set.
"""
from functools import lru_cache

@lru_cache(None)
def tables():
    from emit14 import blockers
    from cones import pat_of_key
    return [None]+[pat_of_key(k.split()[0])for k in blockers()]

def pair_bytes(v):
    return int.from_bytes((v&((1<<56)-1)).to_bytes(7,'little'),'big')|((v>>56&131071)<<56)

def lower(i,d):
    return ((i&~(2*d-1))>>1)|(i&(d-1))

@lru_cache(32768)
def exposed(v):
    id=v>>56
    if id>=8192:return 0x1fffffff
    n,a,c=tables()[id]
    def target(i):
        for h,d in enumerate([1,2,4,8,4,2,1]):
            if v>>(8*h+lower(i,d))&1:i^=d
        return i
    p=list(map(target,range(n)))
    used=sum(1<<i for i in p)
    closed=sum(1<<p[j]for j in range(n)if c>>j&1)
    def row(i):
        if closed>>i&1:return 16383
        if used>>i&1:return used&16383
        return closed&16383
    e=int((used&(3<<14))==3<<14 or bool(closed>>14))
    return row(14)|row(15)<<14|e<<28

def pack(n,masks,count,data,greedy=True):
    if not count:return 0,0
    inp=data.to_bytes(12*count,'little')
    choices={}
    raw=[]
    for i in range(0,len(inp),12):
        t=int.from_bytes(inp[i:i+12],'little')
        v=pair_bytes(t);k=t>>74
        if greedy:
            sample=(masks>>(16*(k%n))&16383)|((masks>>(16*(k%(n+1)))&16383)<<14)|((t>>73&1)<<28)
            raw.append(sample)
            choices[v]=sample
        else: choices[v]=0
    if greedy and len(choices)>1:
        pending=(1<<len(raw))-1
        groups=[]
        best={}
        for v,z in choices.items():
            m=exposed(v)
            support=sum((not ((x^z)&m))<<j for j,x in enumerate(raw))
            if support not in best: best[support]=v
        selections=[]
        while pending:
            group=max(best,key=lambda g:(pending&g).bit_count())
            assert group&pending
            selections.append(best[group])
            pending&=~group
    else: selections=list(choices)
    return len(selections),sum(v<<(73*i)for i,v in enumerate(selections))

if __name__=='__main__':
    from check14 import *
    total=0;old=0;plain=0
    from fast14 import condense
    import fast14
    for i,a,m,nt,data in readtickets():
        n,c=pack(len(m),sum(x<<(16*j)for j,x in enumerate(m)),nt,int.from_bytes(data,'little'))
        total+=n;old+=nt;plain+=condense(data)[0]
        if i==5000:break
    print(old,plain,total,flush=True)
