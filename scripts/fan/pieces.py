"""Generate bounded-memory Lean subtrees for the large continuation proofs.

The simulator only proposes starting records. Each join of two subtrees
requires kernel equality of the complete record, including the bitset D.
"""
from small import *
from thin14 import pack as compress
from functools import lru_cache
import sys,time
sys.path.insert(0,str(src/'scripts/linktable'))
from search import tables
sys.setrecursionlimit(100000)
dir_large=src/'Certificates/Fan/Long'
modules=prefix.replace('Fan.Cleared','Fan.Piece')

@lru_cache(maxsize=6)
def lut(rank):return tables(rank)
def bits(n):
    while n:
        j=(n&-n).bit_length()-1;yield j;n&=n-1
def pack_positions(x,ids):return sum(((x>>v)&1)<<i for i,v in enumerate(ids))
def tri(a):
    return sum((v&((1<<j)-1))<<(j*(j-1)//2)for j,v in enumerate(a))
def graphcode(a,ids):
    return sum(pack_positions(a[v],ids[:j])<<(j*(j-1)//2)for j,v in enumerate(ids))
def ones(n):return (1<<n)-1
@lru_cache(None)
def col(n,w):
    return (ones(1<<n)//ones(2<<w)*ones(1<<w))<<(1<<w)
@lru_cache(maxsize=90000)
def lift(n,m,t):
    d=m.bit_count()
    if not t:return 0
    z=t* (ones(1<<n)//ones(1<<d))
    for j,w in reversed(list(enumerate(bits(m)))):
        if j==w:continue
        hi=z&col(n,j);lo=z^hi
        z=((lo|(lo<<(1<<j)))&~col(n,w))|((hi|(hi>>(1<<j)))&col(n,w))
    return z
@lru_cache(None)
def admissible(n):
    return sum(1<<s for s in range(1<<n) if n-11<=s.bit_count()<=6)
class State:
    __slots__='a','c','D','rank','n','forced','filtered'
    def __init__(self,a,c,D,r):
        self.a=a;self.c=c;self.D=D;self.rank=r;self.n=len(a)
        self.filtered=self.forced=None
    def compute(self,filter):
        T=lut(self.rank);n=self.n;Y=self.D&admissible(n);full=0
        for w,m in enumerate(self.a):
            ids=list(bits(m));d=len(ids)
            G=graphcode(self.a,ids)
            Z=pack_positions(self.c,ids) if d<6 else 0
            deg,_,_,_,next=T[d][G,Z]
            closed=self.c>>w&1
            q=deg&((1<<d)if closed else ones(d+17-n))
            assert q,(w,m,d,G,Z,deg)
            if q.bit_length()-1==d:full|=1<<w
            if filter:
                if closed:Y&=~col(n,w)
                else:
                    if (q&-q).bit_length()-1==d+16-n:Y&=col(n,w)
                    Y&=~col(n,w)|lift(n,m,next)
        self.forced=full
        if filter:self.filtered=Y
    def sub(self,tag,data):
        n,c,a,D=self.n,self.c,self.a,self.D
        if tag==4:
            self.compute(False); c=self.forced
        elif tag==5:
            self.compute(True);D=self.filtered
        elif tag==6:
            z=data[1]
            for i in range(data[0]):
                D&=~(1<<(z&16383));z>>=88
        elif tag==7:c|=1<<data[0]
        elif tag in [8,10]:
            m=data[1] if tag==8 else 0
            a=[v|(((m>>i)&1)<<n)for i,v in enumerate(a)]+[m]
            D|=D<<(1<<n)
        elif tag==11:D&=~(1<<data[1])
        else:raise ValueError(tag)
        return State(a,c,D,self.rank)
    def literal(self):
        R=sum(v<<(16*i)for i,v in enumerate(self.a))
        m=sum(x.bit_count()for x in self.a)//2
        t=sum((self.a[i]&v).bit_count()for v in self.a for i in bits(v))//6
        g=tri(self.a)
        return f'⟨⟨{self.n},{lit(g)},{self.c}⟩,⟨{lit(R)},{m},{t}⟩,{lit(self.D)}⟩'
class Part:
    __slots__='tag','data','children','effort','split','gaps'
    def __init__(self,reader,threshold):
        read=reader.take
        t=self.tag=read(1)
        if t==0:data=[];c=8
        elif t==1:data=[read(9)];c=1
        elif t==2:data=[read(3)];c=1
        elif t==3:data=[];c=1
        elif t==4:data=[];c=4
        elif t==5:data=[];c=12
        elif t==6:
            n=read(2);data=[n,read(n*11)];c=n*.6
        elif t==7:data=[read(1)];c=1
        elif t==8:data=[read(1),read(2)];c=1
        elif t==9:
            n=read(2);m=read(n*2);k=read(4)
            k,vs=compress(n,m,k,read(12*k))
            data=[n,m,k,vs];c=10+n*n*.001+k*.94
        elif t==10:data=[];c=1
        else:raise ValueError(t)
        self.data=data
        self.children=[Part(reader,threshold)for _ in range(2 if t==8 else int(4<=t<=7 or t==10))]
        self.gaps=False;self.split=False
        for h in sorted(self.children,key=lambda t:t.effort):
            if c+h.effort>threshold and h.effort>=threshold*.20:
                h.split=True;self.gaps=True
            else:
                c+=h.effort
                self.gaps|=h.gaps
        self.effort=c
    def render(self,S,join,program):
        if self.tag in (0,1,2,3) and program:return '(.leaf '+self.render(None,join,False)+')'
        op=['impossible','block','forbid','empty','propagate','filter','prune','close','split','finish','lone'][self.tag]
        if self.tag in [0,3]:return '.'+op
        args=['.'+op]+[lit(i)for i in self.data]
        for j,h in enumerate(self.children):
            T=S.sub(self.tag if not j else 11,self.data) if program and (h.gaps or h.split) else None
            if h.split:
                args.append(join(h,T))
            else:args.append(h.render(T,join,program))
        return '('+' '.join(args)+')'
def render(tree,k,i):
    a,e,c,R=key_data(k)
    n,adj,closed=pat_of_key(k)
    rank=ranks.index(ranked((i,k))//2)
    S=State(adj,closed,ones(1<<n),rank)
    lines=[]
    def join(h,T):
        code=h.render(T,join,True)
        j=len(lines);lab=f'piece{i}_{j}'
        ty='Piece '+str(rank)
        op='Piece.sound'
        lines.append(f'''private noncomputable def {lab}s : Snapshot := {T.literal()}
private noncomputable def {lab}p : {ty} := {code}
private theorem {lab} : Cleared {rank} {lab}s := {op} {lab}p (by decide +kernel)

''')
        return f'(.proven {lab}s (@{lab}))'
    code=tree.render(S,join,True)
    lines.append(f'''private noncomputable def pg{i} : Piece {rank} := {code}
theorem hit{i} : Excluded {rank} ⟨{n},{e},{c}⟩ :=
  Piece.discharge {lit(R)} pg{i} (by decide +kernel)
''')
    return ''.join(lines)
def page(keys,pg,threshold=1500,only=None,path=dir_large):
    path.mkdir(exist_ok=True,parents=True)
    reader=Words(gzip.decompress((inputs/f'Part{pg:04}.gz').read_bytes()))
    details=info(pg)
    while reader.pos<len(reader.data):
        i=reader.take(4)
        tree=Part(reader,threshold)
        if (only is not None and i not in only)or (only is None and small(details[i])):continue
        dest=path/f'L{i:05}.lean'
        body=render(tree,keys[i],i)
        dest.write_text(modules+body+suffix)
        print(i,weight(details[i]),len(body),body.count('private theorem'),flush=True)
if __name__=='__main__':
    keys=chosen()
    for pg in range(int(sys.argv[1]),int(sys.argv[2])):page(keys,pg)
