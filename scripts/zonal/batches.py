"""Generate blocks of kernel-verified terminal certificates.

Use the same label order and split boundaries as the audited binary trees.
A cut of a large tree yields separately compiled subtrees. Their remaining
splits are recorded in the index for composition by a later Lean module.
"""
from pathlib import Path
import ctypes as C
import sys, gzip, json, struct, time, argparse, tempfile, subprocess
from fractions import Fraction as Q
from emit import edges, ordered, full, single, folder, root, evidence, pack, tags, table
from tables import boxes

HERE=Path(__file__).parent
def lit(x):return f'(hex% "{x:x}")'

def prepare(tmp):
    global lib
    path=Path(tmp)/'prices.so'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-fPIC','-shared',HERE/'prices.cpp','-o',path],check=True)
    lib=C.CDLL(str(path))
    lib.init.argtypes=[C.c_char_p]
    lib.init.restype=None
    lib.prices.argtypes=[C.c_char_p]*4
    lib.prices.restype=C.c_int
    lib.init(b''.join(c0.to_bytes(16,'little')+struct.pack('<5q',*c) for d in range(11)for c0,*c in table(d)))

def domain(key):
    if key.startswith('16.'):return tags(key)
    def cfg(s):
        return json.loads((evidence/'top30/cfg'/(s+'.json')).read_text())
    base=tags(cfg(key[:4]+'-whole')['meta']['key'])
    cuts=cfg(key)['pair_bounds']
    for p,(i,j)in enumerate(edges):
        lo,hi=boxes[base[p]]
        x,y=map(Q,cuts[f'{i},{j}'])
        base[p]=boxes.index((max(lo,x),min(hi,y)))
    return base

class Node:
    def __init__(self,f,ranges,flat=False):
        self.ranges=ranges
        self.r=pack(ordered([l+32*(u-1)for l,u in ranges]),10)
        if flat or (p:=f.read(1)[0])==120:
            self.data=f.read(672)
            assert len(self.data)==672
            self.n=1
        else:
            assert p<120
            self.i,self.j=edges[p]
            self.m=f.read(1)[0]
            l,h=ranges[p]
            assert l<self.m<h
            child=lambda a,b:Node(f,ranges[:p]+[(a,b)]+ranges[p+1:])
            self.left=child(l,self.m)
            self.right=child(self.m,h)
            self.n=self.left.n+self.right.n

def records():
    import io
    for name in ['fast','additional','additional-trees','additional-end','second','third','fourth','slabs','g004','g007','extra']:
        if name in ['fast','additional']:
            for key,buf in single(name):
                yield key,Node(io.BytesIO(buf),full(),True)
        else:
            path=(root/'Certificates/Zonal/Source' if name=='extra' else folder)/(name+'.gz')
            with gzip.open(path,'rb')as f:
                if name=='extra':
                    assert f.readline()==b'N16-zonal-1\n'
                    while line:=f.readline():
                        key,d,h=line.decode().split()
                        assert d=='5'and h=='4'and f.read(5)==bytes([9,3,4,3,2])
                        yield key,Node(f,full(),True)
                else:
                    assert f.readline()==b'N16-zonal-branches-1\n'
                    while line:=f.readline():
                        yield line.decode().strip(),Node(f,full())
HEADER='''module
public import Certificates.Zonal.Grid
public import N16.Zonal.Tree
import CAPNumeral.Hex
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Zonal.Proofs
'''
class Group:
    def __init__(self,out,limit):
        self.out=out
        self.size=limit
        self.num=self.used=self.leaves=self.cases=0
        self.body=[]
        self.t0=time.monotonic()
    def flush(self):
        if not self.body:return
        p=self.out/f'B{self.num:05}.lean'
        s=HEADER+''.join(self.body)+'end N16.Zonal.Proofs\n'
        p.with_suffix('.tmp').write_text(s)
        p.with_suffix('.tmp').replace(p)
        if self.num%20==0:print(self.num,self.cases,self.leaves,round(time.monotonic()-self.t0,1),flush=True)
        self.num+=1
        self.used=0;self.body=[]
    def visit(self,t):
        if t.n>self.size:
            return [t.i,t.j,t.m,self.visit(t.left),self.visit(t.right)]
        if t.n+self.used>self.size:self.flush()
        self.cases+=1
        self.used+=t.n;self.leaves+=t.n
        prefix=f'r{self.cases}'
        b=lit(self.B)
        def walk(v,idx):
            name=prefix+idx
            r='full'if v.r==pack([992]*120,10)else lit(v.r)
            if v.n==1:
                buf=C.create_string_buffer(16*120)
                ret=lib.prices(v.data,self.tags,bytes(a for pair in v.ranges for a in pair),buf)
                if ret:raise ValueError((self.key,ret,name))
                p=pack((int.from_bytes(buf.raw[i:i+16],'little')for i in range(0,16*120,16)),77)
                f=int.from_bytes(v.data,'little')^int.from_bytes(b'\x00\x80'*336,'little')
                term=f'.leaf {r} {lit(f)} {lit(p)} (by decide +kernel)'
            else:
                x=walk(v.left,idx+'a');y=walk(v.right,idx+'b')
                term=f'.split {r} {v.i} {v.j} {v.m} (by decide) {x} {y}'
            private='private 'if idx else ''
            self.body.append(f'{private}theorem {name} : Closed grid {b} {r} :=\n  {term}\n')
            return name
        walk(t,'')
        return [self.num,self.cases]
    def row(self,key,t):
        self.key=key
        ids=domain(key)
        self.B=pack(ordered(ids),4)
        self.tags=bytes(ids)
        return [key,f'{self.B:x}',self.visit(t)]

def run(args):
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    batch=Group(out,args.size)
    keys=set()
    with (out.parent/'index.jsonl').open('w')as f:
        for i,(key,t)in enumerate(records()):
            if args.skip and i<args.skip:continue
            if args.limit and len(keys)>=args.limit:break
            assert key not in keys
            keys.add(key)
            print(json.dumps(batch.row(key,t),separators=(',',':')),file=f)
    batch.flush()
    print('done',batch.num,len(keys),batch.leaves,flush=True)
    if not (args.skip or args.limit):
        assert len(keys)==54410 and batch.leaves==264053

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--size',type=int,default=128)
    p.add_argument('--skip',type=int,default=0)
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory()as tmp:prepare(tmp);run(args)
