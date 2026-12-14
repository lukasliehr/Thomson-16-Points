"""Emit sharded, kernel-only proofs for trivariate Bernstein nets.

A is signed int64, shape (25,25,25,2), ordered as i,j,k,component.
Store the polynomial lower bound first and the lower bound for the
negative constraint second. Start Search once, compiled from net.cpp.
"""
from pathlib import Path
import math
import time
import numpy as np
from net import Search, reduce, split


def encode(A,w=80,b=61):
    assert A.dtype == np.int64 and w%8 == 0
    assert A.min() >= -(1<<b) and A.max() < (1<<b)
    return int.from_bytes(b''.join((int(v)+(1<<b)).to_bytes(w//8,'little')
                                   for v in A.ravel(order='F')),'little')


def direct(A):
    a,b=A[:,:,:,0],A[:,:,:,1]
    if a.min()>=0:
        return 1,0
    neg=(a<0)
    if np.any(b[neg]<=0):
        return None
    t=np.max(-a[neg]/b[neg])
    if t>2**17:return None
    den=int((2**18-2)/(1+t))
    num=math.ceil(den*t)
    if np.any(a.astype(object)*den+b.astype(object)*num<0):
        return None
    return den,num


def parse(stream):
    it=iter(stream.tolist())
    def one():
        a,b=next(it),next(it)
        if a:return 1,a,b
        l=one()
        r=one()
        return l[0]+r[0],b,l,r
    t=one()
    assert next(it,None) is None
    return t


def literal(t):
    if t[0]==1:
        return f'(.leaf {t[1]} {t[2]})'
    return f'(.fork {t[1]} {literal(t[2])} {literal(t[3])})'


class Proof:
    def __init__(self,search,chunk=128,max_depth=10,initial_depth=3,degree=12,w=80,b=61):
        self.search=search
        self.chunk=chunk
        self.max_depth=max_depth
        self.initial_depth=initial_depth
        self.degree=degree
        self.w=w
        self.b=b
        self.leaves=0
        self.nets=0
        self.decls=[]
        self.number=0

    def add(self,text):
        self.decls.append(text+'\n')

    def name(self):
        self.number+=1
        return f'x{self.number}'

    def split(self,label,p,axis):
        l,r=self.name(),self.name()
        self.add(f'noncomputable def {l} : Nat := {p}.split {axis} true {label}')
        self.add(f'noncomputable def {r} : Nat := {p}.split {axis} false {label}')
        return l,r

    def combine(self,label,p,axis,l,r):
        self.add(f'''theorem {label}_ok : Verified {p} {label} :=
  .fork {axis} (by decide +kernel) {l}_ok {r}_ok''')

    def tree(self,t,p,label):
        if t[0]<=self.chunk:
            self.leaves+=t[0]
            self.add(f'''theorem {label}_ok : Verified {p} {label} :=
  .done {literal(t)} (by decide +kernel)''')
        else:
            l,r=self.split(label,p,t[1])
            self.tree(t[2],p,l)
            self.tree(t[3],p,r)
            self.combine(label,p,t[1],l,r)

    def visit(self,A,label,depth):
        s=direct(A)
        if s:
            self.tree((1,*s),'full',label)
            return
        if depth>=self.initial_depth:
            p,pe=reduce(A[:,:,:,0],self.degree)
            g,ge=reduce(A[:,:,:,1],self.degree)
            Y=np.stack([p,g],-1)
            if Y.min()>=-(1<<self.b) and Y.max()<(1<<self.b):
                result=self.search(Y)
                if len(result):
                    self.nets+=1
                    m=self.name()
                    self.add(f'noncomputable def {m} : Nat := hex% "{encode(Y,self.w,self.b):x}"')
                    self.tree(parse(result),'small',m)
                    self.add(f'''theorem {label}_ok : Verified full {label} :=
  .lower small {m} (by decide +kernel) {m}_ok''')
                    return
            if depth>=self.max_depth:
                raise ValueError(f'No proof at depth {depth}, {label}, loss {pe}, {ge}')
        a=depth%3
        X,Y=split(A,a)
        l,r=self.split(label,'full',a)
        self.visit(X,l,depth+1)
        self.visit(Y,r,depth+1)
        self.combine(label,'full',a,l,r)

    def render(self,A,ns):
        n=A.shape[0]
        assert A.shape==(n,n,n,2)
        self.add(f'''module
public import N16.Separation.Net.Verified
import CAPNumeral.Hex

/-! # Verified control nets for {ns} -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace {ns}
open N16.Separation.Net

noncomputable def full : Params := ⟨{n-1},{self.w},{self.b}⟩
noncomputable def small : Params := ⟨{self.degree},{self.w},{self.b}⟩
noncomputable def root : Nat := hex% "{encode(A,self.w,self.b):x}"
''')
        self.visit(A,'root',0)
        self.add(f'end {ns}')
        return '\n'.join(self.decls)


def generate(A,path,ns,search,**kwargs):
    t=time.monotonic()
    p=Proof(search,**kwargs)
    text=p.render(A,ns)
    Path(path).write_text(text)
    print(ns,'leaves',p.leaves,'reduced',p.nets,'nodes',p.number+1,
          'bytes',len(text),'seconds',round(time.monotonic()-t,3),flush=True)
    return p
