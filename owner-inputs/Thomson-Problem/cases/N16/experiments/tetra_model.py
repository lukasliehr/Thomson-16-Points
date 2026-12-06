"""Exact two-parameter tetrahedral family for the N=16 candidate.

The four fixed vertices have sign product +1. The other twelve form the
orbit of (a,b,c) under cyclic coordinate permutations and even sign changes,
where (a,b,c)=(1,u,v)/sqrt(1+u^2+v^2).
"""
from collections import Counter

N=16
SIGNS=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
LABELS=('tet',)+tuple('cross%d'%i for i in range(4))+tuple('half%d'%i for i in range(3))+tuple('third%d'%i for i in range(4))
MINUS_ONE=None
COUNTS=(6,)+(12,)*4+(6,)*3+(12,)*4
DESCRIPTIONS=tuple((shift,s) for shift in range(3) for s in SIGNS)

def seed(sqrt,u,v):
    a=1/sqrt(1+u*u+v*v)
    return a,u*a,v*a

def points(sqrt,u,v):
    a=seed(sqrt,u,v);r3=sqrt(3*(u*0+1))
    return [tuple(x/r3 for x in s) for s in SIGNS]+[
        tuple(s[j]*a[(j+shift)%3] for j in range(3)) for shift,s in DESCRIPTIONS]

def node_values(sqrt,u,v):
    a,b,c=seed(sqrt,u,v);r3=sqrt(3*(u*0+1))
    return dict(zip(LABELS,[-(u*0+1)/3]+
        [(s[0]*a+s[1]*b+s[2]*c)/r3 for s in SIGNS]+
        [2*x*x-1 for x in (a,b,c)]+
        [s[0]*a*b+s[1]*b*c+s[2]*c*a for s in SIGNS]))

def energy(sqrt,u,v):
    vals=node_values(sqrt,u,v)
    return sum(n/sqrt(2-2*vals[l]) for l,n in zip(LABELS,COUNTS))

def label_table():
    T=[[None]*16 for _ in range(16)]
    for i in range(16):
        for j in range(i):
            if i<4:label='tet'
            elif j<4:
                shift,s=DESCRIPTIONS[i-4];coef=[0]*3
                for d in range(3):coef[(d+shift)%3]+=s[d]*SIGNS[j][d]
                label='cross%d'%SIGNS.index(tuple(coef))
            else:
                ki,si=DESCRIPTIONS[i-4];kj,sj=DESCRIPTIONS[j-4]
                q=Counter()
                for d in range(3):q[tuple(sorted(((d+ki)%3,(d+kj)%3)))]+=si[d]*sj[d]
                if ki==kj:
                    diag=tuple(q[(d,d)] for d in range(3))
                    assert sorted(diag)==[-1,-1,1]
                    label='half%d'%diag.index(1)
                else:
                    off=(q[(0,1)],q[(1,2)],q[(0,2)])
                    label='third%d'%SIGNS.index(off)
            T[i][j]=T[j][i]=label
    actual=Counter(T[i][j] for i in range(16) for j in range(i))
    assert actual==dict(zip(LABELS,COUNTS))
    return T

def symmetry_permutations():
    """Exact signed-coordinate action, checked independently of parameter values."""
    desc=[('fixed',s) for s in SIGNS]+[('moving',k,s) for k,s in DESCRIPTIONS]
    out=[]
    for shift,sign in DESCRIPTIONS:
        perm=[]
        for d in desc:
            if d[0]=='fixed':target=('fixed',tuple(sign[j]*d[1][(j+shift)%3] for j in range(3)))
            else:
                _,k,s=d
                target=('moving',(k+shift)%3,tuple(sign[j]*s[(j+shift)%3] for j in range(3)))
            perm.append(desc.index(target))
        out.append(perm)
    assert len({tuple(p) for p in out})==12
    T=label_table()
    assert all(T[p[i]][p[j]]==T[i][j] for p in out for i in range(16) for j in range(16))
    assert {p[0] for p in out}==set(range(4)) and {p[4] for p in out}==set(range(4,16))
    assert sum(p[0]==0 for p in out)==3 and sum(p[4]==4 for p in out)==1
    return out

class Jet:
    """Value, gradient and Hessian in two variables over any real scalar field."""
    def __init__(self,v,g=None,h=None):
        self.v=v;z=v*0;self.g=[z,z] if g is None else g
        self.h=[[z,z],[z,z]] if h is None else h
    def cast(self,y):return y if isinstance(y,Jet) else Jet(self.v*0+y)
    def __add__(self,y):
        y=self.cast(y);return Jet(self.v+y.v,[self.g[i]+y.g[i] for i in range(2)],[[self.h[i][j]+y.h[i][j] for j in range(2)] for i in range(2)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.v,[-x for x in self.g],[[-x for x in row] for row in self.h])
    def __sub__(self,y):return self+-self.cast(y)
    def __rsub__(self,y):return self.cast(y)+-self
    def __mul__(self,y):
        y=self.cast(y)
        return Jet(self.v*y.v,[self.g[i]*y.v+self.v*y.g[i] for i in range(2)],
                   [[self.h[i][j]*y.v+self.v*y.h[i][j]+self.g[i]*y.g[j]+self.g[j]*y.g[i] for j in range(2)] for i in range(2)])
    __rmul__=__mul__
    def unary(self,f,df,ddf):
        return Jet(f,[df*x for x in self.g],[[df*self.h[i][j]+ddf*self.g[i]*self.g[j] for j in range(2)] for i in range(2)])
    def inv(self):return self.unary(1/self.v,-1/(self.v*self.v),2/(self.v*self.v*self.v))
    def __truediv__(self,y):return self*self.cast(y).inv()
    def __rtruediv__(self,y):return self.cast(y)*self.inv()
    def sqrt(self,root):
        f=root(self.v);return self.unary(f,1/(2*f),-1/(4*f*self.v))

def energy_jet(root,u,v):
    z=u*0;o=z+1
    U=Jet(u,[o,z]);V=Jet(v,[z,o])
    return energy(lambda x:x.sqrt(root),U,V)
