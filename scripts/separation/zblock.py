"""Pack class factors for N16.Legendre.Kernel.

z[k][a][column] is an unscaled integer. Omitted degrees have zero rank.
Pass q to pad the input with additional zero rows, including a dummy class.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from operator import index

@dataclass(frozen=True)
class Blocks:
    q: int
    rb: int
    wG: int
    blocks: tuple

def pack(xs,bits):
    bias=1<<(bits-1)
    assert all(-bias<=x<bias for x in xs)
    return sum((x+bias)<<(bits*i) for i,x in enumerate(xs))

def make(z,q=None):
    if isinstance(z,Blocks):
        if q is None or q==z.q:return z
        raise ValueError("class count changed")
    if any(v<1 or v>12 for v in z):
        raise ValueError("degrees must be in 1..12")
    n=max((len(rows)for rows in z.values()),default=0)
    if q is None:q=n
    if not q>=n:raise ValueError("too few classes")
    matrices=[]
    maxabs=0
    for k in range(1,13):
        X=z.get(k,[])
        r=len(X[0])if len(X)else 0
        if not all(len(row)==r for row in X):raise ValueError("ragged matrix")
        M=[[index(v) for v in row]for row in X]+[[0]*r for _ in range(q-len(X))]
        cols=[list(c)for c in zip(*M)]if M else []
        if r:maxabs=max(maxabs,max(abs(x)for row in M for x in row))
        gram=[sum(x*y for x,y in zip(M[i],M[j]))for j in range(q)for i in range(q)]
        matrices.append((cols,gram))
    rb=maxabs.bit_length()+1
    maxrank=max(len(cols)for cols,gram in matrices)
    wG=max(2,2*rb-1+maxrank.bit_length())
    return Blocks(q,rb,wG,tuple((tuple(pack(col,rb)for col in cols),pack(gram,wG))for cols,gram in matrices))

def emit(z,q=None):
    b=make(z,q)
    def hx(x):return f'hex% "{x:x}"' if x>65535 else str(x)
    body=',\n    '.join('⟨['+', '.join(map(hx,cols))+'], '+hx(G)+'⟩'for cols,G in b.blocks)
    return f'⟨{b.q}, {b.rb}, {b.wG},\n   [{body}]⟩'

def coeff_table():
    P=[[Q(1)],[Q(0),Q(1)]]
    for k in range(1,12):
        P.append([Q((2*k+1)*u-k*v,k+1)for u,v in zip([0]+P[k],P[k-1]+[0,0])])
    return [[(k,int(8192*P[k][l]))for k in range(max(l,1),13)if P[k][l]]for l in range(13)]

COEFF=coeff_table()

def entry(z,a,b,k):
    n=z.blocks[k-1][1]
    return (n>>((a+z.q*b)*z.wG)&((1<<z.wG)-1))-(1<<(z.wG-1))

def coeff(z,a,b,j):
    z=make(z)
    return sum(c*entry(z,a,b,k)for k,c in COEFF[j])if 0<=j<13 else 0
def pos(z,a,b,j):return max(0,coeff(z,a,b,j))
def neg(z,a,b,j):return max(0,-coeff(z,a,b,j))
def traceCost(z,q,n):
    z=make(z,q)
    return 4096*sum((n(a)if callable(n)else n[a])*sum(entry(z,a,a,k)for k in range(1,13))for a in range(q))
