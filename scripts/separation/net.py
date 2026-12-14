"""Generate midpoint splits, reduced controls and optional leaf trees."""
import math
from math import comb
from pathlib import Path
import numpy as np
from subprocess import Popen,PIPE
from functools import lru_cache

def apply3(A,M):
    for k in (0,1,2):
        A=np.moveaxis((np.moveaxis(A,k,-1)@M.T),-1,k)
    return A

@lru_cache(None)
def inverse(n,d):
    B=np.array([[comb(d,j)*comb(n-d,i-j)/comb(n,i) if j<=i else 0 for j in range(d+1)]for i in range(n+1)])
    Q=np.linalg.pinv(B)
    L=math.lcm(*(comb(n,i)for i in range(n+1)))
    H=np.array([[comb(d,j)*comb(n-d,i-j)*(L//comb(n,i))if j<=i else 0 for j in range(d+1)]for i in range(n+1)],dtype=object)
    return Q,H,L**3

def reduce(A,d=12):
    Q,H,L=inverse(len(A)-1,d)
    B=np.rint(apply3(A.astype(float),Q)).astype(np.int64)
    R=apply3(B.astype(object),H)
    loss=max(0,(np.max(R-L*A.astype(object))+L-1)//L)
    return B-loss,loss

def split(A,k):
    X=np.moveaxis(A,k,0)
    L=np.empty_like(X)
    R=np.empty_like(X)
    for i in range(len(X)):
        L[i]=X[0]
        R[-i-1]=X[-1]
        X=(X[:-1]+X[1:])>>1
    return np.moveaxis(L,0,k),np.moveaxis(R,0,k)

def subs(A,depth=6,h=0):
    if h==depth:
        yield A
    else:
        for B in split(A,h%3):
            yield from subs(B,depth,h+1)

class Search:
    def __init__(self,path):
        self.p=Popen([str(path)],stdin=PIPE,stdout=PIPE)
    def __call__(self,A):
        self.p.stdin.write(A.astype('<i8').tobytes(order='F'))
        self.p.stdin.flush()
        n=int.from_bytes(self.p.stdout.read(4),'little')
        return np.frombuffer(self.p.stdout.read(n*4),dtype='<u4')
