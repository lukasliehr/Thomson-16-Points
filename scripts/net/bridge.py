"""Generate exact nonnegative remainders for centred tensor Bernstein coefficients."""
from fractions import Fraction as Q
from math import comb,lcm
from pathlib import Path
import sys
import json

def pack(nums,bits):
    assert all(0<=n<1<<bits for n in nums)
    if bits%8==0:
        return int.from_bytes(b''.join(n.to_bytes(bits//8,'little')for n in nums),'little')
    return sum(x << (bits*i)for i,x in enumerate(nums))
def tensor(mon,d):
    L=lcm(*(comb(d,l)for l in range(d+1)))
    # coefficient of the Bernstein expansion of (2u-1)^j
    B=[[sum((-1)**(j-k)*comb(j,k)*2**k*comb(i,k)*(L//comb(d,k))for k in range(min(i,j)+1))for i in range(d+1)]for j in range(d+1)]
    a={(i,j,k):v for i,j,k,v in mon}
    assert all(0<=max(i,j,k)<=d and min(i,j,k)>=0 for i,j,k in a)
    for _ in range(3):
        data={}
        for (i,j,k),v in a.items():
            row=data.setdefault((j,k),[0]*(d+1))
            for h,b in enumerate(B[i]):row[h]+=v*b
        a={(j,k,i):v for (j,k),row in data.items()for i,v in enumerate(row)if v}
    return [a.get((i,j,k),0)for k in range(d+1)for j in range(d+1)for i in range(d+1)],L**3

def witness(mon,d,K,x,w,b,g=False):
    net,A=tensor(mon,d)
    n=(d+1)**3
    x=x>>(g*w*n)
    buf=(x&((1<<(w*n))-1)).to_bytes(w*n//8,"little")
    assert w%8==0
    rem=[c-A*K*(int.from_bytes(buf[i*w//8:(i+1)*w//8],"little")-(1<<b))for i,c in enumerate(net)]
    if min(rem)<0:raise ValueError(('net overestimates',min(rem)))
    bits=max(8,((max(rem).bit_length()+7)//8)*8)
    return A,bits,pack(rem,bits)
def pilot(path):
    j=json.loads(Path(path).read_text());d=j['d'];K=j['K'];N=j['N'];w=j['w'];b=j['b']
    x=int(j['x'],16);M=j['monomials']
    A,r,z=witness(M,d,K,x,w,b)
    n=(d+1)**3
    bound=(A*N<<(3*d))+(n*(A*K*((1<<w)+(1<<b))+(1<<r))<<(6*d))
    W=max(j['W'],bound.bit_length()+2)
    f=sum(c<<(W*(i+(d+1)*(j+(d+1)*k)))for i,j,k,c in M)%(1<<(W*n))
    print(d,W,bound.bit_length(),A,r,z.bit_length(),f.bit_length(),flush=True)
    Path(path).with_suffix('.probe.lean').write_text(f'''import N16.NetLink.Kernel
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open N16.NetLink
def P : CAP.Wsos.Params := ⟨{W},{d+1},{(d+1)**2},{n},{d},0,0,0,0,0,0,0,0,0,0⟩
def Q : Net := ⟨{d},{w},{b}⟩
def R : Lift := ⟨{A},{r},hex% "{z:x}"⟩
def x := hex% "{x:x}"
def f := hex% "{f:x}"
theorem test : bridge P Q x false f {N} {K} R = true := by decide +kernel
''')
if __name__=='__main__':pilot(sys.argv[1])
