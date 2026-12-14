"""Decode the untrusted compressed extension witnesses into Lean proof programs."""
from pathlib import Path
import gzip,sys
from generate import chosen,src,pat_of_key,ranked
inputs=src/'Certificates/Fan/Source'
ranks=[368,375,382,383,391,460]
def lit(v):
    if v<65536:return str(v)
    return f'(hex% "{v:x}")'
def key_data(k):
    n,a,c=pat_of_key(k)
    e=sum((r&((1<<i)-1))<<(i*(i-1)//2) for i,r in enumerate(a))
    R=sum(r<<(16*i)for i,r in enumerate(a))
    return n,e,c,R
def graph(k):
    n,e,c,R=key_data(k)
    return f'⟨{n},{e},{c}⟩',lit(R)
class Words:
    def __init__(self,data):
        self.data=data;self.pos=0
    def take(self,n):
        j=self.pos
        self.pos+=n
        assert self.pos<=len(self.data)
        return int.from_bytes(self.data[j:j+n],'little')
    def term(self,keep=True):
        read=self.take
        parts=[]
        def go():
            h=read(1)
            if h==0:parts.append('.impossible')
            elif h==1:parts.append(f'(.block {lit(read(9))})')
            elif h==2:parts.append(f'(.forbid {read(3)})')
            elif h==3:parts.append('.empty')
            elif h==4:parts.append('(.propagate ');go();parts.append(')')
            elif h==5:parts.append('(.filter ');go();parts.append(')')
            elif h==6:
                m=read(2);z=read(11*m)
                parts.append(f'(.prune {m} {lit(z)} ');go();parts.append(')')
            elif h==7:parts.append(f'(.close {read(1)} ');go();parts.append(')')
            elif h==8:
                parts.append(f'(.split {read(1)} {read(2)}\n  ');go();parts.append('\n  ');go();parts.append(')')
            elif h==9:
                m=read(2);z=read(m*2);c=read(4);t=read(12*c)
                parts.append(f'(.finish {m} {lit(z)} {c} {lit(t)})')
            elif h==10:parts.append('(.lone ');go();parts.append(')')
            else:raise ValueError((h,self.pos))
        go()
        return ''.join(parts)
    def items(self):
        while self.pos<len(self.data):
            i=self.take(4)
            yield i,self.term()
def records(page):
    return Words(gzip.decompress((inputs/f'Part{page:04}.gz').read_bytes())).items()
header='''module
public import N16.Graph.Fan.Seed
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Fan
'''
def item(i,k,s):
    p,r=graph(k)
    rank=ranks.index(ranked((i,k))//2)
    return f'''
noncomputable def pg{i} : Proof := {s}
theorem hit{i} : run {rank} {p} {r} pg{i} = true := by decide +kernel
'''
if __name__=='__main__':
    keys=chosen(); out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
    for page in map(int,sys.argv[2:]):
        for i,s in records(page):
            text=header+item(i,keys[i],s)+'\nend N16.Graph.Fan\n'
            (out/f'F{i:05}.lean').write_text(text)
            print(i,len(text))
