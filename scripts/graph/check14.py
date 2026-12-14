"""Generate and kernel-check concrete final-board pilots. All Lean commands run remotely."""
from pathlib import Path
import gzip,sys,subprocess
from pilot import read13,D
from paths import ROOT
def readtickets():
    with gzip.open(D/'front/emit14.gz','rb')as f:
        for index,(rank,c,a,m) in enumerate(read13(14)):
            l=f.read(4)
            assert len(l)==4
            nt=int.from_bytes(l,'little')
            data=f.read(12*nt)
            assert len(data)==12*nt
            yield index,a,m,nt,data
        assert f.read()==b''

def summarize(a,m,nt,data):
    r=sum(x<<(16*i)for i,x in enumerate(a))
    p=sum((x&((1<<i)-1))<<(i*(i-1)//2)for i,x in enumerate(a))
    M=sum(x.bit_count()for x in a)//2
    T=sum((x&a[i]).bit_count()for x in a for i in range(14)if x>>i&1)//6
    bits=sum(x<<(16*i)for i,x in enumerate(m))
    packed=int.from_bytes(data,'little')
    return f'⟨⟨14,{p},0⟩,{r},{M},{T},{len(m)},hex% "{bits:x}",{nt},hex% "{packed:x}"⟩'
def known(data):
    return any(((int.from_bytes(data[i:i+12],'little')>>56)&131071)>=8192 for i in range(0,len(data),12))
def sample(n,offset=0,mode='any',cut=50):
    lines=[]
    n_t=0;n_k=0;n_a=0
    for i,a,m,nt,data in readtickets():
        if len(lines)>=n:break
        if i<offset or mode=='none' and nt or mode=='yes' and not nt or mode=='key' and not known(data):continue
        lines.append(summarize(a,m,nt,data))
        n_t+=nt;n_k+=known(data);n_a+=len(m)**2
    print(len(lines),'tasks,',n_t,'tickets,',n_k,'with full keys,',n_a,'projection pairs',flush=True)
    file='''module
public import N16.Graph.Tail.Check
public import Certificates.Graph.Tail.Data
import CAPNumeral.Hex
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Tail.Pilot

structure Item where
  patch : Patch
  rows : Nat
  M : Nat
  T : Nat
  n : Nat
  masks : Nat
  count : Nat
  tickets : Nat

def ok (x : Item) :=
  check complete x.patch x.rows x.M x.T x.n x.masks x.count x.tickets

'''
    for i in range(0,len(lines),cut):
        file+='example : ['+',\n'.join(lines[i:i+cut])+'].all ok = true := by decide +kernel\n'
    return file+'\nend N16.Graph.Tail.Pilot\n'

def run(n,offset=0,mode='any',cut=25):
    path=ROOT/'LeanCode/N16/Graph/Tail/Bench.lean'
    path.write_text(sample(n,offset,mode,cut))
    subprocess.run(['rsync','-a',str(path),'worldstream:Thomson-16-Points/LeanCode/N16/Graph/Tail/'],check=True)
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=2; /usr/bin/time -f "%e sec %U CPU %M kB" nice -n19 lake env lean LeanCode/N16/Graph/Tail/Bench.lean'],check=True)
if __name__=='__main__':
    args=[20,0,'any',25]
    for i,x in enumerate(sys.argv[1:]):args[i]=x if i==2 else int(x)
    run(*args)
