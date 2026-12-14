"""Generate representative 13-label tasks on the worker for direct kernel timing."""
from pathlib import Path
import subprocess,sys,gzip
from domtest import modified
from subset import seed
D=Path(__file__).parent
def source(n):
    s=modified().replace('if(s==2){','''if(s==3) {
        cout<<rmin<<" "<<g.c;
        for(int i=0;i<13;i++)cout<<" "<<g.a[i];
        cout<<" :";
        for(auto m:dom)cout<<" "<<m;
        cout<<"\\n";
        return;
    }
    if(s==2){''')
    return s.replace("if(s==3) {",f"if(s=={16-n}) {{").replace("for(int i=0;i<13;i++)cout",f"for(int i=0;i<{n};i++)cout")
def run(num,mode,n=13):
    subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/pilot"],input=source(n).encode(),check=True)
    left,lib,roots=seed("joint",num).decode().split('END\n')
    data=('END\n'.join([left,lib,'',roots])).encode()
    r=subprocess.run(["ssh","worldstream",f"cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib MODE={mode}; nice -n19 timeout 80s scripts/graph/pilot 0 1"],input=data,capture_output=True,check=True)
    with gzip.open(D/f'front/m{n}.gz','wb')as f:f.write(r.stdout)
    print(r.stderr.decode().splitlines()[-1])
def read13(n=13):
    with gzip.open(D/f'front/m{n}.gz','rt')as f:
        for line in f:
            g,d=line.split(':')
            r,c,*a=map(int,g.split());m=list(map(int,d.split()))
            yield r,c,a,m
if __name__=='__main__':
    if len(sys.argv)>1:run(int(sys.argv[1]),int(sys.argv[2]))
    from collections import Counter
    z=Counter();total=Counter()
    for r,c,a,m in read13():
        z[len(m)//16]+=1
        total['rows']+=1
        total['masks']+=len(m)
        total['full']+=8*len(m)**3
        ds=Counter(h.bit_count()for h in m)
        q=[sum(ds[i]for i in range(4-k,7-k))for k in range(3)]
        total['degree']+=q[0]**3 +3*q[1]**2*q[0]+3*q[1]**2*q[2]+q[2]**3
    print(z,total)
