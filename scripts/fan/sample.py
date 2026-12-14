"""Sample inputs directly from the five admissible root classes."""
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(src/'scripts/graph'))
from pilot import modified, subprocess
from compress import here
from subset import pool
from suffix import broad
from frontier import key
from compress import read
from extend import original
import re,random
def chosen():
    roots=[]
    for group in read(here/'front/trace11.gz'):
        if group['id'] not in [0,1,2,3,5]:continue
        for rows in group['layers'].values():
            for a,c,w in rows:
                if not w:
                    assert len(a)==11 and c&1
                    roots.append(key(a,c))
    random.Random(1600).shuffle(roots)
    return roots
def data(n):
    k=chosen()[:n]
    return (original('reduction/links.txt').read_text()+'END\n'+'\n'.join(sorted(pool('joint')))+'\nEND\nEND\n'+'\n'.join(k)+'\n').encode()
def measure(n,stages):
    code=modified()
    code=code.replace('if(s==2){','if(s==2){if(!getenv("FULL"))return;')
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; mkdir -p scripts/fan; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n18 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/fan/measure'],input=code.encode(),check=True)
    from domtest import summarize
    print(len(chosen()),flush=True)
    for m in stages:
        path=src/'scripts/fan'/f'cost{m}.log'
        with path.open('wb')as f:
            p=subprocess.run(['ssh','worldstream',f'cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib MODE={m}; nice -n18 timeout 100s scripts/fan/measure 0 1'],input=data(n),stdout=subprocess.DEVNULL,stderr=f)
        if p.returncode:print(m,p.returncode,flush=True)
        summarize(path,n)
if __name__=='__main__':measure(int(sys.argv[1]),list(map(int,sys.argv[2:])))
