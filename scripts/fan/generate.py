"""Generate projection-tree proofs. C++ compilation and searches run on Worldstream."""
from sample import *
from emit14 import preamble,header
from enum16 import pat_of_key
from collections import defaultdict
W=src/'scripts/fan'
def full_input():
    return header()
def code():
    t=preamble().replace('if(d==D)break;', 'if(d==D)break;')
    return t+'\n'+(src/'scripts/linktable/common.hpp').read_text().replace('#pragma once','')+'\n'+(W/'driver.cpp').read_text()
def build():
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; mkdir -p scripts/fan; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n18 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/fan/build'],input=code().encode(),check=True)
def ranked(x):
    no,k=x
    n,a,c=pat_of_key(k)
    d=a[0].bit_count()
    return 200*d+sum(l*l-10*l for i in range(1,n)if a[0]>>i&1 for l in [(a[i]&a[0]).bit_count()])
def request(items):
    return full_input()+''.join(f'{i} {k}\n'for i,k in sorted(items,key=ranked)).encode()
def run(items,path,mode=7,write=0):
    raw=request(items)
    with path.with_suffix('.log').open('wb')as f,path.with_suffix('.bin').open('wb')as out:
        p=subprocess.run(['ssh','worldstream',f'cd ~/Thomson-16-Points; ulimit -c 0; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n18 scripts/fan/build {mode} {write}'],input=raw,stdout=out,stderr=f)
    if p.returncode:print(path,p.returncode,flush=True)
    stats(path)
def stats(path):
    t=path.with_suffix('.log').read_text().splitlines()
    rows=[list(map(int,l.split()))for l in t if l and l[0].isdigit()]
    print(path,t[-1][:140],len(rows),[sum(x)for x in zip(*(r[2:]for r in rows))],flush=True)
if __name__=='__main__':
    items=list(enumerate(chosen()))
    if sys.argv[1]=='make':build()
    if len(sys.argv)>2:
        n=int(sys.argv[2])
        for m in sys.argv[3:]:
            run(items[:n],W/f'sample{m}',int(m),int(sys.argv[1])if sys.argv[1].isdigit()else 0)
