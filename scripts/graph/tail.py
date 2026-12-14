"""Experimental last-two-label continuation, independent from the prior census."""
from suffix import modified,inputs
from pathlib import Path
import sys
import subprocess
here=Path(__file__).parent
def source():
    s=modified()
    s=s.replace('U64 next=0;', 'U64 next=0,last=0;')
    s=s.replace('if(d<D)e.next|=1ull<<more;', 'if(d<D)e.next|=1ull<<more; if(d+1==D)e.last|=1ull<<more;')
    needle='        if(s==1){'
    assert needle in s
    return s.replace(needle,(here/'tail2.cpp').read_text()+needle)
if __name__=='__main__':
    if sys.argv[1]=='source':print(source(),end='')
    elif sys.argv[1]=='test':
        subprocess.run(["ssh","worldstream","cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/tail"],
           input=source().encode(),check=True)
        with (here/'front/tail.part').open('wb') as out,(here/'front/tail.log').open('wb')as log:
            subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 timeout 70s scripts/graph/tail 0 1'],
               input=inputs(384),stdout=out,stderr=log,check=True)
    for name in ['broad','tail']:
        stats=[[0]*5 for _ in range(6)]
        for row in (here/f'front/{name}.log').read_text().splitlines():
            if row.startswith('TOTAL'):print(name,row)
            if not row.split()[0].isdigit():continue
            for i in range(6):
                for j in range(5):stats[i][j]+=int(row.split()[7+5*i+j])
        print(stats)
    def keys(n):
        return set((here/f'front/{n}.part').read_text().split())
    print('lost',len(keys('broad')-keys('tail')),'added',len(keys('tail')-keys('broad')))
    assert keys('broad')==keys('tail')
