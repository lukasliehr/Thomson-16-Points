"""Diagnostic variant of the abstract census omitting all vertex-cut constraints."""
import sys
import extend
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

D=Path(__file__).parent
extend.OUT=D/'nocut'
extend.OUT.mkdir(exist_ok=True)
WORKERS=5


def source():
    s=extend.source()
    for old,new in [
        ('db.test(g,true) || !connected4(g)','db.test(g,true)'),
        ('if(s && cnt(g.all()^g.c)<4)return;', ''),
        ('if(cnt(seen)<4)return;', 'if(!seen)return; // otherwise the unseen points would form a disconnected K5')
    ]:
        assert old in s
        s=s.replace(old,new)
    return s


def worker(i):
    remote=f'cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 scripts/graph/nocut {i} {WORKERS}'
    with (extend.OUT/f'{i}.part').open('wb')as out,(extend.OUT/f'{i}.log').open('wb')as log:
        subprocess.run(["ssh","worldstream",remote],input=extend.data(),stdout=out,stderr=log,check=True)
    print("Shard",i,"done",flush=True)


def main():
    if sys.argv[1]=='run':
        subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points && mkdir -p scripts/graph && export PATH=$HOME/N16/env/py/bin:$PATH && nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/nocut'],input=source().encode(),check=True)
        with ThreadPoolExecutor(max_workers=WORKERS)as pool:
            list(pool.map(worker, range(WORKERS)))
    extend.merge()
    extra=set((extend.OUT/'extra.txt').read_text().split())
    prev=set((D/'run/extra.txt').read_text().split())
    print('Old extras',len(prev),'new extras',len(extra-prev),'missing',len(prev-extra))
    (extend.OUT/'novel.txt').write_text(''.join(k+'\n'for k in sorted(extra-prev)))


if __name__=='__main__':main()
