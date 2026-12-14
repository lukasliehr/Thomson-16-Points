"""Experimental continuation from each Prefix11 terminal (not a Lean step)."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import extend
from suffix import broad
from tail import source

D=Path(__file__).parent
extend.OUT=D/'tail'
extend.OUT.mkdir(exist_ok=True)
WORKERS=5


def worker(i):
    remote=f'cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 scripts/graph/tail {i} {WORKERS}'
    with (extend.OUT/f'{i}.part').open('wb')as out,(extend.OUT/f'{i}.log').open('wb')as log:
        subprocess.run(["ssh","worldstream",remote],input=raw,stdout=out,stderr=log,check=True)
    print("Shard",i,"done",flush=True)


def merge():
    from collections import Counter
    used=Counter()
    slots=set()
    stats=Counter()
    visits=[[0]*5 for _ in range(6)]
    for i in range(WORKERS):
        lines=(extend.OUT/f'{i}.log').read_text().splitlines()
        assert lines[-1].startswith('TOTAL')
        for s in lines:
            if s.startswith('W '):
                _,key,c=s.split()
                used[key]+=int(c)
            elif s[0].isdigit():
                (index,r,seen,n,k,_,t,*values)=s.split()
                assert int(index) not in slots
                slots.add(int(index))
                stats['calls']+=int(seen)
                stats['final trials']+=int(n)
                stats['all emitted']+=int(k)
                assert len(values)==30
                for j,v in enumerate(values):
                    visits[j//5][j%5]+=int(v)
        raw=(extend.OUT/f'{i}.part').read_text().split()
        assert len(raw)==len(set(raw))==int(lines[-1].split()[6])
    assert slots==set(range(27924))
    seen=set()
    for i in range(WORKERS):seen.update((extend.OUT/f'{i}.part').read_text().split())
    print('Visited',len(slots),'inputs.',dict(stats),'distinct outputs',len(seen),'distinct blockers used',len(used))
    print('Columns: calls, pass structural tests, interior after exclusions, surviving projections, fan children')
    for s,vs in enumerate(visits):print(16-s,*vs)
    import gzip
    from paths import original
    with gzip.open(original("smaller/results/full-graphs.txt.gz"),'rt')as f: old=set(f.read().split())
    from generate import labelled
    old.update(f'16.0000000000000000.{k:x}' for k,_,_ in labelled())
    old.update((D/'run/extra.txt').read_text().split())
    assert len(old)==54425
    print('Missing keys',len(old-seen),'new',len(seen-old))
    (extend.OUT/'missing.txt').write_text(''.join(k+'\n'for k in sorted(old-seen)))
    (extend.OUT/'novel.txt').write_text(''.join(k+'\n'for k in sorted(seen-old)))
    (extend.OUT/'hits.txt').write_text(''.join(f'{k} {c}\n'for k,c in sorted(used.items())))
    assert old <= seen


if __name__=='__main__':
    if sys.argv[1]=='run':
        subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points && mkdir -p scripts/graph && export PATH=$HOME/N16/env/py/bin:$PATH && nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/tail'],input=source().encode(),check=True)
        from suffix import inputs
        raw=inputs(27924)
        with ThreadPoolExecutor(max_workers=WORKERS)as pool:
            list(pool.map(worker, range(WORKERS)))
    merge()
