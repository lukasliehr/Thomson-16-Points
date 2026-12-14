"""Generate and run a complete extension search without sphere maps.

Compilation takes place on Worldstream. For the census use
    python3 -B scripts/graph/extend.py run
from the repository root.
"""
import gzip
import random
import sys
import subprocess
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

D = Path(__file__).resolve().parent
from paths import ROOT as BASE, original
OUT = D / "run"
WORKERS = 5


def source():
    p = original("smaller/maps/planar/planar.cpp").read_text()
    src = p[:p.index("// For an ordered link")]
    src += p[p.index("bool has_tri"):p.index("void load_links")]
    src += p[p.index('#include "../stars.hpp"'):p.index('void finish(')]
    src = src.replace('#include "../stars.hpp"', original('smaller/maps/stars.hpp').read_text())
    src = src.replace('std::ifstream in(path);', 'std::istringstream in(path);').replace('#pragma once', '')
    return '#include <bits/stdc++.h>\n' + src + '\nusing M=Mask;\n' + (D / 'extend.cpp').read_text()


def data():
    entries = set()
    for path in ["results/patterns.txt","results/recovered.keys","results/cut-extra.txt","link-witnesses.txt"]:
        entries.update(original("reduction/" + path).read_text().splitlines())
    assert len(entries)==13257
    with gzip.open(D/'front/earlier-roots.txt.gz', 'rt') as f:
        roots=f.read().split()
    assert len(roots)==5733
    random.Random(1600).shuffle(roots)
    return (original('reduction/links.txt').read_text() + 'END\n' + '\n'.join(sorted(entries)) +
            '\nEND\n' + '\n'.join(roots)+'\n').encode()


def worker(i):
    task = f'cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n 19 scripts/graph/extend {i} {WORKERS}'
    with (OUT/f'{i}.part').open('wb') as out, (OUT/f'{i}.log').open('wb')as log:
        subprocess.run(["ssh","worldstream",task],input=data(),stdout=out,stderr=log,check=True)
    print("Finished", i, flush=True)


def merge():
    total=[0]*7
    keys=set()
    used=Counter()
    for i in range(WORKERS):
        lines=(OUT/f'{i}.log').read_text().splitlines()
        assert lines[-1].startswith('TOTAL')
        for s in lines:
            if s.startswith('W '):
                _,key,c=s.split()
                used[key]+=int(c)
        nums=list(map(int,lines[-1].split()[1:-1]))
        assert len(nums)==7
        r=(OUT/f'{i}.part').read_text().split()
        assert len(set(r))==len(r)==nums[5]
        keys.update(r)
        total=[a+b for a,b in zip(total,nums)]
    assert total[0]==5733
    from generate import labelled
    named={f'16.0000000000000000.{k:x}' for k,_,_ in labelled()}
    with gzip.open(original('smaller/results/full-graphs.txt.gz'),'rt')as f: old=set(f.read().split())|named
    assert len(old)==53790
    print("Assigned, K4-free, calls, terminal attempts, full, per-shard distinct, per-shard witnesses",total)
    print("Distinct keys",len(keys),"missing",len(old-keys),"extra",len(keys-old),"witnesses",len(used))
    (OUT/'extra.txt').write_text(''.join(k+'\n'for k in sorted(keys-old)))
    (OUT/'missing.txt').write_text(''.join(k+'\n'for k in sorted(old-keys)))
    (OUT/'hits.txt').write_text(''.join(f'{k} {c}\n'for k,c in sorted(used.items())))
    assert old <= keys


if __name__=="__main__":
    if sys.argv[1]=="run":
        OUT.mkdir(exist_ok=True)
        subprocess.run(["ssh","worldstream",
          'cd ~/Thomson-16-Points && mkdir -p scripts/graph && export PATH=$HOME/N16/env/py/bin:$PATH && nice -n 19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/extend'],
          input=source().encode(),check=True)
        with ThreadPoolExecutor(max_workers=WORKERS)as pool:
            list(pool.map(worker, range(WORKERS)))
        merge()
    elif sys.argv[1]=="merge":merge()
    elif sys.argv[1]=="source":print(source(),end='')
    elif sys.argv[1]=="data":sys.stdout.buffer.write(data())
    else:raise ValueError(sys.argv[1])
