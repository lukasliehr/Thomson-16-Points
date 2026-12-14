"""Measure the last-five continuation with a reduced set of available bounds."""
from pathlib import Path
import sys
import subprocess
from tail import source
from suffix import inputs
from paths import original
import gzip

d=Path(__file__).parent

def pool(tag):
    rows=set((d/'front/typed11.txt').read_text().splitlines())
    rows.update(original('reduction/link-witnesses.txt').read_text().splitlines())
    if tag=='local':
        from local_pool import available
        rows={line for line in rows if available(*line.split())}
    if tag=='joint':rows.update((d/'tail/typed.txt').read_text().splitlines())
    return rows

def seed(tag,k):
    links,_,roots=inputs(k).decode().split('END\n')
    return (links+'END\n'+'\n'.join(sorted(pool(tag)))+'\nEND\n'+roots).encode()

if __name__=='__main__':
    tag=sys.argv[1]
    src=source().replace('assert(db.patterns.size()==13258);','assert(db.patterns.size()>5000);')
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export PATH=$HOME/N16/env/py/bin:$PATH; nice -n19 g++ -x c++ -std=c++20 -O3 -march=native - -o scripts/graph/subset'],input=src.encode(),check=True)
    data=seed(tag,384)
    with (d/f'front/{tag}.part').open('wb')as out,(d/f'front/{tag}.log').open('wb')as log:
        subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n19 timeout 45s scripts/graph/subset 0 1'],input=data,stdout=out,stderr=log,check=True)
    with gzip.open(original('smaller/results/full-graphs.txt.gz'),'rt')as f: old=set(f.read().split())
    from generate import labelled
    old.update(f'16.0000000000000000.{k:x}' for k,_,_ in labelled())
    old.update((d/'run/extra.txt').read_text().split())
    baseline=set((d/'front/tail.part').read_text().split())
    keys=set((d/f'front/{tag}.part').read_text().split())
    print(tag,len(pool(tag)),'out',len(keys),'new vs sample',len(keys-baseline),'beyond extended',len(keys-old))
    print((d/f'front/{tag}.log').read_text().splitlines()[-1])
