"""Generate mode-39 inputs while retaining all existing seed identifiers.

This untrusted proposer uses the same graph corpus and 32-item page layout
as the original fan generator. Output is a separate source directory.
"""
from pathlib import Path
import argparse,sys,gzip,subprocess,re,time
from concurrent.futures import ThreadPoolExecutor
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'scripts/fan'))
from generate import chosen,ranked,header,code as fan_code

OUTPUT=ROOT/'Certificates/Fan/StrongSource'
BIN='scripts/linktable/strong'
def code():
    text=fan_code()
    assert text.count('linktable::invalidNow(g)')==1
    assert text.count('linktable::invalid(g,m)')==1
    return (text.replace('linktable::invalidNow(g)','linktable::strongInvalidNow(g)')
                .replace('linktable::invalid(g,m)','linktable::strongInvalid(g,m)'))

def build():
    subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; mkdir -p scripts/linktable; '
        f'export PATH=$HOME/N16/env/py/bin:$PATH; nice -n18 g++ -x c++ -std=c++20 -O3 -march=native - -o {BIN}'],
        input=code().encode(),check=True)

def pageids(path):
    if not path.exists():return []
    return [int(row.split()[0])for row in path.read_text().splitlines()if row and row[0].isdigit()]

def pages(lo,hi,workers,dest=OUTPUT,chunk=32):
    dest.mkdir(parents=True,exist_ok=True)
    jobs=list(enumerate(chosen()))
    inp=header()
    start=time.monotonic()
    def worker(pg):
        entries=jobs[pg*chunk:(pg+1)*chunk]
        if not entries:raise IndexError(pg)
        ranking=sorted(entries,key=ranked)
        ids=[j for j,k in ranking]
        path=dest/f'Part{pg:04}.gz'
        ref=ROOT/'Certificates/Fan/Source'/f'Part{pg:04}.log'
        if ref.exists():assert pageids(ref)==ids,(pg,'original numbering differs')
        log=path.with_suffix('.log')
        if path.exists() and pageids(log)==ids:return path.stat().st_size
        raw=inp+''.join(f'{j} {k}\n'for j,k in ranking).encode()
        tmp=path.with_suffix('.part')
        for attempt in range(3):
            with log.open('wb')as f,tmp.open('wb')as out:
                p=subprocess.run(['ssh','worldstream','set -o pipefail; cd ~/Thomson-16-Points; '
                    f'ulimit -c 0; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n18 {BIN} 39 1 |gzip -1c'],
                    input=raw,stdout=out,stderr=f)
            if p.returncode==0 and pageids(log)==ids and log.read_text().splitlines()[-1].startswith('TOTAL'):
                tmp.rename(path)
                print('page',pg,'count',len(ids),'bytes',path.stat().st_size,'elapsed',round(time.monotonic()-start,1),flush=True)
                return path.stat().st_size
            print('RETRY',pg,log.read_text()[-240:],flush=True)
            time.sleep(2**attempt)
        raise RuntimeError(f'page {pg} failed')
    print('seeds',len(jobs),'pages',lo,hi,'jobs',workers,flush=True)
    with ThreadPoolExecutor(max_workers=workers)as pool:
        size=sum(pool.map(worker,range(lo,hi)))
    print('done',hi-lo,'pages',size,'bytes',round(time.monotonic()-start,1),'seconds',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lo',type=int,default=200)
    parser.add_argument('--hi',type=int,default=628)
    parser.add_argument('-j',type=int,default=7)
    parser.add_argument('--skip-build',action='store_true')
    parser.add_argument('--dest',type=Path,default=OUTPUT)
    args=parser.parse_args()
    if not args.skip_build:build()
    pages(args.lo,args.hi,args.j,args.dest)
