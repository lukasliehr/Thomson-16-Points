"""Generate all inputs, preserving canonical numbering of the active prefixes."""
from generate import *
import os,time
from concurrent.futures import ThreadPoolExecutor
def buildjobs(chunk=32):
    files=src/'Certificates/Fan/Source'
    files.mkdir(parents=True,exist_ok=True)
    jobs=list(enumerate(chosen()))
    inp=header()
    def worker(i):
        entries=jobs[i:i+chunk]
        path=files/f'Part{i//chunk:04}.gz'
        if path.exists():return True
        raw=inp+''.join(f'{j} {k}\n'for j,k in sorted(entries,key=ranked)).encode()
        with path.with_suffix('.log').open('wb')as f,path.with_suffix('.part').open('wb')as out:
            p=subprocess.run(['ssh','worldstream','set -o pipefail; cd ~/Thomson-16-Points; ulimit -c 0; export LD_LIBRARY_PATH=$HOME/N16/env/py/lib; nice -n18 scripts/fan/build 7 1 |gzip -1c'],input=raw,stdout=out,stderr=f)
        if p.returncode:
            print('FAILED',i,path.with_suffix('.log').read_text()[-320:],flush=True)
            return False
        path.with_suffix('.part').rename(path)
        print(i,path.stat().st_size,path.with_suffix('.log').read_text().splitlines()[-1],time.ctime(),flush=True)
        return True
    with ThreadPoolExecutor(max_workers=7)as pool:
        for i in range(0,len(jobs),chunk*14):
            if not all(list(pool.map(worker,range(i,min(i+chunk*14,len(jobs)),chunk)))):raise ValueError('incomplete batch')
if __name__=='__main__':buildjobs()
