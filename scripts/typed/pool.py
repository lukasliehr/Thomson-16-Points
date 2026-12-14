"""Common index of the 11-label exclusions and the last five extension levels.

An exclusion is reused wherever its full key and degree agree.
"""
from pathlib import Path
import sys
import patches
from front import keys,names
from ordinary import root,base

def all_rows():
    k=keys(11)+[tuple(t.split())for t in (root/'scripts/graph/tail/added.txt').read_text().splitlines()]
    assert len(set(k))==len(k)==7678
    return k

def pool():
    nm=names(11)
    for i,(k,_)in enumerate(all_rows()[7037:]):nm[k]=f'Tail{i:04}'
    return [(nm[k],k,d) for k,d in all_rows()]

def remote_inputs():
    for name,k,d in pool():
        try:patches.source(k,d)
        except FileNotFoundError:
            print(f'cert/theta-3_10/D{d}/{k.split(".")[0]}/{k}.cert.json.gz')

def run(jobs):
    rows=[(name,k,d)for name,k,d in pool()if name.startswith(('Later','Tail'))]
    rows.sort(key=lambda t:(int(t[2]),int(t[1].split('.')[0]),t[1]))
    local=[]
    for name,k,d in rows:
        try:patches.source(k,d)
        except FileNotFoundError:continue
        local.append((name,k,d))
    print(len(local),'inputs available of',len(rows),flush=True)
    patches.build(local,root/'Certificates/Patches',jobs)
    if len(local)!=len(rows):raise FileNotFoundError('Use the --missing list to supply the remaining inputs')

if __name__=='__main__':
    if sys.argv[1]=='--missing':remote_inputs()
    else:run(int(sys.argv[1]))
