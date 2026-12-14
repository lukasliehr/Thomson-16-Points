"""Generate checked modules for the short extension programs.

The split into short and large subtrees only affects scheduling.
The row numbers are asserted against the original eleven-label banks
in the assembly stage.
"""
from translate import *
from collections import defaultdict
out=src/'Certificates/Fan/Short'
def weight(q):
    return int(12*sum(q[2:6])+7*q[6]+.5*q[8]+.65*q[17]+.3*q[16]+.2*q[18])
def small(q):return weight(q)<=2050 and q[9]<=176
def info(page):
    return {int(t.split()[0]):list(map(int,t.split())) for t in (inputs/f'Part{page:04}.log').read_text().splitlines() if t and t[0].isdigit()}
def direct(i,k,s):
    p,r=graph(k)
    rank=ranks.index(ranked((i,k))//2)
    return f'''
private noncomputable def pg{i} : Proof := {s}
theorem hit{i} : Excluded {rank} {p} :=
  Excluded.direct {r} pg{i} (by decide +kernel)
'''
prefix=header.replace('Fan.Seed','Fan.Cleared')
suffix='\nend N16.Graph.Fan\n'
def do(keys,page):
    details=info(page)
    content=[]
    for i,s in records(page):
        if small(details[i]):content.append(direct(i,keys[i],s))
    (out/f'S{page:04}.lean').write_text(prefix+''.join(content)+suffix)
    print(page,len(content),sum(weight(t)for t in details.values()if small(t)),flush=True)
if __name__=='__main__':
    out.mkdir(exist_ok=True,parents=True)
    keys=chosen()
    for i in range(*map(int,sys.argv[1:])):
        if not (inputs/f'Part{i:04}.gz').exists():break
        do(keys,i)
