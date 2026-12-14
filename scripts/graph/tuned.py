"""Generate checked continuation pieces for either search corpus.

This is a drop-in alternative to scripts/linktable/strongpick.py. It uses
the same routing choices and source streams. The generated theorems have
the same Excluded conclusions. Only the evaluator and untrusted hints differ.

To compare one root against the previous generator on the worker:
    python3 -B scripts/graph/tuned.py 6570
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'scripts/linktable'))
import strongpick as previous
from strongpick import choices,details,path_for,score,skip
import pick
from pick import *
from wild import classify,condense
from thin14 import pair_bytes
modules=pick.modules.replace('N16.Graph.Turbo.Part','N16.Graph.Turbo.Tuned')

def singles(n,data):
    # The single-row checker reads inverse routings, as does the grouped checker.
    result=0
    for i in range(n):
        v=data&ones(88);data>>=88
        if v>>(14+24):v=v&16383|pair_bytes(v>>14)<<14
        result|=v<<(88*i)
    return result

def render(tree,k,i,mode=39):
    a,e,c,R=key_data(k)
    n,adj,closed=pat_of_key(k)
    rank=ranks.index(ranked((i,k))//2)
    S=State(adj,closed,ones(1<<n),rank)
    lines=[]
    def visit(h,state):
        tag=h.tag;data=h.data
        op=['impossible','block','forbid','empty','propagate','filter','prune','close','split','finish','lone'][tag]
        args=['.'+op]+[lit(i)for i in data]
        if tag==0:return f'(.test {classify(state)})'
        if tag==1:return f'(.bar {lit(pair_bytes(data[0]))})'
        if tag==2 and mode==39:return f'(.strictLeaf (.forbid {data[0]}))'
        if tag==6:
            operations=condense(state.n,*data)
            extra=len(operations)-1
            args=[]
            for ops in operations:
                if ops[0]=='prune':
                    _,length,values=ops
                    args.append(f".prune {'true'if mode==39 else 'false'} {length} {lit(singles(length,values))}")
                else:
                    args.append(' '.join(['.'+ops[0]]+[lit(v)for v in ops[1:]]))
        else:extra=0
        if tag in (0,1,2,3):
            return '(.leaf '+('.'+op if tag in (0,3) else '('+' '.join(args)+')')+')'
        for j,q in enumerate(h.children):
            token,U=narrow(state,tag if not j else 11,data)
            if token is not None:args.append(lit(token))
            if q.split:
                code=visit(q,U)
                lab=f'select{i}_{len(lines)}'
                lines.append(f'''private noncomputable def {lab}s : Snapshot := {U.literal()}
private noncomputable def {lab}p : TunedPart {rank} := {code}
private theorem {lab} : Cleared {rank} {lab}s := TunedPart.sound {lab}p (by decide +kernel)

''')
                args.append(f'(.proven {lab}s (@{lab}))')
            else:args.append(visit(q,U))
        if tag==6:return '('+' ('.join(args[:-1])+' '+args[-1]+')'*(extra+1)
        return '('+' '.join(args)+')' 
    code=visit(tree,S)
    lines.append(f'''private noncomputable def pg{i} : TunedPart {rank} := {code}
theorem hit{i} : Excluded {rank} ⟨{n},{e},{c}⟩ :=
  TunedPart.discharge {lit(R)} pg{i} (by decide +kernel)
''')
    return ''.join(lines)

def page(keys,pg,threshold=1050,only=None,path=dir_large,score=score,score39=None,quiet=False):
    """Generate L{id:05}.lean and return the selected modes by seed id."""
    want=choices(pg,only,score,score39)
    path=Path(path)
    path.mkdir(exist_ok=True,parents=True)
    done=set()
    for mode in (7,39):
        if mode not in want.values():continue
        rows=details(pg,mode)
        reader=Words(gzip.decompress(path_for(pg,mode).read_bytes()))
        while reader.pos<len(reader.data):
            i=reader.take(4)
            if want.get(i)!=mode:
                skip(reader)
                continue
            tree=Part(reader,threshold)
            if i in done:raise ValueError(('duplicate',i))
            dest=path/f'L{i:05}.lean'
            body=render(tree,keys[i],i,mode)
            head=modules
            dest.write_text(head+body+suffix)
            if not quiet:
                print(i,weight(rows[i]),len(body),body.count('private theorem'),mode,flush=True)
            done.add(i)
    if done!=want.keys():raise ValueError(('missing',pg,want.keys()-done))
    return want


def bench(number,threshold=850,compare=True):
    import subprocess
    ks=chosen()
    pg=number//32
    mode=choices(pg,{number})[number]
    reader=Words(gzip.decompress(path_for(pg,mode).read_bytes()))
    while reader.pos<len(reader.data):
        i=reader.take(4)
        if i!=number:
            skip(reader)
            continue
        tree=Part(reader,threshold)
        jobs=[('tuned',modules,render)]
        if compare:jobs.append(('base',previous.modules if mode==39 else pick.modules,previous.render))
        for tag,head,fn in jobs:
            p=ROOT/f'LeanCode/N16/Graph/Turbo/Trial{i}.lean'
            body=fn(tree,ks[i],i,mode)
            p.write_text(head+body+suffix)
            print(tag,i,mode,len(body),body.count('private theorem'),stats,flush=True)
            subprocess.run(['rsync','-a',str(p),'worldstream:Thomson-16-Points/LeanCode/N16/Graph/Turbo/'],check=True)
            subprocess.run(['ssh','worldstream',f'cd ~/Thomson-16-Points; export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=2; /usr/bin/time -f "%e sec %U CPU %M kB" nice -n19 lake env lean LeanCode/N16/Graph/Turbo/Trial{i}.lean'],check=True)
        return
    raise KeyError(number)
if __name__=='__main__':bench(*map(int,sys.argv[1:]))
