"""Generate selective projection proofs using the parent's packed fan records.

This is a drop-in alternative for scripts/fan/pieces.py's page() and render().
The existing input format and exposed Excluded theorem signatures are preserved.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'scripts/fan'))
import pieces as old
from pieces import (State,Part,bits,lut,lift,ones,col,admissible,graphcode,lit,
                    pack_positions,inputs,dir_large,Words,info,small,suffix,weight,
                    chosen,key_data,pat_of_key,ranked,ranks,gzip)
from collections import Counter
stats=Counter()
modules=old.modules.replace('N16.Graph.Fan.Piece','N16.Graph.Turbo.Part')

def flags(S):
    shape=S.forced&~S.c
    selected=list(bits(shape))
    stats['propagate']+=1
    stats['new']+=len(selected)
    return len(selected)|sum(v<<(4+4*i)for i,v in enumerate(selected))

def chosen_filters(S):
    """Choose a cheap collection of row constraints covering removed values."""
    n,c,a,D=S.n,S.c,S.a,S.D
    T=lut(S.rank)
    Y=D&admissible(n)
    stats['filter']+=1;stats['before']+=n
    active={}
    closed=0
    # Closing known rows needs no table read.
    for i in bits(c):
        col_i=col(n,i)
        if Y&col_i:
            active[i]=i
            Y&=~col_i
    condition=[]
    for i in bits(ones(n)^c):
        row=a[i];ids=list(bits(row));d=len(ids)
        G=graphcode(a,ids)
        Z=pack_positions(c,ids) if d<6 else 0
        deg,_,_,_,next=T[d][G,Z]
        q=deg&ones(d+17-n)
        assert q
        if q&-q==1<<(d+16-n):
            stripe=col(n,i)
            if Y&~stripe:
                active[i]=i|16
                Y&=stripe
        condition.append((i,row,next))
    cover=[]
    target=Y
    for i,row,next in condition:
        bad=Y&col(n,i)&~lift(n,row,next)
        if bad:
            cover.append((i,bad));target&=~bad
    remain=Y^target
    while remain:
        i,bad=max(cover,key=lambda s:(remain&s[1]).bit_count())
        assert remain&bad
        active[i]=active.get(i,i)|32
        remain&=~bad
    assert len(active)<=14
    stats['after']+=len(active)
    stats['spreads']+=sum(bool(v&32)for v in active.values())
    stats['queries']+=sum(bool(v&48)for v in active.values())
    S.filtered=target
    return len(active)|sum(v<<(4+6*i)for i,v in enumerate(active.values()))

def narrow(S,tag,data):
    if tag==5:
        token=chosen_filters(S)
        child=State(S.a,S.c,S.filtered,S.rank)
        return token,child
    child=S.sub(tag,data)
    return (flags(S)if tag==4 else None),child

def render(tree,k,i):
    a,e,c,R=key_data(k)
    n,adj,closed=pat_of_key(k)
    rank=ranks.index(ranked((i,k))//2)
    S=State(adj,closed,ones(1<<n),rank)
    lines=[]
    def visit(h,state):
        tag=h.tag;data=h.data
        op=['impossible','block','forbid','empty','propagate','filter','prune','close','split','finish','lone'][tag]
        args=['.'+op]+[lit(i)for i in data]
        if tag in (0,1,2,3):
            return '(.leaf '+('.'+op if tag in (0,3) else '('+' '.join(args)+')')+')'
        for j,q in enumerate(h.children):
            token,U=narrow(state,tag if not j else 11,data)
            if token is not None:args.append(lit(token))
            if q.split:
                code=visit(q,U)
                lab=f'select{i}_{len(lines)}'
                lines.append(f'''private noncomputable def {lab}s : Snapshot := {U.literal()}
private noncomputable def {lab}p : LocalPart {rank} := {code}
private theorem {lab} : Cleared {rank} {lab}s := LocalPart.sound {lab}p (by decide +kernel)

''')
                args.append(f'(.proven {lab}s (@{lab}))')
            else:args.append(visit(q,U))
        return '('+' '.join(args)+')'
    code=visit(tree,S)
    lines.append(f'''private noncomputable def pg{i} : LocalPart {rank} := {code}
theorem hit{i} : Excluded {rank} ⟨{n},{e},{c}⟩ :=
  LocalPart.discharge {lit(R)} pg{i} (by decide +kernel)
''')
    return ''.join(lines)

def page(keys,pg,threshold=1050,only=None,path=dir_large):
    path.mkdir(exist_ok=True,parents=True)
    reader=Words(gzip.decompress((inputs/f'Part{pg:04}.gz').read_bytes()))
    details=info(pg)
    while reader.pos<len(reader.data):
        i=reader.take(4)
        tree=Part(reader,threshold)
        if (only is not None and i not in only)or (only is None and small(details[i])):continue
        dest=path/f'L{i:05}.lean'
        body=render(tree,keys[i],i)
        dest.write_text(modules+body+suffix)
        print(i,weight(details[i]),len(body),body.count('private theorem'),flush=True)

def bench(pg,number,threshold=1050):
    import subprocess
    ks=chosen()
    reader=Words(gzip.decompress((inputs/f'Part{pg:04}.gz').read_bytes()))
    while reader.pos<len(reader.data):
        i=reader.take(4)
        tree=Part(reader,threshold)
        if i!=number:continue
        for tag,head,fn in [('select',modules,render),('baseline',old.modules,old.render)]:
            p=ROOT/'LeanCode/N16/Graph/Turbo/Bench.lean'
            body=fn(tree,ks[i],i)
            p.write_text(head+body+suffix)
            print(tag,i,len(body),body.count('private theorem'),stats,flush=True)
            subprocess.run(['rsync','-a',str(p),'worldstream:Thomson-16-Points/LeanCode/N16/Graph/Turbo/'],check=True)
            subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=2; /usr/bin/time -f "%e sec %U CPU %M kB" nice -n19 lake env lean LeanCode/N16/Graph/Turbo/Bench.lean'],check=True)
        return
    raise KeyError(number)
if __name__=='__main__':bench(*map(int,sys.argv[1:]))
