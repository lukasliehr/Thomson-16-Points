"""Generate branches with selective checks and grouped card exclusions."""
from pick import *
from thin14 import tables,pair_bytes,lower
from functools import lru_cache
import pick
modules=pick.modules.replace('N16.Graph.Turbo.Part','N16.Graph.Turbo.Wild')

@lru_cache(maxsize=16384)
def visibility(n,t):
    id=t>>56
    size,_,c=tables()[id]
    def target(i):
        for h,d in enumerate((1,2,4,8,4,2,1)):
            if t>>(8*h+lower(i,d))&1:i^=d
        return i
    p=list(map(target,range(size)))
    used=sum(1<<i for i in p)
    closed=sum(1<<p[j]for j in range(size) if c>>j&1)
    assert not (closed>>n)
    return (used if used>>n&1 else closed)&ones(n)

def classify(S):
    T=lut(S.rank);n,c=S.n,S.c;L=16-n
    lo=[];hi=[];equal=0
    for i,m in enumerate(S.a):
        ids=list(bits(m));d=len(ids)
        if d>6:return i
        G=graphcode(S.a,ids);Z=pack_positions(c,ids)if d<6 else 0
        deg,l,u,tied,_=T[d].get((G,Z),[0]*5)
        q=deg&((1<<d)if c>>i&1 else ones(d+L+1))
        if not q:return i
        lo.append((q&-q).bit_length()-1)
        hi.append(q.bit_length()-1)
        if hi[-1]==d and tied:equal|=1<<i
    m=sum(x.bit_count()for x in S.a)
    if m>84 or sum(hi)+6*L<72 or 2*sum(hi)+L*(L-1)<72+m or hi.count(4)>9:return 14
    if hi[0]==S.a[0].bit_count():
        top=sum(hi[j]for j in bits(S.a[0]))
        for i in bits(equal):
            if sum(lo[j]for j in bits(S.a[i]))>top:return i+16
    return 15

def condense(n,L,payload):
    # All test rows in a group agree on the card's support.
    inp={};opts={}
    for i in range(L):
        z=payload&ones(88);payload>>=88
        x=z&16383
        inp[x]=z
        if z>>(14+24):
            t=pair_bytes(z>>14)
            w=visibility(n,t)
            opts[t]=(w,x&w)
    stats['raw']+=L
    if len(inp)<2 or not opts:return [('prune',L,sum(v<<(88*i) for i,v in enumerate(inp.values())))]
    U=sum(1<<x for x in inp)
    def sub(v):
        w,b=v
        r=U
        for i in bits(w):r&=col(n,i)if b>>i&1 else ~col(n,i)
        return r
    cover={sub(v):t for t,v in opts.items()}
    ranked=sorted(cover,key=int.bit_count,reverse=True)
    records=[];rows=[]
    for group in ranked:
        xs=group&U
        if xs.bit_count()<2:continue
        if not any(inp[x]>>(14+24)for x in bits(xs)):continue
        start=len(rows)
        rows.extend(bits(xs))
        records.append(cover[group]|start<<73|xs.bit_count()<<87)
        U^=xs
    single=[inp[u]for u in bits(U)]
    stats['singles']+=len(single)
    stats['groups']+=len(records)
    out=[]
    if records:out.append(('groups',len(records),sum(e<<(101*i)for i,e in enumerate(records)),
                         sum(x<<(14*i)for i,x in enumerate(rows))))
    if single:out.append(('prune',len(single),sum(z<<(88*i)for i,z in enumerate(single))))
    return out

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
        if tag==0:return f'(.test {classify(state)})'
        if tag==6:
            operations=condense(state.n,*data)
            extra=len(operations)-1
            args=[' '.join(['.'+ops[0]]+[lit(v)for v in ops[1:]])for ops in operations]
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
private noncomputable def {lab}p : WildPart {rank} := {code}
private theorem {lab} : Cleared {rank} {lab}s := WildPart.sound {lab}p (by decide +kernel)

''')
                args.append(f'(.proven {lab}s (@{lab}))')
            else:args.append(visit(q,U))
        if tag==6:return '('+' ('.join(args[:-1])+' '+args[-1]+')'*(extra+1)
        return '('+' '.join(args)+')' 
    code=visit(tree,S)
    lines.append(f'''private noncomputable def pg{i} : WildPart {rank} := {code}
theorem hit{i} : Excluded {rank} ⟨{n},{e},{c}⟩ :=
  WildPart.discharge {lit(R)} pg{i} (by decide +kernel)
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
        for tag,head,fn in [('groups',modules,render),('select',pick.modules,pick.render)]:
            p=ROOT/'LeanCode/N16/Graph/Turbo/Bench.lean'
            body=fn(tree,ks[i],i)
            p.write_text(head+body+suffix)
            print(tag,i,len(body),body.count('private theorem'),stats,flush=True)
            subprocess.run(['rsync','-a',str(p),'worldstream:Thomson-16-Points/LeanCode/N16/Graph/Turbo/'],check=True)
            subprocess.run(['ssh','worldstream','cd ~/Thomson-16-Points; export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=2; /usr/bin/time -f "%e sec %U CPU %M kB" nice -n19 lake env lean LeanCode/N16/Graph/Turbo/Bench.lean'],check=True)
        return
    raise KeyError(number)
if __name__=='__main__':bench(*map(int,sys.argv[1:]))
