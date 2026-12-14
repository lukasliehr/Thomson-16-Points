"""Generate Lean proofs connecting every closed subdomain to its graph or slab."""
import re,json,sys
from pathlib import Path
from fractions import Fraction as Q
from emit import pack, ordered, root, evidence
here=root/'Certificates/Zonal'
dst=here/'Groups'
dst.mkdir(exist_ok=True)
def lit(k):return f'(hex% "{k:x}")'
def header(files,more=''):
    return ('module\npublic import N16.Zonal.Collection\npublic import Certificates.Graph.Raw\n'
            'public import Certificates.Zonal.Grid\n'+more+
            ''.join(f'public import Certificates.Zonal.Cases.B{j:05}\n' for j in sorted(files))+
            'import CAPNumeral.Hex\nset_option Elab.async false\nset_option maxHeartbeats 0\n'
            'set_option maxRecDepth 100000\n@[expose] public section\nnamespace N16.Zonal.Proofs\nopen N16.Graph\n\n')
def ending():return '\nend N16.Zonal.Proofs\n'
def expr(tree,r,imports):
    if len(tree)==2:
        block,index=tree
        imports.add(block)
        return 'r'+str(index)
    i,j,m,left,right=tree
    assert 0<=i<j<16 and 0<m<32
    p=10*(j*(j-1)//2+i)
    lr=(r&~(31<<(p+5)))|((m-1)<<(p+5))
    rr=(r&~(31<<p))|(m<<p)
    return f'(Closed.split {lit(r)} {i} {j} {m} (by decide) {expr(left,lr,imports)} {expr(right,rr,imports)})'
def join(stmts):
    if len(stmts)==1:return stmts[0]
    h=len(stmts)//2
    return f'(Collection.append {join(stmts[:h])}\n    {join(stmts[h:])})'
def cfg(name):return json.loads((evidence/'top30/cfg'/(name+'.json')).read_text())
def graphChunks(name):
    s=(root/'Certificates/Graph'/name).read_text()
    return [(int(n),int(v,16))for n,v in re.findall(r'\((\d+), hex% "([0-9a-f]+)"\)',s)]
def gen(keys=None):
    info={};tops=[]
    for row in (here/'index.jsonl').read_text().splitlines():
        k,c,t=json.loads(row)
        if k.startswith('16.'):
            v=int(k.split('.')[-1],16)
            assert v not in info
            info[v]=(int(c,16),t)
        else:tops.append((k,int(c,16),t))
    full=pack([992]*120,10)
    names=set(int(k,16) for k in re.findall(r'0x([0-9a-f]+)',(root/'Certificates/Graph/Raw.lean').read_text().split('def namedKeys')[1]))
    assert len(names)==25
    if keys is not None: species=[('Test',[(len(keys),pack(keys,256))],'[]')]
    else:species=[('Main',graphChunks('Raw.lean'),'namedKeys'),('More',graphChunks('Extras.lean'),'[]')]
    imports=[];defs=[]
    for label,cs,skip in species:
        gs=[]
        print(label,len(cs))
        for pos in range(0,len(cs),2):
            uses=set()
            out=''
            chunks=[]
            group=f'{label}{pos//2:04}'
            for k,(n,q) in enumerate(cs[pos:pos+2],pos):
                c=f'chunk{label}{k}'
                chunks.append(c)
                out+=f'def {c} : Chunk := ({n}, {lit(q)})\n'
                out+=f'theorem done{c} : Prefix grid {skip} {c} {n} :=\n'
                code='Prefix.start'
                for j in range(n):
                    v=(q>>(256*j))%(1<<256)
                    if v in names:
                        assert skip=='namedKeys'
                        code=f'(Prefix.keep {code}\n    (by decide +kernel))'
                    else:
                        b,tree=info.pop(v)
                        cert=expr(tree,full,uses)
                        code=f'(Prefix.exclude {code}\n    {lit(v)} {lit(b)} (by decide +kernel) (by decide +kernel) {cert})'
                out+='  '+code+'\n\n'
            out+=f'theorem checked{group} : Collection grid {skip} [{", ".join(chunks)}] :=\n'
            code='Collection.empty'
            for c in reversed(chunks):code=f'(Collection.next done{c} {code})'
            out+='  '+code+'\n'
            (dst/(group+'.lean')).write_text(header(uses)+out+ending())
            imports.append(f'public import Certificates.Zonal.Groups.{group}\n')
            gs.append('checked'+group)
        if keys is None:
            base='chunks'if label=='Main' else 'extraChunks'
            defs.append(f'theorem all{label} : Collection grid {skip} {base} :=\n  {join(gs)}\n')
    if keys is not None:return
    assert not info and len(tops)==10
    for ix,(name,b,tree)in enumerate(tops):
        uses=set()
        c=expr(tree,full,uses)
        k=int(cfg(name[:4]+'-whole')['meta']['key'].split('.')[-1],16)
        p=cfg(name)['pair_bounds']
        vals=[]
        for j in range(16):
            for i in range(j):
                for v in p[f'{i},{j}']:
                    w=10000*(Q(v)+1)
                    assert w.denominator==1
                    vals.append(int(w))
        box=pack(vals,15)
        out=f'/-- {name} -/\ntheorem slab{ix} : ProvedSlab grid {lit(box)} :=\n  ⟨{lit(k)}, {lit(b)}, by decide +kernel, {c}⟩\n'
        (dst/f'Slab{ix}.lean').write_text(header(uses)+out+ending())
        imports.append(f'public import Certificates.Zonal.Groups.Slab{ix}\n')
    (here/'All.lean').write_text(header([], 'public import Certificates.Graph.Extras\n'+''.join(imports))+'\n'.join(defs)+ending())
if __name__=='__main__':
    if len(sys.argv)>1:
        keys=[int(json.loads(s)[0].split('.')[-1],16) for s in (here/'index.jsonl').read_text().splitlines()[:64]]
        gen(keys)
    else:gen()
