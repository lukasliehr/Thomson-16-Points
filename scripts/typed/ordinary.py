"""Rebase three-point witnesses containing additional Legendre blocks.

The declared lower bound includes the exact trace charge and the univariate
minorants include the off-diagonal zonal coefficients. Each equality is
verified by Lean. No solver or floating point oracle is trusted.
"""
from pathlib import Path
import gzip, json, os, re, sys, time
from fractions import Fraction as Q
import inner
from inner import ck, nf, emit, base, root
sys.path.insert(0,str(root/'scripts/separation'))
dest=root/'Certificates/Typed'
def tasks():
    boxes=(root/'Certificates/Cover/Inputs.lean').read_text()
    keys=re.findall(r'/-- `top30/cfg/(.*?).json` -/\ndef (\w+) : Box',boxes)
    skips=set((base/'smaller/results/required-top.txt').read_text().split())
    out={}
    for cfg,b in keys:
        if cfg in skips:continue
        if b.startswith('outer'):directory=base/'reduction/outer'
        elif 'Cell' in b:directory=base/'smaller/top/certs'
        else:continue
        path=directory/(cfg+'.cert.json.gz')
        assert path.is_file(),path
        out[b]=path
    out['g012Whole']=base/'smaller/top/certs/g012-tighter.cert.json.gz'
    assert len(out)==147
    return out

def legendre():
    t=[[Q(1)],[Q(0),Q(1)]]
    for k in range(1,12):
        t.append([x/(k+1) for x in nf.padd([Q(0)]+[(2*k+1)*v for v in t[k]],t[k-1],-k)])
    return t

def convert(file,mb=14,fb=41,eps=36,degree=6):
    inner.t0=time.time()
    obj=json.loads(gzip.decompress(file.read_bytes()))
    ct=ck.Cert(obj)
    assert not any(v for p in ct.pair.values() for v in p['extra'])
    inner.raw={(v['a'],v['k']):v for v in obj['roots']}
    u=max(26,max(v['V']['e'] for v in obj['zonal']))
    sp=2*u+12
    form=inner.make(ct,mb=mb,sP=sp,sF=fb,fBits=fb,eps=eps,D=degree)
    z={r['n']:[[x<<(u-r['V']['e'])for x in row] for row in r['V']['m']]for r in obj['zonal']}
    assert max(z)<=12
    cost=sum(ct.sizes[a]*x*x*4096 for m in z.values() for a,row in enumerate(m) for x in row)
    leg=legendre()
    form['signDepth']=min(50,eps+4)
    form['signPoly']={}
    for (a,b),poly in form['Kpoly'].items():
        v=list(poly)
        for k,r in z.items():
            f=8192*sum(x*y for x,y in zip(r[a],r[b],strict=True))
            v=nf.padd(v,[f*x for x in leg[k]])
        assert all(Q(x).denominator==1 for x in v)
        v=list(map(int,v))
        L=13 if any(v[7:]) else 7
        form['signPoly'][a,b]=v[:L]+[0]*max(0,L-len(v))
    d=nf.build(form,group=16)
    target=92911655303*(1<<sp)+cost*10**9,10**9*(1<<sp)
    diff=d['bound']-Q(*target)
    print(file.name,'margin',float(diff),'params',d['P'],'pieces',d['sign_pieces'],time.time()-inner.t0,flush=True)
    if diff<=0:
        if fb<60:return convert(file,21,65,52,degree)
        raise ValueError(f'negative margin {diff}')
    return d,target,z

def ordinary_body(d,target,z,ns):
    data=emit.body_of(d,target,ns)
    import zblock
    blocks=zblock.emit(z,q=d['P'].q)
    data=data.replace('theorem signs_ok : N11.Circ.signsOk2 params cert dom sP',f'''noncomputable def blocks : N16.Legendre.Blocks := {blocks}

theorem blocks_ok : N16.Legendre.ok blocks params.q = true := by decide +kernel

theorem signs_ok : N16.Typed.signsOk params cert dom blocks sP''')
    data=data.replace('end '+ns,'''theorem target_ok : N16.Typed.targetOk blocks params.q cert.n sP tp tq = true := by decide +kernel

end '''+ns)
    return data

def generate(b):
    file=tasks()[b]
    d,target,z=convert(file)
    name=b[0].upper()+b[1:]
    ns='N16.Typed.'+name
    data=ordinary_body(d,target,z,ns)
    s=emit.module_text([data],'# Typed exclusion for '+b)
    s=s.replace('import CAP.Transport.Hex','public import N16.Typed.Kernel\nimport CAPNumeral.Hex').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false').replace('python N11/ParallelResearch1/cert/emit.py','python scripts/typed/ordinary.py')
    (dest/'Data').mkdir(parents=True,exist_ok=True)
    (dest/'Data'/(name+'.lean')).write_text(s)
    pr=emit.holds_text(emit.entry_of(d,name,target,N=16)).split('/-- The sign conditions')[0]
    statement=f'''module
public import N16.Typed.Sound
public import Certificates.Typed.Data.{name}
public import N11.ParallelResearch1.Circ.Layout
public import Certificates.Cover.Route
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace {ns}
open CAP.Wsos N11.Circ

{pr}
theorem ones_ok : onesOk 16 params.q cert dom = true := by decide +kernel

theorem exclusion : Cover.Exclusion Cover.{b} :=
  box_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok ones_ok
    (by decide +kernel)

end {ns}
'''
    if b=='g012Whole':
        k=int(json.loads((base/'top30/cfg/g012-whole.json').read_text())['meta']['key'].split('.')[-1],16)
        rows=[(k>>(16*(15-i)))&65535 for i in range(16)]
        vals=[int((rows[i]&rows[j])==0)if (rows[i]>>j)&1 else 2+(rows[i]&rows[j]).bit_count()for j in range(16)for i in range(j)]
        packed=sum(x<<(4*i)for i,x in enumerate(vals))
        statement=statement.replace('Cover.Exclusion', 'Cover.MinExclusion').replace('  box_exclusion holds',f'  tight_exclusion (k := 0x{k:x}) (B := 0x{packed:x}) holds')
    (dest/'Proofs').mkdir(parents=True,exist_ok=True)
    (dest/'Proofs'/(name+'.lean')).write_text(statement)
    print('wrote',b,len(s),flush=True)

if __name__=='__main__':
    args=sys.argv[1:]
    if args[0]=='test':convert(tasks()[args[1]])
    elif args[0]=='all':
        from concurrent.futures import ProcessPoolExecutor
        import traceback
        with ProcessPoolExecutor(max_workers=int(args[1])) as pool:
            jobs={b:pool.submit(generate,b) for b in tasks() if not (dest/'Proofs'/(b[0].upper()+b[1:]+'.lean')).exists()}
            for b,job in jobs.items():
                try:job.result()
                except Exception:
                    print('FAIL',b,flush=True)
                    traceback.print_exc()
    else:
        for b in args:generate(b)
