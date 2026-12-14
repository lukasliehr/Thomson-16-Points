"""Generate typed exclusions of closed contact patches, starting with the cone census."""
import sys, traceback
from concurrent.futures import ProcessPoolExecutor
from ordinary import base,root,convert,ordinary_body,emit

def parse(key):
    m,closed,edges=key.split('.')
    m=int(m)
    e=int(edges,16)
    c=sum(int(v)<<i for i,v in enumerate(closed))
    g=sum(((e>>(m*(m-1-j)))&((1<<j)-1))<<(j*(j-1)//2) for j in range(m))
    return m,g,c

def source(k,d):
    for folder in ['reduction','smaller/history','smaller/patches']:
        f=base/folder/'cert/theta-3_10'/('D'+str(d))/k.split('.')[0]/(k+'.cert.json.gz')
        if f.exists():return f
    f=root/"Certificates/Patches/Source/cert/theta-3_10"/("D"+str(d))/k.split(".")[0]/(k+".cert.json.gz")
    if f.exists():return f
    raise FileNotFoundError(k)

def generate(name,k,deg,folder):
    m,g,c=parse(k)
    file=source(k,deg)
    d,target,z=convert(file,degree=int(deg))
    ns='N16.Typed.'+name
    data=ordinary_body(d,target,z,ns)
    s=emit.module_text([data],'# Typed exclusion of '+k)
    s=s.replace('import CAP.Transport.Hex','public import N16.Typed.Weights\nimport CAPNumeral.Hex').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false').replace('python N11/ParallelResearch1/cert/emit.py','python scripts/typed/patches.py')
    (folder/'Data').mkdir(parents=True,exist_ok=True)
    (folder/'Data'/(name+'.lean')).write_text(s)
    pr=emit.holds_text(emit.entry_of(d,name,target,N=16)).split('/-- The sign conditions')[0]
    statement=f'''module
public import N16.Typed.Patch
public import Certificates.{folder.name}.Data.{name}

set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace {ns}
open CAP.Wsos N11.Circ

{pr}
theorem exclusion {{x : Family}} (hx : Minimum x) : ¬Graph.Realizes x ⟨{m},{g},{c}⟩ :=
  patch_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok
    (by decide +kernel) hx

end {ns}
'''
    (folder/'Proofs').mkdir(parents=True,exist_ok=True)
    (folder/'Proofs'/(name+'.lean')).write_text(statement)
    print('wrote',name,len(s),flush=True)

def build(rows,folder,jobs):
    with ProcessPoolExecutor(max_workers=jobs)as pool:
        tasks={name:pool.submit(generate,name,key,degree,folder)for name,key,degree in rows if not (folder/'Proofs'/(name+'.lean')).exists()}
        fail=[]
        for name,job in tasks.items():
            try:job.result()
            except Exception:
                print('FAIL',name,flush=True);traceback.print_exc();fail.append(name)
        if fail:raise RuntimeError(fail)

def cones(jobs):
    rows=[(f'Cone{i:02}',*line.split())for i,line in enumerate((base/'reduction/link-witnesses.txt').read_text().splitlines())]
    folder=root/'Certificates/Cones'
    build(rows,folder,jobs)
    imports=''.join('public import Certificates.Cones.Proofs.'+n+'\n'for n,_,_ in rows)
    proofs=',\n    '.join(n+'.exclusion hx' for n,_,_ in rows)
    (folder/'All.lean').write_text(f'''module
public import Certificates.Graph.Cones
{imports}
set_option maxHeartbeats 0
@[expose] public section
namespace N16
open Typed Graph

theorem Minimum.avoidsCones {{x : Family}} (hx : Minimum x) : Avoids x forbiddenCones := by
  unfold Avoids forbiddenCones
  simp only [List.forall_mem_cons]
  exact ⟨{proofs}, (by simp)⟩

theorem Minimum.cone {{x : Family}} (hx : Minimum x) (v : Fin 16) :
    Reaches x v completeStars := cone_census hx.avoidsCones v

#print axioms Minimum.cone
end N16
''')

if __name__=='__main__':
    cones(int(sys.argv[1])if len(sys.argv)>1 else 2)
