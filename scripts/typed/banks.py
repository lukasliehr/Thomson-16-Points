"""Generate application of the checked exclusions at every index used by the search."""
import re,sys
from front import keys,names,root
from patches import parse

def generate(cut):
    nm=names(cut)
    mod='Prefix'+str(cut)
    outfile=root/'Certificates/Patches'/mod
    outfile.mkdir(exist_ok=True,parents=True)
    table=(root/f'scripts/graph/front/lookup{cut}.txt').read_text().splitlines()
    ref=(root/f'Certificates/Graph/{mod}/Main.lean').read_text()
    earlier=re.findall(r'TypedPremises X (\[.*\]) R\d.bad',ref)
    assert len(earlier)==10
    for i in range(10):
        imports=set()
        term='Accounted.start'
        parts=''
        j=0
        for line in table:
            r,s,h,k=line.split()
            if int(r)!=i:continue
            assert j==int(s)
            j+=1
            g,e,c=parse(k)
            if h=='cert':
                name=nm[k]
                lib='Cones'if name.startswith('Cone')else 'Patches'
                imports.add(f'public import Certificates.{lib}.Proofs.{name}\n')
                arg=f'.excluded ({name}.exclusion hx)'
            elif h=='degree':
                side='inl'if g<=4 else 'inr'
                arg=f'.degree (Or.{side} ⟨by decide +kernel,by decide +kernel⟩)'
            elif h=='geometry':
                arg='.clique rfl'if g==4 else '.threePages rfl'
            elif h=='previous':
                prev=re.findall(r'⟨(\d+), (\d+), (\d+)⟩',earlier[i])
                off=prev.index((str(g),str(e),str(c)))
                arg='.earlierRoot ('+'Or.inr ('*off+'Or.inl rfl'+')'*(off+1)
                arg='.earlierRoot (by simp only [List.mem_cons]; exact '+arg.split('Root (')[1]
            else:raise ValueError(h)
            term=f'(Accounted.step {term}\n    ({arg}))'
            if cut>9 and j%160==0:
                parts+=f'private theorem partial{j} {{x : Family}} (hx : Minimum x) : Accounted x {earlier[i]} bad {j} :=\n  {term}\n\n'
                term=f'(partial{j} hx)'
        out=f'''module
public import N16.Typed.Bank
public import Certificates.Graph.{mod}.R{i}
{''.join(sorted(imports))}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.{mod}.R{i}
open N16.Typed

{parts}theorem accounted {{x : Family}} (hx : Minimum x) : Accounted x {earlier[i]} bad {j} :=
  {term}

end N16.Graph.{mod}.R{i}
'''
        (outfile/f'Root{i}.lean').write_text(out)
    imports=''.join(f'public import Certificates.Patches.{mod}.Root{i}\n'for i in range(10))
    terms=',\n    '.join(f'(R{i}.accounted hx).premises'for i in range(10))
    (outfile/'All.lean').write_text(f'''module
public import Certificates.Graph.{mod}.Main
public import Certificates.Cones.All
public import N16.Zonal.Geometry
{imports}
set_option maxHeartbeats 0
@[expose] public section
namespace N16.Graph.{mod}

theorem verified {{x : Family}} (hx : Minimum x) : Inputs x :=
  ⟨{terms}⟩

theorem reaches {{x : Family}} (hx : Minimum x)
    (hq : ¬ Realizes x clique4)
    (hl : ∀ i, 4 ≤ degree x i) (hu : ∀ i, degree x i ≤ 6)
    (hs : ∑ v, degree x v ≤ 84) : Reached x :=
  coverage ⟨hx.1.1,fun i j ne => (hx.cap i j ne).le,hq,hl,hu⟩ hs hx.avoidsCones (verified hx)

#print axioms verified
#print axioms reaches
end N16.Graph.{mod}
''')

if __name__=='__main__':generate(int(sys.argv[1]))
