"""Generate the suffix exclusion list and the theorem discharging its analytic premises."""
from pool import pool,root
from patches import parse

files=root/'Certificates/Patches/Final'
files.mkdir(parents=True,exist_ok=True)
nm={k:(n,d) for n,k,d in pool()}
lines=[t.split() for t in (root/'scripts/graph/tail/typed.txt').read_text().splitlines()]
assert len(lines)==len(set(k for k,d in lines))==7237
imports=[];proofs=[];banks=[]
for i in range(0,len(lines),96):
    n=i//96
    label=f'Section{n:02}'
    deps=[];terms=[];arms=[]
    for k,d in lines[i:i+96]:
        name,deg=nm[k]
        assert d==deg
        lib='Cones'if name.startswith('Cone')else 'Patches'
        deps.append(f'public import Certificates.{lib}.Proofs.{name}\n')
        m,g,c=parse(k)
        terms.append(f'⟨{m},{g},{c}⟩')
        arms.append(f'{name}.exclusion hx')
    imports.append(f'public import Certificates.Patches.Final.{label}\n')
    banks.append(f's{n}')
    proofs.append(f'(clear{n} hx)')
    text='module\npublic import N16.Graph.Layer\n'+''.join(deps)+'''
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Graph.Blockers
open N16.Typed
'''+f'''
def s{n} : List Patch :=
  ['''+',\n   '.join(terms)+f''']

theorem clear{n} {{x : Family}} (hx : Minimum x) : Avoids x s{n} := by
  unfold Avoids s{n}
  simp only [List.forall_mem_cons]
  exact ⟨'''+',\n    '.join(arms)+''', (by simp)⟩

end N16.Graph.Blockers
'''
    (files/(label+'.lean')).write_text(text)
def tree(seq,op):
    if len(seq)==1:return seq[0]
    h=len(seq)//2
    return op.format(tree(seq[:h],op),tree(seq[h:],op))
(files/'All.lean').write_text('module\n'+''.join(imports)+'''
/-! # Energy exclusions used in the five-label extension -/
set_option maxHeartbeats 0
@[expose] public section
namespace N16.Graph.Blockers

private theorem join {x : Family} {a b : List Patch} (ha : Avoids x a) (hb : Avoids x b) :
    Avoids x (a ++ b) := by
  intro P hp
  exact (List.mem_append.mp hp).elim (ha P) (hb P)

def all : List Patch :=
  '''+tree(banks,'({} ++ {})')+'''

theorem avoided {x : Family} (hx : Minimum x) : Avoids x all :=
  '''+tree(proofs,'(join {}\n    {})')+'''

#print axioms avoided
end N16.Graph.Blockers
''')
