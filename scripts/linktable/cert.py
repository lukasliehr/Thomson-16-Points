"""Generate universal tests of all ordered projections of each complete link."""
from search import root,stars

def generate():
    data=list(stars()); ranked=sorted(data)
    for r in range(6):
        lines=['''module
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-! # Verified projections of the eligible complete stars -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.LinkTable
''']
        for k,rec in enumerate(data):
            rank,g,c,M=rec
            if rank<ranked[r][0]:continue
            tie='true' if rank==ranked[r][0] else 'false'
            lines.append(f'theorem row_{r}_{k} : verify t{r} {len(M)} {g} {c} {tie} = true := by decide +kernel')
        lines.extend(['','end N16.Graph.LinkTable',''])
        (root/f'Certificates/LinkTable/Rows{r}.lean').write_text('\n'.join(lines))

if __name__=='__main__':generate()

def assembly():
    data=list(stars());ranked=sorted(data)
    lines=['module','public import N16.Graph.LinkTable.Accepted']+[f'public import Certificates.LinkTable.Rows{i}'for i in range(6)]
    lines+=['''
/-! # Exhaustiveness of the six threshold tables -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.LinkTable
''']
    for i in range(6):
        lines+=[f'theorem covers_{i} : ∀ P ∈ links, P ∈ earlier {i} ∨ Accepted t{i} {i} P := by',
                '  unfold links','  simp only [List.forall_mem_cons]','  exact ⟨']
        for k,r in enumerate(data):
            if r in ranked[:i]:
                lines.append('    Or.inl (by simp [earlier,priority]),')
            else:
                lines.append(f'    Or.inr ⟨by decide +kernel,row_{i}_{k}⟩,')
        lines+=['    by simp⟩','']
    lines+=['''theorem covers {r : ℕ} (hr : r ≤ 5) : ∀ P ∈ links, P ∈ earlier r ∨ Accepted (table r) r P := by
  interval_cases r
'''.rstrip()]
    lines+=[f'  · exact covers_{i}'for i in range(6)]
    lines+=['''

theorem root_mem {r : ℕ} (hr : r ≤ 5) : root r ∈ links := by
  interval_cases r <;> simp [root,priority,links]

end N16.Graph.LinkTable
''']
    (root/'Certificates/LinkTable/Checks.lean').write_text('\n'.join(lines))

if __name__=='__main__':assembly()
