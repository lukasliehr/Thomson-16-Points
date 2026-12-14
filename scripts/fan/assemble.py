"""Generate the exhaustive correspondence between all fan pieces and the prefix."""
from index import tables,allkeys
from small import *
from pathlib import Path
srcdir=src/'Certificates/Fan'
dest=srcdir/'Assembly'
ranks=[0,1,2,3,5]
def join(parts):
    if len(parts)==1:return parts[0]
    h=len(parts)//2
    return f'(segment.join {join(parts[:h])}\n    {join(parts[h:])})'
def emit(path,imports,body):
    p=dest/(path+'.lean')
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_text('module\n'+''.join(f'public import {m}\n'for m in sorted(set(imports)))+'''
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

'''+body+'\nend N16.Graph.Fan\n')
def make():
    d=allkeys()
    case={i:q for k in range(628)for i,q in info(k).items()}
    assert len(case)==len(d)==20086
    hits=set();allmods=[]
    for rank in ranks:
        banks=tables(rank)
        imports=['N16.Graph.Fan.Census',f'Certificates.Graph.Prefix11.R{rank}']
        own=imports.copy()
        conclusions=[]
        for j,bank in banks.items():
            b=f'R{rank}.b{j}';terms=[]
            for a in range(0,len(bank),128):
                z=min(a+128,len(bank))
                part=f'R{rank}.B{j:02}P{a//128:03}'
                name=f'row_{rank}_{j}_{a}'
                mod=imports.copy()
                term=f'(segment.empty {rank} {b} {a})'
                k=a
                while k<z:
                    if bank[k][0]<11:
                        t=k+1
                        while t<z and bank[t][0]<11:t+=1
                        term=f'(segment.omitSmall {term}\n    {t-k} (by decide +kernel))'
                        k=t;continue
                    assert bank[k][0]==11
                    [i]=d[bank[k]]
                    assert case[i][1]==rank and i not in hits
                    hits.add(i)
                    mod.append('Certificates.Fan.'+(f'Short.S{i//32:04}'if small(case[i])else f'Long.L{i:05}'))
                    term=f'(segment.push {term}\n    (@hit{i}))'
                    k+=1
                body=f'theorem {name} : segment {rank} {b} {a} {z} :=\n  {term}\n'
                own.append('Certificates.Fan.Assembly.'+part)
                emit(part.replace('.','/'),mod,body)
                terms.append(name)
            conclusions.append('(segment.all '+join(terms)+')')
        body=f'theorem finished{rank} : Complete {rank} R{rank}.layers := by\n  unfold Complete R{rank}.layers\n  simp only [List.forall_mem_cons]\n  exact ⟨'+',\n    '.join(conclusions)+', (by simp)⟩\n\n#print axioms finished'+str(rank)+'\n'
        emit('Root'+str(rank),own,body)
        allmods.append('Certificates.Fan.Assembly.Root'+str(rank))
    assert hits==set(range(len(case)))
    emit('All',allmods+['Certificates.Fan.Conclusion'],'''/-- The five possible extremal links, including all continuations. -/
theorem census : Census :=
  ⟨finished0,finished1,finished2,finished3,finished5⟩

/-- Every global minimum has a representative in the checked catalogue. -/
theorem covered : Enumerates extended := enumeration census

/-- The full Thomson theorem for sixteen points. -/
theorem thomson16 : Thomson16 := solution census

/-- info: 'N16.Graph.Fan.thomson16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson16
''')
    print(len(hits),'distinct prefixes covered by the assembly',flush=True)
if __name__=='__main__':make()
