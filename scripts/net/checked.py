"""Assemble the four unordered triples into one estimate per set of weights."""
from counts import labels,dest

for i in range(6):
    label=labels[i]
    tight='true' if i>=3 else 'false'
    body='module\npublic import N16.Triples.Statistics\n'
    body+=''.join(f'public import Certificates.Estimates.{label}.Identity{j}\n'for j in range(4))
    body+=f'''
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.{label}
open N16.Triples

theorem checked : s.Checked {tight} := by
  constructor
'''
    for j in range(4):
        body+=f'''  · apply Statistics.line_of_check
    intro x y z hx hy hz hd
    exact ready_nonneg Box{j}.valid (fun h => Box{j}.positive h hx hy hz hd)
'''
    body+='''
#print axioms checked
end N16.Estimates.'''+label+'\n'
    (dest/label/'Checked.lean').write_text(body)
