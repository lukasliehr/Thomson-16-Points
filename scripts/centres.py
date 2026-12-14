"""Pack the dyadic centres of the inner penalty in 42-bit slots."""
from pathlib import Path
import gzip,json
from fractions import Fraction as Q
root=Path(__file__).resolve().parents[1]
src=root/'exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz'
if not src.exists():src=root/'Certificates/Reference'/src.relative_to(root)
obj=json.loads(gzip.decompress(src.read_bytes()))
z=0;slots=set()
for pair in obj['pairs']:
    i,j=pair['a'],pair['b']
    a,b,c=map(Q,pair['extra'])
    val=-b/(2*c)
    assert c==Q(-3,1000) and a==c*val**2
    t=val*(1<<40)
    assert t.denominator==1 and abs(t)<=(1<<40)
    index=j*(j-1)//2+i
    slots.add(index)
    z|=(abs(int(t))*2+int(t<0))<<(42*index)
assert len(slots)==120
(root/'Certificates/Local/Centres.lean').write_text(f'''module
public import N16.Local.LinkKernel
public import Certificates.Local.Data
import CAPNumeral.Hex

/-! The 120 centres of the penalty, in the order (0,1), (0,2), (1,2), … . -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.LData

noncomputable def taus : Nat := hex% "{z:x}"

/-- The squared error is bounded by 2⁻⁷⁰. -/
theorem link_ok : N16.Local.linkOk dat taus 40 (2 ^ 250) = true := by
  decide +kernel

end N16.LData
''')
