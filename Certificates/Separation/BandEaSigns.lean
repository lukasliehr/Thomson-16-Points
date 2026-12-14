module

public import Certificates.Separation.BandEa
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandEa

def widths : CAP.UniPos.Params := ⟨6,61,61,1024,23⟩
noncomputable def polyNum : Nat := hex% "1000000000000000aaccc90c72072004e34a9cd476e0800ab227ca5d93800079d0a5a45fc1000b1468e10b708c005d5ae04c94f030023bb337d85dbe0010d36355803428008e26e6d5bbd3200499ba5968d65080266ef5f9e80de00166e5b25351bf800"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3506176, 3473408, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandEa
