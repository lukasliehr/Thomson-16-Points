module

public import Certificates.Separation.BandAa
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandAa

def widths : CAP.UniPos.Params := ⟨6,60,60,1024,23⟩
noncomputable def polyNum : Nat := hex% "800000000000000a64ca6d50fe78009b634c862f50400345035b033c77004005634d6fea300aae3ad14cfc5400b811342d68cd4009030f1f87c63a008739b4fa560aa008e248fe421d1c0093339535e61d00099bbe3fff72e700b372d9887138b00"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandAa
