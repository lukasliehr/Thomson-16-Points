module

public import Certificates.Separation.BandAb
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandAb

def widths : CAP.UniPos.Params := ⟨6,63,63,1024,23⟩
noncomputable def polyNum : Nat := hex% "4000000000000000a5df0b231918680136a591d141a32000d4888fe95709200201bae6c7251f800aa771147a715d0016ff69a3537614002410a1278f0e3400439d841baa6af0008e2423696dddc8012667e335ef4da00266efd25719a3a0059b96c828c5e9800"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandAb
