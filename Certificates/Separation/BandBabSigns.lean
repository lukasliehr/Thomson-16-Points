module

public import Certificates.Separation.BandBab
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandBab

def widths : CAP.UniPos.Params := ⟨6,62,62,1024,23⟩
noncomputable def polyNum : Nat := hex% "2000000000000000a53937d28eb1f0026cfe2294fdb0400365f8810bf12800101dc8cda9ff5800a9d333f8dc0ea002dfad484346e3800906804fccba5c0021cecf4cf0ef60008e20068f4d58f0024cce1dc6580240099bbfc5b89764002cdcb63a1b09e800"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13369344, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandBab
