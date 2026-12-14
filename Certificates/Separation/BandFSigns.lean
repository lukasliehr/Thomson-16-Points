module

public import Certificates.Separation.BandF
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandF

def widths : CAP.UniPos.Params := ⟨6,62,62,1024,23⟩
noncomputable def polyNum : Nat := hex% "2000000000000000b4a2ffb6b62860028b00c0b48a60e001772f1b2e5b66000bbd49d54bbc8a00bc11dc9622b6c0030e235ac31e3ac008d4cab328cb1c00212fa3cf886834008e104251688ce0024d2be3e4140260099bd9863762be002cdcb081f65b6200"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3473408, 3440640, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandF
