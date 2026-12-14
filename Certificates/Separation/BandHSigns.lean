module

public import Certificates.Separation.BandH
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandH

def widths : CAP.UniPos.Params := ⟨6,63,63,1024,23⟩
noncomputable def polyNum : Nat := hex% "4000000000000000b87b3f493625680148a7a02b7add30003a3d3400ea60600157a094412798c00c31c227f059690018e17e2ca928f60022d72e23545c6c0041db56f832b1b8008e30e430fb69880126bf462d2361700266fab0fbd2c2e0059b951b433753c00"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13369344, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3473408, 3440640, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandH
