module

public import Certificates.Separation.BandDaa
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandDaa

def widths : CAP.UniPos.Params := ⟨6,63,63,1024,23⟩
noncomputable def polyNum : Nat := hex% "4000000000000000a4abce242c9ba80135b9708acab21000dc8f91cf27422002094592715ec5400a9e4cffbd3d450016fc866f2814220024167f77ebd314004397b188e68348008e1d6fdbb06208012665afa63647d00266ef85e64484a0059b96ce2120d6400"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13369344, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3506176, 3473408, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandDaa
