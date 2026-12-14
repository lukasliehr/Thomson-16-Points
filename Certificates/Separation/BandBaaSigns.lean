module

public import Certificates.Separation.BandBaa
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandBaa

def widths : CAP.UniPos.Params := ⟨6,61,61,1024,23⟩
noncomputable def polyNum : Nat := hex% "1000000000000000a59bc3b944704004da62cbc14261800d687076094124008096b62babf3e00aa37080fdf0d4005c003a684730f002415cba545a098010e722cab2a0dc008e207aee877c0004999ad676193f80266efc989fbde40166e5b26ac7a2600"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 8126464, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandBaa
