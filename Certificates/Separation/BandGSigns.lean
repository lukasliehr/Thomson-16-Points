module

public import Certificates.Separation.BandG
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.BandG

def widths : CAP.UniPos.Params := ⟨6,63,63,1024,23⟩
noncomputable def polyNum : Nat := hex% "4000000000000000b6ad5c45a7e6b801473c9450e49330004977cc8e16c4600165b52ceae415400c093dcc1299970018b841b607074e0022fbbb7c27963c004203d99fef8fe8008e2aca97050fd80126b600fd8ac4f00266f9ed9460f7e0059b95547690b8400"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 13631488, 13369344, 13107200, 12582912, 10485760, 9961472, 9437184, 8388608, 7864320, 7340032, 6291456, 4194304, 3670016, 3538944, 3473408, 3440640, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.BandG
