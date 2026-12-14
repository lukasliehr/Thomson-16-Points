module

public import Certificates.Separation.Upper
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.Upper

def widths : CAP.UniPos.Params := ⟨6,62,62,1024,23⟩
noncomputable def polyNum : Nat := hex% "2000000000000000ac6642decfc550026f2d531610368002a9f177a4e612000f91d2ba19373800acb77374287e6002dd2950a7554b000912445b8164a000220715e182e3d0008df8e0962041d0024c301588503680099b70dbc7d3f6002cdcb700a79d7800"
def cuts : List Nat := [15728640, 15597568, 15532032, 15466496, 15204352, 14680064, 12582912, 12058624, 11534336, 10485760, 9437184, 8912896, 8388608, 4194304, 3670016, 3604480, 3571712, 3538944, 3407872, 3145728, 2097152, 0]

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.Upper
