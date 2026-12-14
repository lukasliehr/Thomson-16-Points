module
public import N16.Graph.Layer
public import Certificates.Patches.Proofs.Tail0638
public import Certificates.Patches.Proofs.Later6999
public import Certificates.Patches.Proofs.Later7000
public import Certificates.Patches.Proofs.Later7001
public import Certificates.Patches.Proofs.Later7002
public import Certificates.Patches.Proofs.Patch0739
public import Certificates.Patches.Proofs.Later7005
public import Certificates.Patches.Proofs.Later7006
public import Certificates.Patches.Proofs.Later7007
public import Certificates.Patches.Proofs.Later7008
public import Certificates.Patches.Proofs.Later7009
public import Certificates.Patches.Proofs.Later7010
public import Certificates.Patches.Proofs.Later7011
public import Certificates.Patches.Proofs.Later7012
public import Certificates.Patches.Proofs.Later7013
public import Certificates.Patches.Proofs.Patch0740
public import Certificates.Patches.Proofs.Later7015
public import Certificates.Patches.Proofs.Later7016
public import Certificates.Patches.Proofs.Later7017
public import Certificates.Patches.Proofs.Patch0741
public import Certificates.Patches.Proofs.Patch0742
public import Certificates.Patches.Proofs.Patch0743
public import Certificates.Patches.Proofs.Patch0744
public import Certificates.Patches.Proofs.Patch0745
public import Certificates.Patches.Proofs.Patch0747
public import Certificates.Patches.Proofs.Later7026
public import Certificates.Patches.Proofs.Later7028
public import Certificates.Patches.Proofs.Later7029
public import Certificates.Patches.Proofs.Later7030
public import Certificates.Patches.Proofs.Later7031
public import Certificates.Patches.Proofs.Later7032
public import Certificates.Patches.Proofs.Later7033
public import Certificates.Patches.Proofs.Later7034
public import Certificates.Patches.Proofs.Later7035
public import Certificates.Patches.Proofs.Later7036
public import Certificates.Patches.Proofs.Tail0639
public import Certificates.Patches.Proofs.Tail0640

set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public section
namespace N16.Graph.Blockers
open N16.Typed

def s75 : List Patch :=
  [⟨9,64632934419,480⟩,
   ⟨9,64632809491,480⟩,
   ⟨9,64645519625,480⟩,
   ⟨9,64645329161,480⟩,
   ⟨9,64637114510,480⟩,
   ⟨9,64643025161,480⟩,
   ⟨9,64632460289,480⟩,
   ⟨9,64633000961,480⟩,
   ⟨9,64628600323,480⟩,
   ⟨9,64628329475,480⟩,
   ⟨9,64628329987,480⟩,
   ⟨9,64637127683,480⟩,
   ⟨9,64637128195,480⟩,
   ⟨9,64637258755,480⟩,
   ⟨9,64633000979,480⟩,
   ⟨9,60918736909,480⟩,
   ⟨9,64636544015,480⟩,
   ⟨9,64645059867,480⟩,
   ⟨9,64636639247,480⟩,
   ⟨9,64643278859,480⟩,
   ⟨9,62520707083,480⟩,
   ⟨9,64634636303,480⟩,
   ⟨9,61455353871,480⟩,
   ⟨9,64643279131,480⟩,
   ⟨9,64643025035,480⟩,
   ⟨9,64610506944,496⟩,
   ⟨9,64610506945,496⟩,
   ⟨9,64643215553,496⟩,
   ⟨9,64643279171,496⟩,
   ⟨9,64584242368,496⟩,
   ⟨9,64651859136,496⟩,
   ⟨9,64651875520,496⟩,
   ⟨9,64643248513,496⟩,
   ⟨9,64647442753,496⟩,
   ⟨9,64636957315,496⟩,
   ⟨9,66782374488,504⟩,
   ⟨9,66782374489,504⟩]

theorem clear75 {x : Family} (hx : Minimum x) : Avoids x s75 := by
  unfold Avoids s75
  simp only [List.forall_mem_cons]
  exact ⟨Tail0638.exclusion hx,
    Later6999.exclusion hx,
    Later7000.exclusion hx,
    Later7001.exclusion hx,
    Later7002.exclusion hx,
    Patch0739.exclusion hx,
    Later7005.exclusion hx,
    Later7006.exclusion hx,
    Later7007.exclusion hx,
    Later7008.exclusion hx,
    Later7009.exclusion hx,
    Later7010.exclusion hx,
    Later7011.exclusion hx,
    Later7012.exclusion hx,
    Later7013.exclusion hx,
    Patch0740.exclusion hx,
    Later7015.exclusion hx,
    Later7016.exclusion hx,
    Later7017.exclusion hx,
    Patch0741.exclusion hx,
    Patch0742.exclusion hx,
    Patch0743.exclusion hx,
    Patch0744.exclusion hx,
    Patch0745.exclusion hx,
    Patch0747.exclusion hx,
    Later7026.exclusion hx,
    Later7028.exclusion hx,
    Later7029.exclusion hx,
    Later7030.exclusion hx,
    Later7031.exclusion hx,
    Later7032.exclusion hx,
    Later7033.exclusion hx,
    Later7034.exclusion hx,
    Later7035.exclusion hx,
    Later7036.exclusion hx,
    Tail0639.exclusion hx,
    Tail0640.exclusion hx, (by simp)⟩

end N16.Graph.Blockers
