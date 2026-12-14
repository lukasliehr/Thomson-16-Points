module
public import Certificates.Graph.Tail.Data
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
public import Certificates.Patches.Proofs.Patch0746
public import Certificates.Patches.Proofs.Patch0747
public import Certificates.Patches.Proofs.Later7025
public import Certificates.Patches.Proofs.Later7026
public import Certificates.Patches.Proofs.Later7027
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
public import N16.Zonal.Geometry

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
@[expose] public section

namespace N16.Graph.Tail
private def terms60 : List Patch := [
  ⟨9, 64633000979, 480⟩,
  ⟨9, 60918736909, 480⟩,
  ⟨9, 64636544015, 480⟩,
  ⟨9, 64645059867, 480⟩,
  ⟨9, 64636639247, 480⟩,
  ⟨9, 64643278859, 480⟩,
  ⟨9, 62520707083, 480⟩,
  ⟨9, 64634636303, 480⟩,
  ⟨9, 61455353871, 480⟩,
  ⟨9, 64643279131, 480⟩,
  ⟨9, 64643278987, 480⟩,
  ⟨9, 64643025035, 480⟩,
  ⟨9, 64643279168, 496⟩,
  ⟨9, 64610506944, 496⟩,
  ⟨9, 64643279169, 496⟩,
  ⟨9, 64610506945, 496⟩,
  ⟨9, 64643215553, 496⟩,
  ⟨9, 64643279171, 496⟩,
  ⟨9, 64584242368, 496⟩,
  ⟨9, 64651859136, 496⟩,
  ⟨9, 64651875520, 496⟩,
  ⟨9, 64643248513, 496⟩,
  ⟨9, 64647442753, 496⟩,
  ⟨9, 64636957315, 496⟩,
  ⟨9, 66782374488, 504⟩,
  ⟨9, 66782374489, 504⟩,
  ⟨4, 63, 0⟩,
  ⟨5, 223, 0⟩]

private theorem encoding60 : certifiedList page60 terms60 0 = true := by decide +kernel

theorem checked60 {X : Family} (hx : Minimum X) (hq : ¬ Realizes X clique4) :
    Valid (contacts X) [] (leaf 7681 28 page60) := by
  apply leaf_valid _ _ rfl encoding60
  apply free_iff.mpr
  unfold Avoids terms60
  simp only [List.forall_mem_cons]
  exact ⟨N16.Typed.Later7013.exclusion hx,
    N16.Typed.Patch0740.exclusion hx,
    N16.Typed.Later7015.exclusion hx,
    N16.Typed.Later7016.exclusion hx,
    N16.Typed.Later7017.exclusion hx,
    N16.Typed.Patch0741.exclusion hx,
    N16.Typed.Patch0742.exclusion hx,
    N16.Typed.Patch0743.exclusion hx,
    N16.Typed.Patch0744.exclusion hx,
    N16.Typed.Patch0745.exclusion hx,
    N16.Typed.Patch0746.exclusion hx,
    N16.Typed.Patch0747.exclusion hx,
    N16.Typed.Later7025.exclusion hx,
    N16.Typed.Later7026.exclusion hx,
    N16.Typed.Later7027.exclusion hx,
    N16.Typed.Later7028.exclusion hx,
    N16.Typed.Later7029.exclusion hx,
    N16.Typed.Later7030.exclusion hx,
    N16.Typed.Later7031.exclusion hx,
    N16.Typed.Later7032.exclusion hx,
    N16.Typed.Later7033.exclusion hx,
    N16.Typed.Later7034.exclusion hx,
    N16.Typed.Later7035.exclusion hx,
    N16.Typed.Later7036.exclusion hx,
    N16.Typed.Tail0639.exclusion hx,
    N16.Typed.Tail0640.exclusion hx,
    hq,
    no_book hx.1.1 (fun i j h => (hx.cap i j h).le),by simp⟩

end N16.Graph.Tail
