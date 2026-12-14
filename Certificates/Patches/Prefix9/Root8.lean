module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix9.R8
public import Certificates.Cones.Proofs.Cone01
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Patches.Proofs.Patch0004
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0020
public import Certificates.Patches.Proofs.Patch0022
public import Certificates.Patches.Proofs.Patch0023
public import Certificates.Patches.Proofs.Patch0024
public import Certificates.Patches.Proofs.Patch0025
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0037
public import Certificates.Patches.Proofs.Patch0039
public import Certificates.Patches.Proofs.Patch0043
public import Certificates.Patches.Proofs.Patch0060
public import Certificates.Patches.Proofs.Patch0064
public import Certificates.Patches.Proofs.Patch0070
public import Certificates.Patches.Proofs.Patch0072
public import Certificates.Patches.Proofs.Patch0083
public import Certificates.Patches.Proofs.Patch0084
public import Certificates.Patches.Proofs.Patch0086
public import Certificates.Patches.Proofs.Patch0091
public import Certificates.Patches.Proofs.Patch0099
public import Certificates.Patches.Proofs.Patch0115
public import Certificates.Patches.Proofs.Patch0130
public import Certificates.Patches.Proofs.Patch0133
public import Certificates.Patches.Proofs.Patch0144
public import Certificates.Patches.Proofs.Patch0164
public import Certificates.Patches.Proofs.Patch0190
public import Certificates.Patches.Proofs.Patch0206
public import Certificates.Patches.Proofs.Patch0228
public import Certificates.Patches.Proofs.Patch0347
public import Certificates.Patches.Proofs.Patch0353
public import Certificates.Patches.Proofs.Patch0354
public import Certificates.Patches.Proofs.Patch0357

set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.Prefix9.R8
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩, ⟨6, 25951, 1⟩, ⟨6, 25947, 1⟩, ⟨6, 25679, 1⟩] bad 43 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inl rfl)))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0004.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0020.exclusion hx)))
    (.excluded (Patch0022.exclusion hx)))
    (.excluded (Patch0024.exclusion hx)))
    (.excluded (Patch0025.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0039.exclusion hx)))
    (.excluded (Patch0043.exclusion hx)))
    (.excluded (Patch0060.exclusion hx)))
    (.excluded (Patch0070.exclusion hx)))
    (.excluded (Patch0115.exclusion hx)))
    (.excluded (Patch0130.exclusion hx)))
    (.excluded (Patch0144.exclusion hx)))
    (.excluded (Patch0190.exclusion hx)))
    (.excluded (Patch0206.exclusion hx)))
    (.excluded (Patch0228.exclusion hx)))
    (.excluded (Cone01.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Cone12.exclusion hx)))
    (.excluded (Patch0023.exclusion hx)))
    (.excluded (Patch0037.exclusion hx)))
    (.excluded (Patch0064.exclusion hx)))
    (.excluded (Patch0072.exclusion hx)))
    (.excluded (Patch0083.exclusion hx)))
    (.excluded (Patch0084.exclusion hx)))
    (.excluded (Patch0086.exclusion hx)))
    (.excluded (Patch0091.exclusion hx)))
    (.excluded (Patch0099.exclusion hx)))
    (.excluded (Patch0133.exclusion hx)))
    (.excluded (Patch0164.exclusion hx)))
    (.excluded (Patch0347.exclusion hx)))
    (.excluded (Patch0353.exclusion hx)))
    (.excluded (Patch0354.exclusion hx)))
    (.excluded (Patch0357.exclusion hx)))

end N16.Graph.Prefix9.R8
