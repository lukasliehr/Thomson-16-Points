module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix9.R7
public import Certificates.Cones.Proofs.Cone03
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Patches.Proofs.Patch0004
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0020
public import Certificates.Patches.Proofs.Patch0022
public import Certificates.Patches.Proofs.Patch0024
public import Certificates.Patches.Proofs.Patch0025
public import Certificates.Patches.Proofs.Patch0028
public import Certificates.Patches.Proofs.Patch0029
public import Certificates.Patches.Proofs.Patch0031
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0035
public import Certificates.Patches.Proofs.Patch0036
public import Certificates.Patches.Proofs.Patch0037
public import Certificates.Patches.Proofs.Patch0038
public import Certificates.Patches.Proofs.Patch0039
public import Certificates.Patches.Proofs.Patch0040
public import Certificates.Patches.Proofs.Patch0042
public import Certificates.Patches.Proofs.Patch0059
public import Certificates.Patches.Proofs.Patch0068
public import Certificates.Patches.Proofs.Patch0070
public import Certificates.Patches.Proofs.Patch0072
public import Certificates.Patches.Proofs.Patch0073
public import Certificates.Patches.Proofs.Patch0084
public import Certificates.Patches.Proofs.Patch0086
public import Certificates.Patches.Proofs.Patch0097
public import Certificates.Patches.Proofs.Patch0099
public import Certificates.Patches.Proofs.Patch0129
public import Certificates.Patches.Proofs.Patch0184
public import Certificates.Patches.Proofs.Patch0205
public import Certificates.Patches.Proofs.Patch0215
public import Certificates.Patches.Proofs.Patch0226
public import Certificates.Patches.Proofs.Patch0346
public import Certificates.Patches.Proofs.Patch0352
public import Certificates.Patches.Proofs.Patch0356

set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.Prefix9.R7
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩, ⟨6, 25951, 1⟩, ⟨6, 25947, 1⟩] bad 48 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inl rfl)))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0004.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0020.exclusion hx)))
    (.excluded (Patch0022.exclusion hx)))
    (.excluded (Patch0024.exclusion hx)))
    (.excluded (Patch0025.exclusion hx)))
    (.excluded (Patch0028.exclusion hx)))
    (.excluded (Patch0031.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0036.exclusion hx)))
    (.excluded (Patch0038.exclusion hx)))
    (.excluded (Patch0039.exclusion hx)))
    (.excluded (Patch0040.exclusion hx)))
    (.excluded (Patch0042.exclusion hx)))
    (.excluded (Patch0070.exclusion hx)))
    (.excluded (Patch0073.exclusion hx)))
    (.excluded (Patch0097.exclusion hx)))
    (.excluded (Patch0129.exclusion hx)))
    (.excluded (Patch0205.exclusion hx)))
    (.excluded (Patch0215.exclusion hx)))
    (.excluded (Patch0226.exclusion hx)))
    (.excluded (Cone03.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Cone12.exclusion hx)))
    (.excluded (Patch0029.exclusion hx)))
    (.excluded (Patch0035.exclusion hx)))
    (.excluded (Patch0037.exclusion hx)))
    (.excluded (Patch0059.exclusion hx)))
    (.excluded (Patch0068.exclusion hx)))
    (.excluded (Patch0072.exclusion hx)))
    (.excluded (Patch0084.exclusion hx)))
    (.excluded (Patch0086.exclusion hx)))
    (.excluded (Patch0099.exclusion hx)))
    (.excluded (Patch0184.exclusion hx)))
    (.excluded (Patch0346.exclusion hx)))
    (.excluded (Patch0352.exclusion hx)))
    (.excluded (Patch0356.exclusion hx)))

end N16.Graph.Prefix9.R7
