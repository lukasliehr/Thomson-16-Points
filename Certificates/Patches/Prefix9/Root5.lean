module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix9.R5
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Cones.Proofs.Cone17
public import Certificates.Cones.Proofs.Cone21
public import Certificates.Patches.Proofs.Patch0004
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0020
public import Certificates.Patches.Proofs.Patch0023
public import Certificates.Patches.Proofs.Patch0025
public import Certificates.Patches.Proofs.Patch0029
public import Certificates.Patches.Proofs.Patch0032
public import Certificates.Patches.Proofs.Patch0033
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0036
public import Certificates.Patches.Proofs.Patch0041
public import Certificates.Patches.Proofs.Patch0043
public import Certificates.Patches.Proofs.Patch0059
public import Certificates.Patches.Proofs.Patch0060
public import Certificates.Patches.Proofs.Patch0061
public import Certificates.Patches.Proofs.Patch0063
public import Certificates.Patches.Proofs.Patch0080
public import Certificates.Patches.Proofs.Patch0100
public import Certificates.Patches.Proofs.Patch0135
public import Certificates.Patches.Proofs.Patch0145
public import Certificates.Patches.Proofs.Patch0165
public import Certificates.Patches.Proofs.Patch0170
public import Certificates.Patches.Proofs.Patch0205
public import Certificates.Patches.Proofs.Patch0206
public import Certificates.Patches.Proofs.Patch0217
public import Certificates.Patches.Proofs.Patch0362
public import Certificates.Patches.Proofs.Patch0382
public import Certificates.Patches.Proofs.Patch0393
public import Certificates.Patches.Proofs.Patch0396
public import Certificates.Patches.Proofs.Patch0420
public import Certificates.Patches.Proofs.Patch0462
public import Certificates.Patches.Proofs.Patch0463
public import Certificates.Patches.Proofs.Patch0464
public import Certificates.Patches.Proofs.Patch0465
public import Certificates.Patches.Proofs.Patch0490

set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.Prefix9.R5
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩] bad 46 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inl rfl)))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0004.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0020.exclusion hx)))
    (.excluded (Patch0025.exclusion hx)))
    (.excluded (Patch0032.exclusion hx)))
    (.excluded (Patch0033.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0036.exclusion hx)))
    (.excluded (Patch0041.exclusion hx)))
    (.excluded (Patch0043.exclusion hx)))
    (.excluded (Patch0060.exclusion hx)))
    (.excluded (Patch0061.exclusion hx)))
    (.excluded (Patch0063.exclusion hx)))
    (.excluded (Patch0100.exclusion hx)))
    (.excluded (Patch0135.exclusion hx)))
    (.excluded (Patch0145.exclusion hx)))
    (.excluded (Patch0165.exclusion hx)))
    (.excluded (Patch0170.exclusion hx)))
    (.excluded (Patch0205.exclusion hx)))
    (.excluded (Patch0206.exclusion hx)))
    (.excluded (Patch0217.exclusion hx)))
    (.excluded (Patch0393.exclusion hx)))
    (.excluded (Patch0396.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Cone12.exclusion hx)))
    (.excluded (Cone17.exclusion hx)))
    (.excluded (Cone21.exclusion hx)))
    (.excluded (Patch0023.exclusion hx)))
    (.excluded (Patch0029.exclusion hx)))
    (.excluded (Patch0059.exclusion hx)))
    (.excluded (Patch0080.exclusion hx)))
    (.excluded (Patch0362.exclusion hx)))
    (.excluded (Patch0382.exclusion hx)))
    (.excluded (Patch0420.exclusion hx)))
    (.excluded (Patch0462.exclusion hx)))
    (.excluded (Patch0463.exclusion hx)))
    (.excluded (Patch0464.exclusion hx)))
    (.excluded (Patch0465.exclusion hx)))
    (.excluded (Patch0490.exclusion hx)))

end N16.Graph.Prefix9.R5
