module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix9.R9
public import Certificates.Cones.Proofs.Cone01
public import Certificates.Cones.Proofs.Cone03
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0019
public import Certificates.Patches.Proofs.Patch0028
public import Certificates.Patches.Proofs.Patch0030
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0035
public import Certificates.Patches.Proofs.Patch0036
public import Certificates.Patches.Proofs.Patch0038
public import Certificates.Patches.Proofs.Patch0039
public import Certificates.Patches.Proofs.Patch0040
public import Certificates.Patches.Proofs.Patch0060
public import Certificates.Patches.Proofs.Patch0092
public import Certificates.Patches.Proofs.Patch0121
public import Certificates.Patches.Proofs.Patch0125
public import Certificates.Patches.Proofs.Patch0126
public import Certificates.Patches.Proofs.Patch0132
public import Certificates.Patches.Proofs.Patch0137
public import Certificates.Patches.Proofs.Patch0138
public import Certificates.Patches.Proofs.Patch0139
public import Certificates.Patches.Proofs.Patch0143
public import Certificates.Patches.Proofs.Patch0162
public import Certificates.Patches.Proofs.Patch0169
public import Certificates.Patches.Proofs.Patch0182
public import Certificates.Patches.Proofs.Patch0183
public import Certificates.Patches.Proofs.Patch0188
public import Certificates.Patches.Proofs.Patch0189
public import Certificates.Patches.Proofs.Patch0192
public import Certificates.Patches.Proofs.Patch0193
public import Certificates.Patches.Proofs.Patch0199
public import Certificates.Patches.Proofs.Patch0200
public import Certificates.Patches.Proofs.Patch0201
public import Certificates.Patches.Proofs.Patch0204
public import Certificates.Patches.Proofs.Patch0345
public import Certificates.Patches.Proofs.Patch0348
public import Certificates.Patches.Proofs.Patch0349
public import Certificates.Patches.Proofs.Patch0351
public import Certificates.Patches.Proofs.Patch0355
public import Certificates.Patches.Proofs.Patch0358
public import Certificates.Patches.Proofs.Patch0361
public import Certificates.Patches.Proofs.Patch0363

set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.Prefix9.R9
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩, ⟨6, 25951, 1⟩, ⟨6, 25947, 1⟩, ⟨6, 25679, 1⟩, ⟨6, 25931, 1⟩] bad 53 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0019.exclusion hx)))
    (.excluded (Patch0028.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0036.exclusion hx)))
    (.excluded (Patch0038.exclusion hx)))
    (.excluded (Patch0039.exclusion hx)))
    (.excluded (Patch0040.exclusion hx)))
    (.excluded (Patch0060.exclusion hx)))
    (.excluded (Patch0125.exclusion hx)))
    (.excluded (Patch0126.exclusion hx)))
    (.excluded (Patch0132.exclusion hx)))
    (.excluded (Patch0138.exclusion hx)))
    (.excluded (Patch0139.exclusion hx)))
    (.excluded (Patch0143.exclusion hx)))
    (.excluded (Patch0188.exclusion hx)))
    (.excluded (Patch0189.exclusion hx)))
    (.excluded (Patch0192.exclusion hx)))
    (.excluded (Patch0193.exclusion hx)))
    (.excluded (Patch0199.exclusion hx)))
    (.excluded (Patch0200.exclusion hx)))
    (.excluded (Patch0201.exclusion hx)))
    (.excluded (Patch0204.exclusion hx)))
    (.excluded (Cone01.exclusion hx)))
    (.excluded (Cone03.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Patch0030.exclusion hx)))
    (.excluded (Patch0035.exclusion hx)))
    (.excluded (Patch0092.exclusion hx)))
    (.excluded (Patch0121.exclusion hx)))
    (.excluded (Patch0137.exclusion hx)))
    (.excluded (Patch0162.exclusion hx)))
    (.excluded (Patch0169.exclusion hx)))
    (.excluded (Patch0182.exclusion hx)))
    (.excluded (Patch0183.exclusion hx)))
    (.excluded (Patch0345.exclusion hx)))
    (.excluded (Patch0348.exclusion hx)))
    (.excluded (Patch0349.exclusion hx)))
    (.excluded (Patch0351.exclusion hx)))
    (.excluded (Patch0355.exclusion hx)))
    (.excluded (Patch0358.exclusion hx)))
    (.excluded (Patch0361.exclusion hx)))
    (.excluded (Patch0363.exclusion hx)))

end N16.Graph.Prefix9.R9
