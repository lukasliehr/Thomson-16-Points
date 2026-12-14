module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix9.R6
public import Certificates.Cones.Proofs.Cone03
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Cones.Proofs.Cone17
public import Certificates.Cones.Proofs.Cone21
public import Certificates.Patches.Proofs.Patch0004
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0020
public import Certificates.Patches.Proofs.Patch0023
public import Certificates.Patches.Proofs.Patch0024
public import Certificates.Patches.Proofs.Patch0025
public import Certificates.Patches.Proofs.Patch0027
public import Certificates.Patches.Proofs.Patch0028
public import Certificates.Patches.Proofs.Patch0029
public import Certificates.Patches.Proofs.Patch0031
public import Certificates.Patches.Proofs.Patch0032
public import Certificates.Patches.Proofs.Patch0033
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0036
public import Certificates.Patches.Proofs.Patch0037
public import Certificates.Patches.Proofs.Patch0039
public import Certificates.Patches.Proofs.Patch0042
public import Certificates.Patches.Proofs.Patch0043
public import Certificates.Patches.Proofs.Patch0063
public import Certificates.Patches.Proofs.Patch0064
public import Certificates.Patches.Proofs.Patch0068
public import Certificates.Patches.Proofs.Patch0070
public import Certificates.Patches.Proofs.Patch0071
public import Certificates.Patches.Proofs.Patch0074
public import Certificates.Patches.Proofs.Patch0075
public import Certificates.Patches.Proofs.Patch0077
public import Certificates.Patches.Proofs.Patch0078
public import Certificates.Patches.Proofs.Patch0080
public import Certificates.Patches.Proofs.Patch0086
public import Certificates.Patches.Proofs.Patch0094
public import Certificates.Patches.Proofs.Patch0100
public import Certificates.Patches.Proofs.Patch0103
public import Certificates.Patches.Proofs.Patch0104
public import Certificates.Patches.Proofs.Patch0122
public import Certificates.Patches.Proofs.Patch0130
public import Certificates.Patches.Proofs.Patch0131
public import Certificates.Patches.Proofs.Patch0134
public import Certificates.Patches.Proofs.Patch0136
public import Certificates.Patches.Proofs.Patch0141
public import Certificates.Patches.Proofs.Patch0142
public import Certificates.Patches.Proofs.Patch0170
public import Certificates.Patches.Proofs.Patch0171
public import Certificates.Patches.Proofs.Patch0194
public import Certificates.Patches.Proofs.Patch0203
public import Certificates.Patches.Proofs.Patch0229
public import Certificates.Patches.Proofs.Patch0233
public import Certificates.Patches.Proofs.Patch0258
public import Certificates.Patches.Proofs.Patch0330
public import Certificates.Patches.Proofs.Patch0336
public import Certificates.Patches.Proofs.Patch0360
public import Certificates.Patches.Proofs.Patch0365
public import Certificates.Patches.Proofs.Patch0383
public import Certificates.Patches.Proofs.Patch0387
public import Certificates.Patches.Proofs.Patch0392
public import Certificates.Patches.Proofs.Patch0418
public import Certificates.Patches.Proofs.Patch0461
public import Certificates.Patches.Proofs.Patch0467
public import Certificates.Patches.Proofs.Patch0488
public import Certificates.Patches.Proofs.Patch0491
public import Certificates.Patches.Proofs.Patch0525
public import Certificates.Patches.Proofs.Patch0526

set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Graph.Prefix9.R6
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩, ⟨6, 25951, 1⟩] bad 75 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inl rfl)))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0004.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0020.exclusion hx)))
    (.excluded (Patch0024.exclusion hx)))
    (.excluded (Patch0025.exclusion hx)))
    (.excluded (Patch0027.exclusion hx)))
    (.excluded (Patch0028.exclusion hx)))
    (.excluded (Patch0031.exclusion hx)))
    (.excluded (Patch0032.exclusion hx)))
    (.excluded (Patch0033.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0036.exclusion hx)))
    (.excluded (Patch0039.exclusion hx)))
    (.excluded (Patch0042.exclusion hx)))
    (.excluded (Patch0043.exclusion hx)))
    (.excluded (Patch0063.exclusion hx)))
    (.excluded (Patch0070.exclusion hx)))
    (.excluded (Patch0075.exclusion hx)))
    (.excluded (Patch0077.exclusion hx)))
    (.excluded (Patch0100.exclusion hx)))
    (.excluded (Patch0104.exclusion hx)))
    (.excluded (Patch0122.exclusion hx)))
    (.excluded (Patch0130.exclusion hx)))
    (.excluded (Patch0131.exclusion hx)))
    (.excluded (Patch0141.exclusion hx)))
    (.excluded (Patch0142.exclusion hx)))
    (.excluded (Patch0170.exclusion hx)))
    (.excluded (Patch0171.exclusion hx)))
    (.excluded (Patch0194.exclusion hx)))
    (.excluded (Patch0203.exclusion hx)))
    (.excluded (Patch0229.exclusion hx)))
    (.excluded (Patch0233.exclusion hx)))
    (.excluded (Patch0258.exclusion hx)))
    (.excluded (Cone03.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Cone12.exclusion hx)))
    (.excluded (Cone17.exclusion hx)))
    (.excluded (Cone21.exclusion hx)))
    (.excluded (Patch0023.exclusion hx)))
    (.excluded (Patch0029.exclusion hx)))
    (.excluded (Patch0037.exclusion hx)))
    (.excluded (Patch0064.exclusion hx)))
    (.excluded (Patch0068.exclusion hx)))
    (.excluded (Patch0071.exclusion hx)))
    (.excluded (Patch0074.exclusion hx)))
    (.excluded (Patch0078.exclusion hx)))
    (.excluded (Patch0080.exclusion hx)))
    (.excluded (Patch0086.exclusion hx)))
    (.excluded (Patch0094.exclusion hx)))
    (.excluded (Patch0103.exclusion hx)))
    (.excluded (Patch0134.exclusion hx)))
    (.excluded (Patch0136.exclusion hx)))
    (.excluded (Patch0330.exclusion hx)))
    (.excluded (Patch0336.exclusion hx)))
    (.excluded (Patch0360.exclusion hx)))
    (.excluded (Patch0365.exclusion hx)))
    (.excluded (Patch0383.exclusion hx)))
    (.excluded (Patch0387.exclusion hx)))
    (.excluded (Patch0392.exclusion hx)))
    (.excluded (Patch0418.exclusion hx)))
    (.excluded (Patch0461.exclusion hx)))
    (.excluded (Patch0467.exclusion hx)))
    (.excluded (Patch0488.exclusion hx)))
    (.excluded (Patch0491.exclusion hx)))
    (.excluded (Patch0525.exclusion hx)))
    (.excluded (Patch0526.exclusion hx)))

end N16.Graph.Prefix9.R6
