module
public import N16.Typed.Bank
public import Certificates.Graph.Prefix11.R9
public import Certificates.Cones.Proofs.Cone01
public import Certificates.Cones.Proofs.Cone03
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone08
public import Certificates.Cones.Proofs.Cone10
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Cones.Proofs.Cone17
public import Certificates.Cones.Proofs.Cone21
public import Certificates.Patches.Proofs.Later0049
public import Certificates.Patches.Proofs.Later6037
public import Certificates.Patches.Proofs.Later6065
public import Certificates.Patches.Proofs.Later6202
public import Certificates.Patches.Proofs.Later6206
public import Certificates.Patches.Proofs.Later6215
public import Certificates.Patches.Proofs.Later6216
public import Certificates.Patches.Proofs.Later6243
public import Certificates.Patches.Proofs.Later6244
public import Certificates.Patches.Proofs.Later6245
public import Certificates.Patches.Proofs.Later6247
public import Certificates.Patches.Proofs.Later6253
public import Certificates.Patches.Proofs.Later6254
public import Certificates.Patches.Proofs.Later6256
public import Certificates.Patches.Proofs.Later6258
public import Certificates.Patches.Proofs.Later6260
public import Certificates.Patches.Proofs.Later6268
public import Certificates.Patches.Proofs.Later6270
public import Certificates.Patches.Proofs.Later6275
public import Certificates.Patches.Proofs.Later6276
public import Certificates.Patches.Proofs.Later6277
public import Certificates.Patches.Proofs.Later6280
public import Certificates.Patches.Proofs.Later6283
public import Certificates.Patches.Proofs.Later6291
public import Certificates.Patches.Proofs.Later6294
public import Certificates.Patches.Proofs.Later6296
public import Certificates.Patches.Proofs.Later6297
public import Certificates.Patches.Proofs.Later6298
public import Certificates.Patches.Proofs.Later6303
public import Certificates.Patches.Proofs.Later6305
public import Certificates.Patches.Proofs.Patch0009
public import Certificates.Patches.Proofs.Patch0019
public import Certificates.Patches.Proofs.Patch0022
public import Certificates.Patches.Proofs.Patch0023
public import Certificates.Patches.Proofs.Patch0028
public import Certificates.Patches.Proofs.Patch0029
public import Certificates.Patches.Proofs.Patch0030
public import Certificates.Patches.Proofs.Patch0031
public import Certificates.Patches.Proofs.Patch0032
public import Certificates.Patches.Proofs.Patch0034
public import Certificates.Patches.Proofs.Patch0035
public import Certificates.Patches.Proofs.Patch0036
public import Certificates.Patches.Proofs.Patch0038
public import Certificates.Patches.Proofs.Patch0039
public import Certificates.Patches.Proofs.Patch0040
public import Certificates.Patches.Proofs.Patch0060
public import Certificates.Patches.Proofs.Patch0061
public import Certificates.Patches.Proofs.Patch0066
public import Certificates.Patches.Proofs.Patch0070
public import Certificates.Patches.Proofs.Patch0076
public import Certificates.Patches.Proofs.Patch0081
public import Certificates.Patches.Proofs.Patch0086
public import Certificates.Patches.Proofs.Patch0091
public import Certificates.Patches.Proofs.Patch0092
public import Certificates.Patches.Proofs.Patch0093
public import Certificates.Patches.Proofs.Patch0094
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
public import Certificates.Patches.Proofs.Patch0225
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
namespace N16.Graph.Prefix11.R9
open N16.Typed

theorem accounted {x : Family} (hx : Minimum x) : Accounted x [⟨5, 863, 1⟩, ⟨5, 859, 1⟩, ⟨5, 591, 1⟩, ⟨5, 843, 1⟩, ⟨5, 587, 1⟩, ⟨6, 25951, 1⟩, ⟨6, 25947, 1⟩, ⟨6, 25679, 1⟩, ⟨6, 25931, 1⟩] bad 106 :=
  (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step (Accounted.step Accounted.start
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    (.earlierRoot (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    (.clique rfl))
    (.threePages rfl))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.degree (Or.inl ⟨by decide +kernel,by decide +kernel⟩)))
    (.excluded (Cone05.exclusion hx)))
    (.excluded (Patch0009.exclusion hx)))
    (.excluded (Patch0019.exclusion hx)))
    (.excluded (Patch0022.exclusion hx)))
    (.excluded (Patch0028.exclusion hx)))
    (.excluded (Patch0031.exclusion hx)))
    (.excluded (Patch0032.exclusion hx)))
    (.excluded (Patch0034.exclusion hx)))
    (.excluded (Patch0036.exclusion hx)))
    (.excluded (Patch0038.exclusion hx)))
    (.excluded (Patch0039.exclusion hx)))
    (.excluded (Patch0040.exclusion hx)))
    (.excluded (Patch0060.exclusion hx)))
    (.excluded (Patch0061.exclusion hx)))
    (.excluded (Patch0070.exclusion hx)))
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
    (.excluded (Later6037.exclusion hx)))
    (.excluded (Patch0200.exclusion hx)))
    (.excluded (Patch0201.exclusion hx)))
    (.excluded (Patch0204.exclusion hx)))
    (.excluded (Later0049.exclusion hx)))
    (.excluded (Cone01.exclusion hx)))
    (.excluded (Cone03.exclusion hx)))
    (.excluded (Cone08.exclusion hx)))
    (.excluded (Cone10.exclusion hx)))
    (.excluded (Cone11.exclusion hx)))
    (.excluded (Cone12.exclusion hx)))
    (.excluded (Cone17.exclusion hx)))
    (.excluded (Cone21.exclusion hx)))
    (.excluded (Patch0023.exclusion hx)))
    (.excluded (Patch0029.exclusion hx)))
    (.excluded (Patch0030.exclusion hx)))
    (.excluded (Patch0035.exclusion hx)))
    (.excluded (Patch0066.exclusion hx)))
    (.excluded (Patch0076.exclusion hx)))
    (.excluded (Patch0081.exclusion hx)))
    (.excluded (Patch0086.exclusion hx)))
    (.excluded (Patch0091.exclusion hx)))
    (.excluded (Patch0092.exclusion hx)))
    (.excluded (Patch0093.exclusion hx)))
    (.excluded (Patch0094.exclusion hx)))
    (.excluded (Patch0121.exclusion hx)))
    (.excluded (Patch0137.exclusion hx)))
    (.excluded (Patch0162.exclusion hx)))
    (.excluded (Patch0169.exclusion hx)))
    (.excluded (Patch0182.exclusion hx)))
    (.excluded (Patch0183.exclusion hx)))
    (.excluded (Later6065.exclusion hx)))
    (.excluded (Patch0225.exclusion hx)))
    (.excluded (Later6202.exclusion hx)))
    (.excluded (Later6206.exclusion hx)))
    (.excluded (Later6215.exclusion hx)))
    (.excluded (Later6216.exclusion hx)))
    (.excluded (Later6243.exclusion hx)))
    (.excluded (Later6244.exclusion hx)))
    (.excluded (Later6245.exclusion hx)))
    (.excluded (Patch0345.exclusion hx)))
    (.excluded (Later6247.exclusion hx)))
    (.excluded (Patch0348.exclusion hx)))
    (.excluded (Later6253.exclusion hx)))
    (.excluded (Later6254.exclusion hx)))
    (.excluded (Patch0349.exclusion hx)))
    (.excluded (Later6256.exclusion hx)))
    (.excluded (Later6258.exclusion hx)))
    (.excluded (Patch0351.exclusion hx)))
    (.excluded (Later6260.exclusion hx)))
    (.excluded (Later6268.exclusion hx)))
    (.excluded (Patch0355.exclusion hx)))
    (.excluded (Later6270.exclusion hx)))
    (.excluded (Later6275.exclusion hx)))
    (.excluded (Later6276.exclusion hx)))
    (.excluded (Later6277.exclusion hx)))
    (.excluded (Later6280.exclusion hx)))
    (.excluded (Patch0358.exclusion hx)))
    (.excluded (Later6283.exclusion hx)))
    (.excluded (Later6291.exclusion hx)))
    (.excluded (Later6294.exclusion hx)))
    (.excluded (Patch0361.exclusion hx)))
    (.excluded (Later6296.exclusion hx)))
    (.excluded (Later6297.exclusion hx)))
    (.excluded (Later6298.exclusion hx)))
    (.excluded (Later6303.exclusion hx)))
    (.excluded (Patch0363.exclusion hx)))
    (.excluded (Later6305.exclusion hx)))

end N16.Graph.Prefix11.R9
