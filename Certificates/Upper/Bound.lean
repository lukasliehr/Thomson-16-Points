module
public import Certificates.Upper.Check
public import N11.ParallelResearch1.Circ.Upper

@[expose] public section
namespace N16.Upper
open N11.Circ

noncomputable def competitor := confOf pts 16

theorem separation : Sep competitor := (upper_sound verified).1

theorem upper : energy competitor ≤ (929116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437647 : ℝ) / 10 ^ 100 := by
  simpa only [competitor, Nat.cast_pow, Nat.cast_ofNat] using (upper_sound verified).2

theorem sublevel : energy competitor ≤ 92911655302545 / 10 ^ 12 := by
  refine upper.trans ?_
  norm_num

end N16.Upper
