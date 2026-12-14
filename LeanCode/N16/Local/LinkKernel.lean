module

public import N16.Local.Kernel
public import N11.ParallelResearch1.Circ.CellKernel

/-! # Sixteen points · LinkKernel

Adapted from Thomson-13-Points, N13/Local/LinkKernel.lean. -/

@[expose] public section

namespace N16.Local

/-- `2^tb <P_a, P_b> - 2^120 (tauP - tauN)`, scale `2^(120 + tb)`. -/
noncomputable def linkD (D : Dat) (T tb a b : Nat) : Nat × Nat :=
  zsub (znat (Nat.shiftLeft 1 tb) (tI D a b))
    (znat (Nat.shiftLeft 1 120) (N11.Circ.tauP T a b, N11.Circ.tauN T a b))

/-- The sum of the squares of `linkD` over the pairs `a < b < 16` is at most `del`. -/
noncomputable def linkOk (D : Dat) (T tb del : Nat) : Bool :=
  zle (zsumP fun a b => Prod.rec (motive := fun _ => Nat × Nat) (fun d1 d2 => zmul (d1, d2) (d1, d2))
    (linkD D T tb a b)) (del, 0)

end N16.Local
