module
public import N16.Separation.Net.Elevate

/-! # Kernel-only assembly of independently checked subtrees -/
@[expose] public section
namespace N16.Separation.Net

inductive Verified : Params → Nat → Prop
  | done {P : Params} {x : Nat} (tree : Tree) (h : ok P tree x = true) : Verified P x
  | fork {P : Params} {x : Nat} (a : Nat)
      (h : (Nat.ble (Nat.add P.b 2) P.w && P.fits x) = true)
      (l : Verified P (P.split a true x)) (r : Verified P (P.split a false x)) : Verified P x
  | lower {P : Params} {x : Nat} (Q : Params) (y : Nat)
      (h : Elevate.le P Q x y = true) (next : Verified Q y) : Verified P x

end N16.Separation.Net
