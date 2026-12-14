module
public import N16.Typed.Energy
public import N16.Typed.Tight
public import N16.Legendre.Gram

/-! # From a typed certificate to a strict energy exclusion -/
@[expose] public section
namespace N16.Typed
open Finset CAP CAP.Wsos N11.Circ

variable {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq : ℕ}
    {z : Legendre.Blocks} {sg : ℕ → ℕ → Sign2} {W : Cover.Box}

theorem excludes {c : Fin 16 → ℕ} {x : Family}
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hz : Legendre.ok z P.q = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true) (hS : InSource2 P.q C Dm c x) :
    U₀ < N16.energy x :=
  recover_energy H hdom hs hb ht hS (Legendre.lower hz x hS.unit c C.n hS.lab.lt hS.lab.card)

theorem box_exclusion
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hz : Legendre.ok z P.q = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true) (hn : onesOk 16 P.q C Dm = true)
    (hbox : exactBox W Dm = true) : Cover.Exclusion W := by
  intro x hx hin
  exact excludes H hdom hz hs hb ht (inSource_of_valid hn hx numbering (exactBox_sound hbox hin))

theorem tight_exclusion {k B : ℕ}
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hz : Legendre.ok z P.q = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true) (hn : onesOk 16 P.q C Dm = true)
    (hbox : tightOk W k B Dm = true) : Cover.MinExclusion W := by
  intro x hx hin
  exact excludes H hdom hz hs hb ht (inSource_of_valid hn hx.1 numbering (tight_sound hbox hx hin))

end N16.Typed
