module

public import N16.Local.Quad
public import N16.Local.Small

/-! # The 48-dimensional Hessian and rigidity bounds from packed integer data -/
set_option exponentiation.threshold 100000

@[expose] public section

namespace N16.Local

open Finset CAP

/-- **The statement G7 from the checks of the kernel.** -/
theorem g7_of (D : Dat) (E Gam Ra Rb Rc ne tmax kap K sig KR : ℕ)
    (PQ : PSD.Params) (rowsQ colsQ : ℕ) (PR : PSD.Params) (rowsR colsR : ℕ)
    (nk dk Kp ns ds : ℕ)
    (henc : encOk D E = true) (hsym : symOk D = true) (hgrad : gradOk D Gam = true)
    (hrows : rowsOk D Ra Rb Rc = true) (hnorm : normOk D ne = true) (htop : topOk D tmax = true)
    (hhess : hessOk D kap K PQ rowsQ colsQ = true) (hrig : rigOk D sig KR PR rowsR colsR = true)
    (hk : kap * dk = nk * 2 ^ 181) (hdk : 0 < dk) (hK : K = Kp * 2 ^ 61)
    (hs : sig * ds = ns * 2 ^ 120) (hds : 0 < ds) :
    G7 (rp D) (ra D) (rb D) (rc D)
      { eps := (E : ℝ) / 2 ^ 60, gam := (Gam : ℝ) / 2 ^ 240, ra := (Ra : ℝ) / 2 ^ 60, rb := (Rb : ℝ) / 2 ^ 60,
        rc := (Rc : ℝ) / 2 ^ 60, nu := (ne : ℝ) / 2 ^ 120, tmax := (tmax : ℝ) / 2 ^ 120,
        kappa := (nk : ℝ) / (dk : ℝ), penQ := (Kp : ℝ), sigma2 := (ns : ℝ) / (ds : ℝ), penR := (KR : ℝ),
        c3 := 0 } where
  norm := norm D ne hnorm
  top := top D tmax htop
  sym := sym D hsym
  enc := enc D E henc
  grad := grad D Gam hgrad
  rows := rows D Ra Rb Rc hrows
  hess := hess D kap K PQ rowsQ colsQ hhess nk dk Kp hk hdk hK
  rig := rig D sig KR PR rowsR colsR hrig ns ds hs hds

end N16.Local
