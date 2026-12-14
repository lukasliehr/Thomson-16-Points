module
public import N16.Analytic.Constants
public import N16.Local.Main
public import N16.Local.Link
public import Certificates.Local.Centres

/-! # Local estimates for the actual data -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
@[expose] public section
namespace N16.LData
open N16.Local N16.Analytic

noncomputable def K : Consts :=
  { eps := (encE : ℝ) / 2 ^ 60, gam := (gam : ℝ) / 2 ^ 240, ra := (rowA : ℝ) / 2 ^ 60,
    rb := (rowB : ℝ) / 2 ^ 60, rc := (rowC : ℝ) / 2 ^ 60, nu := (normE : ℝ) / 2 ^ 120,
    tmax := (tmax : ℝ) / 2 ^ 120, kappa := 1 / 8, penQ := 16384, sigma2 := 4, penR := 64, c3 := 0 }

theorem constants : CK K := by
  constructor <;> norm_num [K, encE, normE, tmax]

theorem quadratic : G7 (rp dat) (ra dat) (rb dat) (rc dat) K := by
  have t := g7_of dat encE gam rowA rowB rowC normE tmax kap penQ sig penR
    parQ rowsQ colsQ parR rowsR colsR 1 8 16384 4 1
    enc_ok sym_ok grad_ok rows_ok norm_ok top_ok hess_ok rig_ok
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  simpa only [K, penR, Nat.cast_ofNat, Nat.cast_one, div_one] using t

noncomputable def τ := N11.Circ.tauV taus 40

theorem centers :
    sumP (fun i j => (dot (rp dat i) (rp dat j) - τ i j) ^ 2) ≤ 1 / 2 ^ 70 := by
  refine le_trans (link dat taus 40 (2 ^ 250) link_ok) ?_
  norm_num

end N16.LData
