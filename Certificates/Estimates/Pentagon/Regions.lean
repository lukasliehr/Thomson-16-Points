module
public import N16.Triples.Region
public import Certificates.Estimates.Pentagon.Box0Constraint
public import Certificates.Estimates.Pentagon.Box0Residual
public import Certificates.Estimates.Pentagon.Box1Constraint
public import Certificates.Estimates.Pentagon.Box1Residual
public import Certificates.Estimates.Pentagon.Box2Constraint
public import Certificates.Estimates.Pentagon.Box2Residual
public import Certificates.Estimates.Pentagon.Box3Constraint
public import Certificates.Estimates.Pentagon.Box3Residual

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Pentagon
open N16.Triples

namespace Box0

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .far .far .far) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.far.Contains x) (hy : Zone.far.Contains y)
    (hz : Zone.far.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.far.norm x) (Zone.far.norm y) (Zone.far.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box0

namespace Box1

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .far .far .edge) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.far.Contains x) (hy : Zone.far.Contains y)
    (hz : Zone.edge.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.far.norm x) (Zone.far.norm y) (Zone.edge.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box1

namespace Box2

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .far .edge .edge) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.far.Contains x) (hy : Zone.edge.Contains y)
    (hz : Zone.edge.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.far.norm x) (Zone.edge.norm y) (Zone.edge.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box2

namespace Box3

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .edge .edge .edge) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.edge.Contains x) (hy : Zone.edge.Contains y)
    (hz : Zone.edge.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.edge.norm x) (Zone.edge.norm y) (Zone.edge.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box3
end N16.Estimates.Pentagon
