module
public import N16.Triples.Region
public import Certificates.Estimates.Crossing.BoxSSDConstraint
public import Certificates.Estimates.Crossing.BoxSSDResidual
public import Certificates.Estimates.Crossing.BoxSXXConstraint
public import Certificates.Estimates.Crossing.BoxSXXResidual
public import Certificates.Estimates.Crossing.BoxDXXConstraint
public import Certificates.Estimates.Crossing.BoxDXXResidual
public import Certificates.Estimates.Crossing.BoxXXYConstraint
public import Certificates.Estimates.Crossing.BoxXXYResidual
public import Certificates.Estimates.Crossing.BoxYYYConstraint
public import Certificates.Estimates.Crossing.BoxYYYResidual

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Crossing
open N16.Triples

namespace BoxSSD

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

end BoxSSD

namespace BoxSXX

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .edge .free .free) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.edge.Contains x) (hy : Zone.free.Contains y)
    (hz : Zone.free.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.edge.norm x) (Zone.free.norm y) (Zone.free.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end BoxSXX

namespace BoxDXX

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .edge .free .free) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.edge.Contains x) (hy : Zone.free.Contains y)
    (hz : Zone.free.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.edge.norm x) (Zone.free.norm y) (Zone.free.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end BoxDXX

namespace BoxXXY

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .free .free .free) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.free.Contains x) (hy : Zone.free.Contains y)
    (hz : Zone.free.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.free.norm x) (Zone.free.norm y) (Zone.free.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end BoxXXY

namespace BoxYYY

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .free .free .free) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.free.Contains x) (hy : Zone.free.Contains y)
    (hz : Zone.free.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.free.norm x) (Zone.free.norm y) (Zone.free.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end BoxYYY
end N16.Estimates.Crossing
