module
public import N16.Triples.Region
public import Certificates.Estimates.Second.Box0Constraint
public import Certificates.Estimates.Second.Box0Residual
public import Certificates.Estimates.Second.Box1Constraint
public import Certificates.Estimates.Second.Box1Residual
public import Certificates.Estimates.Second.Box2Constraint
public import Certificates.Estimates.Second.Box2Residual
public import Certificates.Estimates.Second.Box3Constraint
public import Certificates.Estimates.Second.Box3Residual

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Second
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

theorem determinant_ok : G.matchesExpr (negGram .far .far .tight) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.far.Contains x) (hy : Zone.far.Contains y)
    (hz : Zone.tight.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.far.norm x) (Zone.far.norm y) (Zone.tight.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box1

namespace Box2

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .far .tight .tight) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.far.Contains x) (hy : Zone.tight.Contains y)
    (hz : Zone.tight.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.far.norm x) (Zone.tight.norm y) (Zone.tight.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box2

namespace Box3

noncomputable def G : Witness :=
  ⟨Constraint.params,Constraint.f,Constraint.N,Constraint.K,Constraint.R⟩
noncomputable def W : Witness :=
  ⟨Residual.params,Residual.f,Residual.N,Residual.K,Residual.R⟩

theorem determinant_ok : G.matchesExpr (negGram .tight .tight .tight) = true := by decide +kernel

theorem positive {e : Separation.Expr} (h : W.matchesExpr e = true)
    {x y z : ℝ} (hx : Zone.tight.Contains x) (hy : Zone.tight.Contains y)
    (hz : Zone.tight.Contains z) (hd : 0 ≤ det x y z) :
    0 ≤ e.value (Zone.tight.norm x) (Zone.tight.norm y) (Zone.tight.norm z) :=
  region (W := W) (G := G) root_ok Residual.checked Constraint.checked determinant_ok h hx hy hz hd

end Box3
end N16.Estimates.Second
