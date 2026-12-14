module
public import N16.Crossing.Action

/-!
# Real interpretation of the five polynomial certificates

The projections are the centred arguments of the pair polynomials.
The dot products in the circular factors and the force terms are the
actual inner products on the sphere.
-/
@[expose] public section
namespace N16.Crossing
open N16.Triples N16.Estimates.Crossing
open N16.Separation (Expr)
set_option maxHeartbeats 2000000
noncomputable section

def symbol (e : Edge) := input (zone e) (number e)

private theorem pair_dot (e : Edge) (p : Expr) {u x y t : ℝ} (hp : p.value x y t = coord e u) :
    ((symbol e p).dot).val x y t = u := by
  rw [symbol,input_val,hp,coord,Zone.invert]

def rootForm (a : Bool) (e f g : Edge) (p q r : Expr) :=
  terms (basis a) (radial a e) (radial a f) (symbol e p) (symbol f q) (symbol g r)

theorem root_eval (a : Bool) (e f g : Edge) (p q r : Expr)
    {u v w x y t : ℝ} (hp : p.value x y t = coord e u) (hq : q.value x y t = coord f v)
    (hr : r.value x y t = coord g w) :
    (rootForm a e f g p q r).val x y t = contribution a e f u v w := by
  simp only [rootForm,terms,Fr.val_sub,Fr.val_add,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat,
    adjust_val,value_val,pair_dot e p hp,pair_dot f q hq,pair_dot g r hr]
  simp only [symbol,input,hp,hq,contribution]

def preForm (e : Edge) (p : Expr) :=
  pre (symbol e p) (radial (ends e).1 e) (indexOf (ends e).1) (indexOf (ends e).2)
    (basis (ends e).1) (basis (ends e).2)

private theorem pre_eval (e : Edge) (p : Expr) {u x y t : ℝ}
    (hp : p.value x y t = coord e u) :
    (preForm e p).val x y t = before e u := by
  simp only [preForm,pre,Fr.val_sub,series_val,value_val,twiceZ_val,Fr.val_one,pair_dot e p hp]
  simp only [symbol,input,hp,before,lower,diagonal]

private theorem m_eval (x y t : ℝ) : m.val x y t = (mu:ℝ)/2^48 := by
  rw [m,Fr.val_ratio _ _ _ _ (by decide),Expr.value]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

private theorem sf_eval (a : Fr) (x y t : ℝ) :
    (sf a).val x y t = side (a.val x y t) := by
  simp only [sf,Fr.val_add,Fr.val_sub,Fr.val_mul,Fr.val_sq,Fr.val_nat,
    Fr.val_div _ _ _ _ (by decide : 0 < 20), Fr.val_div _ _ _ _ (by decide : 0 < 16)]
  push_cast
  rfl

private theorem df_eval (a : Fr) (x y t : ℝ) :
    (df a).val x y t = 13/20*(a.val x y t - 3/10) := by
  simp only [df,Fr.val_sub,Fr.val_mul,Fr.val_nat,
    Fr.val_div _ _ _ _ (by decide : 0 < 20), Fr.val_div _ _ _ _ (by decide : 0 < 10)]
  push_cast
  rfl

def payForm (e : Edge) (c : Kind) (p : Expr) : Fr :=
  match e,c with
  | .side,.ssd => shSSSD.eval p
  | .diagonal,.ssd => shDSSD.eval p
  | .mixed,.sxx => shXSXX.eval p
  | .mixed,.dxx => shXDXX.eval p
  | .outside,.xxy => shYXXY.eval p
  | .side,.sxx =>
    (((preForm .side p).sub (m.mul (sf (symbol .side p).dot))).sub
      ((Fr.nat 2).mul (shSSSD.eval p))).div 12
  | .diagonal,.dxx =>
    (((preForm .diagonal p).add (m.mul (df (symbol .diagonal p).dot))).sub
      ((Fr.nat 2).mul (shDSSD.eval p))).div 12
  | .mixed,.xxy =>
    (((preForm .mixed p).sub ((Fr.nat 2).mul (shXSXX.eval p))).sub (shXDXX.eval p)).div 11
  | .outside,.yyy =>
    ((preForm .outside p).sub ((Fr.nat 4).mul (shYXXY.eval p))).div 10
  | _,_ => .zero

theorem pay_eval (e : Edge) (c : Kind) (p : Expr) {u x y t : ℝ}
    (hp : p.value x y t = coord e u) :
    (payForm e c p).val x y t = amount e c u := by
  have he := pre_eval e p hp
  have hd := pair_dot e p hp
  cases e <;> cases c <;>
    simp only [payForm,amount,series_val,Fr.val_add,Fr.val_sub,Fr.val_mul,
      Fr.val_div _ _ _ _ (by decide : 0 < 12),Fr.val_div _ _ _ _ (by decide : 0 < 11),
      Fr.val_div _ _ _ _ (by decide : 0 < 10),Fr.val_nat,Fr.val_zero,
      m_eval,sf_eval,df_eval,he,hd,hp,bonus] <;> push_cast <;> ring

def constant : Kind → ℕ × ℕ
  | .ssd => cSSD
  | .sxx => cSXX
  | .dxx => cDXX
  | .xxy => cXXY
  | .yyy => cYYY

private theorem constant_eval (c : Kind) (x y t : ℝ) :
    (Fr.ratio (.coeff (constant c)) (2^48)).val x y t = due c := by
  rw [Fr.val_ratio _ _ _ _ (by decide),Expr.coeff,Expr.value,Expr.value,Expr.value]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  cases c <;> rfl

def form (a b d : Bool) (e f g : Edge) (c : Kind) : Fr :=
  total (payForm e c .u) (payForm f c .v) (payForm g c .t)
    (rootForm a e f g .u .v .t) (rootForm d f g e .v .t .u)
    (rootForm b g e f .t .u .v) (constant c)

theorem form_eval (a b d : Bool) (e f g : Edge) (c : Kind) (u v t : ℝ) :
    (form a b d e f g c).val (coord e u) (coord f v) (coord g t) =
      balance (a,b,d,e,f,g) c u v t := by
  have hu : Expr.u.value (coord e u) (coord f v) (coord g t) = coord e u := rfl
  have hv : Expr.v.value (coord e u) (coord f v) (coord g t) = coord f v := rfl
  have ht : Expr.t.value (coord e u) (coord f v) (coord g t) = coord g t := rfl
  simp only [form,total,Fr.val_sub,Fr.val_total,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,constant_eval,pay_eval _ _ _ hu,pay_eval _ _ _ hv,
    pay_eval _ _ _ ht,root_eval _ _ _ _ _ _ _ hu hv ht,root_eval _ _ _ _ _ _ _ hv ht hu,
    root_eval _ _ _ _ _ _ _ ht hu hv,balance]
  ring

end
end N16.Crossing
