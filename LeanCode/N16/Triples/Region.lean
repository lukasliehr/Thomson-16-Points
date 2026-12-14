module
public import N16.NetLink.Expr
public import N16.Separation.Net.Main
public import N16.Triples.Stationary

/-!
# From control nets to inequalities on actual spherical triples

The determinant and the residual use the same normalized cube. Positive
scaling factors may differ. The auxiliary identity with the original
expression is checked in centred coordinates at the same Kronecker point.
-/
@[expose] public section
namespace N16.Triples
open N16.Separation (Expr)
open CAP.Wsos
open N16.NetLink (Lift Net bridge)
set_option maxHeartbeats 1500000

inductive Zone
  | far | edge | tight | free

namespace Zone

def mid : Zone → ℕ × ℕ
  | far => (0,700)
  | edge => (1060,0)
  | tight => (1017,0)
  | free => (0,240)

def rad : Zone → ℕ
  | far => 1300
  | edge => 460
  | tight => 417
  | free => 1760

noncomputable def center (z : Zone) : ℝ := (z.mid.1:ℝ)-z.mid.2

noncomputable def point (z : Zone) (x : ℝ) : ℝ := (z.center + z.rad*x)/2000

noncomputable def norm (z : Zone) (x : ℝ) : ℝ := (2000*x-z.center)/z.rad

def Contains (z : Zone) (x : ℝ) := z.point (-1) ≤ x ∧ x ≤ z.point 1

def code (z : Zone) (x : Expr) : Expr :=
  (Expr.coeff z.mid).plus ((Expr.num z.rad).times x)

theorem code_value (z : Zone) (a : Expr) (x y t : ℝ) :
    (z.code a).value x y t = 2000*z.point (a.value x y t) := by
  simp only [code,Expr.coeff,Expr.value,point,center]
  ring

theorem rad_pos (z : Zone) : (0:ℝ)<z.rad := by cases z <;> norm_num [rad]

theorem invert (z : Zone) (x : ℝ) : z.point (z.norm x) = x := by
  unfold point norm
  rw [mul_div_cancel₀ _ (rad_pos z).ne']
  ring

theorem parameter {z : Zone} {x : ℝ} (h : z.Contains x) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ z.norm x = 2*u-1 := by
  let y := z.norm x
  have p := z.rad_pos
  rcases h with ⟨hl,hu⟩
  unfold point at hl hu
  have h1 : -1 ≤ y := by unfold y norm; rw [le_div_iff₀ p]; linarith
  have h2 : y ≤ 1 := by unfold y norm; rw [div_le_iff₀ p]; linarith
  refine ⟨(y+1)/2,by linarith,by linarith,?_⟩
  change y = _
  ring

end Zone

def negGram (a b c : Zone) : Expr :=
  let x := a.code .u
  let y := b.code .v
  let z := c.code .t
  let q := ((x.times x).plus (y.times y)).plus (z.times z)
  Expr.times (.num (2^60)) (((Expr.num 2000).times (q.minus (.num 4000000))).minus
    ((Expr.num 2).times ((x.times y).times z)))

noncomputable def det (x y z : ℝ) := 1 + 2*x*y*z - x^2-y^2-z^2

theorem det_nonneg {x : Family} (hx : Valid x) (i j k : I) :
    0 ≤ det (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) := by
  unfold det
  linarith [N11.Circ.gram3_nonneg3 _ _ _ (hx.1 i) (hx.1 j) (hx.1 k)]

theorem negGram_value (a b c : Zone) (x y z : ℝ) :
    (negGram a b c).value (a.norm x) (b.norm y) (c.norm z) = -(2^60*2000^3)*det x y z := by
  simp only [negGram,Expr.value,Zone.code_value,Zone.invert,Nat.cast_ofNat,Nat.cast_pow]
  unfold det
  ring

structure Witness where
  params : Params
  f : ℕ
  N : ℕ
  K : ℕ
  R : Lift

def Witness.verified (W : Witness) (Q : Net) (x : ℕ) (g : Bool) : Prop :=
  bridge W.params Q x g W.f W.N W.K W.R = true

noncomputable def Witness.matchesExpr (W : Witness) (e : Expr) : Bool :=
  Nat.blt 0 W.K && Nat.ble (NetLink.extent 0 e) W.params.D &&
  Nat.ble (NetLink.extent 1 e) W.params.D && Nat.ble (NetLink.extent 2 e) W.params.D &&
  Nat.ble e.bound W.N && Nat.beq (NetLink.enc W.params e) W.f

theorem Witness.le {W : Witness} {Q : Net} {x : ℕ} {g : Bool} {e : Expr}
    (h : W.verified Q x g) (hm : W.matchesExpr e = true) (u v t : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (W.K:ℝ)*Separation.Net.net Q x g u v t ≤ e.value (2*u-1) (2*v-1) (2*t-1) := by
  simp only [matchesExpr,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hm
  obtain ⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩,he⟩ := hm
  rw [←Expr.poly_value]
  have hr := NetLink.enc_rep W.params e
  rw [he] at hr
  refine NetLink.bridge_coord hr (e.bounded.mono d le_rfl) ?_ h u v t hu hu' hv hv' ht ht'
  intro i
  refine (NetLink.degree i e).trans ?_
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem Witness.pos {W : Witness} {e : Expr} (h : W.matchesExpr e = true) : (0:ℝ)<W.K := by
  simp only [matchesExpr,Bool.and_eq_true,Nat.blt_eq] at h
  exact Nat.cast_pos.mpr h.1.1.1.1.1

theorem region {Q : Net} {m : ℕ} {W G : Witness} {a b c : Zone} {e : Expr}
    (hn : Separation.Net.Verified Q m) (hp : W.verified Q m false) (hg : G.verified Q m true)
    (hd : G.matchesExpr (negGram a b c) = true) (he : W.matchesExpr e = true)
    {x y z : ℝ} (hx : a.Contains x) (hy : b.Contains y) (hz : c.Contains z)
    (ht : 0 ≤ det x y z) : 0 ≤ e.value (a.norm x) (b.norm y) (c.norm z) := by
  obtain ⟨u,hu,hu',eu⟩ := Zone.parameter hx
  obtain ⟨v,hv,hv',ev⟩ := Zone.parameter hy
  obtain ⟨t,htt,htt',et⟩ := Zone.parameter hz
  have hd' := Witness.le hg hd u v t hu hu' hv hv' htt htt'
  rw [←eu,←ev,←et,negGram_value] at hd'
  have hgo := nonpos_of_mul_nonpos_right
    (hd'.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)) (Witness.pos hd)
  have hlo := hn.good u v t hu hu' hv hv' htt htt' hgo
  rw [eu,ev,et]
  exact (mul_nonneg (Witness.pos he).le hlo).trans (Witness.le hp he u v t hu hu' hv hv' htt htt')

end N16.Triples
