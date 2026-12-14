module

public import N16.Separation.BoxSound
public import N16.Separation.FastBox

/-!
# Correctness of the faster packed evaluation
-/

@[expose] public section

namespace N16.Separation.Fast

theorem step_eq (s l h n : ℕ) : step s l h n = (l+h*2^s)*n := by
  change l*n + ((h*n) <<< s) = _
  rw [Nat.shiftLeft_eq]
  ring

theorem repeatLin_eq (s l h k n : ℕ) :
    repeatLin s l h k n = (l+h*2^s)^k*n := by
  induction k with
  | zero => simp [repeatLin]
  | succ k ih =>
    change step s l h (repeatLin s l h k n) = _
    rw [step_eq,ih,pow_succ]
    ring

def basis (s : ℕ) (r : Window) (k : ℕ) : ℕ :=
  (r.lo+r.hi*2^s)^k * (r.den+r.den*2^s)^(25-k)

theorem act_eq (s : ℕ) (r : Window) (k n : ℕ) :
    act s r k n = basis s r k*n := by
  rw [act,repeatLin_eq,repeatLin_eq,basis,mul_assoc]

theorem pack_mul (a b : Expr) (w : ℕ) :
    (a.times b).pack w = mul (a.pack w) (b.pack w) := rfl

theorem pack_lin {a : Expr} {w s : ℕ} (h : a.pack w = (2^s,0)) (l u : ℕ) :
    ((Expr.num l).plus ((Expr.num u).times a)).pack w = (l+u*2^s,0) := by
  simp [Expr.pack,h]

theorem pack_pow {a : Expr} {w x : ℕ} (h : a.pack w = (x,0)) (k : ℕ) :
    (a.power k).pack w = (x^k,0) := by
  induction k with
  | zero => simp [Expr.power,Expr.pack]
  | succ k ih => simp [Expr.power,Expr.pack,ih,h,pow_succ]

theorem pack_chart {a : Expr} {w s : ℕ} (h : a.pack w = (2^s,0)) (r : Window) (k : ℕ) :
    (Expr.chart r a k).pack w = (basis s r k,0) := by
  unfold Expr.chart
  dsimp only
  rw [pack_mul, pack_pow (pack_lin h _ _),pack_pow (pack_lin h _ _)]
  simp [mul,basis]

theorem hu (w : ℕ) : Expr.u.pack w = (2^w,0) := by simp [Expr.pack,Nat.one_shiftLeft]
theorem hv (w : ℕ) : Expr.v.pack w = (2^(51*w),0) := by simp [Expr.pack,Nat.one_shiftLeft,mul_comm]

theorem row_eq (w : ℕ) (x : Window) (l : List (ℕ × Signed)) :
    (Expr.row (Expr.chart x .u) l).pack w = row w x l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [Expr.row, Expr.pack, ih, pack_mul, pack_chart (hu w)]
    simp [Expr.coeff, Expr.pack, mul, row, act_eq, mul_comm]

theorem matrix_eq (w : ℕ) (x y : Window) (l : List Row) :
    (Expr.matrix (Expr.chart x .u) (Expr.chart y .v) l).pack w = matrix w x y l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [Expr.matrix,Expr.pack,ih,pack_mul,row_eq,pack_chart (hv w)]
    simp [mul,matrix,act_eq,mul_comm]

theorem tree_eq (rows : List Row) (t : Tree) (x y : Window) :
    checkTree rows t x y = tree rows t x y := by
  induction t generalizing x y with
  | leaf w =>
    unfold checkTree tree leaf Expr.ge
    dsimp only
    rw [Expr.pack,matrix_eq,Expr.pack]
    simp [Nat.add_comm]
  | cut b l r ihl ihr =>
    cases b <;> simp only [checkTree,tree,ihl,ihr]

theorem ok_eq (x y : Window) (s : Slice) : s.ok x y = ok x y s := by
  rw [Slice.ok,ok,tree_eq]

end N16.Separation.Fast

namespace N16.Separation.Fast

theorem col_eq (w a : ℕ) (l : List (ℕ × Signed)) :
    (((Expr.row (Expr.plain .u) l).substT a).pack w) = col w l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hp : ((Expr.plain .u c.1).substT a).pack w = (2^(w*c.1),0) := by
      have hh : ∀ i, (Expr.power .u i).substT a = Expr.power .u i := by
        intro i
        induction i with
        | zero => rfl
        | succ i e => rw [Expr.power,Expr.substT,e]; rfl
      rw [Expr.plain,hh,pack_pow (hu w),pow_mul]
    rw [Expr.row,Expr.substT,Expr.pack,ih,Expr.substT,pack_mul,hp]
    simp only [Expr.coeff,Expr.substT,Expr.pack,mul,col,shift,add,Nat.add_eq,Nat.mul_eq]
    change _ = ((c.2.1 <<< (w*c.1)) + (col w cs).1, (c.2.2 <<< (w*c.1)) + (col w cs).2)
    simp [Nat.shiftLeft_eq]

theorem grid_eq (w a : ℕ) (l : List Row) :
    (((Expr.matrix (Expr.plain .u) (Expr.plain .v) l).substT a).pack w) = grid w l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hp : ((Expr.plain .v c.y).substT a).pack w = (2^(w*51*c.y),0) := by
      have hh : ∀ i, (Expr.power .v i).substT a = Expr.power .v i := by
        intro i
        induction i with
        | zero => rfl
        | succ i e => rw [Expr.power,Expr.substT,e]; rfl
      rw [Expr.plain,hh,pack_pow (hv w), Nat.mul_comm 51 w, pow_mul _ (w*51)]
    rw [Expr.matrix,Expr.substT,Expr.pack,ih,Expr.substT,pack_mul,hp,col_eq]
    simp only [mul,grid,shift,add,Nat.add_eq,Nat.mul_eq]
    let r := col w c.terms
    change _ = ((r.1 <<< (w*51*c.y)) + (grid w cs).1, (r.2 <<< (w*51*c.y)) + (grid w cs).2)
    simp [Nat.shiftLeft_eq,r]

theorem total_eq (w a : ℕ) (s : Span) (ls : List Slice) :
    (((Expr.assemble s ls).substT a).pack w) = total w a s ls := by
  induction ls with
  | nil => rfl
  | cons c cs ih =>
    rw [Expr.assemble, Expr.substT, Expr.pack, Expr.substT, Expr.substT,
      pack_mul, pack_mul, grid_eq, ih]
    rfl

theorem matchAt_eq (w a : ℕ) (d : PairData) (s : Span) (ls : List Slice) :
    (Expr.fullCheck d s ls).zeroAt w a = matchAt w a d s ls := by
  have he : (((Expr.fullCheck d s ls).substT a).pack w) =
      diff (mul (s.scale,0) (((Expr.residual d).substT a).pack w)) (total w a s ls) := by
    rw [Expr.fullCheck, Expr.substT, Expr.pack, Expr.substT, pack_mul, total_eq]
    rfl
  unfold Expr.zeroAt matchAt
  dsimp only
  rw [he]

theorem identity_sound {w n : ℕ} {d : PairData} {s : Span} {ls : List Slice}
    (h : identity w n d s ls = true) (r u v : ℝ) :
    (s.scale:ℝ)*(Expr.residual d).value r u v = (Expr.assemble s ls).value r u v := by
  have he : (Expr.fullCheck d s ls).identity w n = true := by
    simpa only [Expr.identity,identity,matchAt_eq] using h
  have hz := Expr.identity_sound he r u v
  rw [Expr.fullCheck,Expr.value,Expr.value,Expr.value] at hz
  exact sub_eq_zero.mp hz

end N16.Separation.Fast
