module

public import N16.Separation.Layer
public import N16.Separation.Interval

/-!
# Soundness of the direct checks of degrees and coefficient bounds
-/

@[expose] public section

namespace N16.Separation.Fast

theorem mass_pack (e : Expr) : mass (e.pack 0) = e.bound := by
  induction e with
  | num n | u | v | t => simp [Expr.pack, Expr.bound, mass]
  | plus a b ha hb | minus a b ha hb | times a b ha hb =>
    simp only [Expr.bound, ← ha, ← hb, mass, Expr.pack, Nat.add_eq, Nat.mul_eq]
    ring

private theorem power_degree (e : Expr) (k : ℕ) :
    (e.power k).degree = e.degree*k := by
  induction k with
  | zero => simp [Expr.power,Expr.degree]
  | succ k ih => rw [Expr.power,Expr.degree,ih,Nat.mul_succ]

private theorem power_tdeg (e : Expr) (k : ℕ) :
    (e.power k).tdeg = e.tdeg*k := by
  induction k with
  | zero => simp [Expr.power,Expr.tdeg]
  | succ k ih => rw [Expr.power,Expr.tdeg,ih,Nat.mul_succ]

private theorem power_sub (e : Expr) (k a : ℕ) :
    (e.power k).substT a = (e.substT a).power k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Expr.power,Expr.substT,ih,Expr.power]

private theorem deg_sub (e : Expr) (a : ℕ) : (e.substT a).degree ≤ e.degree := by
  induction e with
  | num n | u | v | t => simp [Expr.substT,Expr.degree]
  | plus x y hx hy | minus x y hx hy => exact max_le_max hx hy
  | times x y hx hy => exact Nat.add_le_add hx hy

private theorem deg_rows (x y : ℕ → Expr)
    (hx : ∀ i ≤ 25, (x i).degree ≤ 25) (hy : ∀ i ≤ 25, (y i).degree ≤ 25)
    (s : Slice) (h : shape s = true) :
    (Expr.matrix x y s.rows).degree ≤ 50 := by
  have row : ∀ l : List (ℕ × Signed), (l.all fun b => Nat.ble b.1 25) = true →
      (Expr.row x l).degree ≤ 25 := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons c cs ih =>
      intro h
      rw [List.all_cons,Bool.and_eq_true] at h
      rw [Expr.row,Expr.degree,Expr.degree]
      exact max_le (by simpa [Expr.coeff,Expr.degree] using hx c.1 (Nat.ble_eq.mp h.1)) (ih h.2)
  unfold shape at h
  generalize s.rows = l at *
  induction l with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [Expr.matrix,Expr.degree,Expr.degree]
    exact max_le (Nat.add_le_add (row c.terms h.1.2) (hy c.y (Nat.ble_eq.mp h.1.1))) (ih h.2)

private theorem plain_td (l : List Row) :
    (Expr.matrix (Expr.plain .u) (Expr.plain .v) l).tdeg = 0 := by
  have row : ∀ cs : List (ℕ × Signed), (Expr.row (Expr.plain .u) cs).tdeg = 0 := by
    intro cs
    induction cs <;> simp [Expr.row, Expr.coeff, Expr.tdeg, Expr.plain, power_tdeg, *]
  induction l <;> simp [Expr.matrix, Expr.tdeg, Expr.plain, power_tdeg, *]

private theorem assemble_td (s : Span) (ls : List Slice) :
    (Expr.assemble s ls).tdeg ≤ ls.length := by
  induction ls with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [Expr.assemble, Expr.tdeg, Expr.tdeg, plain_td, Expr.tdeg, power_tdeg]
    norm_num [Expr.lower, Expr.upper, Expr.coeff, Expr.tdeg, List.length_cons]
    omega

private theorem assemble_deg (s : Span) (a : ℕ) (ls : List Slice) (h : ls.all shape = true) :
    ((Expr.assemble s ls).substT a).degree ≤ 50 := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hu : ((Expr.upper s).substT a).degree = 0 := rfl
    have hl : ((Expr.lower s).substT a).degree = 0 := rfl
    rw [Expr.assemble, Expr.substT, Expr.degree, Expr.substT, Expr.degree, power_sub, power_degree,
        hu, Nat.zero_mul, zero_add, Expr.substT, Expr.degree, hl, zero_add]
    refine max_le ((deg_sub _ _).trans ?_) (ih h.2)
    apply deg_rows _ _ _ _ c h.1 <;> intro i hi <;> simpa [Expr.plain,power_degree,Expr.degree]

private theorem compare_ok {w : ℕ} {x y : Window} (s : Slice) (h : shape s = true)
    (hc : compare w x y s.rows = true) : leaf w x y s.rows = true := by
  have chart (r : Window) (e : Expr) (he : e.degree = 1) (k : ℕ) (hk : k ≤ 25) :
      (Expr.chart r e k).degree ≤ 25 := by
    simp [Expr.chart, Expr.degree, power_degree, he]
    omega
  have hd := deg_rows _ _ (chart x .u rfl) (chart y .v rfl) s h
  have hm := mass_pack (Expr.matrix (.chart x .u) (.chart y .v) s.rows)
  rw [matrix_eq] at hm
  simp only [compare,leaf,Bool.and_eq_true,Nat.ble_eq,Expr.degree,Expr.bound,hm] at hc ⊢
  exact ⟨⟨⟨⟨hc.1.1.1,max_le hd (Nat.zero_le _)⟩,hc.1.1.2⟩,hc.1.2⟩,hc.2⟩

theorem positive_ok (x y : Window) (s : Slice) (h : positive x y s = true) : ok x y s = true := by
  rw [positive,Bool.and_eq_true] at h
  obtain ⟨hs,h⟩ := h
  rw [ok,Bool.and_eq_true]
  refine ⟨hs,?_⟩
  generalize s.tree = t at *
  induction t generalizing x y with
  | leaf w => exact compare_ok s hs h
  | cut b l r ihl ihr =>
    cases b <;> rw [check,Bool.and_eq_true] at h <;> rw [tree,Bool.and_eq_true] <;> exact ⟨ihl _ _ h.1,ihr _ _ h.2⟩

theorem agrees_identity {d : PairData} {s : Span} {w n : ℕ} {ls : List Slice} (hs : ls.all shape = true)
    (h : agrees w n d s ls = true) : identity w n d s ls = true := by
  simp only [agrees, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hw,hd⟩,ht⟩,hl⟩,h⟩ := h
  simp only [identity, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true]
  constructor
  · rw [Expr.fullCheck, Expr.tdeg, Expr.tdeg]
    exact max_lt (by simpa [Expr.tdeg] using ht) ((assemble_td s ls).trans_lt hl)
  intro a ha
  have hx := h a ha
  have hm := mass_pack ((Expr.assemble s ls).substT a)
  rw [total_eq] at hm
  simp only [nodeAt, matchAt, Expr.fullCheck, Expr.substT, Expr.degree, Expr.bound, hm,
    Bool.and_eq_true,Nat.ble_eq] at hx ⊢
  exact ⟨⟨⟨hw,max_le (by simpa using (deg_sub _ a).trans hd) (assemble_deg s a ls hs)⟩,hx.1⟩,hx.2⟩

end N16.Separation.Fast
