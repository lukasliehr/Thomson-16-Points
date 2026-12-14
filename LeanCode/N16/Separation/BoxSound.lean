module

public import N16.Separation.BigPositive
public import N16.Separation.BoxKernel
public import N16.Separation.Recurrence

/-!
# Certificate of strict positivity of a bivariate layer

Use a positive projective coordinate on each chord interval, with the
lower endpoint included. At an interior subdivision point the second
child contains the split point. The final upper endpoint exceeds every
possible chord.
-/

@[expose] public section

namespace N16.Separation

def Window.covers (w : Window) (r : ℝ) : Prop :=
  0 < w.den ∧ (w.lo : ℝ) ≤ r*w.den ∧ r*w.den < w.hi

theorem Window.split {w : Window} {r : ℝ} (h : w.covers r) :
    w.left.covers r ∨ w.right.covers r := by
  obtain ⟨hd,hl,hr⟩ := h
  by_cases e : r*(2*w.den) < (w.lo:ℝ)+w.hi
  · left
    simp only [Window.covers,Window.left,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact ⟨by omega, by linarith, e⟩
  · right
    simp only [Window.covers,Window.right,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact ⟨by omega, not_lt.mp e, by linarith⟩

theorem Window.coordinate {w : Window} {r : ℝ} (h : w.covers r) :
    ∃ x : ℝ, 0 ≤ x ∧ 0 < (w.den:ℝ) + w.den*x ∧
      (w.lo : ℝ) + w.hi*x = ((w.den:ℝ)+w.den*x)*r := by
  obtain ⟨hd,hl,hr⟩ := h
  let x := (r*w.den-w.lo)/(w.hi-r*w.den)
  have he : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  refine ⟨x,he,by positivity,?_⟩
  have hh : 0 < (w.hi:ℝ)-r*w.den := sub_pos.mpr hr
  unfold x
  field_simp
  ring

theorem chart_value (x y r : ℝ) (w : Window) (e : Expr)
    (h : (w.lo:ℝ) + w.hi*e.value x y 0 = ((w.den:ℝ)+w.den*e.value x y 0)*r)
    (k : ℕ) (hk : k ≤ 25) :
    (Expr.chart w e k).value x y 0 = ((w.den:ℝ)+w.den*e.value x y 0)^25*r^k := by
  simp only [Expr.chart, Expr.value, Expr.power_value, h, mul_pow]
  generalize (w.den:ℝ)+w.den*e.value x y 0 = d
  rw [show d^25=d^k*d^(25-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  ring

theorem row_value (x y r d : ℝ) (f : ℕ → Expr)
    (hf : ∀ i ≤ 25, (f i).value x y 0 = d*r^i)
    (cs : List (ℕ × Signed)) (hc : cs.all (fun c => Nat.ble c.1 25) = true) :
    (Expr.row f cs).value x y 0 = d*(Expr.row (.plain .u) cs).value r 0 0 := by
  induction cs with
  | nil => simp [Expr.row,Expr.value]
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    rw [Expr.row,Expr.value,Expr.value,hf c.1 (Nat.ble_eq.mp hc.1),ih hc.2]
    simp only [Expr.coeff, Expr.row, Expr.value, Expr.plain, Expr.power_value]
    ring

theorem matrix_value (x y r s c d : ℝ) (f g : ℕ → Expr)
    (hf : ∀ i ≤ 25, (f i).value x y 0 = c*r^i)
    (hg : ∀ i ≤ 25, (g i).value x y 0 = d*s^i)
    (rows : List Row)
    (h : (rows.all fun a => Nat.ble a.y 25 && a.terms.all fun b => Nat.ble b.1 25) = true) :
    (Expr.matrix f g rows).value x y 0 =
      c*d*(Expr.matrix (.plain .u) (.plain .v) rows).value r s 0 := by
  induction rows with
  | nil => simp [Expr.matrix,Expr.value]
  | cons b rows ih =>
    simp only [List.all_cons,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨he,hc⟩,ht⟩ := h
    rw [Expr.matrix,Expr.value,Expr.value,hg b.y he,ih ht]
    rw [row_value x y r c f hf b.terms hc]
    have h₀ : (Expr.row (Expr.plain .u) b.terms).value r s 0 =
        1*(Expr.row (Expr.plain .u) b.terms).value r 0 0 :=
      row_value r s r 1 _ (by intro i _; simp [Expr.plain,Expr.power_value,Expr.value]) _ hc
    rw [Expr.matrix,Expr.value,Expr.value,h₀]
    simp only [Expr.plain,Expr.power_value,Expr.value]
    ring

theorem tree_sound {rows : List Row}
    (h : (rows.all fun a => Nat.ble a.y 25 && a.terms.all fun b => Nat.ble b.1 25) = true)
    (tree : Tree) {X Y : Window} {r s : ℝ} (hx : X.covers r) (hy : Y.covers s)
    (hok : checkTree rows tree X Y = true) :
    0 < (Expr.matrix (.plain .u) (.plain .v) rows).value r s 0 := by
  induction tree generalizing X Y with
  | leaf w =>
    obtain ⟨x,hx₀,hx₁,hx₂⟩ := Window.coordinate hx
    obtain ⟨y,hy₀,hy₁,hy₂⟩ := Window.coordinate hy
    rw [checkTree] at hok
    have hh := Expr.ge_sound hok x y 0 hx₀ hy₀ le_rfl
    rw [Expr.value,Expr.value,Nat.cast_one] at hh
    have hm := matrix_value x y r s _ _ (Expr.chart X .u) (Expr.chart Y .v)
      (chart_value x y r X .u hx₂) (chart_value x y s Y .v hy₂) rows h
    change _ = ((X.den:ℝ)+X.den*x)^25*((Y.den:ℝ)+Y.den*y)^25 * _ at hm
    rw [hm] at hh
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (sub_nonneg.mp hh)) (by positivity)
  | cut b l r ihl ihr =>
    cases b
    · rw [checkTree,Bool.and_eq_true] at hok
      rcases Window.split hy with h | h
      · exact ihl hx h hok.1
      · exact ihr hx h hok.2
    · rw [checkTree,Bool.and_eq_true] at hok
      rcases Window.split hx with h | h
      · exact ihl h hy hok.1
      · exact ihr h hy hok.2

end N16.Separation
