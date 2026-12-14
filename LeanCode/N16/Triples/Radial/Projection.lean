module
public import N16.Triples.Radial.Kernel
public import N16.Separation.BigPositive
public import N16.Separation.Recurrence

/-! # Projective substitution and interval coverage -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Triples.Radial
open N16.Separation (Expr)

private theorem homogenize (a b : ℕ) (u v : ℝ) :
    (u^a*v)*u^(b-a) = u^(max a b) * v := by
  rw [mul_right_comm,← pow_add,show a+(b-a)=max a b by omega]

theorem project_value (p q f : Expr) (x : ℝ) (hq : 0 < q.value x 0 0) :
    (project p q f).value x 0 0 =
      (q.value x 0 0)^f.degree * f.value (p.value x 0 0 / q.value x 0 0) 0 0 := by
  induction f with
  | num c => simp [project,Expr.value,Expr.degree]
  | u => simp [project,Expr.value,Expr.degree,mul_div_cancel₀ _ hq.ne']
  | v | t => simp [project,Expr.value]
  | plus f g ih ig =>
    simp only [project, Expr.value, Expr.power_value, Expr.degree, ih, ig,
      homogenize,max_comm g.degree f.degree,mul_add]
  | minus f g ih ig =>
    simp only [project, Expr.value, Expr.power_value, Expr.degree, ih, ig,
      homogenize,max_comm g.degree f.degree,mul_sub]
  | times f g ih ig =>
    simp only [project,Expr.value,Expr.degree,ih,ig,pow_add]
    ring

private theorem positive {p q f : Expr} {w : ℕ} (h : (project p q f).ge w 51 = true)
    (x : ℝ) (hx : 0 ≤ x) (hq : 0 < q.value x 0 0) :
    0 ≤ f.value (p.value x 0 0 / q.value x 0 0) 0 0 := by
  have hp := Expr.ge_sound h x 0 0 hx le_rfl le_rfl
  rw [project_value _ _ _ _ hq] at hp
  exact nonneg_of_mul_nonneg_right hp (pow_pos hq _)

private theorem dyad_sound {a b n : ℕ} {f : Expr} (h : dyad f a b n = true) (hn : 0 < n)
    (x : ℝ) (ha : (a:ℝ) ≤ n*x) (hb : n*x < (b:ℝ)) : 0 ≤ f.value x 0 0 := by
  let z : ℝ := ((n:ℝ)*x-a)/(b-n*x)
  have he : z * (b - n*x) = (n:ℝ)*x-a := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have hd : 0 < (n:ℝ)*(1+z) := mul_pos (Nat.cast_pos.mpr hn) (by linarith)
  unfold dyad at h
  have hp := positive h z hz (by simpa [Expr.value] using hd)
  simp only [Expr.value,Nat.cast_one] at hp
  have e : (a+b*z) / (n*(1+z)) = x := by rw [div_eq_iff hd.ne'];linarith
  rwa [e] at hp

theorem check_sound {a b n steps : ℕ} {f : Expr} (h : check f steps a b n = true)
    (hn : 0 < n) (x : ℝ) (ha : (a:ℝ) ≤ n*x) (hb : n*x < (b:ℝ)) :
    0 ≤ f.value x 0 0 := by
  induction steps generalizing a b n with
  | zero => exact dyad_sound h hn x ha hb
  | succ k ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨hl,hr⟩
    · exact dyad_sound h hn x ha hb
    rcases lt_or_ge (2*n*x) ((a:ℝ)+b) with hi|hi
    · exact ih hl (by omega) (by push_cast;linarith) (by push_cast;linarith)
    · exact ih hr (by omega) (by push_cast;linarith) (by push_cast;linarith)

theorem bound_sound {f : Expr} (h : bound f = true)
    (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : 0 ≤ f.value x 0 0 := by
  rw [bound,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hx' with rfl|hs
  · have hh := positive h.2 0 le_rfl (by simp [Expr.value])
    simpa [Expr.value] using hh
  · have hh := check_sound h.1 Nat.one_pos ((x+1)/2) (by norm_num;linarith)
      (by norm_num;linarith)
    rw [project_value _ _ _ _ (by simp [Expr.value])] at hh
    simp only [Expr.value,Nat.cast_one,Nat.cast_ofNat,one_pow,one_mul,div_one] at hh
    rwa [show 2*((x+1)/2)-1=x by ring] at hh

end N16.Triples.Radial
