module
public import N16.Graph.Propagate.Strong.Cone

/-! # Exact bounds for the radial component and tangent direction -/
@[expose] public section
namespace N16.Graph.Fan.Strong
set_option maxHeartbeats 1500000
noncomputable section

structure Site where
  r : ℝ
  h : ℝ
  ray : Ray
  pos : 0 < h
  norm : r^2+h^2 = 1

namespace Site

def close (v : Site) := 3/10 ≤ v.r ∧ v.r ≤ 717/1000
def product (a b : Site) := a.r*b.r + a.h*b.h*(a.ray.dot b.ray)

def chord (x : ℝ) := 11385/10000 - 616/1000*x

variable {a b v w z : Site}

theorem secant (ha : a.close) : 6968/10000 ≤ chord a.r ∧ chord a.r ≤ a.h := by
  unfold chord
  refine ⟨by linarith [ha.2],?_⟩
  apply le_of_sq_le_sq _ a.pos.le
  nlinarith only [a.norm,ha.1,ha.2,mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]

theorem height (ha : a.close) : 6968/10000 ≤ a.h :=
  (secant ha).1.trans (secant ha).2

private theorem estimates (ha : a.close) (hb : b.close) :
    3/10 ≤ a.r*b.r + a.h*b.h*(231/1000) ∧
    717/1000 ≤ a.r*b.r + a.h*b.h*(756/1000) ∧
    a.r*b.r + a.h*b.h*(-442/1000) ≤ 3/10 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)
  have h₂ := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.1)
  have h₄ := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have h := mul_le_mul (secant ha).2 (secant hb).2
    (by linarith [(secant hb).1]) a.pos.le
  have k := mul_le_mul (height ha) (height hb) (by norm_num) a.pos.le
  have e := mul_le_mul ha.2 hb.2 (by linarith [hb.1]) (by norm_num)
  unfold chord at h
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [h,h₁,h₂,h₃,h₄,k,e]

theorem far (ha : a.close) (hb : b.close) (h : a.product b ≤ 3/10) :
    a.ray.dot b.ray ≤ 231/1000 := by
  unfold product at h
  exact le_of_mul_le_mul_left (by linarith only [h,(estimates ha hb).1]) (mul_pos a.pos b.pos)

theorem top (ha : a.close) (hb : b.close) (h : a.product b ≤ 717/1000) :
    a.ray.dot b.ray ≤ 756/1000 := by
  unfold product at h
  exact le_of_mul_le_mul_left (by linarith only [h,(estimates ha hb).2.1]) (mul_pos a.pos b.pos)

theorem direction (hv : v.close) (ha : a.close) (ve : v.ray.x = 1) (vf : v.ray.y = 0)
    (h : 3/10 ≤ v.product a) (h' : v.product a ≤ 717/1000) : a.ray.band := by
  have q : v.ray.dot a.ray = a.ray.x := by simp [Ray.dot,ve,vf]
  have low : -442/1000 ≤ v.ray.dot a.ray := by
    unfold product at h
    exact le_of_mul_le_mul_left (by linarith only [h,(estimates hv ha).2.2]) (mul_pos v.pos a.pos)
  unfold Ray.band
  rw [←q]
  exact ⟨low,top hv ha h'⟩

theorem obstruction (hv : v.close) (ve : v.ray.x = 1) (vf : v.ray.y = 0)
    (hw : w.r ≤ 3/10) (h : v.product w ≤ w.r) : w.ray.x ≤ 231/1000 := by
  simp only [product,Ray.dot,ve,vf,one_mul,zero_mul,add_zero] at h
  by_contra! h₁
  have ww : 0 < w.r := by
    by_contra! l
    have := mul_nonpos_of_nonpos_of_nonneg l (show 0 ≤ 1-v.r by linarith [hv.2])
    nlinarith only [this,h,mul_pos (mul_pos v.pos w.pos) (show 0 < w.ray.x by linarith)]
  have wh : 9537/10000 ≤ w.h := by
    apply le_of_sq_le_sq _ w.pos.le
    nlinarith only [w.norm,pow_le_pow_left₀ ww.le hw 2]
  have hh := (secant hv).2
  unfold chord at hh
  have c : 1-v.r ≤ 734/1000*v.h := by linarith [hv.1]
  have le := mul_le_mul c hw ww.le (show 0 ≤ 734/1000*v.h by have := v.pos; positivity)
  have gt := mul_lt_mul_of_pos_left h₁ (mul_pos v.pos w.pos)
  nlinarith only [le,gt,h,mul_le_mul_of_nonneg_left wh v.pos.le,v.pos]

theorem high (ha : a.close) (hw : w.r ≤ 3/10) (h : 3/10 ≤ a.product w) :
    0 < a.ray.dot w.ray := by
  by_contra! hh
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_pos a.pos w.pos).le hh
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ a.r by linarith [ha.1])
  unfold product at h
  linarith only [h,h₁,h₂,ha.2]

theorem floor (hv : v.close) (ha : a.close) (ve : v.ray.x = 1) (vf : v.ray.y = 0)
    (ht : 3/10 ≤ v.product a) (hb : 3/10 ≤ a.product w)
    (hs : a.ray.x+a.ray.dot w.ray ≤ 0) : -4/100 ≤ w.r := by
  simp only [product,Ray.dot,ve,vf,one_mul,zero_mul,add_zero] at ht
  unfold product at hb
  by_contra! h
  have h₀ : a.r*w.r ≤ 3/10*(-4/100) := by
    nlinarith only [mul_le_mul_of_nonpos_right ha.1 (show w.r ≤ 0 by linarith),h]
  have h₁ := mul_le_mul hv.2 ha.2 (by linarith [ha.1]) (by norm_num)
  have wh : w.h ≤ 1 := by nlinarith only [w.norm,sq_nonneg w.r]
  have e := mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos a.pos v.pos) w.pos).le hs
  have g : (3/10-v.r*a.r)*w.h + (3/10-a.r*w.r)*v.h ≤ 0 := by
    nlinarith only [e,mul_le_mul_of_nonneg_right ht w.pos.le,
      mul_le_mul_of_nonneg_right hb v.pos.le]
  nlinarith only [g,mul_le_mul_of_nonneg_right h₁ w.pos.le,
    mul_le_mul_of_nonneg_right h₀ v.pos.le,wh,height hv]

theorem height_far (hw : w.r ≤ 3/10) (h : -4/100 ≤ w.r) : 95/100 ≤ w.h := by
  apply le_of_sq_le_sq _ w.pos.le
  nlinarith only [w.norm,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h),hw,h]

theorem rejoin (hz : z.close) (hw : w.r ≤ 3/10) (h : -4/100 ≤ w.r)
    (hc : 65/100 < z.ray.dot w.ray) : 3/10 ≤ z.product w := by
  have wh := height_far hw h
  have h₁ := mul_le_mul (height hz) wh (by norm_num) z.pos.le
  have h₂ := mul_le_mul h₁ hc.le (by norm_num) (mul_pos z.pos w.pos).le
  have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ z.r by linarith [hz.1])
  unfold product
  linarith only [h₂,h₃,hz.2]

end Site
end
end N16.Graph.Fan.Strong
