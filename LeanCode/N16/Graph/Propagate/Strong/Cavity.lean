module
public import N16.Graph.Propagate.Strong.Radius

/-! # The common-neighbour configuration in cylindrical coordinates -/
@[expose] public section
namespace N16.Graph.Fan.Strong.Site
set_option maxHeartbeats 1500000
noncomputable section

variable {a b v w z : Site}

private theorem tilted (hz : z.close) (hw : w.r ≤ 3/10) (h : -4/100 ≤ w.r) :
    w.h-z.h ≤ 65/100*(z.r-w.r) := by
  have wh := height_far hw h
  have zh := height hz
  have p := add_pos w.pos z.pos
  have le : z.r+w.r ≤ 65/100*(w.h+z.h) := by linarith [hz.2]
  apply le_of_mul_le_mul_right _ p
  nlinarith only [w.norm,z.norm,mul_le_mul_of_nonneg_left le
    (show 0 ≤ z.r-w.r from sub_nonneg.mpr (hw.trans hz.1))]

private theorem compare (ha : a.close) (hz : z.close) (hw : w.r ≤ 3/10)
    (h : -4/100 ≤ w.r) (aw : 3/10 ≤ a.product w)
    (e : a.ray.dot w.ray ≤ a.ray.dot z.ray) : 3/10 ≤ a.product z := by
  have h₀ : 0 ≤ a.r := by linarith [ha.1]
  have h₁ : 0 ≤ 3/10-a.r*w.r := by linarith [ha.2,mul_le_mul_of_nonneg_left hw h₀]
  have h₂ : (65/100)*(3/10-a.r*w.r) ≤ a.r*w.h := by
    have e₁ := mul_le_mul_of_nonneg_left h h₀
    have e₂ := mul_le_mul ha.1 (height_far hw h) (by norm_num) h₀
    linarith only [e₁,e₂,ha.2]
  have e₁ := mul_le_mul_of_nonneg_right (tilted hz hw h) h₁
  have e₂ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (hw.trans hz.1))
  have ee : w.h*(3/10-a.r*z.r) ≤ z.h*(3/10-a.r*w.r) := by nlinarith only [e₁,e₂]
  unfold product at aw ⊢
  apply le_of_mul_le_mul_left _ w.pos
  nlinarith only [ee,mul_le_mul_of_nonneg_left aw z.pos.le,
    mul_le_mul_of_nonneg_left e (mul_pos (mul_pos a.pos z.pos) w.pos).le]

theorem cavity (hv : v.close) (ha : a.close) (hb : b.close) (hz : z.close)
    (ve : v.ray.x = 1) (vf : v.ray.y = 0)
    (hw : w.r ≤ 3/10) (hvw : v.product w ≤ w.r)
    (hva : 3/10 ≤ v.product a) (hvA : v.product a ≤ 717/1000)
    (hvb : 3/10 ≤ v.product b) (hvB : v.product b ≤ 717/1000)
    (hab : a.product b ≤ 3/10) (haw : 3/10 ≤ a.product w) (hbw : 3/10 ≤ b.product w)
    (hvz : v.product z ≤ 3/10) (haz : a.product z ≤ 717/1000) (hbz : b.product z ≤ 717/1000) :
    3/10 ≤ z.product w ∧ (3/10 ≤ a.product z ∨ 3/10 ≤ b.product z) := by
  have da := direction hv ha ve vf hva hvA
  have db := direction hv hb ve vf hvb hvB
  have ab := far ha hb hab
  have hs := Ray.opposite da db ab
  have wh := obstruction hv ve vf hw hvw
  have aw := high ha hw haw
  have bw := high hb hw hbw
  obtain ⟨neg,alt⟩ := Ray.behind da db hs wh aw bw
  have hlow : -4/100 ≤ w.r := by
    rcases alt with a'|b'
    · exact floor hv ha ve vf hva haw a'
    · exact floor hv hb ve vf hvb hbw b'
  have zz : z.ray.x ≤ 231/1000 := by
    have e := far hv hz hvz
    simpa [Ray.dot,ve,vf] using e
  obtain ⟨jump,near⟩ := Ray.cone_estimate da db hs ab neg aw bw zz (top ha hz haz) (top hb hz hbz)
  exact ⟨rejoin hz hw hlow jump,near.imp (compare ha hz hw hlow haw) (compare hb hz hw hlow hbw)⟩

end
end N16.Graph.Fan.Strong.Site
