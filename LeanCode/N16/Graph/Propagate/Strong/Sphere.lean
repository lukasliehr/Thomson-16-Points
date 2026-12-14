module
public import N16.Graph.Propagate.Strong.Cavity
public import N16.Crossing.Partition

/-! # Constructing the cylindrical coordinates on the unit sphere -/
@[expose] public section
namespace N16.Graph.Fan.Strong
open N16.Crossing (Related)
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

def Ray.rotate (e r : Ray) : Ray := ⟨e.dot r,e.det r,e.circle r⟩

theorem Ray.rotation (e a b : Ray) : (e.rotate a).dot (e.rotate b) = a.dot b := by
  simp only [rotate,dot,det]
  linear_combination (a.x*b.x+a.y*b.y)*e.unit

def regular (u x : Point) := ‖x‖ = 1 ∧ -1 < ⟪u,x⟫ ∧ ⟪u,x⟫ < 1

private theorem regular_close {u x : Point} (hx : ‖x‖ = 1) (h : Related u x) :
    regular u x := ⟨hx,by linarith [h.1],by linarith [h.2]⟩

private theorem regular_far {u a w : Point} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hw : ‖w‖ = 1) (h : ⟪u,w⟫ ≤ 3/10) (e : Related u a)
    (g : 3/10 ≤ ⟪a,w⟫) : regular u w := by
  have hh := abs_real_inner_le_norm a (u+w)
  rw [ha,one_mul,inner_add_right,real_inner_comm u a] at hh
  have hh' : 3/5 ≤ ‖u+w‖ := by linarith [le_abs_self (⟪u,a⟫+⟪a,w⟫),e.1]
  have hsq := pow_le_pow_left₀ (by norm_num) hh' 2
  rw [norm_add_sq_real,hu,hw] at hsq
  exact ⟨hw,by linarith,by linarith⟩

private theorem frame {u v : Point} (hu : ‖u‖ = 1) (hv : regular u v) :
    ∃ f : ∀ x, regular u x → Site,
      (∀ y hy, (f y hy).r = ⟪u,y⟫) ∧
      (∀ y hy z hz, (f y hy).product (f z hz) = ⟪y,z⟫) ∧
      (f v hv).ray.x=1 ∧ (f v hv).ray.y=0 := by
  obtain ⟨p,q,h⟩ := CAP.ThreePoint.frame_coords u hu
  let s := fun x => Real.sqrt (1-⟪u,x⟫^2)
  have sp (x) (hx : regular u x) : 0 < s x := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith only [mul_pos (sub_pos.mpr hx.2.1) (sub_pos.mpr hx.2.2)]
  have se (x) (hx : regular u x) : (s x)^2 = 1-⟪u,x⟫^2 := by
    apply Real.sq_sqrt
    nlinarith only [mul_pos (sub_pos.mpr hx.2.1) (sub_pos.mpr hx.2.2)]
  have circle (x) (hx : regular u x) : (p x/s x)^2 + (q x/s x)^2 = 1 := by
    have hh := h x x
    rw [real_inner_self_eq_norm_sq,hx.1] at hh
    rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ (sp x hx).ne')]
    nlinarith only [hh,se x hx]
  let a := fun x hx => Ray.mk (p x/s x) (q x/s x) (circle x hx)
  let f := fun x hx => Site.mk ⟪u,x⟫ (s x) ((a v hv).rotate (a x hx))
    (sp x hx) (by linarith only [se x hx])
  refine ⟨f,fun _ _ => rfl,?_,?_,?_⟩
  · intro y hy z hz
    change ⟪u,y⟫*⟪u,z⟫ + s y*s z*((a v hv).rotate (a y hy)).dot ((a v hv).rotate (a z hz)) = _
    rw [Ray.rotation,h y z]
    simp only [Ray.dot,a]
    have sy := sp y hy
    have sz := sp z hz
    field_simp
    ring
  · change (a v hv).dot (a v hv) = 1
    unfold Ray.dot
    simpa only [pow_two] using (a v hv).unit
  · change (a v hv).det (a v hv) = 0
    unfold Ray.det
    ring

theorem sphere {u v a b w z : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (uv : Related u v) (ua : Related u a) (ub : Related u b) (uz : Related u z)
    (uw : ⟪u,w⟫ ≤ 3/10) (vw : ⟪v,w⟫ ≤ ⟪u,w⟫)
    (va : Related v a) (vb : Related v b)
    (ab : ⟪a,b⟫ ≤ 3/10) (aw : 3/10 ≤ ⟪a,w⟫) (bw : 3/10 ≤ ⟪b,w⟫)
    (vz : ⟪v,z⟫ ≤ 3/10) (az : ⟪a,z⟫ ≤ 717/1000) (bz : ⟪b,z⟫ ≤ 717/1000) :
    3/10 ≤ ⟪z,w⟫ ∧ (3/10 ≤ ⟪a,z⟫ ∨ 3/10 ≤ ⟪b,z⟫) := by
  have cv := regular_close hv uv
  have ca := regular_close ha ua
  have cb := regular_close hb ub
  have cw := regular_far hu ha hw uw ua aw
  have cz := regular_close hz uz
  obtain ⟨f,h₁,h₂,ve,vf⟩ := frame hu cv
  have close (x) (e : regular u x) (h : Related u x) : (f x e).close := by
    rw [Site.close,h₁]
    exact h
  have res := Site.cavity (w := f w cw) (close v cv uv) (close a ca ua)
    (close b cb ub) (close z cz uz) ve vf
  simp only [h₁,h₂] at res
  exact res uw vw va.1 va.2 vb.1 vb.2 ab aw bw vz az bz

end
end N16.Graph.Fan.Strong
