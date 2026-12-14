module
public import N16.Graph.Propagate.Strong.Circle

/-! # The short arc between the two anchor directions -/
@[expose] public section
namespace N16.Graph.Fan.Strong.Ray
set_option maxHeartbeats 1800000
noncomputable section

variable {a b w z : Ray}

private theorem oriented (hs : a.y*b.y < 0) (hw : w.x < 0)
    (ha : 0 < a.dot w) (hb : 0 < b.dot w) : 0 < a.y*a.det b := by
  have hn := mul_neg_of_neg_of_pos hs ha
  have h₀ := mul_nonneg (sq_nonneg a.y) hb.le
  unfold dot at hn h₀
  unfold det
  by_contra! h
  nlinarith only [hn,h₀,mul_nonneg_of_nonpos_of_nonpos h hw.le]

private theorem left_of (hs : a.y*b.y < 0) (hw : w.x < 0)
    (ha : 0 < a.dot w) (hb : 0 < b.dot w) (he : a.dot b ≤ 231/1000) :
    a.x+b.x < 0 := by
  have o := add_pos (oriented hs hw ha hb)
    (oriented (by rw [mul_comm];exact hs : b.y*a.y < 0) hw hb ha)
  have e : a.y*a.det b + b.y*b.det a = (a.x+b.x)*(a.dot b-1) := by
    unfold dot det
    linear_combination -b.x*a.unit - a.x*b.unit
  rw [e] at o
  by_contra! h
  exact o.not_ge (mul_nonpos_of_nonneg_of_nonpos h (by linarith))

private theorem side_sign (ha : a.band) (hb : b.band) (hs : a.y*b.y < 0)
    (left : a.x+b.x < 0) (hz : z.x ≤ 231/1000) (az : a.dot z ≤ 756/1000)
    (bz : b.dot z ≤ 756/1000) : 0 < a.y*a.det z := by
  have h : a.y ≠ 0 := by intro e;rw [e,zero_mul] at hs;exact lt_irrefl _ hs
  rcases le_or_gt 0 (a.y*z.y) with e|e
  · exact det_sign h e (closer ha hz e az)
  have e' : 0 ≤ b.y*z.y := by
    have hh := mul_pos_of_neg_of_neg hs e
    by_contra! neg
    nlinarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a.y) neg.le]
  have zlt := closer hb hz e' bz
  have h' : a.neg.y ≠ 0 := neg_ne_zero.mpr h
  have h'' : 0 ≤ a.neg.y*z.y := by simp only [neg]; linarith
  have hh := det_sign h' h'' (show z.x < a.neg.x by change z.x < -a.x; linarith)
  simp only [neg,det] at hh ⊢
  nlinarith only [hh]

theorem cone (ha : a.band) (hb : b.band) (hs : a.y*b.y < 0) (he : a.dot b ≤ 231/1000)
    (hw : w.x < 0) (aw : 0 < a.dot w) (bw : 0 < b.dot w)
    (hz : z.x ≤ 231/1000) (az : a.dot z ≤ 756/1000) (bz : b.dot z ≤ 756/1000) :
    ∃ L R S : ℝ, 0 < L ∧ 0 < R ∧ 0 < S ∧
      ∀ p : Ray, L*a.dot p + R*b.dot p = S*z.dot p := by
  have left := left_of hs hw aw bw he
  have sc := oriented hs hw aw bw
  have sr := side_sign ha hb hs left hz az bz
  have sl := side_sign hb ha (by rw [mul_comm]; exact hs) (by linarith) hz bz az
  refine ⟨-(a.y*b.det z),a.y*a.det z,a.y*a.det b,?_,sr,sc,?_⟩
  · by_contra! h
    nlinarith only [mul_neg_of_neg_of_pos hs sl,
      mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr (sq_nonneg b.y))]
  · intro p
    unfold dot det
    ring

private theorem close_bound (aw : 0 < a.dot w) (zw : 0 < z.dot w)
    (az : a.dot z ≤ 756/1000) (le : a.dot w ≤ a.dot z * z.dot w) :
    65/100 < z.dot w := by
  have e : a.dot w - a.dot z * z.dot w = z.det a * z.det w := by
    unfold det dot
    linear_combination -(a.x*w.x+a.y*w.y)*z.unit
  have f : (a.dot w - a.dot z * z.dot w)^2 =
      (1-(a.dot z)^2)*(1-(z.dot w)^2) := by
    rw [e,mul_pow,←sub_eq_iff_eq_add'.mpr (circle z w).symm,
      ←sub_eq_iff_eq_add'.mpr (circle z a).symm,reverse z a]
  have a0 := pos_of_mul_pos_left (aw.trans_le le) zw.le
  have g : (a.dot w - a.dot z * z.dot w)^2 < (a.dot z * z.dot w)^2 := by
    nlinarith only [sq_pos_of_pos aw, mul_le_mul_of_nonneg_left le aw.le]
  by_contra! low
  nlinarith only [f,g,pow_le_pow_left₀ a0.le az 2,pow_le_pow_left₀ zw.le low 2]

theorem cone_estimate (ha : a.band) (hb : b.band) (hs : a.y*b.y < 0)
    (he : a.dot b ≤ 231/1000) (hw : w.x < 0) (aw : 0 < a.dot w) (bw : 0 < b.dot w)
    (hz : z.x ≤ 231/1000) (az : a.dot z ≤ 756/1000) (bz : b.dot z ≤ 756/1000) :
    65/100 < z.dot w ∧ (a.dot w ≤ a.dot z ∨ b.dot w ≤ b.dot z) := by
  obtain ⟨L,R,S,l,r,s,form⟩ := cone ha hb hs he hw aw bw hz az bz
  have zz : z.dot z = 1 := by unfold dot; simpa only [pow_two] using z.unit
  have fs := form z
  rw [zz,mul_one] at fs
  have fw := form w
  have p := pos_of_mul_pos_right ((add_pos (mul_pos l aw) (mul_pos r bw)).trans_eq fw) s.le
  have alt : a.dot w ≤ a.dot z * z.dot w ∨ b.dot w ≤ b.dot z * z.dot w := by
    by_contra! h
    have f := add_lt_add (mul_lt_mul_of_pos_left h.1 l) (mul_lt_mul_of_pos_left h.2 r)
    rw [←mul_assoc,←mul_assoc,←add_mul,fs,fw] at f
    exact lt_irrefl _ f
  constructor
  · rcases alt with al|al
    · exact close_bound aw p az al
    · exact close_bound bw p bz al
  · have hh : z.dot w ≤ 1 := by nlinarith only [circle z w,sq_nonneg (z.det w)]
    by_contra! h
    have f := add_lt_add (mul_lt_mul_of_pos_left h.1 l) (mul_lt_mul_of_pos_left h.2 r)
    rw [fs,fw] at f
    nlinarith only [f,mul_le_mul_of_nonneg_left hh s.le]

end
end N16.Graph.Fan.Strong.Ray
