module
public import N16.Precision.Enclosure
/-! # Gram entries of every low energy configuration in the rotation slice -/
@[expose] public section
noncomputable section
namespace N16.Precision
open Finset Analytic Local LData

set_option maxHeartbeats 1500000

theorem dist_sq (Y Z : Rows) (i : I) :
    ‖toE Y i - toE Z i‖ ^ 2 ≤ nsq (dsub (toN Y) (toN Z)) := by
  refine le_trans ?_ (single_le_sum (f := fun j =>
    dot (dsub (toN Y) (toN Z) j) (dsub (toN Y) (toN Z) j))
    (fun j _ => dot_self_nonneg _) (mem_range.mpr i.isLt))
  rw [EuclideanSpace.real_norm_sq_eq,dot,←sum_fin3]
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  rw [pow_two]
  simp only [dsub,toN_apply]
  rfl

def Precise (x : Family) : Prop :=
  ∀ i j, |inner ℝ (x i) (x j) - inner ℝ (Upper.competitor i) (Upper.competitor j)| ≤
    4 / 10^57

theorem precise {Y : Rows} (hY : NearP (rp dat) (toN Y))
    (h : energy (toE Y) ≤ energy Upper.competitor) : Precise (toE Y) := by
  obtain ⟨Z,hZ,he,hgram,hr⟩ := aligned
  have cmp := quantitative quadratic constants hZ hY hr
  have sy := (onSphere_iff_dot Y).mpr hY.sph
  have sz := (onSphere_iff_dot Z).mpr hZ.sph
  rw [←energy_eq_En Z sz,←energy_eq_En Y sy,←energy_toE,←energy_toE,he] at cmp
  have close (i : I) : ‖toE Y i - toE Z i‖ ≤ 2 / 10^57 := by
    have err : 6400 * δ^2 ≤ (2 / 10^57)^2 := by norm_num [δ,forceScale]
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [h,dist_sq Y Z i,cmp,err]
  intro i j
  rw [←hgram]
  have a := abs_real_inner_le_norm (toE Y i - toE Z i) (toE Y j)
  have b := abs_real_inner_le_norm (toE Z i) (toE Y j - toE Z j)
  rw [inner_sub_left,norm_toE Y sy,mul_one,abs_le] at a
  rw [inner_sub_right,norm_toE Z sz,one_mul,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [a,b,close i,close j]

end N16.Precision
