module
public import N16.Crossing.Payments

/-! # The side inequality and the diagonal trace cost -/
@[expose] public section
namespace N16.Crossing
open N16.Triples N16.Estimates.Crossing Finset CAP.Wsos
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

private def fourSet : Finset I := {0,1,2,3}

private theorem not_marked : ∀ i : I, i ∉ fourSet → marked i = false := by decide +kernel

theorem extra_symm (x : Family) (i j : I) : extra x j i = extra x i j := by
  unfold extra
  rw [edge_symm i j,argument_symm x i j]

private theorem extra_zero (x : Family) (i j : I) (h : i ∉ fourSet) : extra x i j = 0 := by
  simp only [extra,edge,not_marked i h]
  cases marked j <;> rfl

theorem extra_nonpos {x : Family} (h : Marked x) : off (extra x) ≤ 0 := by
  have eq : off (extra x) =
      ∑ i ∈ fourSet, ∑ j ∈ fourSet, if i ≠ j then extra x i j else 0 := by
    symm
    refine Eq.trans (sum_congr rfl fun i _ =>
      sum_subset (subset_univ _)
        (f := fun j => if i ≠ j then extra x i j else 0)
          (fun j _ hj => by rw [extra_symm x j i,extra_zero x j i hj];simp)) ?_
    exact sum_subset (subset_univ _) fun i _ hi => sum_eq_zero fun j _ => by
      rw [extra_zero x i j hi];simp
  have sides := h.sides
  unfold Condition at sides
  have hmu : 0 ≤ (2:ℝ)*(mu:ℝ)/2^48 := by positivity
  have rhs := mul_nonpos_of_nonneg_of_nonpos hmu (sub_nonpos.mpr sides)
  rw [eq]
  simp [fourSet]
  rw [extra_symm x 0 1,extra_symm x 0 2,extra_symm x 0 3,extra_symm x 1 2,
    extra_symm x 1 3,extra_symm x 2 3]
  unfold extra
  rw [show edge 0 1 = .diagonal by decide,show edge 2 3 = .diagonal by decide,
    show edge 0 2 = .side by decide,show edge 0 3 = .side by decide,
    show edge 1 2 = .side by decide,show edge 1 3 = .side by decide]
  simp only [bonus,argument]
  linarith only [rhs]

def due : Kind → ℝ
  | .ssd => unit cSSD
  | .sxx => unit cSXX
  | .dxx => unit cDXX
  | .xxy => unit cXXY
  | .yyy => unit cYYY

def target (i j k : I) : ℝ := due (kind i j k)

def population (a : ℕ) := if a=0 then 4 else 12

theorem trace_exact : Legendre.traceCost z 2 population =
    4096*23043299665337881731137653668 := by decide +kernel

theorem trace_sum {x : Family} (hx : Minimum x) :
    ∑ i, zonal x i i = (23043299665337881731137653668:ℝ)/2^96 := by
  have ht := Legendre.class_trace z_ok color population color_lt color_card
  rw [trace_exact] at ht
  have hd (i : I) : argument x i i = 1 := by
    unfold argument;rw [real_inner_self_eq_norm_sq,hx.1.1 i,one_pow]
  simp only [zonal,hd,←sum_div]
  congr 1
  push_cast at ht
  linarith only [ht]

theorem budget {x : Family} (hx : Minimum x) :
    U₀ < dsum3 target / 6 - ∑ i, zonal x i i := by
  unfold target
  rw [target_total,trace_sum hx]
  norm_num [U₀,due,unit,num,cSSD,cSXX,cDXX,cXXY,cYYY]

end
end N16.Crossing
