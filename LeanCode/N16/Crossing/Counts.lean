module
public import N16.Crossing.Types

/-! # Exact multiplicities, counted on ordered labels -/
@[expose] public section
namespace N16.Crossing
open N16.Triples CAP.ThreePoint CAP.Wsos Finset
noncomputable section

private theorem group_sum {α β : Type} [Fintype β] [DecidableEq β] (t : Finset α)
    (label : α → β) (m : β → ℕ)
    (hm : ∀ b : β, (t.filter (fun i => label i = b)).card = m b)
    (f : β → ℝ) :
    ∑ i ∈ t, f (label i) = ∑ b, (m b:ℝ) * f b := by
  rw [←sum_fiberwise_of_maps_to (g := label) (t := univ) (fun i _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  have h : ∀ i ∈ t.filter (fun i => label i = b), f (label i) = f b :=
    fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,hm b]

theorem sum_kind (f : Kind → ℝ) :
    ∑ c, f c = f .ssd + f .sxx + f .dxx + f .xxy + f .yyy := by
  have e : (univ : Finset Kind) = {.ssd,.sxx,.dxx,.xxy,.yyy} := by
    ext a;cases a <;> simp
  rw [e]
  simp
  ring

theorem sum_edge (f : Edge → ℝ) :
    ∑ e, f e = f .side + f .diagonal + f .mixed + f .outside := by
  have eq : (univ : Finset Edge) = {.side,.diagonal,.mixed,.outside} := by
    ext a;cases a <;> simp
  rw [eq]
  simp
  ring

theorem third_sum {i j : I} (ne : i ≠ j) (f : Kind → ℝ) :
    (∑ k, if i ≠ k ∧ j ≠ k then f (kind i j k) else 0) =
      ∑ c, (multiplicity (edge i j) c:ℝ) * f c := by
  rw [←sum_filter]
  exact group_sum _ _ _ (fun c => third_counts c i j ne) f

theorem pair_sum (f : Edge → ℝ) :
    off (fun i j => f (edge i j)) = ∑ e, (frequency e:ℝ) * f e := by
  have g := group_sum _ _ _ edge_counts f
  rw [sum_filter,Fintype.sum_prod_type] at g
  exact g

theorem target_total (f : Kind → ℝ) :
    dsum3 (fun i j k => f (kind i j k)) / 6 =
      4*f .ssd + 48*f .sxx + 24*f .dxx + 264*f .xxy + 220*f .yyy := by
  let r (e : Edge) := ∑ c, (multiplicity e c:ℝ)*f c
  have eq : dsum3 (fun i j k => f (kind i j k)) = off (fun i j => r (edge i j)) := by
    unfold dsum3 sum3 off
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases ne : i=j
    · simp [Distinct3,ne]
    · simp only [Distinct3,Ne, ne, not_false_eq_true, true_and, if_true]
      exact third_sum ne f
  rw [eq,pair_sum,sum_edge]
  unfold r
  simp only [sum_kind,frequency,multiplicity]
  push_cast
  ring

end
end N16.Crossing
