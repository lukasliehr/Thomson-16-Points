module
public import N16.Zonal.Geometry
public import N16.Legendre.Weighted

/-!
# Stationary three-point estimates

This reduction is common to the count and crossing arguments. Each
directed edge can carry an arbitrary force multiplier. It is included
inside the rooted kernel, so that one identity accounts for all repeated
and distinct endpoint terms.
-/
@[expose] public section
namespace N16.Triples
open Finset CAP.ThreePoint CAP.Wsos
open scoped RealInnerProductSpace
abbrev I := Fin 16
abbrev Pair := I → I → ℝ
abbrev Triple := I → I → I → ℝ

noncomputable def off (F : Pair) : ℝ := ∑ i, ∑ j, if i ≠ j then F i j else 0
noncomputable def cost (x : Family) (i j : I) := 1 / ‖x i - x j‖

theorem off_cost (x : Family) : off (cost x) = 2*energy x := by
  exact sum_ne_eq_two_mul_sum_lt (cost x) (by intro i j; unfold cost; rw [norm_sub_rev])

/-- Directed force multiplier, including the partner term k = j.
The expression is defined as zero at the root k = i. -/
noncomputable def force (x : Family) (m : Pair) (i j k : I) : ℝ :=
  if i ≠ j ∧ i ≠ k then m i j * ((⟪x j,x k⟫ - ⟪x j,x i⟫ * ⟪x i,x k⟫) / ‖x i-x k‖^3) else 0

theorem force_zero {x : Family} (hx : Minimum x) (m : Pair) (i j : I) :
    ∑ k, force x m i j k = 0 := by
  by_cases ij : i = j
  · simp [force,ij]
  have e := hx.balanced i (x j)
  rw [← mul_zero (m i j), ← e, Finset.mul_sum, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  unfold force
  exact if_congr (and_iff_right ij |>.trans ne_comm) rfl rfl

noncomputable def corrected (x : Family) (m : Pair) (S : Triple) (i j k : I) : ℝ :=
  S i j k - (force x m i j k + force x m i k j) / 2

theorem sum_corrected {x : Family} (hx : Minimum x) (m : Pair) (S : Triple) (i : I) :
    ∑ j, ∑ k, corrected x m S i j k = ∑ j, ∑ k, S i j k := by
  have eq : ∑ j, ∑ k, force x m i k j = 0 := by
    rw [sum_comm]
    simp only [force_zero hx, sum_const_zero]
  simp only [corrected,sum_sub_distrib,← sum_div,sum_add_distrib,force_zero hx,sum_const_zero,eq]
  ring

theorem force_diag {x : Family} (hx : Valid x) (m : Pair) (i j : I) (ne : i ≠ j) :
    force x m i j j = m i j * ((1+⟪x i,x j⟫)/2 * cost x i j) := by
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.2.ne ne))
  have hs : ‖x i - x j‖ ^ 2 = 2 - 2*⟪x i,x j⟫ :=
    Separation.chord_sq (hx.1 i) (hx.1 j)
  unfold force cost
  rw [if_pos ⟨ne,ne⟩,real_inner_self_eq_norm_sq,hx.1 j,real_inner_comm (x i) (x j)]
  congr 1
  field_simp
  nlinarith [congrArg (fun z => z*⟪x i,x j⟫) hs]

noncomputable def charge (x : Family) (m : Pair) (i j : I) : ℝ :=
  (1 + (1+⟪x i,x j⟫)/2 * (m i j + m j i)) * cost x i j

/-- The extra potential need only have nonpositive sum. For the crossing
problem it is the negative of a multiple of the side inequality. -/
theorem estimate {x : Family} (hx : Minimum x) (m Z extra : Pair) (S share target : Triple)
    (hZ : 0 ≤ ∑ i, ∑ j, Z i j) (he : off extra ≤ 0)
    (hs : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k)
    (hzero : ∀ i j, S i i j = 0 ∧ S i j i = 0)
    (hpair : ∀ i j, i ≠ j →
      (∑ k, if i ≠ k ∧ j ≠ k then share i j k else 0) + S i j j + S j i i + 2 * Z i j
        ≤ charge x m i j + extra i j)
    (htriple : ∀ i j k, Distinct3 i j k → target i j k ≤
      share i j k + share i k j + share j k i -
        2 * (corrected x m S i j k + corrected x m S j i k + corrected x m S k i j)) :
    dsum3 target / 6 - (∑ i, Z i i) ≤ energy x := by
  let R := corrected x m S
  have hR : ∀ i, 0 ≤ ∑ j, ∑ k, R i j k := by
    intro i
    unfold R
    rw [sum_corrected hx]
    exact hs i
  have zr (i j : I) : R i i j = 0 ∧ R i j i = 0 := by
    simp [R,corrected,force,(hzero i j).1,(hzero i j).2]
  let H : Pair := fun i j =>
    (∑ k, if i ≠ k ∧ j ≠ k then share i j k else 0) + R i j j + R j i i
  have h := typed_sum R share target H hR (by
    intro i j _
    unfold H
    rw [(zr i j).1,(zr i j).2,(zr j i).1,(zr j i).2]
    ring) htriple
  have hh (i j : I) (ne : i ≠ j) :
      H i j ≤ cost x i j + extra i j - 2*Z i j := by
    have q := hpair i j ne
    unfold charge at q
    unfold H R corrected
    rw [force_diag hx.1 m i j ne,force_diag hx.1 m j i ne.symm,
      real_inner_comm (x i) (x j),show cost x j i = cost x i j by unfold cost;rw [norm_sub_rev]]
    linarith
  have e : off H ≤ off (cost x) + off extra - 2*off Z := by
    unfold off
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases ne : i = j
    · simp [ne]
    · simp only [if_pos ne]
      exact hh i j ne
  have z : off Z + (∑ i, Z i i) = ∑ i, ∑ j, Z i j := by
    unfold off
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter]
    have eq : univ.filter (fun j : I => i ≠ j) = univ.erase i := by ext; simp [ne_comm]
    rw [eq,sum_erase_add _ _ (mem_univ i)]
  change dsum3 target ≤ 3 * off H + 6 * ∑ i, R i i i at h
  have zero : ∑ i, R i i i = 0 := sum_eq_zero fun i _ => (zr i i).1
  rw [zero] at h
  rw [off_cost] at e
  linarith

end N16.Triples
