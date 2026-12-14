module
public import N16.Candidate.Reference
public import N16.Analytic.Orbit

/-! # A minimizing point in the interior of the candidate cell -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Candidate
open Cover Finset Analytic LData Local

def domain : Set Family := {X | (∀ i, ‖X i‖ = 1) ∧ InBox near X}

theorem compact : IsCompact domain := by
  have box : IsCompact (Set.pi Set.univ (fun _ : Fin 16 => Metric.sphere (0 : Point) 1)) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  refine box.of_isClosed_subset ?_ ?_
  · have eq : domain =
        (⋂ i, {x : Family | ‖x i‖ = 1}) ∩
        ⋂ i : Fin 16, ⋂ j : Fin 16, ⋂ (_ : i < j),
          {x : Family | decode (low near i j) ≤ inner ℝ (x i) (x j)} ∩
          {x : Family | inner ℝ (x i) (x j) ≤ decode (high near i j)} := by
      ext x
      simp only [domain,InBox,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    rw [eq]
    exact IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        IsClosed.inter (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const))
  · intro x hx
    exact Set.mem_pi.mpr fun i _ => Metric.mem_sphere.mpr (by simpa using hx.1 i)

theorem valid {x : Family} (hx : x ∈ domain) : Valid x := by
  have ne (i j : Fin 16) (ij : i < j) : x i ≠ x j := by
    intro e
    have h := (hx.2 i j ij).2.trans_lt (below_one i j ij)
    rw [e, real_inner_self_eq_norm_sq, hx.1 j] at h
    norm_num at h
  refine ⟨hx.1,fun i j e => ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ne i j hij e).elim
  · exact hij
  · exact (ne j i hij e.symm).elim

theorem continuous : ContinuousOn energy domain := by
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
  intro x hx
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((valid hx).2.ne (mem_filter.mp hj).2.ne))

def CellMin (x : Family) : Prop := x ∈ domain ∧ ∀ y ∈ domain, energy x ≤ energy y

theorem attained : ∃ x, CellMin x := by
  obtain ⟨x,hx,hm⟩ := compact.exists_isMinOn
    ⟨Upper.competitor, Upper.separation.unit, incumbent⟩ continuous
  exact ⟨x,hx,isMinOn_iff.mp hm⟩

theorem CellMin.energy_le {x : Family} (hx : CellMin x) : energy x ≤ U :=
  (hx.2 Upper.competitor ⟨Upper.separation.unit,incumbent⟩).trans Upper.sublevel

theorem small_error {x : Family} (hx : x ∈ domain) (he : energy x ≤ U) :
    gramError τ x < 74 / 10^12 := by
  have b := Inner.sharp _ (valid hx) hx.2
  unfold L at b
  unfold U at he
  linarith

theorem CellMin.lower {x : Family} (hx : CellMin x) : L < energy x := by
  have b := Inner.sharp _ (valid hx.1) hx.1.2
  have hp : 0 ≤ gramError τ x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem CellMin.interior {x : Family} (hx : CellMin x) (i j : Fin 16) (ij : i < j) :
    decode (low near i j) + 1/20 ≤ inner ℝ (x i) (x j) ∧
    inner ℝ (x i) (x j) ≤ decode (high near i j) - 1/20 := by
  have hs : (inner ℝ (x i) (x j) - τ i j)^2 ≤ gramError τ x := by
    unfold gramError
    refine le_trans ?_ (single_le_sum (f := fun a : Fin 16 =>
      ∑ b : Fin 16 with a < b, (inner ℝ (x a) (x b) - τ a b)^2)
      (fun a _ => sum_nonneg fun b _ => sq_nonneg _) (mem_univ i))
    exact single_le_sum (f := fun b : Fin 16 => (inner ℝ (x i) (x b) - τ i b)^2)
      (fun b _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ j,ij⟩)
  have ht := hs.trans_lt (small_error hx.1 hx.energy_le)
  have hb : |inner ℝ (x i) (x j) - τ i j| ≤ 1/20 :=
    abs_le_of_sq_le_sq (ht.le.trans (by norm_num)) (by norm_num)
  obtain ⟨a,b⟩ := clearance i j ij
  rw [abs_le] at hb
  constructor <;> linarith

theorem CellMin.aligned {x : Family} (hx : CellMin x) :
    ∃ Z : Rows, CellMin (toE Z) ∧ NearP (rp dat) (toN Z) := by
  obtain ⟨A,hA,hN⟩ := aligned_near quadratic constants centers (ofE_sph (valid hx.1))
    (confined_of_error (small_error hx.1 hx.energy_le))
  let Z := alignC A (ofE x)
  have e : ∀ i, toE Z i = isometryOfMatrix A hA (x i) := aligned_image A hA x
  have he : energy (toE Z) = energy x :=
    congruent_energy ⟨isometryOfMatrix A hA,Equiv.refl _,e⟩
  refine ⟨Z,⟨⟨?_,?_⟩,fun y hy => he.le.trans (hx.2 y hy)⟩,hN⟩
  · intro i
    rw [e,LinearIsometryEquiv.norm_map,hx.1.1 i]
  · intro i j ij
    rw [e,e,LinearIsometryEquiv.inner_map_map]
    exact hx.1.2 i j ij

end N16.Candidate
