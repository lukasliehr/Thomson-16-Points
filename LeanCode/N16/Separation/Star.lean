module
public import N16.Graph.Star
public import N16.Zonal.Geometry
public import N11.ParallelResearch1.Circ.Fast
public import CAP.Wsos.Layout

/-!
# The partition at a marked vertex

Class zero is the vertex itself, class one its neighbours at threshold
3/10, and class two the rest. The last formal class has no points.
-/
set_option maxHeartbeats 1500000
@[expose] public section

namespace N16.Separation
open Graph Finset CAP.Wsos N11.Circ

noncomputable def starClass (x : Family) (v i : Fin 16) : ℕ :=
  if v = i then 0 else if i ∈ neighbors x v then 1 else 2

def starNear : Ival := ⟨3,0,10,717,0,1000⟩
def starFar : Ival := ⟨0,1,1,3,0,10⟩
def starAny : Ival := ⟨0,1,1,717,0,1000⟩

private theorem star_cards {x : Family} {v : Fin 16} {C : Cert}
    (h0 : C.n 0 = 1) (h1 : C.n 1 = degree x v) (h2 : C.n 2 = 15 - degree x v)
    (h3 : C.n 3 = 0) : Labelling 4 C (starClass x v) := by
  have eq0 : univ.filter (fun i => starClass x v i = 0) = {v} := by
    ext i
    rw [mem_filter]
    by_cases h : v = i
    · simp [starClass,h]
    · simp [starClass,h,Ne.symm h]
      split <;> decide
  have eq1 : univ.filter (fun i => starClass x v i = 1) = neighbors x v := by
    ext i
    rw [mem_filter]
    by_cases h : v = i
    · subst i
      simp [starClass,neighbors]
    · simp [starClass,h]
  have eq2 : univ.filter (fun i => starClass x v i = 2) =
      (univ.erase v) \ neighbors x v := by
    ext i
    rw [mem_filter]
    by_cases h : v = i
    · subst i
      simp [starClass]
    · simp [starClass,h,Ne.symm h]
  have sub : neighbors x v ⊆ univ.erase v := by
    intro i hi
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.1.symm,mem_univ _⟩
  have lt (i) : starClass x v i < 3 := by unfold starClass; split_ifs <;> decide
  refine ⟨fun i => (lt i).trans (by decide), ?_⟩
  intro a ha
  interval_cases a
  · rw [eq0,card_singleton,h0]
  · rw [eq1,h1]; rfl
  · rw [eq2,card_sdiff_of_subset sub,h2,card_erase_of_mem (mem_univ _)]
    simp [degree]
  · rw [h3,card_eq_zero]
    exact filter_false_of_mem fun i _ => (lt i).ne

private theorem star_any {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 717/1000) :
    starAny.lo ≤ t ∧ t ≤ starAny.hi := by
  norm_num [starAny,Ival.lo,Ival.hi]
  exact ⟨hl,hh⟩

theorem star_source {x : Family} (hx : Minimum x) (v : Fin 16)
    {q : ℕ} {C : Cert} {D : Dom} (hq : q = 4)
    (h0 : C.n 0 = 1) (h1 : C.n 1 = degree x v) (h2 : C.n 2 = 15 - degree x v)
    (h3 : C.n 3 = 0) (hn : D.iv 0 1 = starNear) (hf : D.iv 0 2 = starFar)
    (haa : D.iv 1 1 = starAny) (hab : D.iv 1 2 = starAny)
    (hbb : D.iv 2 2 = starAny) (hc : D.cuts = []) :
    InSource2 q C D (starClass x v) x := by
  subst q
  refine ⟨star_cards h0 h1 h2 h3,hx.1.1,hx.1.2,?_,?_⟩
  · intro i j ij le
    have low := inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
    have high := (hx.cap i j ij).le
    by_cases vi : v = i
    · subst i
      by_cases hj : j ∈ neighbors x v
      · simp [starClass, ij, hj, hn]
        norm_num [starNear,Ival.lo,Ival.hi]
        exact ⟨(mem_filter.mp hj).2.2,high⟩
      · simp [starClass, ij, hj, hf]
        norm_num [starFar,Ival.lo,Ival.hi]
        exact ⟨low, le_of_not_ge (fun hh => hj (mem_filter.mpr ⟨mem_univ _,ij,hh⟩))⟩
    · by_cases vj : v = j
      · simp only [starClass, if_neg vi, if_pos vj] at le
        split at le <;> omega
      · by_cases hi : i ∈ neighbors x v <;> by_cases hj : j ∈ neighbors x v <;>
          simp only [starClass, if_neg vi, if_neg vj, hi, hj, if_true, if_false, haa, hab, hbb] at le ⊢
        · exact star_any low high
        · exact star_any low high
        · omega
        · exact star_any low high
  · intro i j k _ _ _ g hg
    simp [hc,findCuts] at hg

end N16.Separation
