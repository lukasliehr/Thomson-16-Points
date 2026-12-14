module
public import N16.Crossing.Types
public import Mathlib.Data.Fintype.Sum

/-! # Putting the diagonals at the first two pairs of labels -/
@[expose] public section
namespace N16.Crossing
open N16.Triples Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

structure Marked (x : Family) : Prop where
  rel : ∀ i j : I, marked i = true → marked j = true → i ≠ j → Related (x i) (x j)
  sides : Condition (x 0) (x 1) (x 2) (x 3)

theorem minimum_permutation {x : Family} (hx : Minimum x) (σ : Equiv.Perm I) :
    Minimum (x ∘ σ) := by
  have he : off (cost (x ∘ σ)) = off (cost x) := by
    let f (i j : I) := if i ≠ j then cost x i j else 0
    change _ = ∑ i, ∑ j, f i j
    rw [← Equiv.sum_comp σ (fun i => ∑ j, f i j)]
    unfold off
    refine sum_congr rfl fun i _ => ?_
    rw [←Equiv.sum_comp σ (f (σ i))]
    simp only [f,Ne,σ.injective.eq_iff,cost,Function.comp_apply]
  rw [off_cost,off_cost] at he
  refine ⟨⟨fun i => hx.1.1 _,hx.1.2.comp σ.injective⟩,fun y hy => ?_⟩
  linarith [hx.2 y hy]

private theorem extend (v : Fin 4 → I) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm I, ∀ (i : I) (h : i.val < 4), σ i = v ⟨i.val,h⟩ := by
  let f : I → I := fun i => if h : i.val < 4 then v ⟨i.val,h⟩ else i
  let s := univ.filter (fun i : I => i.val < 4)
  have ih : Set.InjOn f s := by
    intro i hi j hj h
    have ii : i.val < 4 := (mem_filter.mp hi).2
    have jj : j.val < 4 := (mem_filter.mp hj).2
    simp only [f,dif_pos ii,dif_pos jj] at h
    exact Fin.ext (congrArg (fun z : Fin 4 => z.val) (hv h))
  obtain ⟨e,he⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset I))
    (by simp) (subset_univ (s.image f)) ih
  let σ : Equiv.Perm I :=
    { toFun := fun i => (e i).val
      invFun := fun i => e.symm ⟨i,mem_univ _⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  refine ⟨σ,fun i hi => ?_⟩
  change (e i).val = _
  rw [he i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  exact dif_pos hi

theorem mark {x : Family} (hx : Minimum x) (h : Graph.Realizes x Graph.clique4) :
    ∃ y : Family, Minimum y ∧ Marked y := by
  obtain ⟨p,hp⟩ := h
  let v : Fin 4 → I := fun i => p i.val
  have vi : Function.Injective v := fun i j he => Fin.ext (hp.inj _ _ i.isLt j.isLt he)
  have hc : ∀ i j : Fin 4, i ≠ j → N11.Circ.adjG Graph.clique4.edges i.val j.val = true :=
    by decide +kernel
  have hr (i j : Fin 4) (ne : i ≠ j) : Related (x (v i)) (x (v j)) :=
    ⟨(hp.adj _ _ i.isLt j.isLt (fun h => ne (Fin.ext h))).mp (hc i j ne),
     (hx.cap _ _ (vi.ne ne)).le⟩
  obtain ⟨τ,ht⟩ := four (x ∘ v) (fun _ => hx.1.1 _) hr
  obtain ⟨σ,hs⟩ := extend (v ∘ τ) (vi.comp τ.injective)
  refine ⟨x ∘ σ,minimum_permutation hx σ,?_,?_⟩
  · intro i j hi hj ne
    have ii : i.val < 4 := of_decide_eq_true hi
    have jj : j.val < 4 := of_decide_eq_true hj
    rw [Function.comp_apply,Function.comp_apply,hs i ii,hs j jj]
    exact hr _ _ (τ.injective.ne fun h => ne (Fin.ext (congrArg (fun z : Fin 4 => z.val) h)))
  · simp only [Function.comp_apply]
    rw [hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),hs 3 (by decide)]
    exact ht

end N16.Crossing
