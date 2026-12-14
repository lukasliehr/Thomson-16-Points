module
public import N16.Graph.Finite
public import N16.Typed.Patch
public import Certificates.LinkTable.FourCommon
public import Certificates.LinkTable.Chain

/-! # The two auxiliary energy exclusions for common neighbours -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP.Wsos Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

namespace Chain

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 7 cert X) :=
  tyAll2_append (tysOk_holds layoutInj_6 tg0 tys_ok0)
    (tyAll2_append (tysOk_holds layoutInj_6 tg1 tys_ok1) (tysOk_holds layoutInj_6 tg2 tys_ok2))

theorem holds : CertHolds2 params 7 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall

theorem excluded {x : Family} (hx : Minimum x) : ¬ Realizes x ⟨6,22782,0⟩ :=
  Typed.patch_exclusion holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok) target_ok
    (by decide +kernel) hx

end Chain
namespace FourCommon

theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 3 cert X) :=
  tysOk_holds Typed.layoutInj_8 tg0 tys_ok0

theorem holds : CertHolds2 params 3 cert xs :=
  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall

private def group (A B : Finset (Fin 16)) (i : Fin 16) : ℕ :=
  if i ∈ A then 0 else if i ∈ B then 1 else 2

private theorem lab {A B : Finset (Fin 16)} (a : A.card=2) (b : B.card=4) (h : Disjoint A B) :
    Labelling params.q cert (group A B) := by
  refine ⟨?_,?_⟩
  · intro i
    change group _ _ _ < 4
    unfold group; split_ifs <;> decide
  intro i hi
  change i < 4 at hi
  interval_cases i
  · have eq : univ.filter (fun k => group A B k = 0) = A := by
      ext k
      rw [mem_filter]
      unfold group
      split_ifs <;> simp_all
    rw [eq,a];rfl
  · have eq : univ.filter (fun k => group A B k = 1) = B := by
      ext k
      rw [mem_filter]
      by_cases e : k ∈ A
      · have : k ∉ B := disjoint_left.mp h e
        simp [group,e,this]
      · simp [group,e]
    rw [eq,b];rfl
  · have eq : univ.filter (fun k => group A B k = 2) = univ \ (A ∪ B) := by
      ext k
      rw [mem_filter]
      by_cases e : k ∈ A <;> by_cases f : k ∈ B <;> simp [group,e,f]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint h,a,b]
    simp only [card_univ,Fintype.card_fin];rfl
  · change (univ.filter (fun k => group A B k = 3)).card = 0
    rw [card_eq_zero]
    apply filter_false_of_mem
    intro k _
    unfold group
    split_ifs <;> decide

private theorem source {x : Family} (hx : Minimum x) {A B : Finset (Fin 16)}
    (a : A.card=2) (b : B.card=4) (h : Disjoint A B)
    (miss : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → contacts x i j = false)
    (hit : ∀ i ∈ A, ∀ j ∈ B, contacts x i j = true) :
    InSource2 params.q cert dom (group A B) x := by
  refine ⟨lab a b h,hx.1.1,hx.1.2,?_,?_⟩
  · intro i j ij le
    have low := inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
    have high := hx.capped i j ij
    have free : Typed.unrestricted.lo ≤ ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ ≤ Typed.unrestricted.hi := by
      norm_num [Typed.unrestricted,Ival.lo,Ival.hi]
      exact ⟨low,high⟩
    unfold group at le ⊢
    by_cases ia : i ∈ A
    · rw [if_pos ia]
      by_cases ja : j ∈ A
      · rw [if_pos ja]
        change Typed.absent.lo ≤ _ ∧ _ ≤ Typed.absent.hi
        norm_num [Typed.absent,Ival.lo,Ival.hi]
        refine ⟨low,le_of_not_ge (fun e => ?_)⟩
        exact Bool.false_ne_true ((miss i ia j ja ij).symm.trans (contacts_iff.mpr ⟨ij,e⟩))
      rw [if_neg ja]
      by_cases jb : j ∈ B
      · rw [if_pos jb]
        change Typed.contact.lo ≤ _ ∧ _ ≤ Typed.contact.hi
        norm_num [Typed.contact,Ival.lo,Ival.hi]
        exact ⟨(contacts_iff.mp (hit i ia j jb)).2,high⟩
      rw [if_neg jb]
      exact free
    · rw [if_neg ia] at le ⊢
      by_cases ja : j ∈ A
      · rw [if_pos ja] at le;split at le <;> omega
      rw [if_neg ja] at le ⊢
      by_cases ib : i ∈ B <;> by_cases jb : j ∈ B <;>
        simp only [ib,jb,if_true,if_false] at le ⊢ <;> first | exact free | omega
  · intro i j k _ _ _ g hg
    rw [show dom.cuts=[] from rfl] at hg
    simp [findCuts] at hg

theorem maximum {x : Family} (hx : Minimum x) {i j : Fin 16}
    (ij : i ≠ j) (ne : contacts x i j = false) :
    (adjacent (contacts x) i ∩ adjacent (contacts x) j).card ≤ 3 := by
  by_contra! h
  obtain ⟨B,hB,b⟩ := exists_subset_card_eq (n := 4) h
  let A : Finset (Fin 16) := {i,j}
  have a : A.card = 2 := by simp [A,ij]
  have hit : ∀ u ∈ A, ∀ k ∈ B, contacts x u k = true := by
    intro u hu k hk
    have e := hB hk
    simp only [adjacent,mem_inter,mem_filter,mem_univ,true_and] at e
    simp only [A,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> tauto
  have hd : Disjoint A B := disjoint_left.mpr fun k h₁ h₂ =>
    (contacts_iff.mp (hit _ h₁ _ h₂)).1 rfl
  have miss : ∀ u ∈ A, ∀ k ∈ A, u ≠ k → contacts x u k = false := by
    intro u hu k hk hne
    simp only [A,mem_insert,mem_singleton] at hu hk
    rcases hu with rfl|rfl <;> rcases hk with rfl|rfl
    · contradiction
    · exact ne
    · rw [show contacts x u k = contacts x k u by
        apply Bool.eq_iff_iff.mpr; rw [contacts_iff,contacts_iff,real_inner_comm,ne_comm]]
      exact ne
    · contradiction
  exact (Typed.excludes holds dom_ok blocks_ok signs_ok (boundOk3_imp holds bound_ok)
    target_ok (source hx a b hd miss hit)).not_ge hx.sublevel

end FourCommon
end N16.Graph.Fan
