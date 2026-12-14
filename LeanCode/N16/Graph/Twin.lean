module
public import N16.Graph.Sparse
public import Mathlib.Tactic.IntervalCases

/-! # The obstruction to equal degree-four neighborhoods -/

@[expose] public section
namespace N16.Graph.Sparse
open N11.Circ Finset

variable {X : Family} {x y : Fin 16}

theorem mem_nbr (X : Family) (x y : Fin 16) :
    y ∈ neighbors X x ↔ x ≠ y ∧ 3/10 ≤ inner ℝ (X x) (X y) := by
  simp [neighbors]

theorem nbr_flip (X : Family) (x y : Fin 16) :
    y ∈ neighbors X x ↔ x ∈ neighbors X y := by
  rw [mem_nbr,mem_nbr,real_inner_comm,ne_comm]

theorem not_nbr_self (X : Family) (x : Fin 16) : x ∉ neighbors X x := by
  simp [mem_nbr]

theorem iso_flip (X : Family) (x y : Fin 16) :
    y ∈ isolated X x ↔ x ∈ isolated X y := by
  rw [isolated,isolated,mem_filter,mem_filter,nbr_flip]
  simp only [common,inter_comm]

/-- Three independent neighbors common to two nonadjacent points give
the forbidden K₂,₃, whose triangular adjacency code is 504. -/
theorem twin_forces {p : ℕ → Fin 16} (h : Fits X p thinStar) (z : Fin 16)
    (hne : p 0 ≠ z) (hz : neighbors X z = neighbors X (p 0)) :
    Realizes X ⟨5,504,0⟩ := by
  let q : ℕ → Fin 16 := fun i => if i < 3 then p (i+1) else if i = 3 then p 0 else z
  have old (i : ℕ) (hi : i < 3) : q i ∈ neighbors X (p 0) := by
    have e : adjG thinStar.edges 0 (i+1) = true := by
      interval_cases i <;> decide
    rw [show q i = p (i+1) from if_pos hi,mem_nbr]
    have hi' : i+1 < thinStar.n := by change i+1 < 5;omega
    exact ⟨fun h' => (Nat.zero_ne_add_one i) (h.inj _ _ (by decide) hi' h'),
      (h.adj 0 (i+1) (by decide) hi' (Nat.zero_ne_add_one _)).mp e⟩
  have pair (i j : ℕ) (ij : i < j) (hj : j < 5) : q i ≠ q j ∧
      (adjG 504 i j = true ↔ 3/10 ≤ inner ℝ (X (q i)) (X (q j))) := by
    by_cases small : j < 3
    · have eq : adjG 504 i j = adjG thinStar.edges (i+1) (j+1) := by
        have hi : i < 3 := ij.trans small
        interval_cases i <;> interval_cases j <;> first | omega | rfl
      have hi' : i+1 < thinStar.n := by change i+1 < 5;omega
      have hj' : j+1 < thinStar.n := by change j+1 < 5;omega
      rw [show q i = p (i+1) from if_pos (ij.trans small),
          show q j = p (j+1) from if_pos small, eq]
      exact ⟨fun h' => (show i+1 ≠ j+1 by omega) (h.inj _ _ hi' hj' h'),
        h.adj _ _ hi' hj' (by omega)⟩
    by_cases hi : i < 3
    · have e : adjG 504 i j = true := by
        interval_cases i <;> interval_cases j <;> first | omega | decide
      have mem : q i ∈ neighbors X (q j) := by
        rw [show q j = if j = 3 then p 0 else z from if_neg small]
        split
        · exact old i hi
        · rw [hz]; exact old i hi
      obtain ⟨ne,he⟩ := (mem_nbr _ _ _).mp ((nbr_flip _ _ _).mp mem)
      exact ⟨ne, iff_of_true e he⟩
    have i3 : i = 3 := by omega
    have j4 : j = 4 := by omega
    subst i; subst j
    have notadj : ¬3/10 ≤ inner ℝ (X (p 0)) (X z) := by
      intro hx
      have mem := (mem_nbr X (p 0) z).mpr ⟨hne,hx⟩
      rw [← hz] at mem
      exact not_nbr_self X z mem
    exact ⟨hne, iff_of_false (by decide) notadj⟩
  refine ⟨q,?_,?_,?_⟩
  · intro i j hi hj e
    rcases lt_trichotomy i j with l | l | l
    · exact ((pair _ _ l hj).1 e).elim
    · exact l
    · exact ((pair _ _ l hi).1 e.symm).elim
  · intro i j hi hj e
    rcases lt_or_gt_of_ne e with lt | gt
    · exact (pair _ _ lt hj).2
    · rw [adjG_symm _ e, real_inner_comm]
      exact (pair _ _ gt hi).2
  · intro i hi hc
    change i < 5 at hi
    interval_cases i <;> contradiction

noncomputable def heavy (X : Family) := univ.filter fun v => 2 ≤ cost X v

theorem mem_active : x ∈ active X ↔ 1 ≤ cost X x := by
  simp [active]; omega

theorem mem_heavy : x ∈ heavy X ↔ 2 ≤ cost X x := by
  simp [heavy]

theorem budget_card (X : Family) :
    (active X).card + (heavy X).card ≤ ∑ v, cost X v := by
  have h (v : Fin 16) : (if 0 < cost X v then 1 else 0) +
      (if 2 ≤ cost X v then 1 else 0) ≤ cost X v := by
    split_ifs <;> omega
  have hsum := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at hsum
  simpa [active,heavy] using hsum

theorem degree_even (X : Family) : ∃ t, ∑ v, degree X v = t+t := by
  let f (i j : Fin 16) : ℕ := if i < j ∧ j ∈ neighbors X i then 1 else 0
  have q (i j : Fin 16) : (if j ∈ neighbors X i then (1:ℕ) else 0) = f i j + f j i := by
    rcases lt_trichotomy i j with l | l | l
    · simp [f,l,not_lt.mpr l.le]
    · subst j
      simp [f,not_nbr_self]
    · simp [f,l,not_lt.mpr l.le,nbr_flip X i j]
  have e (i : Fin 16) : degree X i = ∑ j : Fin 16, (if j ∈ neighbors X i then (1:ℕ) else 0) := by
    rw [← sum_filter]
    simp [degree]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp only [e,q,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

structure SparseCase (X : Family) : Prop where
  shape : ∀ i, Local X i
  lowStar : ∀ i, degree X i = 4 → ∃ p, p 0 = i ∧ Fits X p thinStar
  size : ∀ i, 4 ≤ degree X i ∧ degree X i ≤ 6
  counts : Aggregate (contacts X)
  noTwins : ¬ Realizes X ⟨5,504,0⟩

namespace SparseCase
variable (h : SparseCase X)

include h

theorem limit : (active X).card + (heavy X).card + (∑ v, six X v) ≤ 8 :=
  (Nat.add_le_add_right (budget_card X) _).trans (budget h.shape h.counts)

theorem low_active (hx : degree X x = 4) : neighbors X x ⊆ active X := by
  intro i hi
  have hl := ((h.shape x).low hx).2 i hi
  rw [common,inter_comm] at hl
  exact mem_active.mpr ((h.shape i).paid x ((nbr_flip _ _ _).mp hi) hl)

theorem expensive (hx : degree X x ≠ 4) {i : Fin 16} (hi : x ∈ isolated X i) :
    x ∈ heavy X :=
  mem_heavy.mpr (((h.shape x).high hx).2
    (Finset.card_pos.mpr ⟨i,(iso_flip X i x).mp hi⟩))

theorem split_active (hx : degree X x = 4) (hy : degree X y = 4)
    (hyx : y ∈ isolated X x) :
    neighbors X x ∪ neighbors X y = active X ∧ (active X).card = 8 ∧
    Disjoint (neighbors X x) (neighbors X y) := by
  have hd : Disjoint (neighbors X x) (neighbors X y) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp hyx).2)
  have he : (neighbors X x ∪ neighbors X y).card = 8 := by
    rw [card_union_of_disjoint hd]
    exact congrArg₂ Nat.add hx hy
  have hs := union_subset (h.low_active hx) (h.low_active hy)
  have hv := h.limit
  have eq := eq_of_subset_of_card_le hs (by omega)
  exact ⟨eq,eq ▸ he,hd⟩

theorem no_low_pair (hx : degree X x = 4) (hyx : y ∈ isolated X x) :
    degree X y ≠ 4 := by
  intro hy
  obtain ⟨eq,h8,dis⟩ := h.split_active hx hy hyx
  have hcard := ((h.shape x).low hx).1
  obtain ⟨z,hz,hzy⟩ : ∃ z ∈ isolated X x, z ≠ y := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (isolated X x).card by omega)
    by_cases e : a = y
    · exact ⟨b,hb,by exact e ▸ ne.symm⟩
    · exact ⟨a,ha,e⟩
  have hz4 : degree X z = 4 := by
    by_contra hn
    have := Finset.card_pos.mpr ⟨z,h.expensive hn hz⟩
    have := h.limit
    omega
  obtain ⟨eq',_,_⟩ := h.split_active hx hz4 hz
  have twin : neighbors X y = neighbors X z := by
    refine eq_of_subset_of_card_le ?_ (hz4.trans hy.symm).le
    intro w hw
    have hmem := h.low_active hy hw
    rw [← eq'] at hmem
    exact (mem_union.mp hmem).resolve_left (fun hw' => disjoint_left.mp dis hw' hw)
  obtain ⟨p,hp,hs⟩ := h.lowStar y hy
  apply h.noTwins
  exact twin_forces hs z (by rw [hp];exact hzy.symm) (by rw [hp];exact twin.symm)

theorem expensive_neighbors (hx : degree X x = 4) : isolated X x ⊆ heavy X :=
  fun _ hy => h.expensive (h.no_low_pair hx hy) hy

theorem unique_low (hx : degree X x = 4) (hy : degree X y = 4) : x = y := by
  by_contra ne
  have hd : Disjoint (isolated X x) (isolated X y) := by
    apply disjoint_left.mpr
    intro w hw hw'
    have hb := ((h.shape w).high (h.no_low_pair hx hw)).1
    have hl := one_lt_card.mpr ⟨x,(iso_flip X x w).mp hw,
      y,(iso_flip X y w).mp hw',ne⟩
    exact hl.not_ge hb
  have hc := card_le_card (union_subset (h.expensive_neighbors hx) (h.expensive_neighbors hy))
  rw [card_union_of_disjoint hd, ((h.shape x).low hx).1, ((h.shape y).low hy).1] at hc
  have hx1 : cost X x = 1 := by simp [cost,weight,hx]
  have notHeavy : x ∉ heavy X := by rw [mem_heavy,hx1];omega
  have more : insert x (heavy X) ⊆ active X := by
    refine insert_subset (mem_active.mpr hx1.ge) ?_
    exact fun i hi => mem_active.mpr (le_trans (by decide : 1 ≤ 2) (mem_heavy.mp hi))
  have hs := card_le_card more
  rw [card_insert_of_notMem notHeavy] at hs
  have := h.limit
  omega

theorem no_low (x : Fin 16) : degree X x ≠ 4 := by
  intro hx
  have hx1 : cost X x = 1 := by simp [cost,weight,hx]
  have bound := card_le_card (insert_subset (mem_active.mpr hx1.ge) (h.low_active hx))
  rw [card_insert_of_notMem (not_nbr_self X x)] at bound
  have expensive := card_le_card (h.expensive_neighbors hx)
  rw [((h.shape x).low hx).1] at expensive
  have hl := h.limit
  have other (y : Fin 16) (ne : y ≠ x) : degree X y = 5 := by
    have notFour : degree X y ≠ 4 := fun q => ne (h.unique_low q hx)
    have notSix : degree X y ≠ 6 := by
      intro q
      have hy : six X y ≤ ∑ v, six X v :=
        single_le_sum (f := six X) (fun _ _ => Nat.zero_le _) (mem_univ y)
      have e : six X y = 2 := by simp [six,q]
      unfold degree at hx
      omega
    have := h.size y
    omega
  obtain ⟨t,even⟩ := degree_even X
  rw [← add_sum_erase univ _ (mem_univ x), hx,
    sum_congr rfl (fun y hy => other y (ne_of_mem_erase hy))] at even
  simp at even
  omega

end SparseCase
end N16.Graph.Sparse
