module
public import N16.Graph.Propagate.Cost

/-! # Edge capacity with and without the internal hidden-edge bound -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos Finset
set_option maxHeartbeats 1500000

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record}
    (a : Inputs x p P r rec)

private theorem separate (x : Family) (p : ℕ → Fin 16) (n : ℕ) (u : Fin 16) :
    degree x u = (neighbors x u ∩ seen p n).card + (neighbors x u ∩ hidden p n).card := by
  have eq : neighbors x u ∩ hidden p n = neighbors x u \ seen p n := by ext; simp [hidden]
  rw [eq,card_inter_add_card_sdiff]; rfl

private theorem exchange (x : Family) (s t : Finset (Fin 16)) :
    ∑ y ∈ s, (neighbors x y ∩ t).card = ∑ z ∈ t, (neighbors x z ∩ s).card := by
  have h (y : Fin 16) (u : Finset (Fin 16)) :
      (neighbors x y ∩ u).card = ∑ z ∈ u, if contacts x y z then 1 else 0 := by
    rw [←sum_filter]
    have eq : u.filter (fun z => contacts x y z = true) = neighbors x y ∩ u := by
      ext z; simp [neighbors,contacts_iff,and_comm]
    simp [eq]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [(Sectors.simple_contacts x).sym y z]

include a

theorem Inputs.degree_total : degreeSum (contacts x) =
    (∑ i ∈ range P.n, degree x (p i)) + ∑ y ∈ hidden p P.n, degree x y := by
  simp only [degreeSum,deg_eq]
  exact a.total _

theorem Inputs.visible_bounds :
    sumN (dnow rec) P.n ≤ ∑ i ∈ range P.n, degree x (p i) ∧
    (∑ i ∈ range P.n, degree x (p i)) ≤ sumN (hi r P rec) P.n := by
  rw [sumN_eq,sumN_eq]
  exact ⟨sum_le_sum fun i hi => (a.partial (mem_range.mp hi)).le,
    sum_le_sum fun i hi => (a.bounds (mem_range.mp hi)).2⟩

theorem Inputs.cap_one : degreeSum (contacts x) ≤ sumN (hi r P rec) P.n + 6*remaining P := by
  have hh : (∑ y ∈ hidden p P.n, degree x y) ≤ ∑ _y ∈ hidden p P.n, (6:ℕ) :=
    sum_le_sum fun y _ => (a.minimal.degrees y).2
  rw [sum_const,smul_eq_mul,a.hidden_card,mul_comm] at hh
  rw [a.degree_total]
  exact Nat.add_le_add a.visible_bounds.2 hh

theorem Inputs.cap_two :
    degreeSum (contacts x) + sumN (dnow rec) P.n ≤
      2 * sumN (hi r P rec) P.n + remaining P * (remaining P).pred := by
  have hv : sumN (dnow rec) P.n +
      ∑ y ∈ hidden p P.n, (neighbors x y ∩ seen p P.n).card =
      ∑ i ∈ range P.n, degree x (p i) := by
    rw [exchange,seen,sum_image a.seen_inj,sumN_eq,← sum_add_distrib]
    exact sum_congr rfl fun i hi => a.now_plus (mem_range.mp hi)
  have he : ∑ y ∈ hidden p P.n, degree x y =
      (∑ y ∈ hidden p P.n, (neighbors x y ∩ seen p P.n).card) +
        ∑ y ∈ hidden p P.n, (neighbors x y ∩ hidden p P.n).card := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun _ _ => separate _ _ _ _
  have hh : (∑ y ∈ hidden p P.n, (neighbors x y ∩ hidden p P.n).card) ≤
      ∑ _y ∈ hidden p P.n, (remaining P).pred := by
    refine sum_le_sum fun y hy => ?_
    have sub : neighbors x y ∩ hidden p P.n ⊆ (hidden p P.n).erase y := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_inter.mp hz).1).2.1.symm,(mem_inter.mp hz).2⟩
    have := card_le_card sub
    rw [card_erase_of_mem hy,a.hidden_card] at this
    rwa [Nat.pred_eq_sub_one]
  rw [sum_const,smul_eq_mul,a.hidden_card] at hh
  have := a.visible_bounds.2
  rw [a.degree_total,he]
  omega

theorem Inputs.four_cap :
    sumN (fun i => cond (Nat.beq (hi r P rec i) 4) 1 0) P.n ≤ degreeFour (contacts x) := by
  rw [degreeFour,card_filter,a.total,sumN_eq]
  refine le_trans (sum_le_sum fun i hi => ?_) (Nat.le_add_right _ _)
  rw [deg_eq]
  cases h : Nat.beq (Fan.hi r P rec i) 4
  · exact Nat.zero_le _
  · have hl := (a.minimal.degrees (p i)).1
    have hh := (a.bounds (mem_range.mp hi)).2.trans_eq (Nat.eq_of_beq_eq_true h)
    rw [if_pos (le_antisymm hh hl)]
    exact le_rfl

theorem Inputs.budget_ok : budgetOk r P rec = true := by
  simp only [budgetOk,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.mul_eq]
  have h := a.minimal.counts a.minimal.noFour
  have h4 : degreeFour (contacts x) ≤ 9 := by rcases h.2.2 with he | he <;> omega
  have hm := a.visible_bounds.1.trans
    ((Nat.le_add_right _ _).trans_eq a.degree_total.symm)
  exact ⟨⟨⟨hm.trans h.2.1,h.1.trans a.cap_one⟩,
    (Nat.add_le_add_right h.1 _).trans a.cap_two⟩,a.four_cap.trans h4⟩

end N16.Graph.Fan
