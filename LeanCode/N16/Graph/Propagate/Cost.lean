module
public import N16.Graph.Propagate.Weight

/-! # The sum of 3 times degree minus incident triangles

Each vertex outside the patch has cost at least eight, or at least ten
once all roots of degree four have been excluded. The two possible
global excesses give precisely the totals 165 and 168.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos Finset
set_option maxHeartbeats 1500000

private noncomputable def localTest (P : Patch) : Bool :=
  starOk P && Nat.ble 8 (LinkTable.linkCost P) && Nat.ble (LinkTable.linkCost P) 14 &&
    (Nat.ble 10 (LinkTable.linkCost P) ||
      (LinkTable.earlier 5).any (LinkTable.same P))

private theorem local_test : links.all localTest = true := by decide +kernel

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record}
    (a : Inputs x p P r rec)
include a

theorem Inputs.local_range (v : Fin 16) :
    2*floorDegree r ≤ LinkTable.cost x v ∧ LinkTable.cost x v ≤ 14 ∧
    2*LinkTable.cost x v + incident (contacts x) v = 6*degree x v := by
  obtain ⟨Q,hQ,f,rfl,hf⟩ := reached_link a.minimal v
  have hh := List.all_eq_true.mp local_test Q hQ
  simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hh
  obtain ⟨⟨⟨hstar,lo⟩,hi⟩,hc⟩ := hh
  have eq : LinkTable.cost x (f 0) = LinkTable.linkCost Q := by
    unfold LinkTable.cost LinkTable.linkCost
    rw [incident_link hstar hf,←star_degree hstar hf,Nat.pred_succ]
  refine ⟨?_,by rwa [eq],?_⟩
  · rw [eq,floorDegree]
    cases he : Nat.beq r 5
    · exact lo
    · rw [cond_true]
      rcases hc with h|h
      · exact h
      · obtain ⟨q,hq,e⟩ := List.any_eq_true.mp h
        have := LinkTable.same_iff _ _ |>.mp e
        subst q
        rw [← Nat.eq_of_beq_eq_true he] at hq
        exact (a.avoid _ hq ⟨f,hf⟩).elim
  · have ee := Sectors.even_incident (Sectors.simple_contacts x) (f 0)
    have hpos := lo.trans_eq eq.symm
    unfold LinkTable.cost at hpos ⊢
    omega

theorem Inputs.global_cost :
    (∑ v, LinkTable.cost x v) = 165 ∨ (∑ v, LinkTable.cost x v) = 168 := by
  have e : (∑ v, (2*LinkTable.cost x v + incident (contacts x) v)) =
      ∑ v, 6*deg (contacts x) v := by
    refine sum_congr rfl fun v _ => ?_
    rw [deg_eq];exact (a.local_range v).2.2
  rw [sum_add_distrib,←mul_sum,←mul_sum] at e
  change 2 * (∑ v, LinkTable.cost x v) + orderedTriangles (contacts x) =
    6 * degreeSum (contacts x) at e
  rcases (a.minimal.counts a.minimal.noFour).2.2 with h|h <;> omega

theorem Inputs.total (f : Fin 16 → ℕ) :
    ∑ y, f y = (∑ i ∈ range P.n, f (p i)) + ∑ y ∈ hidden p P.n, f y := by
  rw [←sum_image a.seen_inj]
  exact (sum_add_sum_compl (seen p P.n) f).symm

theorem Inputs.cost_min : costMin r P rec ≤ ∑ v, LinkTable.cost x v := by
  have h : (∑ _y ∈ hidden p P.n, 2*floorDegree r) ≤ ∑ y ∈ hidden p P.n, LinkTable.cost x y :=
    sum_le_sum fun y _ => (a.local_range y).1
  rw [sum_const,smul_eq_mul,a.hidden_card] at h
  rw [a.total,costMin,sumN_eq]
  exact Nat.add_le_add (sum_le_sum fun i hi => (a.cost_bounds (mem_range.mp hi)).1) h

theorem Inputs.cost_max : (∑ v, LinkTable.cost x v) ≤ costMax r P rec := by
  have h : (∑ y ∈ hidden p P.n, LinkTable.cost x y) ≤ ∑ _y ∈ hidden p P.n, (14:ℕ) :=
    sum_le_sum fun y _ => (a.local_range y).2.1
  rw [sum_const,smul_eq_mul,a.hidden_card] at h
  rw [a.total,costMax,sumN_eq]
  exact Nat.add_le_add (sum_le_sum fun i hi => (a.cost_bounds (mem_range.mp hi)).2) h

theorem Inputs.viable_ok : viable r P rec = true := by
  simp only [viable,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq]
  have := a.cost_min
  have := a.cost_max
  rcases a.global_cost with h|h <;> omega

end N16.Graph.Fan
