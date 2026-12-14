module
public import N16.Graph.Propagate.Bounds

/-! # Exact costs for full rows and the secondary priority test -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos Finset
set_option maxHeartbeats 1500000

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record} {w s t : ℕ}
    (a : Inputs x p P r rec)
include a

theorem Inputs.and_eq (hs : s < 2 ^ P.n) (ht : t < 2 ^ P.n) :
    selected p (s &&& t) = selected p s ∩ selected p t := by
  ext y
  rw [a.selected_iff (Nat.lt_of_le_of_lt (Nat.and_le_left) hs),mem_inter,
      a.selected_iff hs,a.selected_iff ht]
  simp only [tbit_eq_testBit,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,⟨h₁,h₂⟩,rfl⟩
    exact ⟨⟨j,hj,h₁,rfl⟩,j,hj,h₂,rfl⟩
  · rintro ⟨⟨i,hi,ha,rfl⟩,j,hj,hb,eq⟩
    have := a.fits.inj j i hj hi eq
    subst j
    exact ⟨i,hi,⟨ha,hb⟩,rfl⟩

theorem Inputs.weight (hw : w < P.n) (hf : fullRow r P rec w = true)
    (F : Fin 16 → ℕ) :
    (∑ z ∈ neighbors x (p w), F z) =
      ∑ i ∈ range (dnow rec w), F (p (indexAt (slot 16 rec.rows w) i)) := by
  rw [←a.all_seen hw (a.full_eq hw hf),selected,sum_image (a.selected_inj (a.pad _ hw))]
  rfl

theorem Inputs.cost_eq (hw : w < P.n) (hf : fullRow r P rec w = true) :
    fullCost rec w = LinkTable.cost x (p w) := by
  have eq : weightSum rec w (fun j => count (Nat.land (slot 16 rec.rows w) (slot 16 rec.rows j))) =
      incident (contacts x) (p w) := by
    rw [Sectors.incident_pages,adjacent_eq,a.weight hw hf]
    unfold weightSum
    simp only [sumN_eq]
    refine sum_congr rfl fun i hi => ?_
    let j := indexAt (slot 16 rec.rows w) i
    have hj : j < P.n := a.index_lt (a.pad _ hw) (mem_range.mp hi)
    change count (slot 16 rec.rows w &&& slot 16 rec.rows j) = Sectors.pages _ _ (p j)
    have hlt : slot 16 rec.rows w &&& slot 16 rec.rows j < 2^P.n :=
      lt_of_le_of_lt Nat.and_le_left (a.pad _ hw)
    rw [←a.selected_card hlt,a.and_eq (a.pad _ hw) (a.pad _ hj),a.visible hj,
      Sectors.pages,adjacent_eq,adjacent_eq]
    have ha := a.all_seen hw (a.full_eq hw hf)
    have hh := ha
    rw [a.visible hw] at hh
    rw [ha,inter_left_comm,hh,inter_comm]
  change 3*dnow rec w - _ / 2 = 3*degree x (p w) - incident (contacts x) (p w) / 2
  rw [a.full_eq hw hf,eq]

theorem Inputs.cost_bounds (hw : w < P.n) :
    costLo r P rec w ≤ LinkTable.cost x (p w) ∧ LinkTable.cost x (p w) ≤ costHi r P rec w := by
  unfold costLo costHi
  cases h : fullRow r P rec w
  · exact ⟨(a.query hw).lo,(a.query hw).hi⟩
  · rw [cond_true,cond_true,a.cost_eq hw h]
    exact ⟨le_rfl,le_rfl⟩

theorem Inputs.secondary_bounds (hw : w < P.n) (hf : fullRow r P rec w = true) :
    weightSum rec w (lo r P rec) ≤ secondary x (p w) ∧
    secondary x (p w) ≤ weightSum rec w (hi r P rec) := by
  rw [secondary,a.weight hw hf]
  simp only [weightSum,sumN_eq]
  constructor
  · exact sum_le_sum fun i hi => (a.bounds
      (a.index_lt (a.pad _ hw) (mem_range.mp hi))).1
  · exact sum_le_sum fun i hi => (a.bounds
      (a.index_lt (a.pad _ hw) (mem_range.mp hi))).2

theorem Inputs.secondary_ok (best : Best x (LinkTable.root r) (p 0)) :
    tieOk r P rec = true := by
  unfold tieOk
  rw [Bool.or_eq_true]
  cases h : fullRow r P rec 0
  · exact Or.inl rfl
  right
  refine (allN_iff _ _).mpr fun i hi => ?_
  by_cases q : (fullRow r P rec i && LinkTable.tied (qrow r P rec.rows i)) = true
  · rw [q,Bool.not_true,Bool.false_or,Nat.ble_eq]
    rw [Bool.and_eq_true] at q
    obtain ⟨g,eg,hg⟩ := (LinkTable.tied_iff a.rank (reached_link a.minimal _)
      a.avoid (a.partial hi) (a.full_eq hi q.1).symm).mp q.2
    have he := best g hg
    rw [eg] at he
    exact (a.secondary_bounds hi q.1).1.trans (he.trans (a.secondary_bounds (by omega) h).2)
  · rw [Bool.eq_false_iff.mpr q];rfl

end N16.Graph.Fan
