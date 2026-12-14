module
public import N16.Zonal.Geometry
public import N16.Zonal.Link
public import N16.Graph.Route

/-! # From graph and box codes to actual pointwise restrictions -/

@[expose] public section
namespace N16.Zonal
open N16.Graph N16.Cover Finset CAP.Wsos
open scoped RealInnerProductSpace

/-- A designation at equality can select either incident closed interval. -/
def Marked (k : ℕ) (x : Points) : Prop :=
  ∀ i j : Index, i ≠ j →
    (edge k i j = true → 3/10 ≤ ⟪x i,x j⟫) ∧ (edge k i j = false → ⟪x i,x j⟫ ≤ 3/10)

def neighbours (k : ℕ) (i j : Index) := univ.filter (fun r : Index => both k i j r = true)

theorem common_eq (k : ℕ) (i j : Index) :
    common k i j = (neighbours k i j).card := by
  unfold common neighbours
  rw [sumN_eq, ← Fin.sum_univ_eq_sum_range (fun r => cond (both k i j r) 1 0) 16]
  calc
    _ = ∑ r : Index, if both k i j r = true then (1:ℕ) else 0 := by
      exact sum_congr rfl fun r _ => by cases h : both k i j r <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

theorem both_iff (k : ℕ) (i j r : Index) :
    r ∈ neighbours k i j ↔ r ≠ i ∧ r ≠ j ∧ edge k i r = true ∧ edge k j r = true := by
  have aux (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
    rw [Bool.eq_false_iff,Ne,Nat.beq_eq]
  simp [neighbours,both,aux,Fin.ext_iff,and_assoc]

theorem marked_bounds {k : ℕ} {x : Points} (hx : Minimum x)
    (gap : Gap x) (h : Marked k x) (i j : Index) (ne : i ≠ j)
    (id : ℕ) (small : id < 9) (eq : id = expected k i j) :
    lowDot id ≤ ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ ≤ highDot id := by
  have cap := hx.cap i j ne
  have none (h0 : common k i j = 0) :
      ⟪x i,x j⟫ < -(3/20) ∨ 1/2 < ⟪x i,x j⟫ := by
    refine gap i j ne fun r hri hrj => ?_
    have miss : r ∉ neighbours k i j := by
      rw [common_eq, card_eq_zero] at h0
      simp [h0]
    rw [both_iff] at miss
    cases e1 : edge k i r
    · exact .inl ((h i r hri.symm).2 e1)
    cases e2 : edge k j r
    · exact .inr ((h j r hrj.symm).2 e2)
    exact (miss ⟨hri,hrj,e1,e2⟩).elim
  unfold expected at eq
  cases flag : edge k i j
  · have le := (h i j ne).2 flag
    have e : id = 2 + common k i j := by simpa [flag] using eq
    by_cases hz : common k i j = 0
    · have h2 : id = 2 := by omega
      have b := N11.Circ.inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
      norm_num [h2,lowDot,highDot]
      rcases none hz with h'|h' <;> constructor <;> linarith
    have pos : 0 < (neighbours k i j).card := by rw [← common_eq];omega
    have a := common_bound hx i j _ pos (fun r hr => by
      obtain ⟨a,b,c,d⟩ := (both_iff k i j r).mp hr
      exact ⟨(h i r a.symm).1 c,(h j r b.symm).1 d⟩)
    have h₁ : id ≠ 0 ∧ id ≠ 1 ∧ id ≠ 2 ∧ id ≠ 9 ∧ id ≠ 10 := by omega
    rw [← common_eq] at a
    simpa [lowDot,highDot,h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2,
      show id-2=common k i j by omega] using (And.intro a le)
  · have ge := (h i j ne).1 flag
    by_cases hz : common k i j = 0
    · have h1 : id = 1 := by simpa [flag,hz] using eq
      norm_num [h1,lowDot,highDot]
      rcases none hz with h'|h' <;> constructor <;> linarith
    have h0 : id = 0 := by
      have hy : Nat.beq (common k i j) 0 = false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq]; exact hz
      simpa [flag,hy] using eq
    norm_num [h0,lowDot,highDot]
    exact ⟨ge,cap.le⟩

theorem Proved.excludes {k : ℕ} (p : Proved grid k) {x : Points}
    (hx : Minimum x) (gap : Gap x) (key : HasKey k x) : U₀ < energy x := by
  obtain ⟨b,hb,hc⟩ := p
  have mark : Marked k x := by
    intro i j ij
    refine ⟨(key i j ij).mp,fun hf => ?_⟩
    exact le_of_not_ge (fun ge => Bool.false_ne_true (hf.symm.trans ((key i j ij).mpr ge)))
  refine complete hc hx fun i j ij => ?_
  have h := (every_iff _ _).mp ((every_iff _ _).mp hb j j.isLt) i ij
  rw [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  exact ⟨by omega,marked_bounds hx gap mark i j ij.ne _ h.1 h.2⟩

end N16.Zonal
