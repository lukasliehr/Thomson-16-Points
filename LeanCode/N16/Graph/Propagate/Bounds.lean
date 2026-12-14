module
public import N16.Graph.Propagate.Visible

/-! # Final-degree intervals, closure and mandatory incidences -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos
set_option maxHeartbeats 1500000

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record} {w : ℕ}
    (a : Inputs x p P r rec)

private theorem extrema (s d : ℕ) (h : tbit s d = true) (h4 : 4 ≤ d) (h6 : d ≤ 6) :
    least s ≤ d ∧ d ≤ greatest s := by
  unfold least greatest
  interval_cases d <;> rw [h] <;> cases tbit s 4 <;> cases tbit s 5 <;> cases tbit s 6 <;> decide

theorem forced_lt (r : ℕ) (P : Patch) (rec : Record) : forced r P rec < 2 ^ P.n :=
  LinkTable.bits_lt _ _

theorem mandatory_lt (r : ℕ) (P : Patch) (rec : Record) : mandatory r P rec < 2 ^ P.n :=
  LinkTable.bits_lt _ _

include a
theorem Inputs.degree_bit (hw : w < P.n) :
    tbit (allowedDegree r P rec w) (degree x (p w)) = true := by
  have hh := (a.query hw).degree
  unfold allowedDegree
  rw [tbit_eq_testBit] at hh ⊢
  change (LinkTable.degrees (qrow r P rec.rows w) &&&
    cond (tbit P.closed w) (pow (dnow rec w)) (mask (dnow rec w + remaining P + 1))).testBit _ = true
  rw [Nat.testBit_and,hh,Bool.true_and]
  cases hc : tbit P.closed w
  · rw [cond_false,mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
    exact Nat.lt_succ_of_le (a.capacity hw)
  · rw [cond_true,pow_eq,a.exact_of_closed hw hc,Nat.testBit_two_pow];simp

theorem Inputs.bounds (hw : w < P.n) :
    lo r P rec w ≤ degree x (p w) ∧ degree x (p w) ≤ hi r P rec w :=
  extrema _ _ (a.degree_bit hw) (a.minimal.degrees _).1 (a.minimal.degrees _).2

theorem Inputs.pos_degree (hw : w < P.n) : 0 < allowedDegree r P rec w := by
  have hh := a.degree_bit hw
  by_contra! h
  rw [show allowedDegree r P rec w = 0 by omega,tbit_eq_testBit,Nat.zero_testBit] at hh
  contradiction

theorem Inputs.full_eq (hw : w < P.n) (h : fullRow r P rec w = true) :
    dnow rec w = degree x (p w) := by
  have eq : dnow rec w = hi r P rec w := Nat.eq_of_beq_eq_true h
  exact le_antisymm (a.partial hw).le ((a.bounds hw).2.trans_eq eq.symm)

theorem Inputs.kept (hw : w < P.n) (hc : tbit P.closed w = true) :
    tbit (forced r P rec) w = true := by
  have e : ∀ i, tbit (allowedDegree r P rec w) i = true → dnow rec w = i := by
    intro i hi
    unfold allowedDegree at hi
    simp only [hc,cond_true,pow_eq,tbit_eq_testBit] at hi
    change (_ &&& 2 ^ dnow rec w).testBit i = true at hi
    rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.and_eq_true,decide_eq_true_iff] at hi
    exact hi.2
  rw [forced,LinkTable.bit_bits _ hw,fullRow,Nat.beq_eq,hi,greatest]
  cases h₆ : tbit (allowedDegree r P rec w) 6
  · cases h₅ : tbit (allowedDegree r P rec w) 5
    · have h₄ := (a.minimal.degrees (p w)).1
      have hh := (a.bounds hw).2
      unfold hi greatest at hh
      rw [h₆,h₅,cond_false,cond_false] at hh
      rw [cond_false,cond_false,a.exact_of_closed hw hc]
      omega
    · exact e 5 h₅
  · exact e 6 h₆

theorem Inputs.refine_patch : Fits x p (refined r P rec) := by
  refine ⟨a.fits.inj,a.fits.adj,?_⟩
  intro i hi hc
  change i < P.n at hi
  change tbit (forced r P rec) i = true at hc
  rw [forced,LinkTable.bit_bits _ hi] at hc
  exact a.full hi (a.full_eq hi hc)

theorem Inputs.requires {y : Fin 16} (hy : ¬Labelled p P.n y)
    (hw : w < P.n) (hm : tbit (mandatory r P rec) w = true) :
    tbit (maskOf x p P.n y) w = true := by
  rw [mandatory,LinkTable.bit_bits _ hw,allNeeded,Nat.beq_eq] at hm
  exact a.all_new hw (le_antisymm (hm.trans_le (a.bounds hw).1) (a.capacity hw)) hy

end N16.Graph.Fan
