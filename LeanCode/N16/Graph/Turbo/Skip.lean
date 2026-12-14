module
public import N16.Graph.Turbo.Prune

/-! # Localized failures and lazy intersection of parallel filters -/

@[expose] public section

namespace N16.Graph.Fan.Prune
open CAP CAP.Wsos N11.Circ Tail
set_option maxHeartbeats 1500000

noncomputable def tie (r : Nat) (s : Snapshot) (i : Nat) :=
  !(fullRow r s.patch s.facts 0) ||
  (!(fullRow r s.patch s.facts i && LinkTable.tied (qrow r s.patch s.facts.rows i)) ||
    Nat.ble (weightSum s.facts i (lo r s.patch s.facts))
      (weightSum s.facts 0 (hi r s.patch s.facts)))

noncomputable def passes (r : Nat) (s : Snapshot) (which : Nat) : Bool :=
  cond (Nat.blt which s.size) (Nat.blt 0 (allowedDegree r s.patch s.facts which))
    (cond (Nat.beq which 14) (budgetOk r s.patch s.facts)
      (cond (Nat.beq which 15) (viable r s.patch s.facts)
        (cond (Nat.blt (Nat.sub which 16) s.size) (tie r s (Nat.sub which 16))
          (valid r s.patch s.facts))))

theorem passes_ok {r : Nat} {s : Snapshot} (h : valid r s.patch s.facts = true) (which : Nat) :
    passes r s which = true := by
  have v := h
  simp only [valid,Bool.and_eq_true,allN_iff] at v
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := v
  unfold passes
  cases h₁ : Nat.blt which s.size
  · rw [cond_false]
    cases Nat.beq which 14
    · rw [cond_false]
      cases Nat.beq which 15
      · rw [cond_false]
        cases h₂ : Nat.blt (Nat.sub which 16) s.size
        · exact h
        rw [cond_true,tie,Bool.or_eq_true]
        rw [tieOk,Bool.or_eq_true] at d
        exact d.imp_right (fun g => (allN_iff _ _).mp g _ (Nat.blt_eq.mp h₂))
      · exact c
    · exact b
  · exact a _ (Nat.blt_eq.mp h₁)

def lazyAnd (a : Nat) (b : Nat) :=
  hold a fun z => cond (Nat.beq z 0) 0 (Nat.land z b)

theorem lazyAnd_eq (a b : Nat) : lazyAnd a b = Nat.land a b := by
  rw [lazyAnd,hold_eq]
  cases h : Nat.beq a 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]
    exact (Nat.zero_and _).symm

def filtered (P : Patch) (R M T m x y : ℕ) (e : Bool) :=
  lazyAnd (Nat.land (oldScreen m R x y) (compareRows m x y))
    (lazyAnd (localScreen P m x y M T e) (stronger P R M T m x y e))

theorem filtered_eq (P : Patch) (R M T m x y : ℕ) (e : Bool) :
    filtered P R M T m x y e = live P R M T m x y e := by
  rw [filtered,lazyAnd_eq,lazyAnd_eq]
  exact (Nat.and_assoc _ _ _).symm

def combined (P : Patch) (R M T m x y : ℕ) :=
  Nat.lor (filtered P R M T m x y false) (Nat.shiftLeft (filtered P R M T m x y true) 1)

def terminal (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :=
  force (Tail.size n) fun m => force (left n masks) fun x => force (right n masks) fun y =>
  force (combined P R M T m x y) fun z =>
  Nat.beq (Nat.land z (total lib m x y R data count)) z

theorem terminal_eq (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :
    terminal lib P R M T n masks count data = fastCheck lib P R M T n masks count data := by
  simp only [terminal,combined,filtered_eq]
  rfl

end N16.Graph.Fan.Prune
