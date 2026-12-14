module
public import N16.Graph.LinkTable.Coding

/-! # The exhaustive test covers every injective list of known neighbours -/
@[expose] public section
namespace N16.Graph.LinkTable
open CAP.Wsos N11.Circ
set_option maxHeartbeats 1500000

variable {T : Table} {D g c d n k G Z : ℕ} {eq : Bool} {f p : ℕ → ℕ}

private theorem here (h : scan T D g c eq n k f = true) :
    inspect T D g c eq k f = true := by
  cases n with
  | zero => exact h
  | succ n =>
    change (inspect T D g c eq k f &&
      allN (fun v => !(unused f k v) || scan T D g c eq n k.succ (put f k v)) D) = true at h
    rw [Bool.and_eq_true] at h
    exact h.1

private theorem descend (h : scan T D g c eq n k f = true)
    (lt : ∀ i < d, p i < D)
    (inj : ∀ i j, i < j → j < d → p i ≠ p j)
    (hmatch : ∀ i < k, f i = p i) (hk : k ≤ d) (hd : d ≤ k+n) :
    ∃ r : ℕ → ℕ, (∀ i < d, r i = p i) ∧ inspect T D g c eq d r = true := by
  induction n generalizing f k with
  | zero =>
    have : k = d := by omega
    subst k
    exact ⟨f,hmatch,here h⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with hkd|hkd
    · subst k
      exact ⟨f,hmatch,here h⟩
    change (inspect T D g c eq k f &&
      allN (fun v => !(unused f k v) || scan T D g c eq n k.succ (put f k v)) D) = true at h
    have hu : unused f k (p k) = true := by
      refine unused_iff.mpr fun i hi => ?_
      rw [hmatch i hi]
      exact inj i k hi hkd
    rw [Bool.and_eq_true] at h
    have hh := (allN_iff _ _).mp h.2 (p k) (lt k hkd)
    rw [hu,Bool.not_true,Bool.false_or] at hh
    refine ih hh ?_ hkd (by omega)
    intro i hi
    unfold put
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hs
    · rw [Nat.beq_refl,cond_true]
    · have he : Nat.beq i k = false := Bool.eq_false_iff.mpr fun e => hs.ne (Nat.eq_of_beq_eq_true e)
      rw [he,cond_false,hmatch i hs]

theorem find_prefix (h : verify T D g c eq = true) (hd : d ≤ D)
    (lt : ∀ i < d, p i < D) (inj : ∀ i j, i < j → j < d → p i ≠ p j) :
    ∃ r : ℕ → ℕ, (∀ i < d, r i = p i) ∧ inspect T D g c eq d r = true :=
  descend h lt inj (by intro i hi;omega) (Nat.zero_le _) (by omega)

theorem inspect_row (h : inspect T D g c eq d f = true)
    (hG : induced g f d = G) (hz : Z < 2^d)
    (hc : ∀ i < d, tbit Z i = true → ∀ v < D, unused f d v = true →
      leafEdge g (f i) v = false) :
    validRow D c eq d (required g f d D) (lookup T d G Z) = true := by
  rw [inspect,strict_eq,strict_eq,strict_eq,hG,allN_iff] at h
  by_cases hd : d=6
  · subst d
    have e := h 0 (by decide)
    rw [strict_eq] at e
    have a : Nat.beq (Nat.land (closable g f D 6) 0) 0 = true := by
      change Nat.beq (_ &&& 0) 0 = true
      rw [Nat.and_zero,Nat.beq_refl]
    rw [a,Bool.not_true,Bool.false_or] at e
    exact e
  · have he : Nat.beq d 6 = false :=
      Bool.eq_false_iff.mpr fun e => hd (Nat.eq_of_beq_eq_true e)
    have hlt : Z < cond (Nat.beq d 6) 1 (Nat.shiftLeft 1 d) := by
      rw [he,cond_false]
      change Z < 1 <<< d
      rwa [Nat.one_shiftLeft]
    have e := h Z hlt
    rw [strict_eq,closable_ok hz hc,Bool.not_true,Bool.false_or] at e
    exact e

theorem row_spec {row : ℕ} (h : validRow D c eq d (required g f d D) row = true) :
    tbit (degrees row) D = true ∧ lower row ≤ c ∧ c ≤ upper row ∧
    (d=D → tied row = eq) ∧
    ∀ v < D, unused f d v = true → tbit (next row) (attachment g f d v) = true := by
  simp only [validRow,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  refine ⟨h₁,h₂,h₃,?_,fun v hv hu => included h₅ (required_bit hv hu)⟩
  intro hd
  subst d
  rw [Nat.beq_refl,Bool.not_true] at h₄
  exact sameB_iff.mp (h₄.resolve_left Bool.false_ne_true)

end N16.Graph.LinkTable
