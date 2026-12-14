module

public import N16.Graph.Layer

/-!
# Sharing a single embedding across many attachment sets

An attachment witness reads only the old labels which occur in its
image. Its induced adjacencies thus remain correct if any other bits
of the new label's mask change. A required closed label is old, so even
its incidence with a label outside the embedding is unchanged.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover CAP

def compatible (mask s t : ℕ) : Bool :=
  Nat.beq (Nat.land s mask) (Nat.land t mask)

theorem compatible_at {mask s t i : ℕ} (h : compatible mask s t = true)
    (hi : tbit mask i = true) : tbit s i = tbit t i := by
  have he : s &&& mask = t &&& mask := Nat.eq_of_beq_eq_true h
  have ht := congrArg (fun z : ℕ => z.testBit i) he
  rw [tbit_eq_testBit] at hi
  simp only [Nat.testBit_and, hi, Bool.and_true] at ht
  simpa only [tbit_eq_testBit] using ht

theorem admissible_bits {P : Patch} {w s : ℕ} (h : admissible P w s = true) :
    s < Nat.shiftLeft 1 P.n ∧ tbit s w = true ∧ s &&& P.closed = 0 := by
  unfold admissible at h
  simp only [Bool.and_eq_true, Nat.blt_eq, every_iff] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < P.n
  · have hh := h.2 i hi
    rw [tbit_eq_testBit,tbit_eq_testBit] at hh
    simp only [Bool.not_eq_true'] at hh
    rw [Bool.and_comm, hh]
  · have hl : s < 1 <<< P.n := h.1.1
    rw [Nat.one_shiftLeft] at hl
    have hu := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow hu, Bool.false_and]

def marked (mask n a : ℕ) : Bool := Nat.beq a n || tbit mask a

private theorem add_agree {P : Patch} {mask s t a b : ℕ}
    (he : P.edges < 2 ^ pairs P.n) (h : compatible mask s t = true)
    (ha : a < P.n+1) (hb : b < P.n+1) (hne : a ≠ b)
    (whenA : a = P.n → marked mask P.n b = true)
    (whenB : b = P.n → marked mask P.n a = true) :
    adjG (P.add s).edges a b = adjG (P.add t).edges a b := by
  have aux {u v : ℕ} (hu : u < v) (hv : v < P.n + 1)
      (hm : v = P.n → marked mask P.n u = true) :
      adjG (P.add s).edges u v = adjG (P.add t).edges u v := by
    change adjG (P.edges + (s <<< pairs P.n)) u v = adjG (P.edges + (t <<< pairs P.n)) u v
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, adjG_lt hu, adjG_lt hu]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hl | rfl
    · rw [tbit_ext_lo he (pairs_add_lt hu hl), tbit_ext_lo he (pairs_add_lt hu hl)]
    · rw [tbit_ext_hi he, tbit_ext_hi he]
      have hmb := hm rfl
      unfold marked at hmb
      rw [Bool.or_eq_true] at hmb
      exact compatible_at h (hmb.resolve_left (fun hbeq => hu.ne (Nat.eq_of_beq_eq_true hbeq)))
  rcases lt_or_gt_of_ne hne with e | e
  · exact aux e hb whenB
  · rw [adjG_symm _ hne, adjG_symm (P.add t).edges hne]
    exact aux e ha whenA

theorem masked_embedding {P Q : Patch} {a r s t mask : ℕ}
    {X : Family} {p : ℕ → Fin 16}
    (he : P.edges < 2 ^ pairs P.n) (hc : P.closed < 2 ^ P.n)
    (hs : compatible mask s t = true)
    (visible : ∀ i < Q.n, marked mask P.n (dig a i) = true)
    (h : embeds Q (P.add t) a r = true) (hp : Fits X p (P.add s)) :
    Fits X (fun i => p (dig a i)) Q := by
  unfold embeds at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlt, hm⟩ := embOk_sound h.1
  have inj (i j : ℕ) (hi : i < Q.n) (hj : j < Q.n) (hne : i ≠ j) :
      dig a i ≠ dig a j ∧ adjG Q.edges i j = adjG (P.add t).edges (dig a i) (dig a j) := by
    rcases lt_or_gt_of_ne hne with e | e
    · exact hm j hj i e
    · obtain ⟨hij,eq⟩ := hm i hi j e
      exact ⟨hij.symm, by rw [adjG_symm _ hne, eq, adjG_symm _ hij]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj e
    by_contra hne
    exact (inj i j hi hj hne).1 (hp.inj _ _ (hlt _ hi) (hlt _ hj) e)
  · intro i j hi hj hne
    obtain ⟨hne', eq⟩ := inj i j hi hj hne
    rw [eq, ← add_agree he hs (hlt _ hi) (hlt _ hj) hne' (fun _ => visible _ hj) (fun _ => visible _ hi)]
    exact hp.adj _ _ (hlt _ hi) (hlt _ hj) hne'
  · intro i hi hci y hy
    have hci' := (every_iff _ _).mp h.2 i hi
    rw [hci, cond_true, Bool.and_eq_true] at hci'
    obtain ⟨u, hu, rfl⟩ := hp.closed _ (hlt i hi) hci'.1 y hy
    by_cases hsu : dig a i = u
    · exact ⟨i, hi, congrArg p hsu⟩
    have hold : dig a i ≠ P.n := by
      intro e
      have hh : tbit P.closed (dig a i) = true := hci'.1
      rw [e, tbit_eq_testBit, Nat.testBit_lt_two_pow hc] at hh
      contradiction
    have ed := (hp.adj _ _ (hlt _ hi) hu hsu).mpr hy
    rw [add_agree he hs (hlt _ hi) hu hsu (fun e => (hold e).elim) (fun _ => visible i hi)] at ed
    have sub := (every_iff _ _).mp hci'.2 u hu
    have hne : Nat.beq (dig a i) u = false :=
      Bool.eq_false_iff.mpr fun hh => hsu (Nat.eq_of_beq_eq_true hh)
    simp only [hne, ed, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at sub
    exact ⟨dig r u, sub.1, congrArg p (Nat.eq_of_beq_eq_true sub.2)⟩

end N16.Graph
