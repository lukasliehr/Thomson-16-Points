module

public import N16.Graph.Route
public import N11.ParallelResearch1.Circ.Enum

/-!
# Induced contact patches with closed vertices

The little triangular bit table stores only labelled pairs. Closed labels
have all their neighbors among the labels. Both conditions must be checked
when a larger patch is eliminated by a smaller one. All graph decisions
use the exact threshold 3/10, including equality in the contact relation.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover

structure Patch where
  n : ℕ
  edges : ℕ
  closed : ℕ

def Labelled (p : ℕ → Fin 16) (n : ℕ) (i : Fin 16) : Prop :=
  ∃ a < n, p a = i

def FullAt (X : Family) (p : ℕ → Fin 16) (n i : ℕ) : Prop :=
  ∀ y, 3 / 10 ≤ inner ℝ (X (p i)) (X y) → Labelled p n y

structure Fits (X : Family) (p : ℕ → Fin 16) (P : Patch) : Prop where
  inj : InjOn' p P.n
  adj : ∀ a b, a < P.n → b < P.n → a ≠ b →
    (adjG P.edges a b = true ↔ 3 / 10 ≤ inner ℝ (X (p a)) (X (p b)))
  closed : ∀ a, a < P.n → tbit P.closed a = true → FullAt X p P.n a

def Realizes (X : Family) (P : Patch) : Prop := ∃ p, Fits X p P

def Patch.close (P : Patch) (w : ℕ) : Patch :=
  ⟨P.n, P.edges, Nat.lor P.closed (Nat.shiftLeft 1 w)⟩

def Patch.add (P : Patch) (s : ℕ) : Patch :=
  ⟨P.n.succ, Nat.add P.edges (Nat.shiftLeft s (pairs P.n)), P.closed⟩

noncomputable def admissible (P : Patch) (w s : ℕ) : Bool :=
  Nat.blt s (Nat.shiftLeft 1 P.n) && tbit s w &&
  every (fun a => !(tbit P.closed a && tbit s a)) P.n

/-- An induced embedding with a partial inverse on the extra neighbors
which must be accounted for at images of closed vertices. -/
noncomputable def embeds (P Q : Patch) (s r : ℕ) : Bool :=
  embOk P.n P.edges Q.n Q.edges s &&
    every (fun a => cond (tbit P.closed a)
      (tbit Q.closed (dig s a) &&
        every (fun u =>
          Nat.beq (dig s a) u || !(adjG Q.edges (dig s a) u) ||
            (Nat.blt (dig r u) P.n && Nat.beq (dig s (dig r u)) u)) Q.n)
      true) P.n

variable {X : Family} {P Q : Patch} {p : ℕ → Fin 16}

theorem embeds_sound {s r : ℕ} (h : embeds P Q s r = true)
    (hq : Fits X p Q) : Fits X (fun a => p (dig s a)) P := by
  unfold embeds at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlt, he⟩ := embOk_sound h.1
  have inj (a b : ℕ) (ha : a < P.n) (hb : b < P.n) (hab : a ≠ b) :
      dig s a ≠ dig s b ∧ adjG P.edges a b = adjG Q.edges (dig s a) (dig s b) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact he b hb a hlt
    · obtain ⟨hne, e⟩ := he a ha b hgt
      exact ⟨hne.symm, by rw [adjG_symm _ hab, e, adjG_symm _ hne]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb e
    by_contra hab
    exact (inj a b ha hb hab).1 (hq.inj _ _ (hlt _ ha) (hlt _ hb) e)
  · intro a b ha hb hab
    obtain ⟨hne, e⟩ := inj a b ha hb hab
    rw [e]
    exact hq.adj _ _ (hlt _ ha) (hlt _ hb) hne
  · intro a ha hc y hy
    have hc' := (every_iff _ _).mp h.2 a ha
    rw [hc, cond_true, Bool.and_eq_true] at hc'
    obtain ⟨u, hu, rfl⟩ := hq.closed _ (hlt a ha) hc'.1 y hy
    by_cases hsu : dig s a = u
    · exact ⟨a, ha, congrArg p hsu⟩
    have ed := (hq.adj _ _ (hlt _ ha) hu hsu).mpr hy
    have sub := (every_iff _ _).mp hc'.2 u hu
    have hne : Nat.beq (dig s a) u = false :=
      Bool.eq_false_iff.mpr fun hh => hsu (Nat.eq_of_beq_eq_true hh)
    simp only [hne, ed, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at sub
    exact ⟨dig r u, sub.1, congrArg p (Nat.eq_of_beq_eq_true sub.2)⟩

theorem Fits.close {w : ℕ} (h : Fits X p P) (hw : FullAt X p P.n w) :
    Fits X p (P.close w) := by
  refine ⟨h.inj, h.adj, ?_⟩
  intro a ha hc
  change tbit (P.closed ||| (1 <<< w)) a = true at hc
  rw [tbit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at hc
  by_cases e : w = a
  · subst a
    exact hw
  · have hh : tbit P.closed a = true := by
      rw [tbit_eq_testBit]
      simpa [e, Ne.symm e] using hc
    exact h.closed _ ha hh

def pushLabel (p : ℕ → Fin 16) (n : ℕ) (y : Fin 16) : ℕ → Fin 16 :=
  fun i => if i < n then p i else y

noncomputable def maskOf (X : Family) (p : ℕ → Fin 16) (n : ℕ) (y : Fin 16) : ℕ :=
  nbCode (fun i => 3 / 10 ≤ inner ℝ (X (p i)) (X y)) n

theorem maskOf_spec {y : Fin 16} {n i : ℕ} (hi : i < n) :
    tbit (maskOf X p n y) i = true ↔ 3 / 10 ≤ inner ℝ (X (p i)) (X y) :=
  nbCode_bit _ _ _ hi

theorem Fits.admissible {w : ℕ} {y : Fin 16} (h : Fits X p P)
    (hw : w < P.n) (hy : ¬Labelled p P.n y)
    (he : 3 / 10 ≤ inner ℝ (X (p w)) (X y)) :
    admissible P w (maskOf X p P.n y) = true := by
  unfold N16.Graph.admissible
  simp only [Bool.and_eq_true, Nat.blt_eq, every_iff]
  have hm : maskOf X p P.n y < Nat.shiftLeft 1 P.n := by
    change maskOf X p P.n y < 1 <<< P.n
    rw [Nat.one_shiftLeft]
    exact nbCode_lt _ _
  refine ⟨⟨hm, (maskOf_spec hw).mpr he⟩, ?_⟩
  intro i hi
  cases hc : tbit P.closed i with
  | false => rfl
  | true =>
    have hn : tbit (maskOf X p P.n y) i = false := Bool.eq_false_iff.mpr fun hh =>
      hy (h.closed i hi hc y ((maskOf_spec hi).mp hh))
    rw [hn]
    rfl

theorem Fits.add {y : Fin 16} (h : Fits X p P) (hy : ¬Labelled p P.n y)
    (he : P.edges < 2 ^ pairs P.n) (hc : P.closed < 2 ^ P.n) :
    Fits X (pushLabel p P.n y) (P.add (maskOf X p P.n y)) := by
  let s := maskOf X p P.n y
  let g := P.edges + s * 2 ^ pairs P.n
  have fresh (a : ℕ) (ha : a < P.n) : p a ≠ y := fun e => hy ⟨a, ha, e⟩
  have new (a : ℕ) (ha : a < P.n) :
      adjG g a P.n = true ↔ 3 / 10 ≤ inner ℝ (X (p a)) (X y) := by
    unfold g
    rw [adjG_lt ha, tbit_ext_hi he]
    exact maskOf_spec ha
  have old (a b : ℕ) (ha : a < P.n) (hb : b < P.n) (hne : a ≠ b) :
      adjG g a b = adjG P.edges a b := by
    unfold g
    rcases lt_or_gt_of_ne hne with e | e
    · rw [adjG_lt e, adjG_lt e, tbit_ext_lo he (pairs_add_lt e hb)]
    · rw [adjG_symm _ hne, adjG_symm P.edges hne, adjG_lt e, adjG_lt e,
        tbit_ext_lo he (pairs_add_lt e ha)]
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb e
    change a < P.n + 1 at ha
    change b < P.n + 1 at hb
    unfold pushLabel at e
    split at e <;> rename_i ha' <;> split at e <;> rename_i hb'
    · exact h.inj _ _ ha' hb' e
    · exact (fresh _ ha' e).elim
    · exact (fresh _ hb' e.symm).elim
    · omega
  · intro a b ha hb hne
    change a < P.n + 1 at ha
    change b < P.n + 1 at hb
    change adjG (P.edges + (s <<< pairs P.n)) a b = true ↔ _
    rw [Nat.shiftLeft_eq]
    change adjG g a b = true ↔ _
    unfold pushLabel
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha' | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb' | rfl
      · rw [old a b ha' hb' hne, if_pos ha', if_pos hb']
        exact h.adj a b ha' hb' hne
      · rw [if_pos ha', if_neg (lt_irrefl _)]
        exact new a ha'
    · have hb' : b < P.n := by omega
      rw [adjG_symm _ hne, if_neg (lt_irrefl _), if_pos hb', real_inner_comm]
      exact new b hb'
  · intro a ha hbit z hz
    change a < P.n + 1 at ha
    change tbit P.closed a = true at hbit
    have ha' : a < P.n := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hl | rfl
      · exact hl
      · rw [tbit_eq_testBit, Nat.testBit_lt_two_pow hc] at hbit
        contradiction
    rw [pushLabel, if_pos ha'] at hz
    obtain ⟨j, hj, hjz⟩ := h.closed a ha' hbit z hz
    exact ⟨j, Nat.lt_succ_of_lt hj, by rw [pushLabel, if_pos hj, hjz]⟩

/-- Exhaustive extension at an arbitrary chosen label. The closing branch
preserves the graph. Every other branch appends one previously unseen
neighbor and records all of its adjacencies to old labels. -/
theorem close_or_add {w : ℕ} (hp : Realizes X P) (hw : w < P.n)
    (he : P.edges < 2 ^ pairs P.n) (hc : P.closed < 2 ^ P.n) :
    Realizes X (P.close w) ∨ ∃ s, admissible P w s = true ∧ Realizes X (P.add s) := by
  obtain ⟨p,h⟩ := hp
  by_cases hh : FullAt X p P.n w
  · exact Or.inl ⟨p, h.close hh⟩
  · unfold FullAt at hh
    push Not at hh
    obtain ⟨y, hy, hn⟩ := hh
    exact Or.inr ⟨_, h.admissible hw hn hy, _, h.add hn he hc⟩

/-- Compare the triangular representation of a completed patch with both
directions of the contact matrix in the list of final keys. -/
noncomputable def terminal (P : Patch) (k : ℕ) : Bool :=
  Nat.beq P.n 16 && every (fun i => every (fun j =>
    Nat.beq i j || sameB (edge k i j) (adjG P.edges i j)) 16) 16

theorem terminal_sound {k : ℕ} (h : terminal P k = true) (hp : Realizes X P) :
    ∃ σ : Equiv.Perm (Fin 16), HasKey k (X ∘ σ) := by
  obtain ⟨p, hP⟩ := hp
  unfold terminal at h
  rw [Bool.and_eq_true] at h
  have hn := Nat.eq_of_beq_eq_true h.1
  have hl (i : Fin 16) : i.val < P.n := hn.symm ▸ i.isLt
  have hi : Function.Injective (fun i : Fin 16 => p i) :=
    fun i j e => Fin.ext (hP.inj _ _ (hl i) (hl j) e)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi), ?_⟩
  intro i j hij
  have hn' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have he := (every_iff _ _).mp ((every_iff _ _).mp h.2 i i.isLt) j j.isLt
  have hne : Nat.beq i.val j.val = false := Bool.eq_false_iff.mpr fun hb =>
    hn' (Nat.eq_of_beq_eq_true hb)
  rw [hne, Bool.false_or, sameB_iff] at he
  rw [he]
  exact hP.adj _ _ (hl i) (hl j) hn'

end N16.Graph
