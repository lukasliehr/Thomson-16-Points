module

public import N16.Cover.Kernel
public import CAP.Core.PackedLemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From a successful cover check to an actual relabelling

All assertions are about closed intervals and actual real inner products.
The source point needs no unit or separation hypothesis.
-/

@[expose] public section

namespace N16.Cover
open CAP

local notation "Config₁₆" => Fin 16 → EuclideanSpace ℝ (Fin 3)

noncomputable def decode (v : ℕ) : ℝ := ((v : ℝ) - 10000) / 10000

/-- Membership in the box of all 120 constraints on inner products. -/
def InBox (B : Box) (x : Config₁₆) : Prop :=
  ∀ i j : Fin 16, i < j →
    decode (low B i j) ≤ inner ℝ (x i) (x j) ∧
    inner ℝ (x i) (x j) ≤ decode (high B i j)

/-- Some relabelling of the configuration lies in a member of the family. -/
def Covered (cells : List Box) (x : Config₁₆) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16), ∃ C ∈ cells, InBox C (x ∘ σ)

theorem decode_mono {u v : ℕ} (h : u ≤ v) : decode u ≤ decode v :=
  div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr h) le_rfl) (by norm_num)

theorem every_iff (f : ℕ → Bool) : ∀ n, every f n = true ↔ ∀ i < n, f i = true
  | 0 => by simp [every]
  | n+1 => by
    change (every f n && f n) = true ↔ _
    rw [Bool.and_eq_true, every_iff f n]
    constructor
    · rintro ⟨h, hf⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | h'
      · exact h i h'
      · exact h' ▸ hf
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- Updating one endpoint has no effect on a different one. -/
theorem slot_put (B : Box) (j v k : ℕ) (hv : v < 2 ^ 15) :
    slot 15 (put B j v) k = if k = j then v else slot 15 B k := by
  change slot 15 ((B &&& mask (15 * j)) +
      ((v + ((B >>> (15 * (j + 1))) <<< 15)) <<< (15 * j))) k = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h := Nat.mod_lt B (Nat.two_pow_pos (15 * j))
  rcases lt_trichotomy k j with hk | hk | hk
  · rw [slot_add_mul_lo _ _ _ _ _ h hk, slot_mod _ _ _ _ hk, if_neg hk.ne]
  · subst k
    rw [if_pos rfl]
    exact (slot_add_mul_hi _ _ _ _ 0 h).trans (slot_cons_zero _ _ _ hv)
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, k = j + (r + 1) := ⟨k-j-1, by omega⟩
    rw [if_neg hk.ne', hr, slot_add_mul_hi _ _ _ _ _ h, slot_cons_succ _ _ _ _ hv, slot_div]
    congr 1
    omega

private theorem pos_eq (a b : ℕ) : pos a b = 2 * (b * (b - 1) / 2 + a) := rfl

private theorem pos_lt {a b c d : ℕ} (hab : a < b) (hbd : b < d) :
    pos a b < pos c d := by
  have hm : (b + 1) * b ≤ d * (d - 1) := Nat.mul_le_mul hbd (by omega)
  have he : b * (b - 1) + 2 * b = (b + 1) * b := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, b = k+1 := ⟨b-1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  rw [pos_eq, pos_eq]
  omega

private theorem pos_injective {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : pos a b = pos c d) : a = c ∧ b = d := by
  rcases lt_trichotomy b d with h' | h' | h'
  · exact False.elim ((pos_lt (c := c) hab h').ne h)
  · subst d
    rw [pos_eq, pos_eq] at h
    omega
  · exact False.elim ((pos_lt (c := a) hcd h').ne h.symm)

private theorem pos_ne (a b c d : ℕ) : pos a b ≠ (pos c d).succ := by
  rw [pos_eq, pos_eq]
  omega

/-- Closed daughters of a coordinate split cover their parent. -/
theorem split_sound {B : Box} {x : Config₁₆} {a b cut : ℕ}
    (hab : a < b) (hb : b < 16) (hc : cut < 2 ^ 15) (hx : InBox B x) :
    InBox (put B (pos a b).succ cut) x ∨ InBox (put B (pos a b) cut) x := by
  let i : Fin 16 := ⟨a, hab.trans hb⟩
  let j : Fin 16 := ⟨b, hb⟩
  rcases le_total (inner ℝ (x i) (x j)) (decode cut) with h | h
  · left
    intro u v huv
    have hu := hx u v huv
    unfold low high
    rw [slot_put _ _ _ _ hc, if_neg (pos_ne _ _ _ _), slot_put _ _ _ _ hc]
    simp only [Nat.succ.injEq]
    refine ⟨hu.1, ?_⟩
    split
    · next e =>
        obtain ⟨e₁,e₂⟩ := pos_injective huv hab e
        have eu : u = i := Fin.ext e₁
        have ev : v = j := Fin.ext e₂
        rwa [eu, ev]
    · exact hu.2
  · right
    intro u v huv
    have hu := hx u v huv
    unfold low high
    rw [slot_put _ _ _ _ hc, slot_put _ _ _ _ hc, if_neg (Ne.symm (pos_ne a b _ _))]
    refine ⟨?_, hu.2⟩
    split
    · next e =>
        obtain ⟨e₁,e₂⟩ := pos_injective huv hab e
        have eu : u = i := Fin.ext e₁
        have ev : v = j := Fin.ext e₂
        rwa [eu, ev]
    · exact hu.1

def act (g : ℕ) (i : Fin 16) : Fin 16 := ⟨image g i, slot_lt 4 g i⟩

theorem permOk_at {g r : ℕ} (h : permOk g r = true) (i : Fin 16) :
    image r (image g i) = i.val ∧ image g (image r i) = i.val := by
  unfold permOk at h
  have he := (every_iff _ _).mp h i i.isLt
  rw [Bool.and_eq_true] at he
  exact ⟨Nat.eq_of_beq_eq_true he.1, Nat.eq_of_beq_eq_true he.2⟩

noncomputable def permutation {g r : ℕ} (h : permOk g r = true) : Equiv.Perm (Fin 16) where
  toFun := act g
  invFun := act r
  left_inv := fun i => Fin.ext (permOk_at h i).1
  right_inv := fun i => Fin.ext (permOk_at h i).2

theorem subPerm_sound {B C : Box} {g r : ℕ} {x : Config₁₆}
    (hg : permOk g r = true) (h : subPerm B C g = true) (hx : InBox B x) :
    InBox C (x ∘ permutation hg) := by
  intro i j hij
  let σ := permutation hg
  have hne : σ i ≠ σ j := σ.injective.ne hij.ne
  have hpair := (every_iff _ _).mp ((every_iff _ _).mp h j j.isLt) i hij
  rcases lt_or_gt_of_ne hne with e | e
  · have c : Nat.blt (image g i) (image g j) = true := Nat.blt_eq.mpr e
    rw [c] at hpair
    change fits B C (σ i) (σ j) i j = true at hpair
    unfold fits at hpair
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hpair
    have q := hx (σ i) (σ j) e
    exact ⟨(decode_mono hpair.1).trans q.1, q.2.trans (decode_mono hpair.2)⟩
  · have c : Nat.blt (image g i) (image g j) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun he => e.not_ge (Nat.blt_eq.mp he).le
    rw [c] at hpair
    change fits B C (σ j) (σ i) i j = true at hpair
    unfold fits at hpair
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hpair
    have q := hx (σ j) (σ i) e
    rw [real_inner_comm] at q
    exact ⟨(decode_mono hpair.1).trans q.1, q.2.trans (decode_mono hpair.2)⟩

theorem check_sound {cells : List Box} {t : Tree} {B : Box} {x : Config₁₆}
    (h : check cells t B = true) (hx : InBox B x) : Covered cells x := by
  induction t generalizing B with
  | leaf idx g r =>
    change (match cells[idx]? with
      | none => false
      | some C => permOk g r && subPerm B C g) = true at h
    cases e : cells[idx]? with
    | none => simp [e] at h
    | some C =>
      rw [e] at h
      change (permOk g r && subPerm B C g) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hg, hs⟩ := h
      exact ⟨permutation hg, C, List.mem_of_getElem? e, subPerm_sound hg hs hx⟩
  | split S a b cut left right il ir =>
    change (Nat.beq B S && Nat.blt a b && Nat.blt b 16 && Nat.blt cut 32768 &&
      check cells left (put S (pos a b).succ cut) && check cells right (put S (pos a b) cut)) = true at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨e, hab⟩, hb⟩, hc⟩, hl⟩, hr⟩ := h
    have he := Nat.eq_of_beq_eq_true e
    subst B
    exact (split_sound hab hb hc hx).elim (il hl) (ir hr)

end N16.Cover
