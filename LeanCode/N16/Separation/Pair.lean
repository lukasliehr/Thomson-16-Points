module

public import N16.Minimizer
public import N16.Separation.Initial

/-!
# A marked pair and the remaining fourteen charges

A polynomial minorant on the unmarked pairs and the projection of the two
forces reduce a lower energy estimate to fourteen scalar inequalities.
-/

@[expose] public section

namespace N16.Separation

open Finset

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Family := Fin 16 → Point

/-- Scalar Coulomb force tested against any vector. -/
def Balanced (x : Family) : Prop :=
  ∀ i (w : Point), ∑ j : Fin 16 with j ≠ i,
      (inner ℝ w (x j) - inner ℝ w (x i) * inner ℝ (x i) (x j)) / ‖x i - x j‖ ^ 3 = 0

def others (i j : Fin 16) := (univ.erase i).erase j

theorem others_iff {i j k : Fin 16} : k ∈ others i j ↔ k ≠ j ∧ k ≠ i := by
  simp [others]

private theorem split_sum {i j : Fin 16} (hne : i ≠ j) (g : Fin 16 → ℝ) :
    ∑ k, g k = g i + (g j + ∑ k ∈ others i j, g k) := by
  rw [← add_sum_erase univ g (mem_univ i), ← add_sum_erase (univ.erase i) g
    (mem_erase.mpr ⟨hne.symm, mem_univ j⟩)]
  rfl

theorem card_others {i j : Fin 16} (hne : i ≠ j) : (others i j).card = 14 := by
  rw [others, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _)]
  simp

theorem chord_sq {u v : Point} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u-v‖ ^ 2 = 2 - 2*inner ℝ u v := by
  rw [norm_sub_sq_real, hu, hv]
  ring

variable {x : Family} {i j : Fin 16}

/-- The residual in the derivative from a third point. -/
noncomputable def forcePiece (u v z : Point) : ℝ :=
  (inner ℝ v z - inner ℝ u v * inner ℝ u z) / ‖u-z‖^3 +
  (inner ℝ u z - inner ℝ u v * inner ℝ v z) / ‖v-z‖^3

private theorem force_row (hu : ∀ k, ‖x k‖ = 1) (bal : Balanced x) (hne : i ≠ j) :
    (1 - (inner ℝ (x i) (x j))^2) / ‖x i - x j‖^3 +
      ∑ k ∈ others i j,
        (inner ℝ (x j) (x k) - inner ℝ (x i) (x j) * inner ℝ (x i) (x k)) / ‖x i - x k‖^3 = 0 := by
  have h := bal i (x j)
  have he : (univ.filter fun k : Fin 16 => k ≠ i) = univ.erase i := by ext; simp
  rw [he, ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ j⟩),
    real_inner_self_eq_norm_sq, hu j, one_pow, real_inner_comm (x i) (x j), ← sq] at h
  exact h

theorem pair_force (hu : ∀ k, ‖x k‖ = 1) (hi : Function.Injective x) (bal : Balanced x)
    (hne : i ≠ j) :
    (1 + inner ℝ (x i) (x j)) / ‖x i - x j‖ +
      ∑ k ∈ others i j, forcePiece (x i) (x j) (x k) = 0 := by
  have h₁ := force_row hu bal hne
  have h₂ := force_row hu bal hne.symm
  have e : others j i = others i j := erase_right_comm
  rw [real_inner_comm (x i) (x j), norm_sub_rev (x j), e] at h₂
  have h₃ : (1 + inner ℝ (x i) (x j)) / ‖x i - x j‖ =
      2 * ((1 - (inner ℝ (x i) (x j))^2) / ‖x i - x j‖^3) := by
    have d : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.ne hne))
    field_simp
    linear_combination (1 + inner ℝ (x i) (x j)) * chord_sq (hu i) (hu j)
  simp only [forcePiece, sum_add_distrib, h₃]
  linarith

theorem energy_split (x : Family) (hne : i ≠ j) :
    2 * N16.energy x =
      2 / ‖x i - x j‖ +
      2 * (∑ k ∈ others i j, (1 / ‖x i - x k‖ + 1 / ‖x j - x k‖)) +
      ∑ k ∈ others i j, ∑ l ∈ others i j, 1 / ‖x k - x l‖ := by
  let d := fun k l => 1 / ‖x k - x l‖
  have sym : ∀ k l, d k l = d l k := fun k l => by simp [d, norm_sub_rev (x k) (x l)]
  have diag : ∀ k, d k k = 0 := fun k => by simp [d]
  have h : 2 * N16.energy x = ∑ k, ∑ l, d k l := by
    rw [show 2 * N16.energy x = ∑ k, ∑ l, if k ≠ l then d k l else 0
      from (CAP.ThreePoint.sum_ne_eq_two_mul_sum_lt d sym).symm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    by_cases h : k = l
    · simp [h, diag]
    · simp [h]
  rw [h, split_sum hne]
  have row : ∀ k, ∑ l, d k l = d i k + (d j k + ∑ l ∈ others i j, d k l) := by
    intro k
    rw [split_sum hne, sym k i, sym k j]
  simp only [row, diag, sym j i, sum_add_distrib]
  unfold d
  ring

/-- A contradiction from the force identity, the minorant, and the
sum-of-squares contribution of the fourteen remaining points. -/
theorem pair_contra (hu : ∀ k, ‖x k‖ = 1) (hi : Function.Injective x) (bal : Balanced x)
    (hne : i ≠ j) (hE : N16.energy x ≤ 92911655303 / 10^9)
    (H : ℝ → ℝ) (L : Point → ℝ) (h₀ c C : ℝ)
    (hminor : ∀ t, -1 ≤ t → t < 1 → H t ≤ 1 / Real.sqrt (2 - 2*t))
    (hpsd : 2 * (∑ k ∈ others i j, L (x k)) - 2*C ≤
      ∑ k ∈ others i j, ∑ l ∈ others i j, (H (inner ℝ (x k) (x l)) - h₀))
    (hpiece : ∀ k ∈ others i j, 92911655303 / (10:ℝ)^9 <
      (1+c*(1+inner ℝ (x i) (x j))) / ‖x i - x j‖ +
        91*h₀ - 7*(H 1 - h₀) - C +
        14*(1/‖x i - x k‖ + 1/‖x j - x k‖ + L (x k) + c*forcePiece (x i) (x j) (x k))) : False := by
  let Z := others i j
  have hc : Z.card = 14 := card_others hne
  have hrest : ∑ k ∈ Z, ∑ l ∈ Z, (H (inner ℝ (x k) (x l)) - h₀) ≤
      (∑ k ∈ Z, ∑ l ∈ Z, 1 / ‖x k - x l‖) + 14*(H 1 - h₀) - 182*h₀ := by
    have row : ∀ k ∈ Z, ∑ l ∈ Z, (H (inner ℝ (x k) (x l)) - h₀) ≤
        (∑ l ∈ Z, 1 / ‖x k - x l‖) + (H 1 - h₀) - 13*h₀ := by
      intro k hk
      have off : ∑ l ∈ Z.erase k, (H (inner ℝ (x k) (x l)) - h₀) ≤
          ∑ l ∈ Z.erase k, (1 / ‖x k - x l‖ - h₀) := by
        refine sum_le_sum fun l hl => sub_le_sub_right ?_ _
        rw [← N11.Circ.one_div_dist (hu k) (hu l)]
        exact hminor _ (N11.Circ.inner_ge_neg_one (hu k) (hu l))
          ((inner_lt_one_iff_real_of_norm_eq_one (hu k) (hu l)).mpr
            (hi.ne (ne_of_mem_erase hl).symm))
      conv_rhs at off => rw [sum_sub_distrib, sum_const, card_erase_of_mem hk, hc]
      norm_num only [nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat] at off
      rw [← add_sum_erase Z (fun l => H (inner ℝ (x k) (x l)) - h₀) hk,
        ← add_sum_erase Z (fun l => 1 / ‖x k - x l‖) hk, real_inner_self_eq_norm_sq, hu k]
      simp only [one_pow, sub_self, norm_zero, div_zero]
      linarith
    have h := sum_le_sum row
    rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, hc] at h
    norm_num only [nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  have hnonempty : Z.Nonempty := card_pos.mp (by rw [hc]; decide)
  have hp := sum_lt_sum_of_nonempty hnonempty hpiece
  simp only [sum_const, sum_add_distrib, ← mul_sum, hc, nsmul_eq_mul] at hp
  have hbal := congrArg (fun z : ℝ => c*z) (pair_force hu hi bal hne)
  have hsum := energy_split x hne
  change _ ≤ ∑ k ∈ Z, ∑ l ∈ Z, _ at hpsd
  dsimp only [Z] at *
  norm_num only [Nat.cast_ofNat] at hp
  rw [mul_add, mul_zero] at hbal
  simp only [div_eq_mul_inv, one_mul, sum_add_distrib] at hp hbal hsum hrest hE
  linarith

end N16.Separation
