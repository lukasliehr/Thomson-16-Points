module
public import N16.Typed.Signs
public import N16.Typed.Bridge
public import N16.Cover.Route
/-!
# Energy after subtracting the Legendre contribution

Adapted from the Circ energy theorem. We first sum the adjusted potential
on distinct pairs, and recover the actual Coulomb energy by paying the
trace of the positive semidefinite blocks exactly once.
-/
@[expose] public section
namespace N16.Typed
open Finset CAP CAP.Wsos N11.Circ

noncomputable def adjusted (sP : ℕ) (z : Legendre.Blocks) (a b : ℕ) (t : ℝ) : ℝ :=
  1 / Real.sqrt (2 - 2 * t) - zpoly z (min a b) (max a b) t / 2^sP

theorem adjusted_comm (sP : ℕ) (z : Legendre.Blocks) (a b : ℕ) (t : ℝ) :
    adjusted sP z b a t = adjusted sP z a b t := by
  unfold adjusted
  rw [min_comm, max_comm]

section Points

variable {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP : ℕ} {z : Legendre.Blocks}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {cls : ι → ℕ} {x : ι → EuclideanSpace ℝ (Fin 3)}

omit [DecidableEq ι] in
/-- The pair polynomial of two points is at most the potential, in the unit of the checker. -/
theorem pair_adjusted (hmin : Minorant P C Dm z sP) (hS : InSource2 P.q C Dm cls x) {i j : ι} (hij : i ≠ j) :
    pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv3 P.m x i j)
      ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) := by
  have L := hS.lab
  have key : ∀ i j : ι, i ≠ j → cls i ≤ cls j →
      pairH P C (cls i) (cls j) (wv3 P.m x i j)
        ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP)
          * (1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
            - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP) := by
    intro i j hij hle
    obtain ⟨hlo, hhi⟩ := hS.iv i j hij hle
    have ht1 : inner ℝ (x i) (x j) < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (hS.unit i) (hS.unit j)).mpr fun e => hij (hS.inj e)
    have hH := hmin _ (L.lt i) _ (L.lt j) hle (L.pcnt_pos hij) _ hlo hhi ht1
    have h2 : spolyV P.wP (1 : ℝ) (inner ℝ (x i) (x j)) P.D (C.H (cls i) (cls j))
        ≤ 2 ^ sP * (1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
          - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP) := by
      have hp : (0 : ℝ) < 2 ^ sP := by positivity
      have h3 : spolyV P.wP (1 : ℝ) (inner ℝ (x i) (x j)) P.D (C.H (cls i) (cls j)) / 2 ^ sP
          ≤ 1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
            - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP := by
        linarith
      rw [div_le_iff₀ hp] at h3
      linarith
    have h3 : (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * spolyV P.wP (1 : ℝ) (inner ℝ (x i) (x j)) P.D (C.H (cls i) (cls j)))
        ≤ (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * (2 ^ sP * (1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
          - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have e : (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * (1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
          - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP)
        = (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * (2 ^ sP * (1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j))
          - zpoly z (cls i) (cls j) (inner ℝ (x i) (x j)) / 2^sP))) := by
      rw [pow_add, pow_add, pow_mul]
      ring
    unfold pairH wv3
    rw [spolyV_hom, e]
    exact h3
  rcases le_total (cls i) (cls j) with hle | hle
  · unfold adjusted
    rw [min_eq_left hle, max_eq_right hle]
    exact key i j hij hle
  · have h := key j i (Ne.symm hij) hle
    rw [wv3_comm P.m x i j, real_inner_comm (x i) (x j)] at h
    unfold adjusted
    rw [min_eq_right hle, max_eq_left hle]
    exact h

/-- **The sum of the potentials of points in the domain of a typed certificate exceeds `tp / tq`.** The sum
runs over the ordered pairs of distinct points, hence the factor `1 / 2`. -/
theorem adjusted_gt {M tp tq : ℕ} (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hmin : Minorant P C Dm z sP) (hb : boundOk2 P C xs sP M tp tq = true) (hS : InSource2 P.q C Dm cls x) :
    (tp : ℝ) / tq < (∑ i, ∑ j, if i ≠ j then adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) else 0) / 2 := by
  have hD := inDomain2_of_source H hdom hS
  have hT : dsum3 (fun i j k => tyC2 P Q C (typeOf xs (cls i) (cls j) (cls k)))
      ≤ 3 * (∑ i, ∑ j, if i ≠ j then
          pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv3 P.m x i j) else 0)
        + 6 * ∑ i, rootS2 P C (cls i) Q Q ((2 : ℝ) ^ P.m) ((2 : ℝ) ^ P.m) ((2 : ℝ) ^ P.m) :=
    typed_bound2 H hD
  have hsum : (∑ i, ∑ j, if i ≠ j then
        pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv3 P.m x i j) else 0)
      ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP)
        * ∑ i, ∑ j, if i ≠ j then adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_pos hij, if_pos hij]
      exact pair_adjusted hmin hS hij
  refine boundOk2_sound H hb hS.lab _ ?_
  have e : 6 * (2 : ℝ) ^ (P.m * P.D + P.aP + sP)
        * ((∑ i, ∑ j, if i ≠ j then adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) else 0) / 2)
      = 3 * ((2 : ℝ) ^ (P.m * P.D + P.aP + sP)
        * ∑ i, ∑ j, if i ≠ j then adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) else 0) := by ring
  rw [e]
  linarith

end Points

/-- The same for points with the indices `Fin n`, with the sum over the pairs `i < j`. -/
theorem adjusted_gt_fin {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq n : ℕ}
    {z : Legendre.Blocks} {cls : Fin n → ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 3)} (H : CertHolds2 P Q C xs)
    (hdom : domOk P C Dm xs = true) (hmin : Minorant P C Dm z sP) (hb : boundOk2 P C xs sP M tp tq = true)
    (hS : InSource2 P.q C Dm cls x) :
    (tp : ℝ) / tq < ∑ i, ∑ j ∈ univ.filter (fun j => i < j), adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)) := by
  have h := adjusted_gt H hdom hmin hb hS
  rw [CAP.ThreePoint.sum_ne_eq_two_mul_sum_lt (fun i j => adjusted sP z (cls i) (cls j) (inner ℝ (x i) (x j)))
    (fun i j => by rw [adjusted_comm, real_inner_comm]), mul_div_cancel_left₀ _ (two_ne_zero)] at h
  exact h


theorem target_value {z : Legendre.Blocks} {q : ℕ} {n : ℕ → ℕ} {sP tp tq : ℕ}
    (h : targetOk z q n sP tp tq = true) :
    (tp : ℝ) / tq = U₀ + (Legendre.traceCost z q n : ℝ) / 2^sP := by
  unfold targetOk at h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, shl_one] at h
  have he : tq = 1000000000 * 2^sP := h.1
  have hf : tp = 92911655303 * 2^sP + 1000000000 * Legendre.traceCost z q n := h.2
  rw [he,hf,U₀]
  push_cast
  field_simp
  ring

theorem recover_energy {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq : ℕ}
    {z : Legendre.Blocks} {sg : ℕ → ℕ → Sign2} {c : Fin 16 → ℕ} {x : Family}
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true) (hS : InSource2 P.q C Dm c x)
    (hl : -(Legendre.traceCost z P.q C.n : ℝ) ≤
       ∑ i, ∑ j : Fin 16 with i < j,
        zpoly z (min (c i) (c j)) (max (c i) (c j)) (inner ℝ (x i) (x j))) :
    U₀ < N16.energy x := by
  have h := adjusted_gt_fin H hdom (signs_sound hs) hb hS
  have he : (∑ i, ∑ j : Fin 16 with i < j,
      adjusted sP z (c i) (c j) (inner ℝ (x i) (x j))) =
      N16.energy x - (∑ i, ∑ j : Fin 16 with i < j,
        zpoly z (min (c i) (c j)) (max (c i) (c j)) (inner ℝ (x i) (x j))) / 2^sP := by
    unfold N16.energy
    rw [Finset.sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [adjusted, one_div_dist (hS.unit i) (hS.unit j)]
  rw [he, target_value ht] at h
  have hd := div_le_div_of_nonneg_right hl (show (0:ℝ) ≤ 2^sP by positivity)
  rw [neg_div] at hd
  linarith

end N16.Typed
