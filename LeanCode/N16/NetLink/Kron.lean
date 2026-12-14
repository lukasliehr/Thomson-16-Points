module
public import N16.NetLink.Eval

/-! # Injectivity on a rectangular degree bound

The three-variable Bernstein representation may have total degree 3d.
Its coordinate degrees are bounded separately, so only (d+1)³ slots
are needed. The last part adapts the proof of CAP.Wsos.kron_zero.
-/
@[expose] public section
namespace N16.NetLink
open CAP CAP.Wsos Finset MvPolynomial
set_option maxHeartbeats 1500000

theorem axes {P : Params} {Q : Net} (hl : layout P Q = true) :
    P.D = Q.d ∧ P.k1 = Q.size ∧ P.k2 = Q.size*Q.size ∧ P.slots = Q.count := by
  simp only [layout,Bool.and_eq_true,Nat.beq_eq] at hl
  exact ⟨hl.1.1.1,hl.1.1.2,hl.1.2,hl.2⟩

private theorem inj_step {a b c d n : ℕ} (ha : a < n) (hb : b < n)
    (h : a+n*c = b+n*d) : a = b ∧ c = d := by
  have hn := Nat.zero_lt_of_lt ha
  have he := congrArg (· % n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  rw [he] at h
  exact ⟨he,Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel h)⟩

theorem rectangular {P : Params} {Q : Net} (hl : layout P Q = true)
    {m : Fin 3 →₀ ℕ} (h : ∀ i, m i ≤ Q.d) : pos P m < P.slots := by
  obtain ⟨_,e,f,g⟩ := axes hl
  rw [pos,e,f,g]
  have lt := Separation.Net.index_lt (h 0) (h 1) (h 2)
  unfold Separation.Net.index at lt
  rw [mul_add, ←mul_assoc, ←add_assoc] at lt
  exact lt

theorem rectangle_inj {P : Params} {Q : Net} (hl : layout P Q = true)
    {m n : Fin 3 →₀ ℕ} (hm : ∀ i, m i ≤ Q.d) (hn : ∀ i, n i ≤ Q.d)
    (he : pos P m = pos P n) : m = n := by
  obtain ⟨_,e,f,_⟩ := axes hl
  have h (k : Fin 3 →₀ ℕ) : pos P k = k 0 + Q.size*(k 1 + Q.size*k 2) := by
    rw [pos,e,f]
    ring
  rw [h,h] at he
  obtain ⟨h0,h12⟩ := inj_step (show m 0 < Q.size from Nat.lt_succ_iff.mpr (hm 0))
    (Nat.lt_succ_iff.mpr (hn 0)) he
  obtain ⟨h1,h2⟩ := inj_step (show m 1 < Q.size from Nat.lt_succ_iff.mpr (hm 1))
    (Nat.lt_succ_iff.mpr (hn 1)) h12
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem kron {P : Params} {Q : Net} (hl : layout P Q = true)
    {F : Poly} {B d : ℕ} (hB : Bd F B d) (hd : ∀ i, degreeOf i F ≤ Q.d)
    (hW : B < 2 ^ (P.W - 1)) (h0 : ev P F ≡ 0 [ZMOD (2:ℤ)^Mb P]) : F = 0 := by
  classical
  have hdeg : ∀ m ∈ F.support, ∀ i, m i ≤ Q.d :=
    fun m hm i => (le_degreeOf_of_mem_support i hm).trans (hd i)
  have hpos : ∀ m ∈ F.support, pos P m < P.slots := fun m hm => rectangular hl (hdeg m hm)
  have hB2 : B < 2 ^ P.W := lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set cp : (Fin 3 →₀ ℕ) → ℕ := fun m => (coeff m F).toNat with hcp
  set cn : (Fin 3 →₀ ℕ) → ℕ := fun m => (-coeff m F).toNat with hcn
  have hc : ∀ m, coeff m F = (cp m : ℤ) - cn m := fun m => (Int.toNat_sub_toNat_neg _).symm
  have hcpB : ∀ m, cp m ≤ B := fun m => by
    have h1 := hB.coeff_le m
    exact_mod_cast (toNat_le_abs (coeff m F)).trans h1
  have hcnB : ∀ m, cn m ≤ B := fun m => by
    have h1 := hB.coeff_le m
    have h2 := toNat_le_abs (-coeff m F)
    rw [abs_neg] at h2
    exact_mod_cast h2.trans h1
  -- a fibre of the layout has at most one element
  have hfib : ∀ (g : (Fin 3 →₀ ℕ) → ℕ), ∀ m₀ ∈ F.support,
      ∑ m ∈ F.support with pos P m = pos P m₀, g m = g m₀ := by
    intro g m₀ hm₀
    refine sum_eq_single_of_mem m₀ (mem_filter.mpr ⟨hm₀, rfl⟩) fun b hb hne => ?_
    exact absurd (rectangle_inj hl (hdeg b (mem_filter.mp hb).1) (hdeg m₀ hm₀) (mem_filter.mp hb).2) hne
  have hfibB : ∀ (g : (Fin 3 →₀ ℕ) → ℕ), (∀ m, g m ≤ B) → ∀ p,
      ∑ m ∈ F.support with pos P m = p, g m < 2 ^ P.W := by
    intro g hg p
    by_cases hne : (F.support.filter fun m => pos P m = p).Nonempty
    · obtain ⟨m₀, hm₀⟩ := hne
      have hp : p = pos P m₀ := (mem_filter.mp hm₀).2.symm
      rw [hp, hfib g m₀ (mem_filter.mp hm₀).1]
      exact lt_of_le_of_lt (hg m₀) hB2
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact Nat.two_pow_pos _
  set fp : ℕ → ℕ := fun p => ∑ m ∈ F.support with pos P m = p, cp m with hfp
  set fn : ℕ → ℕ := fun p => ∑ m ∈ F.support with pos P m = p, cn m with hfn
  have hev : ev P F = (packSum P.W P.slots fp : ℤ) - packSum P.W P.slots fn := by
    rw [ev_eq, ← sum_eq_packSum P F.support cp hpos, ← sum_eq_packSum P F.support cn hpos]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by rw [hc m]; ring
  have hlt1 : packSum P.W P.slots fp < 2 ^ (P.W * P.slots) :=
    packSum_lt P.W P.slots fp fun j _ => hfibB cp hcpB j
  have hlt2 : packSum P.W P.slots fn < 2 ^ (P.W * P.slots) :=
    packSum_lt P.W P.slots fn fun j _ => hfibB cn hcnB j
  have heq : packSum P.W P.slots fp = packSum P.W P.slots fn := by
    have h1 : (packSum P.W P.slots fp : ℤ) ≡ packSum P.W P.slots fn [ZMOD (2 : ℤ) ^ Mb P] := by
      have := h0
      rw [hev] at this
      exact Int.modEq_iff_dvd.mpr (by
        have h2 := Int.modEq_zero_iff_dvd.mp this
        have h3 : (packSum P.W P.slots fn : ℤ) - packSum P.W P.slots fp
            = -((packSum P.W P.slots fp : ℤ) - packSum P.W P.slots fn) := by ring
        rw [h3]; exact (dvd_neg).mpr h2)
    have h2 : packSum P.W P.slots fp ≡ packSum P.W P.slots fn [MOD 2 ^ Mb P] := by
      rw [← Int.natCast_modEq_iff]; exact_mod_cast h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hlt1 hlt2
  have hslots := packSum_injective P.W P.slots fp fn (fun j _ => hfibB cp hcpB j)
    (fun j _ => hfibB cn hcnB j) heq
  rw [← support_eq_empty]
  by_contra hne
  obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hne
  have h1 := hslots (pos P m) (hpos m hm)
  rw [hfp, hfn] at h1
  simp only at h1
  rw [hfib cp m hm, hfib cn m hm] at h1
  have h2 := hc m
  rw [h1, sub_self] at h2
  exact (mem_support_iff.mp hm) h2

end N16.NetLink
