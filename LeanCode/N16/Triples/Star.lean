module
public import N16.Triples.Radial

/-! # Comparing the checked rooted terms with the exact force -/
@[expose] public section
namespace N16.Triples
open Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

private theorem abs_cross {x : Family} (hu : ∀ i, ‖x i‖ = 1) (i j k : I) :
    |⟪x j,x k⟫-⟪x i,x j⟫*⟪x i,x k⟫| ≤ 1 := by
  let z := x j - ⟪x i,x j⟫ • x i
  have hn : ‖z‖ ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←real_inner_self_eq_norm_sq]
    unfold z
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu,one_pow,norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
    rw [real_inner_comm (x i) (x j)]
    nlinarith [sq_nonneg ⟪x i,x j⟫]
  have h := abs_real_inner_le_norm z (x k)
  rw [hu,mul_one] at h
  unfold z at h
  rw [inner_sub_left,real_inner_smul_left] at h
  exact h.trans hn

def argument (X : Family) (i j : I) := inner ℝ (X i) (X j)

theorem term_le {x : Family} (hx : Valid x) {i j k : I}
    {r r' s s' : Radial} {a b : Zone}
    (hr : r.Valid r' a) (hs : s.Valid s' b) (he : s.error = 0 → r.limit = 0)
    (ha : a.Contains (argument x i j)) (hb : b.Contains (argument x i k)) :
    r.term s (a.norm (argument x i j)) (b.norm (argument x i k))
        (argument x i j) (argument x i k) (argument x j k) ≤
      r.st (a.norm (argument x i j)) *
       ((argument x j k - argument x j i * argument x i k) / ‖x i - x k‖ ^ 3) := by
  have A := (hr _ _ ha (norm_nonneg _) (Separation.chord_sq (hx.1 i) (hx.1 j))).2.2
  have B := (hs _ _ hb (norm_nonneg _) (Separation.chord_sq (hx.1 i) (hx.1 k))).2.1
  have hc : |argument x j k - argument x i j * argument x i k| ≤ 1 := abs_cross hx.1 i j k
  rw [show argument x j i = argument x i j from real_inner_comm _ _]
  unfold Radial.term
  by_cases e : s.error = 0
  · have rz : r.st (a.norm (argument x i j)) = 0 := by
      rw [he e, Nat.cast_zero, zero_div] at A
      exact abs_nonpos_iff.mp A
    rw [rz,e]
    simp
  have h := mul_le_mul (mul_le_mul hc A (abs_nonneg _) (by norm_num)) (B e)
    (abs_nonneg _) (by positivity)
  rw [←abs_mul, ←abs_mul,abs_le] at h
  have h' := h.1
  rw [one_mul,div_mul_div_comm,←pow_add] at h'
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

theorem kernel_symm (S : Basis) (a b : ℕ) (u v r s w : ℝ) :
    kernel S a b u v r s w = kernel S b a v u s r w := by
  unfold kernel
  congr 1
  refine List.map_congr_left fun m _ => ?_
  unfold harmonic
  rw [mul_comm (phi _ _ _),mul_comm r s,mul_comm (1-r^2)]

def rootVal (S : Basis) (m n : Radial) (a b : ℕ) (u v r s w : ℝ) : ℝ :=
  m.term n u v r s w + n.term m v u s r w - 2*kernel S a b u v r s w

theorem rootVal_symm (S : Basis) (m n : Radial) (a b : ℕ) (u v r s w : ℝ) :
    rootVal S m n a b u v r s w = rootVal S n m b a v u s r w := by
  unfold rootVal
  rw [add_comm, kernel_symm S a b]

theorem rootVal_eq (S : Basis) (r s : Radial) (a b : Arg) (w : Fr) (x y z : ℝ) :
    (atRoot S r s a b w).val x y z =
    rootVal S r s a.label b.label (a.arg.value x y z) (b.arg.value x y z)
      (a.dot.val x y z) (b.dot.val x y z) (w.val x y z) := by
  simp only [atRoot,Fr.val_sub,Fr.val_add,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat,adjust_val,
    rooted_val,rootVal]

end
end N16.Triples
