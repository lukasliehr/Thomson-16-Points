module
public import N16.Triples.Form
/-!
# Positivity of the circular features

Their values depend on the directed pair type and the box coordinate.
The two endpoints may coincide, but neither equals the root.
-/
@[expose] public section
namespace N16.Triples
open Finset N11.Circ
open N16.Separation (Expr univariate horner_value)
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

def phi (m : Mode) (i : ℕ) (u : ℝ) : ℝ := univariate u (m.field i) / 2^48

def harmonic (k : ℕ) (r s w : ℝ) : ℝ :=
  qV2 (w-r*s) ((1-r^2)*(1-s^2)) k

def kernel (S : Basis) (a b : ℕ) (u v r s w : ℝ) : ℝ :=
  (S.map fun m => phi m a u * phi m b v * harmonic m.k r s w).sum

theorem waves_val (x y z : ℝ) (a b : Fr) (k : ℕ) :
    ((waves a b k).1.val x y z,(waves a b k).2.val x y z) =
      qPair2 (a.val x y z) (b.val x y z) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [waves,Fr.val_zero,Fr.val_one,qPair2]
  | one => simp [waves,Fr.val_one,qPair2,cf]
  | more n h ih =>
    rw [waves,qPair2,←ih]
    simp only [Fr.val_sub,Fr.val_mul,Fr.val_nat]

theorem wave_val (x y z : ℝ) (a b c : Fr) (k : ℕ) :
    (wave a b c k).val x y z = harmonic k (a.val x y z) (b.val x y z) (c.val x y z) := by
  have h := congrArg Prod.snd (waves_val x y z (c.sub (a.mul b))
    ((Fr.one.sub a.sq).mul (Fr.one.sub b.sq)) k)
  simp only [Fr.val_sub,Fr.val_mul,Fr.val_one,Fr.val_sq] at h
  exact h

theorem mode_val (x y z : ℝ) (m : Mode) (a b : Arg) (w : Fr) :
    (m.eval a b w).val x y z =
      phi m a.label (a.arg.value x y z) * phi m b.label (b.arg.value x y z) *
      harmonic m.k (a.dot.val x y z) (b.dot.val x y z) (w.val x y z) := by
  rw [Mode.eval,Fr.val_mul,wave_val,Fr.val_ratio _ _ _ _ (by norm_num),Expr.value,
    horner_value,horner_value]
  unfold phi
  push_cast
  ring

theorem rooted_val (x y z : ℝ) (S : Basis) (a b : Arg) (w : Fr) :
    (rooted S a b w).val x y z = kernel S a.label b.label
      (a.arg.value x y z) (b.arg.value x y z) (a.dot.val x y z) (b.dot.val x y z) (w.val x y z) := by
  simp only [rooted,Fr.val_total,List.map_map,Function.comp_def,mode_val,kernel]

theorem harmonic_psd (x : Family) (hu : ∀ i, ‖x i‖ = 1) (i : I) (k : ℕ) (v : I → ℝ) :
    0 ≤ ∑ j, ∑ l, v j * v l * harmonic k ⟪x i,x j⟫ ⟪x i,x l⟫ ⟪x j,x l⟫ := by
  obtain ⟨p,q,h⟩ := CAP.ThreePoint.frame_coords (x i) (hu i)
  have e (j l : I) :
      ⟪x j,x l⟫ - ⟪x i,x j⟫ * ⟪x i,x l⟫ = p (x j)*p (x l) + q (x j)*q (x l) := by
    linarith [h (x j) (x l)]
  have d (j : I) : 1-⟪x i,x j⟫^2 = p (x j)^2 + q (x j)^2 := by
    have r := e j j
    rw [real_inner_self_eq_norm_sq,hu j] at r
    linarith
  simp only [harmonic,e,d]
  exact qV2_quad_nonneg k v (fun j => p (x j)) (fun j => q (x j))

def block (x : Family) (S : Basis) (lab : I → ℕ) (p : I → ℝ) (i j k : I) : ℝ :=
  if i ≠ j ∧ i ≠ k then kernel S (lab j) (lab k) (p j) (p k)
    ⟪x i,x j⟫ ⟪x i,x k⟫ ⟪x j,x k⟫ else 0

theorem block_psd {x : Family} (hu : ∀ i, ‖x i‖ = 1)
    (S : Basis) (lab : I → ℕ) (p : I → ℝ) (i : I) :
    0 ≤ ∑ j, ∑ k, block x S lab p i j k := by
  induction S with
  | nil => simp [block,kernel]
  | cons m S ih =>
    let v := fun j => if i ≠ j then phi m (lab j) (p j) else 0
    have e (j k : I) :
        block x (m::S) lab p i j k =
          v j * v k * harmonic m.k ⟪x i,x j⟫ ⟪x i,x k⟫ ⟪x j,x k⟫ + block x S lab p i j k := by
      by_cases a : i = j <;> by_cases b : i = k <;>
        simp only [v,block,kernel,List.map_cons,List.sum_cons,a,b,ne_eq,not_true_eq_false,
          true_and,and_true,false_and,and_false,if_true,if_false,not_false_eq_true,
          mul_zero,zero_mul,zero_add]
    simp only [e,sum_add_distrib]
    exact add_nonneg (harmonic_psd x hu i m.k v) ih

end
end N16.Triples
