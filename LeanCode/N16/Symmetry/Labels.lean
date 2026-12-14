module
public import N16.Precision.Anchors
/-!
# Cyclic coordinate permutations and sign changes of product one

Each row of the permutation table below is checked against the exact
formula for the tuple. The first coordinate of the index selects the
sign pattern, the second the cyclic shift.
-/
@[expose] public section
noncomputable section
namespace N16.Symmetry
open Analytic Finset
set_option maxHeartbeats 6000000
abbrev I := Fin 16

def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

def act (s : Fin 4) (k : Fin 3) (x : Point) : Point :=
  WithLp.toLp 2 (fun i => signs s i * x (i+k))

theorem act_inner (s : Fin 4) (k : Fin 3) (x y : Point) :
    inner ℝ (act s k x) (act s k y) = inner ℝ x y := by
  have sq (i : Fin 3) : signs s i * signs s i = 1 := by
    fin_cases s <;> fin_cases i <;> norm_num [signs]
  simp only [PiLp.inner_apply,Real.inner_apply]
  rw [←Equiv.sum_comp (Equiv.addRight k) (fun i => x i * y i)]
  refine sum_congr rfl fun i _ => ?_
  change (signs s i * x (i+k)) * (signs s i * y (i+k)) = x (i+k)*y (i+k)
  rw [mul_mul_mul_comm,sq,one_mul]

def label : Fin 4 → Fin 3 → I → I :=
  ![![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
      ![8,7,2,4,14,15,9,13,11,12,5,0,6,1,3,10],
      ![11,13,2,14,3,10,12,1,0,6,15,8,9,7,4,5]],
    ![![13,12,3,2,14,9,11,10,15,5,7,6,1,0,4,8],
      ![15,10,3,14,4,8,5,0,6,1,9,13,11,12,2,7],
      ![6,0,3,4,2,7,1,12,13,11,8,15,5,10,14,9]],
    ![![5,15,14,4,3,0,10,11,12,13,6,7,8,9,2,1],
      ![12,11,14,3,2,1,13,9,7,8,0,5,10,15,4,6],
      ![7,9,14,2,4,6,8,15,5,10,1,12,13,11,3,0]],
    ![![9,8,4,14,2,13,7,6,1,0,11,10,15,5,3,12],
      ![1,6,4,2,3,12,0,5,10,15,13,9,7,8,14,11],
      ![10,5,4,3,14,11,15,8,9,7,12,1,0,6,2,13]]]

theorem bij (s : Fin 4) (k : Fin 3) : Function.Bijective (label s k) := by
  apply Finite.injective_iff_bijective.mp
  have h : ∀ t u, ∀ i j, label t u i = label t u j → i = j := by decide +kernel
  exact fun i j => h s k i j

def perm (s : Fin 4) (k : Fin 3) : Equiv.Perm I := Equiv.ofBijective _ (bij s k)

def anchor (i : I) := i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 14
instance (i : I) : Decidable (anchor i) := by unfold anchor; infer_instance

theorem transit : ∀ j : I, ¬anchor j → ∃ s k, label s k 5 = j := by decide +kernel

private def signBit : Fin 4 → Fin 3 → Bool :=
  ![![false,false,false],![false,true,true],![true,false,true],![true,true,false]]

private def slot : I → Fin 3 → Fin 8 :=
  ![![4,1,6],
    ![5,2,4],
    ![3,3,3],
    ![3,7,7],
    ![7,7,3],
    ![0,1,2],
    ![6,0,5],
    ![2,4,5],
    ![1,6,4],
    ![0,5,6],
    ![2,0,1],
    ![6,4,1],
    ![5,6,0],
    ![4,5,2],
    ![7,3,7],
    ![1,2,0]]

private def val (a b c d : ℝ) : Fin 8 → ℝ := ![a,b,c,d,-a,-b,-c,-d]

private theorem code :
    ∀ s k i r, slot (label s k i) r =
      if signBit s r then slot i (r + k) + 4 else slot i (r + k) := by
  decide +kernel

private theorem signed (a b c d : ℝ) (s : Fin 4) (r : Fin 3) (z : Fin 8) :
    signs s r * val a b c d z = val a b c d (if signBit s r then z + 4 else z) := by
  have e : signs s r = if signBit s r then -1 else 1 := by
    fin_cases s <;> fin_cases r <;> rfl
  rw [e]
  split
  · rw [neg_one_mul]
    fin_cases z <;> first | rfl | exact neg_neg _
  · rw [one_mul]

private theorem slot_value (a b c d : ℝ) (i : I) (r : Fin 3) :
    shape d a b c i r = val a b c d (slot i r) := by
  fin_cases i <;> fin_cases r <;> rfl

theorem image (a b c : ℝ) (s : Fin 4) (k : Fin 3) (i : I) :
    act s k (tetra a b c i) = tetra a b c (label s k i) := by
  apply PiLp.ext
  intro r
  change signs s r * shape (Real.sqrt (1/3)) a b c i (r+k) =
        shape (Real.sqrt (1/3)) a b c (label s k i) r
  rw [slot_value,slot_value,signed,code]

def HasGroup (X : Family) : Prop :=
  ∀ U : Point ≃ₗᵢ[ℝ] Point,
    (∃ σ : Equiv.Perm I, ∀ i, U (X i) = X (σ i)) ↔
      ∃ (s : Fin 4) (k : Fin 3), ∀ (x : Point) (i : Fin 3), U x i = signs s i * x (i+k)

end N16.Symmetry
