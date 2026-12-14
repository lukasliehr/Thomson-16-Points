module
public import N16.Crossing.Kernel
public import N16.Crossing.Counts

/-!
# Distributing a pair potential to the possible third vertices

An internal pair has two marked third vertices and twelve outside.
For a mixed pair the other marked vertices contribute two sides and
one diagonal. For an outside pair, four marked vertices remain.
-/
@[expose] public section
namespace N16.Crossing
open N16.Triples N16.Estimates.Crossing Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

def ends : Edge → Bool × Bool
  | .side | .diagonal => (true,true)
  | .mixed => (true,false)
  | .outside => (false,false)

def indexOf (a : Bool) : ℕ := cond a 0 1

theorem orientation : ∀ i j : I,
    ends (edge i j) = (marked i, marked j) ∨ ends (edge i j) = (marked j, marked i) :=
  by decide +kernel

theorem lower_valid (e : Edge) : (radial (ends e).1 e).Valid (radial (ends e).2 e) (zone e) := by
  cases e
  · exact validSA
  · exact validDA
  · exact validXA
  · exact validYB

def lower (e : Edge) (t : ℝ) :=
  (radial (ends e).1 e).lower.real (coord e t)

def diagonal (e : Edge) (b : Bool) (t : ℝ) :=
  scaled (basis b) (number e) (number e) (coord e t) (coord e t) t t 1

def before (e : Edge) (t : ℝ) :=
  lower e t - diagonal e (ends e).1 t - diagonal e (ends e).2 t -
    2*(Legendre.kernel z (indexOf (ends e).1) (indexOf (ends e).2) t / 2^96)

def bonus : Edge → ℝ → ℝ
  | .side, t => -((mu:ℝ)/2^48 * side t)
  | .diagonal, t => (mu:ℝ)/2^48 * (13/20*(t-3/10))
  | _, _ => 0

def extra (x : Family) (i j : I) := bonus (edge i j) (argument x i j)

def amount (e : Edge) (c : Kind) (r : ℝ) : ℝ :=
  let u := coord e r
  let f := before e r + bonus e r
  match e,c with
  | .side,.ssd => shSSSD.real u
  | .diagonal,.ssd => shDSSD.real u
  | .mixed,.sxx => shXSXX.real u
  | .mixed,.dxx => shXDXX.real u
  | .outside,.xxy => shYXXY.real u
  | .side,.sxx => (f-2*shSSSD.real u)/12
  | .diagonal,.dxx => (f-2*shDSSD.real u)/12
  | .mixed,.xxy => (f-2*shXSXX.real u-shXDXX.real u)/11
  | .outside,.yyy => (f-4*shYXXY.real u)/10
  | _,_ => 0

def share (x : Family) (i j k : I) :=
  amount (edge i j) (kind i j k) (argument x i j)

theorem argument_symm (x : Family) (i j : I) :
    argument x j i = argument x i j := real_inner_comm _ _

theorem share_symm (x : Family) (i j k : I) :
    share x j i k = share x i j k := by
  unfold share
  rw [edge_symm i j,kind_symm i j k,argument_symm x i j]

theorem amount_sum (e : Edge) (r : ℝ) :
    ∑ c, (multiplicity e c:ℝ)*amount e c r = before e r + bonus e r := by
  rw [sum_kind]
  cases e <;> simp only [multiplicity,amount] <;> push_cast <;> ring

theorem share_sum (x : Family) (i j : I) (ij : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then share x i j k else 0) =
      before (edge i j) (argument x i j) + extra x i j :=
  (third_sum ij (fun c => amount (edge i j) c (argument x i j))).trans (amount_sum _ _)

theorem lower_le {x : Family} (hx : Minimum x) (h : Marked x)
    (i j : I) (ij : i ≠ j) :
    lower (edge i j) (argument x i j) ≤ charge x (forceWeight x) i j := by
  have hh := (lower_valid (edge i j) _ _ (in_zone hx h ij) (norm_nonneg _)
    (Separation.chord_sq (hx.1.1 i) (hx.1.1 j))).1
  unfold charge forceWeight cost
  rw [edge_symm i j,argument_symm x i j]
  unfold lower
  rcases orientation i j with e|e
  · rw [e] at hh ⊢
    exact hh
  · rw [e] at hh ⊢
    rw [add_comm ((radial (marked i) _).st _)]
    exact hh

theorem diagonal_value {x : Family} (hx : Minimum x) (i j : I) (ne : i ≠ j) :
    roots x i j j = diagonal (edge i j) (marked i) (argument x i j) := by
  have e : argument x j j = 1 := by
    unfold argument;rw [real_inner_self_eq_norm_sq,hx.1.1 j,one_pow]
  unfold roots rootedSum
  rw [if_pos ⟨ne,ne⟩,e]
  rfl

theorem before_value {x : Family} (hx : Minimum x) (i j : I) (ij : i ≠ j) :
    before (edge i j) (argument x i j) + roots x i j j + roots x j i i + 2*zonal x i j =
      lower (edge i j) (argument x i j) := by
  rw [diagonal_value hx i j ij,diagonal_value hx j i ij.symm,
    argument_symm x i j,edge_symm i j]
  unfold before zonal
  rcases orientation i j with e|e
  · rw [e]
    change _ - 2*(Legendre.kernel z (color i) (color j) (argument x i j)/2^96) + _ + _ + _ = _
    ring
  · rw [e,Legendre.symmetric z_ok (color_lt i) (color_lt j)]
    change _ - 2*(Legendre.kernel z (color j) (color i) (argument x i j)/2^96) + _ + _ + _ = _
    ring

theorem pair_payment {x : Family} (hx : Minimum x) (h : Marked x)
    (i j : I) (ij : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then share x i j k else 0) +
      roots x i j j + roots x j i i + 2*zonal x i j ≤ charge x (forceWeight x) i j + extra x i j := by
  rw [share_sum x i j ij]
  linarith only [before_value hx i j ij,lower_le hx h i j ij]

end
end N16.Crossing
