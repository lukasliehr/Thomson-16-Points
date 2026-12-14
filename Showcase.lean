import Mathlib

/-!
# The Thomson problem for 16 points

The energy is the sum of the 120 reciprocal chord lengths. The asserted
configuration consists of a regular tetrahedron and an orbit of twelve
points under the rotations of the tetrahedron. All definitions needed
to read the proposition `Solution` are given here. Mathlib is the only
import. The proofs are in `Showcase_WithProofs.lean`.
-/

noncomputable section
namespace Thomson16

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Sixteen distinct points on the unit sphere. -/
def IsConfiguration (X : Fin 16 → Point) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- Each of the 120 unordered pairs contributes once. -/
def E (X : Fin 16 → Point) : ℝ :=
  ∑ i : Fin 16, ∑ j : Fin 16 with i < j, 1 / ‖X i - X j‖

def Congruent (Y X : Fin 16 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)),
    ∀ i, Y i = U (X (σ i))

def IsUniqueMinimizer (X : Fin 16 → Point) : Prop :=
  IsConfiguration X ∧ ∀ Y, IsConfiguration Y →
    E X ≤ E Y ∧ (E Y = E X ↔ Congruent Y X)

/-- Four vertices of a regular tetrahedron and the orbit of (a,b,c)
under cyclic coordinate permutations and sign changes of product one.
The order of the rows is the order in the inner certificate. -/
def X (a b c : ℝ) : Fin 16 → Point :=
  let d : ℝ := Real.sqrt (1/3)
  ![!₂[-a,b,-c], !₂[-b,c,-a], !₂[d,d,d], !₂[d,-d,-d],
    !₂[-d,-d,d], !₂[a,b,c], !₂[-c,a,-b], !₂[c,-a,-b],
    !₂[b,-c,-a], !₂[a,-b,-c], !₂[c,a,b], !₂[-c,-a,b],
    !₂[-b,-c,a], !₂[-a,-b,c], !₂[-d,d,-d], !₂[b,c,a]]

/-- All pair products are at most 19/25. -/
def Capped (Y : Fin 16 → Point) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ≤ 19/25

/-- The contact relation, up to arbitrary relabeling. -/
def SameGraph (Y Z : Fin 16 → Point) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16), ∀ i j, i ≠ j →
    (3/10 ≤ inner ℝ (Y (σ i)) (Y (σ j)) ↔ 3/10 ≤ inner ℝ (Z i) (Z j))

/-- Each cyclic coordinate permutation can be followed by one of these
four sign changes. All twelve transformations preserve orientation. -/
def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

/-- An orthogonal transformation preserves the configuration exactly
when it is one of the twelve rotations of the tetrahedron. -/
def HasTetrahedralGroup (Y : Fin 16 → Point) : Prop :=
  ∀ U : Point ≃ₗᵢ[ℝ] Point,
    (∃ σ : Equiv.Perm (Fin 16), ∀ i, U (Y i) = Y (σ i)) ↔
      ∃ (s : Fin 4) (k : Fin 3), ∀ (x : Point) (i : Fin 3),
        U x i = signs s i * x (i+k)

def a₀ : ℝ := 0.9101919405218037578587366882032669187116964727686073997
def b₀ : ℝ := 0.3351223186552951353836586469864454887616801520353919960
def c₀ : ℝ := -0.2434002114794727874150371533325664391107198784059922310

/-- The lower endpoint, truncated to 100 decimal places. -/
def E₀ : ℝ :=
  92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646

/-- **The Thomson problem for sixteen points.** The exact parameters lie
within 10⁻⁵⁵ of their stated values. Over all configurations of sixteen
distinct points on the unit sphere, equality in the minimum energy
comparison holds exactly up to an orthogonal transformation and relabeling.
Both endpoints of the energy enclosure are strict. -/
def Solution : Prop :=
  ∃ a b c : ℝ,
    |a - a₀| ≤ 1 / 10^55 ∧ |b - b₀| ≤ 1 / 10^55 ∧ |c - c₀| ≤ 1 / 10^55 ∧
    IsUniqueMinimizer (X a b c) ∧ HasTetrahedralGroup (X a b c) ∧
    E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10^100

/-- The independent comparison within the candidate contact graph,
including existence and a sharp enclosure for the local minimum. -/
def CandidateBranch : Prop :=
  ∃ a b c : ℝ,
    |a - a₀| ≤ 1 / 10^55 ∧ |b - b₀| ≤ 1 / 10^55 ∧ |c - c₀| ≤ 1 / 10^55 ∧
    IsConfiguration (X a b c) ∧ Capped (X a b c) ∧ HasTetrahedralGroup (X a b c) ∧
    E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10^100 ∧
    ∀ Y, IsConfiguration Y → Capped Y → SameGraph Y (X a b c) →
      E (X a b c) ≤ E Y ∧ (E Y = E (X a b c) ↔ Congruent Y (X a b c))

/-- Global existence, an interval for the minimum, separation and equilibrium. -/
def Bounds : Prop :=
  ∃ Z : Fin 16 → Point, IsConfiguration Z ∧
    (∀ Y, IsConfiguration Y → E Z ≤ E Y) ∧
    92.81959992 ≤ E Z ∧
    E Z ≤ 92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437647 ∧
    (∀ i j, i ≠ j → inner ℝ (Z i) (Z j) < 717/1000) ∧
    ∀ i, (∑ j : Fin 16 with j ≠ i, (‖Z i - Z j‖ ^ 3)⁻¹ •
      (Z j - inner ℝ (Z i) (Z j) • Z i)) = 0

end Thomson16
