module

public import N16.Symmetry.Conclusion
public import N16.Analytic.Polyhedron

/-!
# The Thomson problem for 16 points: the theorem in the form of the proof

This file states the theorem for 16 points as the proposition `Thomson16Structure` and derives it from the
statement `N16.Localization`, which says that every global minimizer lies, after a relabelling of its points, in the
neighbourhood of the candidate in which the local analysis applies. The proof of `N16.Localization` is the
computational part; the theorem without a hypothesis is `N16.thomson16Structure` in
`Certificates/Theorem/Thomson16.lean`.

**The family** (`orbit`). `orbit a b c` consists of the four points `(±d, ±d, ±d)` with an even number of minus signs,
where `d = √(1/3)`, and of the twelve points that arise from `(a, b, c)` by the cyclic permutations of the
coordinates and by the same four changes of signs. Its labels are those of the statement of `Showcase.lean`: the
points `0, …, 3` are the vertices of the tetrahedron, and the point `4 + 4 k + s` arises from `(a, b, c)` by the
cyclic permutation by `k` places and the `s`-th change of signs. The local analysis uses other labels, those of its
certificates (`tetra a b c` of `N16/Analytic/Orbit.lean`); `toProof` is the relabelling, and
`orbit a b c = tetra a b c ∘ toProof` (`orbit_eq`).

**The symmetry group** (`HasRotationGroup`). A map of `ℝ³` is a symmetry of a configuration if it maps the set of
its points onto itself (`IsSymmetry`). The twelve rotations `Symmetry.act s k` of the tetrahedron are symmetries of
`orbit a b c`, and every orthogonal transformation that is a symmetry is one of them. This is the statement
`Symmetry.HasGroup` of `N16/Symmetry/Labels.lean` in terms of sets: an orthogonal transformation that maps the set
of the points onto itself permutes the points (`perm_of_isSymmetry`).

**The polyhedron.** The parameters `a`, `b`, `c` of the theorem and `√(1/3)` agree with the entries of the table
`Xdec` up to `10⁻¹⁰` (`orbitRows_close`), so that `N16.Analytic.polyhedron_of_close` applies.

**The theorem** (`Thomson16Structure`). There are `a`, `b`, `c` within `10⁻⁵⁵` of the decimal numbers
`Precision.a₀`, `Precision.b₀`, `Precision.c₀` such that `orbit a b c` is a global minimizer of the energy, every
configuration with the same energy arises from it by an orthogonal transformation and a relabelling, its symmetry
group consists of the twelve rotations, its convex hull is the polyhedron of `N16/Polyhedron.lean`, and its energy
lies strictly between `Precision.endpoint` and `Precision.ceiling`, two numbers with the difference `10⁻¹⁰⁰`.
-/

@[expose] public section

noncomputable section

namespace N16

open Analytic

/-! ## The family in the labels of the statement -/

/-- The label of the proof that belongs to a label of the statement. -/
def toProof : Equiv.Perm (Fin 16) where
  toFun := ![2, 3, 14, 4, 5, 9, 0, 13, 15, 8, 1, 12, 10, 7, 6, 11]
  invFun := ![6, 10, 0, 1, 3, 4, 14, 13, 9, 5, 12, 15, 11, 7, 2, 8]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The coordinates of the sixteen points: the four vertices `(±d, ±d, ±d)` with an even number of minus signs, and
the twelve images of `(a, b, c)` under the cyclic permutations of the coordinates and the same changes of signs. -/
def orbitRows (d a b c : ℝ) : Rows :=
  ![![d, d, d], ![d, -d, -d], ![-d, d, -d], ![-d, -d, d],
    ![a, b, c], ![a, -b, -c], ![-a, b, -c], ![-a, -b, c],
    ![b, c, a], ![b, -c, -a], ![-b, c, -a], ![-b, -c, a],
    ![c, a, b], ![c, -a, -b], ![-c, a, -b], ![-c, -a, b]]

/-- The rows in the labels of the statement are the rows of `shape` in the labels of the proof. -/
theorem orbitRows_eq (d a b c : ℝ) (i : Fin 16) : orbitRows d a b c i = shape d a b c (toProof i) := by
  fin_cases i <;> rfl

/-- **The family of the theorem**: a regular tetrahedron and the twelve images of the point `(a, b, c)` under its
rotations. -/
def orbit (a b c : ℝ) : Family := toE (orbitRows (Real.sqrt (1 / 3)) a b c)

/-- The family of the theorem is the family `tetra` of the local analysis with other labels. -/
theorem orbit_eq (a b c : ℝ) : orbit a b c = tetra a b c ∘ toProof := by
  funext i
  show WithLp.toLp 2 (orbitRows (Real.sqrt (1 / 3)) a b c i)
    = WithLp.toLp 2 (shape (Real.sqrt (1 / 3)) a b c (toProof i))
  rw [orbitRows_eq]

theorem range_orbit (a b c : ℝ) : Set.range (orbit a b c) = Set.range (tetra a b c) := by
  rw [orbit_eq]
  exact toProof.surjective.range_comp _

theorem energy_orbit (a b c : ℝ) : energy (orbit a b c) = energy (tetra a b c) := by
  rw [orbit_eq]
  exact congruent_energy (Cover.relabel_congruent _ _)

/-- A configuration arises from a relabelled configuration iff it arises from the configuration. -/
theorem congruent_relabel (y x : Family) (σ : Equiv.Perm (Fin 16)) : Congruent y (x ∘ σ) ↔ Congruent y x := by
  constructor
  · rintro ⟨U, ρ, h⟩
    exact ⟨U, ρ.trans σ, fun i => h i⟩
  · rintro ⟨U, ρ, h⟩
    refine ⟨U, ρ.trans σ.symm, fun i => ?_⟩
    show y i = U (x (σ (σ.symm (ρ i))))
    rw [Equiv.apply_symm_apply]
    exact h i

/-! ## The symmetry group -/

/-- The map `f` of `ℝ³` is a symmetry of the configuration `x`: it maps the set of the points of `x` onto itself. -/
def IsSymmetry (f : Point → Point) (x : Family) : Prop := f '' Set.range x = Set.range x

/-- **The symmetry group consists of the twelve rotations of the tetrahedron**: the maps `Symmetry.act s k` are
symmetries of `x`, and every orthogonal transformation that is a symmetry of `x` is one of them. -/
def HasRotationGroup (x : Family) : Prop :=
  (∀ s k, IsSymmetry (Symmetry.act s k) x) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U x → ∃ s k, ⇑U = Symmetry.act s k

/-- A map that permutes the points of a configuration is a symmetry of the configuration. -/
theorem isSymmetry_of_perm {f : Point → Point} {x : Family} (σ : Equiv.Perm (Fin 16))
    (h : ∀ i, f (x i) = x (σ i)) : IsSymmetry f x := by
  unfold IsSymmetry
  ext q
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨σ i, (h i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x (σ.symm i), ⟨σ.symm i, rfl⟩, by rw [h, Equiv.apply_symm_apply]⟩

/-- An orthogonal transformation that is a symmetry of a configuration of distinct points permutes its points. -/
theorem perm_of_isSymmetry {x : Family} (hx : Function.Injective x) (U : Point ≃ₗᵢ[ℝ] Point)
    (h : IsSymmetry U x) : ∃ σ : Equiv.Perm (Fin 16), ∀ i, U (x i) = x (σ i) := by
  have hex : ∀ i, ∃ j, U (x i) = x j := by
    intro i
    have hmem : U (x i) ∈ U '' Set.range x := ⟨_, ⟨i, rfl⟩, rfl⟩
    unfold IsSymmetry at h
    rw [h] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj.symm⟩
  choose f hf using hex
  have finj : Function.Injective f := by
    intro i j hij
    apply hx
    apply U.injective
    rw [hf i, hf j, hij]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), hf⟩

/-- The symmetry group of the family of the theorem, from the statement `Symmetry.HasGroup` about `tetra`. -/
theorem hasRotationGroup_orbit {a b c : ℝ} (hv : Valid (tetra a b c)) (hg : Symmetry.HasGroup (tetra a b c)) :
    HasRotationGroup (orbit a b c) := by
  refine ⟨fun s k => ?_, fun U hU => ?_⟩
  · unfold IsSymmetry
    rw [range_orbit]
    exact isSymmetry_of_perm (Symmetry.perm s k) (Symmetry.image a b c s k)
  · unfold IsSymmetry at hU
    rw [range_orbit] at hU
    obtain ⟨σ, hσ⟩ := perm_of_isSymmetry hv.2 U hU
    obtain ⟨s, k, h⟩ := (hg U).mp ⟨σ, hσ⟩
    exact ⟨s, k, funext fun p => PiLp.ext fun i => h p i⟩

/-! ## The coordinates -/

/-- The table of the candidate is the family with decimal parameters of fifteen places. -/
theorem Xdec_eq (i : Fin 16) (k : Fin 3) :
    Xdec i k = orbitRows (577350269189626 / 10 ^ 15) (910191940521804 / 10 ^ 15) (335122318655295 / 10 ^ 15)
      (-243400211479473 / 10 ^ 15) i k := by
  fin_cases i <;> fin_cases k <;> norm_num [Xdec, XdecZ, orbitRows]

/-- Two families whose parameters differ by at most `ε` have coordinates that differ by at most `ε`. -/
theorem orbitRows_sub_le {d a b c d' a' b' c' ε : ℝ} (hd : |d - d'| ≤ ε) (ha : |a - a'| ≤ ε) (hb : |b - b'| ≤ ε)
    (hc : |c - c'| ≤ ε) (i : Fin 16) (k : Fin 3) : |orbitRows d a b c i k - orbitRows d' a' b' c' i k| ≤ ε := by
  have hd' : |-d - -d'| ≤ ε := by rwa [neg_sub_neg, abs_sub_comm]
  have ha' : |-a - -a'| ≤ ε := by rwa [neg_sub_neg, abs_sub_comm]
  have hb' : |-b - -b'| ≤ ε := by rwa [neg_sub_neg, abs_sub_comm]
  have hc' : |-c - -c'| ≤ ε := by rwa [neg_sub_neg, abs_sub_comm]
  fin_cases i <;> fin_cases k <;>
    first | exact hd | exact ha | exact hb | exact hc | exact hd' | exact ha' | exact hb' | exact hc'

/-- Ten decimal places of `√(1/3)`. -/
theorem sqrt_third_bounds : (57735026918 : ℝ) / 10 ^ 11 ≤ Real.sqrt (1 / 3) ∧
    Real.sqrt (1 / 3) ≤ 57735026919 / 10 ^ 11 := by
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- **The coordinates of the family of the theorem** agree with the table of the candidate up to `10⁻¹⁰`. -/
theorem orbitRows_close {a b c : ℝ} (h : Precision.close a b c) (i : Fin 16) (k : Fin 3) :
    |orbitRows (Real.sqrt (1 / 3)) a b c i k - Xdec i k| ≤ 1 / 10 ^ 10 := by
  obtain ⟨ha, hb, hc⟩ := h
  have sd := sqrt_third_bounds
  rw [abs_le] at ha hb hc
  unfold Precision.a₀ at ha
  unfold Precision.b₀ at hb
  unfold Precision.c₀ at hc
  rw [Xdec_eq]
  refine orbitRows_sub_le ?_ ?_ ?_ ?_ i k
  · rw [abs_le]
    constructor <;> linarith only [sd.1, sd.2]
  · rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2]
  · rw [abs_le]
    constructor <;> linarith only [hb.1, hb.2]
  · rw [abs_le]
    constructor <;> linarith only [hc.1, hc.2]

/-- The inner products of the pairs of points of the family of the theorem: between `0.472` and `0.657` for the
42 edges of the polyhedron, at most `0.002` for the other pairs. This statement is not part of the theorem. -/
theorem edgeAngles_orbit {a b c : ℝ} (h : Precision.close a b c) :
    EdgeAngles (orbitRows (Real.sqrt (1 / 3)) a b c) :=
  edgeAngles_of_close (orbitRows_close h)

/-! ## The theorem -/

/-- **The Thomson problem for 16 points**, in the form of the proof: for some `a`, `b`, `c` within `10⁻⁵⁵` of the
decimal numbers `Precision.a₀`, `Precision.b₀`, `Precision.c₀` the configuration `orbit a b c` is a global minimizer
of the Coulomb energy, it is the only one up to orthogonal transformations and relabelling of the points, its
symmetry group consists of the twelve rotations of the tetrahedron, its convex hull is a polyhedron with 42 edges
and 28 triangular faces, and its energy lies strictly between `Precision.endpoint` and `Precision.ceiling`. -/
def Thomson16Structure : Prop :=
  ∃ a b c : ℝ, Precision.close a b c ∧
    Minimum (orbit a b c) ∧
    (∀ y, Valid y → (energy y = energy (orbit a b c) ↔ Congruent y (orbit a b c))) ∧
    HasRotationGroup (orbit a b c) ∧
    Polyhedron (orbitRows (Real.sqrt (1 / 3)) a b c) ∧
    Precision.endpoint < energy (orbit a b c) ∧ energy (orbit a b c) < Precision.ceiling

/-- **The analytic part**: the localization of the global minimizers gives the theorem. -/
theorem thomson16Structure_of (h : Localization) : Thomson16Structure := by
  obtain ⟨a, b, c, hp, hg, hm, hu, lo, hi⟩ := Precision.solution h
  refine ⟨a, b, c, hp, ?_, fun y hy => ?_, hasRotationGroup_orbit hm.1 (Symmetry.group hg),
    polyhedron_of_close (orbitRows_close hp), ?_, ?_⟩
  · rw [orbit_eq]
    exact Cover.relabel_minimum hm toProof
  · rw [energy_orbit, orbit_eq, congruent_relabel]
    exact hu y hy
  · rw [energy_orbit]
    exact lo
  · rw [energy_orbit]
    exact hi

end N16
