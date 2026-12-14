# The Thomson problem for 16 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=16$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the four vertices of a regular tetrahedron and of the twelve images of one further
point under the rotations of the tetrahedron, that its symmetry group is the rotation group $T$ of
the tetrahedron, that its convex hull is a polyhedron with 42 edges and 28 triangular faces, and
where it lies: the coordinates of the further point are given up to $10^{-55}$ and the minimal
energy up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group $T$,
which consists of twelve rotations: the identity, the rotations by $\pi$ about three perpendicular
axes, and the rotations by $2\pi/3$ and $4\pi/3$ about the four axes through the vertices of the
tetrahedron. These twelve map the minimizer onto itself, and no other orthogonal transformation
does. In particular no reflection does: the mirror image of the minimizer is a minimizer that
does not arise from it by a rotation. The four vertices of the tetrahedron are one orbit of the
group, and the other twelve points are a second one. The second part is the polyhedron: the points
are the vertices of a convex polyhedron with 42 edges and 28 faces, all of which are triangles,
and the theorem lists the edges and the faces. The four vertices of the tetrahedron have six
neighbours and the other twelve points have five. The Lean code proves one more statement, which
is not part of the main theorem: the edges join the pairs of points whose inner product lies
between $0.472$ and $0.657$, an angular distance of 48° to 62°, and every other pair has an inner
product of at most $0.002$ and is more than 89° apart.

![The minimizer for 16 points on the unit sphere, rotating about an axis through a vertex of the tetrahedron.](Visualization/thomson-16-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_1,\ldots,y_{16})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{1\le i\lt j\le 16}\frac{1}{\lVert y_i-y_j\rVert}.
```

For real numbers $a,b,c$ let $X(a,b,c)=(x_1,\ldots,x_{16})$ be the following sixteen points of
$\mathbb{R}^3$, where $d=1/\sqrt3$: row $i$ of the table contains the three coordinates of the
point $x_i$.

```math
X(a,b,c)=\left(\begin{array}{rrr}
d & d & d\\
d & -d & -d\\
-d & d & -d\\
-d & -d & d\\
a & b & c\\
a & -b & -c\\
-a & b & -c\\
-a & -b & c\\
b & c & a\\
b & -c & -a\\
-b & c & -a\\
-b & -c & a\\
c & a & b\\
c & -a & -b\\
-c & a & -b\\
-c & -a & b
\end{array}\right)
```

The first four points are the vertices of a regular tetrahedron. The other twelve arise from the
point $(a,b,c)$ by the cyclic permutations of the coordinates and by changes of the signs of two
coordinates. These twelve maps, the identity among them, are the rotations of the tetrahedron:
for $k\in\lbrace 0,1,2\rbrace$ and a vector of signs $\varepsilon$ among $(1,1,1)$, $(1,-1,-1)$,
$(-1,1,-1)$, $(-1,-1,1)$ let

```math
R_{\varepsilon,k}(p_1,p_2,p_3)=(\varepsilon_1\,p_{1+k},\ \varepsilon_2\,p_{2+k},\ \varepsilon_3\,p_{3+k}),
```

where the indices are taken modulo $3$. Let

```math
\begin{aligned}
a_0&=0.9101919405218037578587366882032669187116964727686073997,\\
b_0&=0.3351223186552951353836586469864454887616801520353919960,\\
c_0&=-0.2434002114794727874150371533325664391107198784059922310,\\
E_0&=92.91165530254494369072369192395104219845246404143259\\
&\phantom{{}=92.}46546451505413607622247605539241183186053785437646.
\end{aligned}
```

The two lines of digits of $E_0$ are one number with 100 decimal places.

## Formalized theorem

**Theorem.** There exist real numbers $a,b,c$ with $|a-a_0|\le10^{-55}$, $|b-b_0|\le10^{-55}$ and
$|c-c_0|\le10^{-55}$ such that the configuration $X=X(a,b,c)$ has the following properties:

1. $X$ consists of 16 distinct points of $S^2$. Every configuration $Y$ of 16 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
2. The symmetry group of $X$ is the rotation group $T$ of the tetrahedron: the twelve rotations
   $R_{\varepsilon,k}$ map the set $\lbrace x_1,\ldots,x_{16}\rbrace$ onto itself, and they are
   the only orthogonal transformations of $\mathbb{R}^3$ with this property.
3. The convex hull of $X$ is a polyhedron with 16 vertices, 42 edges and 28 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 28 triples $(i,j,k)$ below, and
   its edges are the 42 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
4. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 28 triples of the faces are

```math
\begin{gathered}
(1,5,6),\ (1,5,15),\ (1,6,9),\ (1,9,12),\ (1,12,13),\ (1,13,15),\ (2,5,6),\\
(2,5,10),\ (2,6,16),\ (2,10,11),\ (2,11,14),\ (2,14,16),\ (3,7,8),\ (3,7,13),\\
(3,8,11),\ (3,10,11),\ (3,10,15),\ (3,13,15),\ (4,7,8),\ (4,7,12),\ (4,8,14),\\
(4,9,12),\ (4,9,16),\ (4,14,16),\ (5,10,15),\ (6,9,16),\ (7,12,13),\ (8,11,14).
\end{gathered}
```

By the first property every minimizer arises from $X$ by an orthogonal transformation $U$ and a
relabelling. So its symmetry group consists of the twelve transformations $USU^{-1}$, where $S$
runs through the symmetry group of $X$, and its convex hull is a polyhedron with the same edges
and faces after the relabelling. By the fourth property the digits of $E_0$ are the first 100
decimal places of the minimal energy.

`thomson_16_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_16_points :
    ∃ a b c : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 55 ∧ |b - b₀| ≤ 1 / 10 ^ 55 ∧ |c - c₀| ≤ 1 / 10 ^ 55 ∧
      IsUniqueMinimizer (X a b c) ∧
      HasSymmetryGroupT (X a b c) ∧
      IsPolyhedron (X a b c) ∧
      E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10 ^ 100
```

The second and the third property are the following definitions of the same file. In the first
ones `signs` is the list of the four vectors of signs, `rotation s k` is the rotation
$R_{\varepsilon,k}$ with the `s`-th vector of signs, and `IsSymmetry f Z` says that `f` maps the
set of the points of `Z` onto itself. In the others `edges` and `triangles` are the lists of the
42 pairs and of the 28 triples, and `inner ℝ u p` is the inner product. Lean numbers the points
from 0 to 15 and the coordinates from 0 to 2.

```lean
def rotation (s : Fin 4) (k : Fin 3) (p : Point) : Point :=
  !₂[signs s 0 * p k, signs s 1 * p (k + 1), signs s 2 * p (k + 2)]

def HasSymmetryGroupT (Z : Fin 16 → Point) : Prop :=
  (∀ s k, IsSymmetry (rotation s k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ s k, ⇑U = rotation s k

def IsFace (Z : Fin 16 → Point) (S : Set (Fin 16)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 16 → Point) : Prop :=
  ∀ S : Set (Fin 16), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_16_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N16/Structure.lean](LeanCode/N16/Structure.lean): the theorem in the form of the
  proof, `N16.Thomson16Structure`, and its derivation `N16.thomson16Structure_of` from the
  statement that every global minimizer lies near the candidate after a relabelling of its
  points, `N16.Localization`.
- [Certificates/Theorem/Thomson16.lean](Certificates/Theorem/Thomson16.lean): the theorems
  `N16.localization : N16.Localization` and
  `N16.thomson16Structure : N16.Thomson16Structure`.
- [Certificates/Fan/Assembly/All.lean](Certificates/Fan/Assembly/All.lean) and
  [Certificates/Localization.lean](Certificates/Localization.lean): the two statements that the
  localization takes from the certificates. `N16.Graph.Fan.covered` says that the contact graph
  of every global minimizer is, with some numbering of the points, one of the 54,425 graphs of a
  catalogue, and `N16.penalty_of_enumeration` derives the localization from it with the bounds
  for the energy of the certificates.
- [LeanCode/N16/Analytic/Main.lean](LeanCode/N16/Analytic/Main.lean) and
  [LeanCode/N16/Precision/Result.lean](LeanCode/N16/Precision/Result.lean): the local analysis.
  `N16.exists_global` is the existence of a minimizer, `N16.local_comparison` the uniqueness near
  the candidate, and `N16.Precision.solution` the theorem with the 55 decimal places of the
  point and the 100 decimal places of the energy.
- [LeanCode/N16/Symmetry/Group.lean](LeanCode/N16/Symmetry/Group.lean): the symmetry group. The
  twelve rotations map the minimizer to itself because the minimizer is unique, and no further
  orthogonal transformation does (`N16.Symmetry.group`).
- [LeanCode/N16/Polyhedron.lean](LeanCode/N16/Polyhedron.lean) and
  [LeanCode/N16/Analytic/Polyhedron.lean](LeanCode/N16/Analytic/Polyhedron.lean): the polyhedron.
  `N16.Analytic.polyhedron_of_close` proves the statement on the faces for every configuration
  whose coordinates differ from those of a table of decimal numbers by at most $10^{-10}$, and
  `N16.Analytic.edgeAngles_of_close` proves the bounds for the inner products. Both rest on facts
  about the table that the kernel decides in integers, and on no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 27,026 Lean modules with exact data, the kernel checks and the statements that follow from them. The 18,392 modules with data are stored compressed. The folder [Certificates/Reference](Certificates/Reference) contains a second proof of the theorem, which does not use Lean. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, the enumeration of the contact graphs, local analysis, symmetry group and polyhedron. |
| [Visualization](Visualization) | The animation above, an SVG file of 93 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile the library,
the certificates and both showcase files, run

```sh
python3 Certificates/unpack.py
lake exe cache get
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864:glibc.malloc.mmap_threshold=33554432
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` unpacks the
compressed modules of the certificates and compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 only.
`GLIBC_TUNABLES` configures the memory allocator; the figures of this section were measured with
this setting. `LEAN_NUM_THREADS` is the number of modules compiled at a time. The memory decides
how many these can be: the module `Certificates/Inner/Data.lean` needs 11 GB, the largest of the
147 modules of `Certificates/Typed/Data` needs 9.5 GB, the largest modules of the other folders
with data need between 0.5 and 4 GB, the module `Certificates/Theorem/Thomson16.lean` needs
10 GB, and the last module, `Showcase_WithProofs`, needs 24 GB. A complete build on Linux compiles
27,407 modules of this repository on top of Mathlib in about 145 hours of CPU time: 90 hours for
the 6,795 modules of `Certificates/Fan/Long`, and about 55 hours for all other modules. These
figures are from a build in stages on a server that ran other jobs; the second one is the sum of
the times that Lake reported for the modules. The unpacked modules need 27.5 GB of disk space and
the `.lake` directory about 38 GB.

## Verifying the result without Lean

The folder [Certificates/Reference](Certificates/Reference) contains a second computer-assisted
proof of the theorem, with programs in Python and C++ that verify it in exact arithmetic and do
not use Lean. It is independent of the Lean modules, and the Lean proof does not use it. See
[Certificates/README.md](Certificates/README.md).
