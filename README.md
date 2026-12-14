# The Thomson problem for 16 points

The Thomson problem asks how to place sixteen identical charges on the unit sphere to minimize their Coulomb energy. Four vertices of a regular tetrahedron and the orbit of a further point under its twelve rotations give the unique minimizer up to orthogonal transformations and relabeling.

**Lean verification complete.** The unconditional theorem [`Thomson16.thomson_16_points`](Showcase_WithProofs.lean) was checked on Worldstream. The [build and import report](Certificates/Reports/Lean.txt) records the definition of the energy, the exact statement, and the dependencies `propext`, `Classical.choice` and `Quot.sound`. The [independent computer-assisted proof](Certificates/Reference/smaller/PROOF.md) also passed [a complete replay](Certificates/Reports/Reference.txt).

![The tetrahedral configuration rotating on the sphere. The tetrahedron vertices are orange, the twelve-point orbit is blue, and the edges indicate contacts.](Visualization/tetrahedral-orbit.svg)

## Preliminaries

For sixteen distinct points $Y=(y_1,\ldots,y_{16})$ in $S^2$, put

```math
 E(Y)=\sum_{1\le i<j\le16}\frac{1}{\lVert y_i-y_j\rVert}.
```

Let $A$ consist of the four normalized sign vectors whose signs have product one. Let $T$ consist of cyclic coordinate permutations followed by changes of sign whose product is one. Write

```math
 X(a,b,c)= A\,\cup\, T(a,b,c),\qquad
 (a,b,c)\approx(0.910191940521804,\ 0.335122318655295,\ -0.243400211479473).
```

The exact point $(a,b,c)$ comes from an interior minimum. The display is rounded. The [formal statement](Showcase.lean) gives each parameter with an error bound of $10^{-55}$. Two configurations are congruent if an orthogonal transformation and a permutation of the labels take one to the other. The contact graph joins $i$ and $j$ when $\langle y_i,y_j\rangle\ge3/10$.

## Main statement

[Showcase.lean](Showcase.lean) defines the problem and `Solution` using Mathlib alone. [Showcase_WithProofs.lean](Showcase_WithProofs.lean) gives the proof in namespace `Thomson16`.

```lean
theorem thomson_16_points : Solution
```

The assertion includes existence and uniqueness up to congruence, the full orthogonal symmetry group and rigorous numerical bounds. In the orientation above, an orthogonal transformation preserves the configuration exactly when it belongs to $T$. The energy enclosure is $E_0<E(X)<E_0+10^{-100}$, where

```text
E₀ = 92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646
```

The independent [candidate theorem](LeanCode/N16/Candidate/Showcase.lean) proves the same comparison and equality characterization within the candidate graph, assuming all pair products are at most $19/25$. Its proof needs only the local energy certificates. The global problem requires excluding all competing graphs.

## Proof outline

* **Local analysis.** Compactness gives a minimizer. An exact polynomial inequality places a low-energy configuration from the inner cell in a narrow Gram neighborhood. Uniqueness in a rotation slice forces the tetrahedral shape. A bound on the residual force at a rational competitor gives the sharp energy and coordinate enclosures.
* **Geometry.** Tangential equilibrium sharpens the separation estimate. The link bounds, exclusion of a four-clique and triangle counts restrict the possible contact graphs. The proof uses a parity argument on the local angular orders and six further energy inequalities.
* **Graph coverage.** Five extremal link types lead to 20,086 eleven-label cases. A shared library of obstructions prunes possible rows of the adjacency matrix. The last two labels are handled together by packed arithmetic. The assembly checks every continuation against the original prefix banks.
* **Energy.** The verified catalogue contains 54,425 keys. Zonal bounds, three-point inequalities and closed covers exclude the competing branches. The graph conclusion transfers this result to a minimizer on the sphere.

[The arguments of the proof](AnalyticArguments/analytic_arguments.pdf) give the mathematical details, including the statements checked by the certificates and the corresponding Lean theorems. The [LaTeX source](AnalyticArguments/analytic_arguments.tex) and [section guide](AnalyticArguments/README.md) are in the same folder.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | Self-contained mathematical definitions and theorem statement |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | Proofs and guarded axiom checks |
| [AnalyticArguments](AnalyticArguments/README.md) | Mathematical argument, LaTeX source and correspondence with Lean |
| [LeanCode](LeanCode/README.md) | Analytic proofs, geometric reductions and certificate checkers |
| [Certificates](Certificates/README.md) | Witnesses, Lean modules, unpacking and verification reports |
| [Certificates/Reference](Certificates/Reference/smaller/README.md) | Independent Python and C++ replay |
| [Visualization](Visualization/orbit.py) | Animation and its source |
| [scripts](scripts/README.md) | Build drivers and untrusted generators |
| [comparator.json](comparator.json) | Optional statement comparison |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | Pinned Lean 4.33.0 and Mathlib dependencies |

## Checking the Lean proof

From the repository root, with Lean and Python 3 available, run

```sh
lake exe cache get
bash scripts/verify.sh all
lake env lean scripts/inspect.lean
```

The last command imports the result from disk and prints its exact statement and axioms. The build driver verifies the source checksums, unpacks the certificates and uses Lake to compile the modules. It supports a smaller `candidate` target and a `showcase` target for the main dependency chain. The default is two workers. For a many-core machine adjust `ZONAL_THREADS`, `PATCH_THREADS` and `FAN_THREADS` independently. See the [certificate guide](Certificates/README.md) for memory and disk requirements.

The proof uses Lean's kernel. A guarded `#print axioms` checks the main theorem against `propext`, `Classical.choice` and `Quot.sound`. The untrusted programs can propose witnesses, but every numerical inequality and every graph transition must pass the Lean checks. The independent computation and archived logs are outside this trust boundary.

The two showcase files share the definitions. To prepare an independent statement-only challenge for [Comparator](comparator.json), run `python3 -B scripts/challenge.py`. The optional generated file has a single blank proof. It is outside the build and is never imported by the solution.

## Replaying the independent computation

With a C++20 compiler and a Python environment containing the [pinned packages](Certificates/Reference/reduction/requirements.txt), run

```sh
cd Certificates/Reference
bash smaller/verify.sh 8
```

The [Worldstream run](Certificates/Reports/Reference.txt) took 6 minutes 58 seconds with eight workers, including the refined energy enclosure. This timing is for the independent proof.

## Related projects

The organization follows [Thomson-13-Points](https://github.com/lukasliehr/Thomson-13-Points) and [Thomson-14-Points](https://github.com/lukasliehr/Thomson-14-Points). The numerical layer adapts [Lean4CAP](https://github.com/lukasliehr/Lean4CAP), including packed polynomial arithmetic, Gram-factor checks and univariate sign certificates. See [LeanCode](LeanCode/README.md) for source revisions and changes.
