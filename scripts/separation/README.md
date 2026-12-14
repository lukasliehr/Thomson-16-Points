# Pair and degree bounds in Lean

From the project root, with the Lean toolchain and mathlib revision in the project configuration, run

```bash
bash scripts/separation/build.sh 2
```

The optional argument sets the maximum number of gap intervals built together. The driver finishes with `lake build N16.Separation.Gap`, which imports the two separation theorems. Each statement is guarded by `#print axioms` and `#guard_msgs`. Lean checks the concrete computations by `decide +kernel`. A full build from scratch can use several GiB per concurrent certificate module. To check a single interval, use e.g. `lake build N16.Separation.BandAa`. The sixteen module names appear in [Gap.lean](../../LeanCode/N16/Separation/Gap.lean).

All three statements use distinct unit vectors in real dimension three and the unordered Coulomb sum bounded by $92911655303/10^9$.

* [N16.Separation.initial](../../LeanCode/N16/Separation/Initial.lean) gives $t_{ij}<4/5$ for distinct labels.
* [N16.Separation.stationary](../../LeanCode/N16/Separation/Stationary.lean) gives $t_{ij}<717/1000$ in equilibrium.
* [N16.Separation.noCommonGap](../../LeanCode/N16/Separation/Gap.lean) gives $t_{ij}<-3/20$ or $t_{ij}>1/2$ in equilibrium when every third point has product at most $3/10$ with at least one of the marked points. The lower or upper contact designation at the threshold can therefore be used in a closed box.

Here equilibrium is [Balanced](../../LeanCode/N16/Separation/Pair.lean). The scalar force theorem `N16.stationarity_inner` from [Minimizer.lean](../../LeanCode/N16/Minimizer.lean) supplies it for a global minimizer.

## What is checked

For the initial inequality the coefficient list is the exact decimal input of [initial.py](../../Certificates/Reference/reduction/degree/initial.py). After clearing a common denominator, a signed Kronecker evaluation checks an expansion of the nonconstant part in 70 circular kernels. The bound on coefficient mass rules out any carry between distinct monomials. The two sign conditions use the CAP univariate checker on $[-1,1)$ and the marked-pair interval starting at $4/5$. The inequality with a marked pair gives the lower bound $92.91243881$.

For a marked pair $X,Y$, take the fourteen other charges as one group. In a frame along $X+Y$ and $X-Y$, complete a square in each circular harmonic. The shift in a mode of even angular order is rescaled by powers of the lengths of those two axes. The doubling recurrence removes the square roots from the linear term. [Completion.lean](../../LeanCode/N16/Separation/Completion.lean) proves the resulting sum inequality. Combining it with the projected forces leaves a scalar polynomial in $r=|X-z|, s=|Y-z|$ and $t=X\cdot Y$. In [Criterion.lean](../../LeanCode/N16/Separation/Criterion.lean), an affine bound for the marked-pair energy follows from $(w |X-Y|-1)^2(w|X-Y|+2)\ge 0$. The polynomial has had the strictly positive chord and scale factors cleared.

The two separation certificates cover $[0.76,0.8)$ and $[0.717,0.76)$ in succession. The proof uses the current cutoff for the other two chords in each interval. For the gap certificate, one chord is at least $\sqrt{7/5}$. [GapBase.lean](../../LeanCode/N16/Separation/GapBase.lean) proves the symmetry that lets the checker place that chord first, independently for each remaining point. The last of the 16 gap intervals extends to $0.5001$ so the closed boundary $0.5$ is included.

A certificate supplies 22 bivariate polynomial layers. Their positive combination uses powers of the distances from the left and right endpoints in $t$. The reconstructed polynomial is checked at 23 distinct integer arguments using exact bivariate Kronecker evaluation. A verified degree bound turns those equalities into the polynomial identity at every real argument. Every leaf in a subdivision tree uses the projective coordinates $(l+hZ)/(d+dZ)$, $Z\ge0$, for the corresponding half-open chord interval. The checker verifies nonnegativity of the coefficients after subtracting one from the cleared numerator. It checks every leaf, both children of every split, and the complete reconstruction. [BigPositive.lean](../../LeanCode/N16/Separation/BigPositive.lean) excludes a borrow between slots and [LayerSound.lean](../../LeanCode/N16/Separation/LayerSound.lean) proves the optimized evaluation agrees with the mathematical expressions.

| Scope | Pair-product intervals | Terminal chord rectangles across all layers |
|---|---:|---:|
| Upper stationary cutoff | 2 | 652 |
| No common contact | 16 | 4,932 |

## Reproducing the input data

No Python or solver is required for verification. The two initial inputs can be regenerated with `python3 -B Certificates/Separation/generate.py`. The remaining source files can be reproduced and checked byte for byte with the standard library alone.

```bash
python3 -B scripts/separation/regenerate.py
```

The command uses a scratch directory by default. The optional `--write` flag replaces the 71 generated files. The inputs are [upper.json](upper.json), [separation.json](../../Certificates/Reference/smaller/stationary/separation.json), and [gap.json](gap.json). The latter stores the small rational coefficients before constructing or subdividing the bivariate polynomials.

For discovery, [robust_probe.py](robust_probe.py) maximizes a shared lower bound at three marked-pair products in each interval. It uses Python with NumPy, SciPy and Clarabel. The harmonic coefficients seen in each frame are related by their exact target scaling. The search fits one witness across the three products, then the generator subdivides intervals whose proposed witnesses fail. Floating choices influence the amount of arithmetic. The implication from each check to a continuum inequality is proved in Lean.

## Degree exclusions

Run `bash scripts/separation/stars.sh` after the pair bounds and the analytic prerequisites. This builds the degree-24 links one at a time to limit peak memory. Its optional argument controls the number of subdivision trees built together. A single link can need over 10 GiB of RAM.

For a minimizer, [Star.lean](../../LeanCode/N16/Separation/Star.lean) partitions the labels into the vertex, its neighbours, and the remaining labels. Equality at $3/10$ counts as a neighbour. The stationary cutoff gives the common upper endpoint $717/1000$. No assumptions on the edges among the neighbours enter these two exclusions.

* [Degree7.lean](../../LeanCode/N16/Separation/Degree7.lean) proves `N16.Minimum.not_seven`. The degree-16 typed bound uses sparse sums of squares and the standard circular kernel. Omitting zero rows, columns and blocks shortens the data. The ordinary CAP weight checker verifies each retained factor in its indicated degree.
* [Degree3.lean](../../LeanCode/N16/Separation/Degree3.lean) proves `N16.Minimum.not_three`. Its exact input is the three-class witness from [d3.json](../../Certificates/Reference/reduction/certs/d3.json), rebased to dyadic monomial coefficients. The two-point term uses orders 1 to 12 with the scalar trace charged once. The pair minorant, including this term, has degree 24. [Star3Bridge.lean](../../LeanCode/N16/Separation/Star3Bridge.lean) relates each of the seven inequalities to a pair of certified Bernstein nets on the unit cube. The net checks have 61,600 terminal boxes in total.

### The Bernstein check

At each node the arrays give lower bounds for the polynomial and the negative of the Gram determinant. A leaf checks their nonnegative linear combination coefficient by coefficient, with strictly positive weight on the first polynomial. This proves the claimed sign wherever the determinant is nonnegative. At a fork the verifier performs midpoint de Casteljau subdivision in one coordinate, rounding every average down. The proof of the digit bounds prevents carries between adjacent entries. The proof of [Net.sound](../../LeanCode/N16/Separation/Net/Sound.lean) includes both children and the shared boundary.

The search estimates degree-12 controls on smaller boxes using a pseudoinverse. [Net.Elevate.transfer](../../LeanCode/N16/Separation/Net/Reduce.lean) checks that the proposed nets are lower bounds by elevating them to degree 24 with binomial convolution. It compares all coefficients using integer arithmetic. [Net.Verified.good](../../LeanCode/N16/Separation/Net/Main.lean) combines the degree changes, forks and terminal certificates. Only the Lean data and the proof modules are needed for verification.

### Regenerating the degree data

The Python tools use NumPy, SciPy, gmpy2 and python-flint. The C++20 program proposes subdivision trees. Run the following in the project root to regenerate the data, replacing the corresponding generated Lean files.

```bash
python3 -B scripts/separation/star.py 7 --write
g++ -std=c++20 -O3 scripts/separation/net.cpp -o /tmp/n16-net
python3 -B scripts/separation/degree3.py base
python3 -B scripts/separation/degree3.py /tmp/n16-net
python3 -B scripts/separation/degree3.py link
```

The second and third degree-three commands accept optional triple names such as `011` and `222` after the executable path or `link`. For a byte comparison of the degree-seven source, omit `--write`. Regenerating the degree-three projections on a different numerical library may produce different proposal data. Re-run the Lean check on any regenerated files.
