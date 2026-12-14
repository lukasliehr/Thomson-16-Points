# Audit of the sixteen-point Thomson proof

14 December 2026. **I found one incorrect arithmetic comparison and corrected it. I found no open graph case, unverified leaf, or remaining mathematical gap in the proof I reviewed.** This is an ordinary computer-assisted proof subject to the correctness of its arguments and verification software. These checks do not constitute a formalization or independent human peer review.

## What changed

The earlier [local proof, §2](../reduction/PROOF.md) bounded the third derivative of one pair by an expression it evaluated as at most 530. The expression is
$$
60\cdot 2^3 + 3\cdot4\cdot 2\cdot 2+ 2\cdot 2 = 532 .
$$
The original verifier hardcoded 530. Its success could not catch this error. The revised [local checker](../reduction/local.py) evaluates the chain-rule expression and the supporting derivative bounds in rational arithmetic. The corrected uniform lower bound for the Hessian on the slice is
$$
\frac{8}{25}-15\cdot532\cdot10^{-5} = \frac{1201}{5000}=0.2402>0.2.
$$
This suffices for all downstream uses. One could also keep 530 by using $24/(4/5)^4<59$ for the third derivative of the inverse norm. The revision uses 532 throughout. No energy certificate, graph, proof tree, or radius changed.

I verified the [original archive hash](archive.log) and ran the complete verifier from a fresh extraction using ten workers. [Full replay](unpacked-replay.log). The digest of the original tar was `540480ebd004b4b3e8d5eb55a484a38205ab497ffcdc00b6e20b8591f6cf6d63`. I reran the [corrected local checker, including the inner certificate, and the final identification](corrected-local.log). These are the only proof computations that import the changed local code. The comparison with the original manifest checks that the rest of the proof inputs and verifier programs are unchanged. The optional cross-checks below are separate from the main replay. They use the actual packaged evidence.

## Alternative graph coverage

I used [plantri 5.8 from the authors](https://users.cecs.anu.edu.au/~bdm/plantri/) as a separate graph generator. Its [manual](https://users.cecs.anu.edu.au/~bdm/plantri/plantri-guide.txt) describes the general plane graph options and the planar code format. The generation procedures bypass the project's root choice, hole scheduling, closure propagation and partial-graph pruning.

| Conditions on the generator | Generated | After maximum degree six | After all count tests | Forbidden injections | Matched to the energy list |
|---|---:|---:|---:|---:|---:|
| [4-connected](all-maps.log) | 14,193,648 | 4,542,866 | 1,534,046 | 1,480,256 | 53,790 |
| [Connected](connected.log) | 33,662,013 | 7,949,881 | 1,859,359 | 1,805,569 | 53,790 |

Both runs use simple plane graphs with 16 vertices, minimum degree at least four, and 36 through 42 edges. No face-size option is passed to the generator. [filter.cpp](filter.cpp) recomputes the degrees, triangle number and the bounds of §3 of [the global proof](../smaller/PROOF.md). [coverage.cpp](coverage.cpp) independently reads the adjacency matrices and checks explicit isomorphisms to the list of 53,765 other graphs plus 25 named graphs. Every one occurred exactly once. On other rows it uses the project's general matching helper only to suggest an injection. The audit checks distinct images, every adjacency and nonadjacency, and equality of ambient and pattern degrees at each required closed vertex. The last condition ensures there is no neighbor outside the image. A missed match fails the test. The connected run also admits the verified separator patterns as individual forbidden injections. No separator recursion is needed in this comparison.

**Why mere connectivity suffices for the second check.** The no-crossing argument needs the sublevel separation, empty triangles and stationarity, independently of the link table or any connectivity claim. In a simple embedded graph of minimum degree four satisfying those geometric facts every 3-cycle is facial on its empty short side. All other faces have total boundary length at least four, counting every occurrence, even if a walk repeats an edge. A walk of length one or two would require a loop, parallel edges or a vertex of degree one. If $c$ is the number of components, the number of regions is $f=m-15+c$. Hence $2m\ge 4f-T_3$ and
$$
H=T_3-2m+56\ge4(c-1).
$$
The count certificate gives $H\le1$, so $c=1$. Each edge has at most two common neighbors because each produces a triangular face incident with it. The stronger count tests therefore also apply without invoking four-connectivity.

**Short check on the extreme degrees.** Around any vertex in a crossing-free graph with facial triangles, a contact between two neighbors must join consecutive neighbors in circular order. Choose any eight if at least eight exist. Their induced edges are contained in an eight-cycle. If the cycle is missing an edge, order along the resulting path and take positions 1, 3, 5, 7 and 8. Among these five at most one edge occurs. If the cycle is full, take seven consecutive neighbors, which give a seven-vertex path. The three cones are excluded respectively by the [open witnesses](../reduction/link-witnesses.txt) ending in `82082081f`, `820830a1f`, and `848891a2c4c8b07f`. [degree.py](degree.py) checks this on all 256 masks, plus all four closed stars of degrees zero through two. [Output](degrees.log). The existing degree-three and degree-seven inequalities complete the argument. This provides a cross-check independent of the project's link generation.

The comparisons still use the same analytic inequalities, including the exact energy witnesses for the forbidden patterns. The main proof has no dependency on plantri.

## Other independent checks

* [Box unions](boxes.py). I divided each of the 120 coordinate intervals at all relevant rational endpoints and represented the remaining elementary intervals by bitsets. To lie outside a closed box a product must miss that box in some coordinate. Propagate any forced coordinate choice and branch exhaustively on the remaining disjunctions. The closed elementary intervals cover their endpoints. In logical terms one assigns each coordinate a closed elementary interval and requires the product of those intervals to be contained in some image. This checks the candidate directly with its two near images and all outer images, without the intermediate nested hulls. It also checks the 23 other graph covers. The separate g012 bound applies to the whole graph. [Output](direct-boxes.log).
* [Final energy stage](energy.py). I wrote a second parser for the ten proof streams, starting from the graph rows and slab intervals. It reconstructs the pair bounds, reads both branches at every split and checks that every key is used exactly once. For the polynomial ratio underlying [the zonal bound](../smaller/zonal/README.md), I used 32 segments for all domains and interpolated $1,-2rP_j(1-r^2/2),r$ at 13 equidistant points on each segment over the rationals. Degree 12 is sufficient since the true degrees are at most 11. I inverted the Bernstein evaluation matrix exactly and enclosed each ratio to a grid of $2^{-36}$. [The new kernel](energy.cpp) chooses the lower or upper endpoint according to the sign of each dot product of the integer factors, sums in signed 128-bit arithmetic and compares directly to $92.911655303$. It was compiled with undefined-behavior checks enabled. [All 263,418 inequalities passed](new-energy.log). The lowest bound rounded down to twelve places was 92.911664565527. Varying the Bernstein degree, precision and subdivision changes the bounds.
* [Local calculation](local_root.py). The archived calculation tests an augmented ambient Hessian with 48 pivots. I instead formed a pair of orthonormal tangent directions at every reference point. In this basis $D^2(f\circ t)=3r^{-5}Dt\otimes Dt+r^{-3}D^2t$, with $D^2t$ having diagonal blocks $-tI$ and off-diagonal entries given by dot products of the two tangent bases. I subtracted $8/25$ times the identity and added the squared rotation constraint, zero on the slice. All 32 Cholesky pivots were positive using 540-bit Arb ball arithmetic. The [same check](local-root.log) verified the centers of the 120 penalty polynomials, chart clearance, gradients and the energy enclosure independently of the fixed-point code. The sharp inner inequality itself still uses the archived typed verifier.

## Reproduction

Run in the N16 root with the [verification dependencies](../smaller/README.md). The full verifier does not call any of the following optional checks.

```bash
python3 -B recheck/degree.py
python3 -B recheck/local_root.py
python3 -B recheck/boxes.py
bash recheck/energy.sh
bash recheck/plane.sh /absolute/path/to/plantri.c 6
bash recheck/connected.sh /absolute/path/to/plantri.c 5
```

Only the last two commands require the external C source. The SHA-256 of `plantri.c` from the authors' version 5.8 distribution used here is `3f70de5a3cacc78b2ed25b6a257588da94a518d8ae1dae74bcd0bf259cea07e8`. The external source is not redistributed.
