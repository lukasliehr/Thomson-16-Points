# Global argument for sixteen charges on the two-sphere

This is a computer-assisted proof manuscript. Its finite checks, including the actual certificates, are part of the argument. [Verification guide](README.md) · [Five-degree energy bound](zonal/README.md) · [Status](../SMALLER.md)

## 1. Statement

For $X=(x_1,\ldots,x_{16})\in(S^2)^{16}$ set
$$
 E(X)=\sum_{1\le i<j\le16}\frac{1}{\|x_i-x_j\|}.
$$
Give a collision infinite energy. Let $T$ consist of the twelve rotations given by cyclic coordinate permutations followed by sign changes whose product is one. Let $A$ be the four normalized sign vectors whose signs have product one. Write $\widehat w=w/\|w\|$.

**Claim.** The minimum is attained, up to orthogonal transformations and permutations of the labels, only at
$$
 X_*=A\ \cup\ T\widehat{(1,u_*,v_*)}.
$$
The exact choice of the parameters is specified by the unique local root in §2. Numerically $u_*=0.368188624547887\ldots$, $v_*=-0.267416355433705\ldots$. The orthogonal symmetry group is precisely $T$. In particular the two mirror images are inequivalent under proper rotations alone. If $b$ is the following exact decimal, the minimum is strictly between $b$ and $b+10^{-100}$.

```text
92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646
```

This statement concerns all configurations of sixteen distinct points on the unit sphere, without a prescribed contact graph, symmetry class, or minimum separation.

## 2. Upper bound, local root, and the candidate graph

A minimum exists by compactness and lower semicontinuity. An explicit configuration with finite energy excludes collisions at a minimum. A minimizer is therefore a smooth critical point of the energy on the product of spheres.

Use the reference $P$, rotation slice $V$, chart $X(h)$ and function $F(h)=E(X(h))$ in [§2 of the local proof](../reduction/PROOF.md). The reference uses the exact decimal input
$$
 (u,v)=(0.36818862454788703962,-0.26741635543370547561).
$$
The fixed-point interval calculation gives $E(P)<U=92.911655302545$. We can use the more convenient cutoff $U_0=92.911655303$ for global exclusions. On the radius $10^{-5}$ ball in the 29-dimensional slice, $D^2F\succ(1/5)I$ and $\|DF(0)\|<7\cdot10^{-16}$. The boundary has greater energy than the center. Denote the unique interior minimizer on this ball by $h_*$ and put $X_*=X(h_*)$.

The symmetry argument there forces the four axis points to stay on their axes, and the other twelve points to form a single $T$-orbit. Choose its member close to $\widehat{(1,u,v)}$. The ratios of its second and third coordinates to the first are $u_*,v_*$. This defines the configuration without a numerical equation-solving assumption.

Join labels when $t_{ij}=x_i\cdot x_j\ge3/10$. For the candidate graph the rational box cover, including all necessary relabelings, and 96 strict energy bounds leave only the inner box up to relabeling. The verified inner inequality is
$$
 E(Y)-0.003\sum_{i<j}(t_{ij}(Y)-\tau_{ij})^2\ge B>92.91165530254478.
$$
Its centers are within $10^{-12}$ of the corresponding reference products. Hence if $E(Y)\le U$, the norm of the off-diagonal differences, counting pairs once, is below $8.600011\cdot10^{-6}$. The Gram comparison and orthogonal alignment in [the local proof](../reduction/PROOF.md) put $Y$ in the chart ball. The exact conclusion in this graph is $E(Y)\ge E(X_*)$ with equality only at a copy of $X_*$. Below, we show that a global minimizer must have this graph.

## 3. Necessary structure at a minimizer

All statements in this section are used only for a global minimizer. This is important because some of the stronger conclusions require zero tangential gradient. It suffices to classify minimizers to prove the universal lower bound.

1. [The sublevel argument, §§3–5 and §7](../reduction/PROOF.md), gives $t_{ij}<19/25$, degree range $4,5,6$, a finite table of allowed links, and four-vertex-connectivity. In the shorter-arc drawing every contact triangle is empty and any crossing produces a four-clique. These stages are replayed by [verify.sh](../reduction/verify.sh) and [connectivity.sh](../reduction/connectivity.sh). We do not need the earlier entire eleven-label enumeration.
2. [The stationary pair argument](stationary/README.md) gives $t_{ij}<717/1000$. If two labels have no common contact, $t_{ij}<-3/20$ or $t_{ij}>1/2$. For the marked pair $X,Y$, take the directional derivative in the two tangent directions $Y-tX,X-tY$. Its vanishing supplies an equality that can be added to the energy. On the other fourteen charges complete harmonic squares and verify the resulting polynomial lower bound on rectangles. The checker uses rational endpoint comparisons, integer square roots and Bernstein subdivision.
3. [The crossing proof, §§1–3](bounds/README.md), rules out the four-clique itself. A four-clique would be a convex quadrilateral with both diagonals crossing. If $s_i$ are its sides, $u,v$ the two diagonals, in dot-product coordinates, and $p=13/20$, then geometry gives
   $$
   G=\sum_{i=1}^4(s_i-p+\tfrac{25}{16}(s_i-p)^2)-p(u+v-3/5)\ge0.
   $$
   The checked inequality gives $E\ge E-\mu G>92.9130011337$ with $\mu\ge0$ at stationarity. This contradicts the upper bound. Thus the geometric contact graph is planar.
4. Every 3-cycle is now a face. Four-connectivity gives simple induced facial cycles. For completeness, an edge joining two nonconsecutive vertices of a face, together with a path between them through the interior of the face, would give a Jordan curve separating the two boundary arcs after deletion of the endpoints. This contradicts connectivity. Write $m$ for the number of edges, $T_3$ for the number of triangles and $n_4$ for the number of vertices of degree four. Euler's formula gives
   $$
   H=T_3-2m+56=\sum_{F:\,|F|\ge4}(|F|-4).
   $$
   [The count inequalities, §§4–5](bounds/README.md), give $36\le m\le42$ including the planar upper bound, $H\le1$, and $n_4\le9$. All nontriangular faces are therefore quadrilaterals with at most one pentagon. If $H=1$, then $37\le m\le40$ and $n_4\le8$. The final conditional bounds used after enumeration are shown below.

| Maximum $n_4$ | $m=36$ | 37 | 38 | 39 | 40 | 41 | 42 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $H=0$ | 9 | 8 | 7 | 7 | 6 | 5 | 4 |
| $H=1$ | impossible | 6 | 6 | 5 | 4 | impossible | impossible |

The [typed inequality](../exact/STATEMENT.md) underlying the older exclusion format and the [degree certificate proof](../reduction/PROOF.md) are used throughout these steps. The nonzero added terms in the stationary and count arguments have the signs or identities given in their respective derivations. The ordinary exclusions used as graph premises are separately checked for **zero** added potential.

## 4. Finite graph coverage

Choose an extremal root by the score in [the direct planar proof](maps/planar/README.md). If a vertex has degree $d$ and its neighbors have degrees $l_j$ in the link, its score is
$$
 100d+\tfrac12\sum_j(l_j^2-10l_j).
$$
Minimize this, then maximize the sum of degrees of its neighbors among ties. Each edge can belong to at most two triangles. Thus $0\le l_j\le2$, so the score lies between $92d$ and $100d$. There is a vertex of degree at most five, whence this root has degree four or five. After the four-clique exclusion the link table gives exactly ten initial closed stars. This step makes no assumption that a vertex is fixed by a symmetry.

Start inside the prescribed graph at a triangle, whose one side is empty. Insert the remaining prescribed vertices, then extend the open neighborhoods. In a true drawing the next vertex with an old neighbor must lie in one hole. Attach its spokes to distinct old boundary labels in cyclic order, allowing repeated vertex occurrences on a boundary walk. An adjacent pair of old neighbors must occupy a boundary step, since its triangle with the new vertex is a face. An occupied hole must have at least four distinct open boundary labels, or deleting these labels separates the new component from the closed root. These facts, link and degree budgets, the root rule, the bounds on final faces and checked forbidden patterns are the pruning rules. The detailed coverage argument is in [the planar proof](maps/planar/README.md) and its [insertion lemma](maps/README.md).

A forbidden pattern encodes induced adjacencies, induced nonadjacencies and a set of vertices whose entire neighborhoods are present. A positive match checks all these conditions. It transfers an energy exclusion because the remaining points can be assigned to the free class of the pattern. The direct computation supplies exactly 6,132 such premises, partitioned into [531](maps/planar/results/local.txt) and [5,601](maps/planar/results/archived.txt). Both parts are checked arithmetically. Eliminating a key by a hash collision alone would be unsound. Here the representation merged at completion is the full relabeled adjacency matrix, compared for equality.

The replay starts at the ten stars and produces [68,205 complete keys](maps/planar/results/graphs.txt.gz). This is an overcover. Realizability of any particular key is unnecessary. [partition.py](partition.py) recomputes the counts, applies the last table and verifies the relabelings to the top-level boxes. In particular it uses the final candidate hull in its actual labeling. There are 53,790 keys after removing 14,415 by the stronger counts.

## 5. Excluding all alternatives

The partition identifies 25 keys with pre-existing graph cells. The candidate uses §2. For the other 24 keys the following exhaustive split applies.

* On g012 the stationary product bounds give a single [whole-graph certificate](top/certs/g012-tighter.cert.json.gz), with verified lower bound at least $92.911975436314506$.
* For the other 23 graphs, [verify.py](top/verify.py) checks that the rational cell covers, with images under graph automorphisms, include every product tuple of the graph cell. Fifty cells have ordinary verified lower bounds strictly above $U_0$. The ten [remaining slab names](results/required-top.txt) are exactly the complement in these covers. Their intersections with the stationary product bounds are verified by the trees in [the last test](zonal/README.md).

The other [53,765 keys](results/full-graphs.txt.gz) go directly to the same test. For each box and five matrices $Z_l=F_l^T F_l$ the addition formula gives
$$
 E\ge-\sum_{l=1}^5\operatorname{tr}Z_l+
  \sum_{i<j}\min_{r\in I_{ij}}
  \left[\frac1r-2\sum_{l=1}^5(Z_l)_{ij}P_l(1-r^2/2)\right].
$$
The checked matrices have only 21 rows of factors altogether. The lower bounds are obtained in exact arithmetic on the full chord intervals. Every division of an interval is recorded as a binary split with both children verified. [finish.py](zonal/finish.py) rejects missing cases as well as insufficient bounds. It checks 170,997 leaf inequalities on unlisted graphs and 92,421 on the ten slabs. Each is strictly above $U_0$. The classification never infers an energy inequality from a failed search, a small numerical error estimate, or the absence of a graph in a sample.

This leaves only the candidate graph for an arbitrary minimizer. By §2 the global minimum is $E(X_*)$ and equality is unique modulo $O(3)$ and relabeling.

## 6. Identifying the symmetry and the energy interval

The small [identification check](identify.py) uses a second explicit reference $Y$ of the same form as $P$, with longer rational inputs. It checks the coordinates differ from those of $P$ by less than $10^{-18}$ each. The two tuples are equivariant with respect to the same tetrahedral action, so $P^T Y$ commutes with the even sign changes and cyclic permutations. It is scalar, in particular symmetric. The tangent projections of $Y$ at $P$ therefore satisfy the rotation-slice equation and give $h_Y$ strictly inside the chart ball.

The interval calculations at common denominator $10^{140}$ prove that every component of the spherical gradient at $Y$ has magnitude less than $10^{-100}$. Its Euclidean norm is below $7\cdot10^{-100}$. Since the chart derivative has operator norm at most $1.01$, $\|DF(h_Y)\|<8\cdot10^{-100}$. Strong convexity and minimization of the supporting quadratic give
$$
 E(Y)-\tfrac52(8\cdot10^{-100})^2\le E(X_*)\le E(Y).
$$
The exact enclosure of $E(Y)$ with this loss lies strictly inside the interval in §1. The computation does not need a claim that the input decimals solve any equation exactly.

All pair products of $Y$ clear the endpoints of its candidate contact cell by more than $1/10$. The same edge decisions hold at $X_*$ since both tuples are within the small chart neighborhood. Exactly the four axis points have degree six. Any orthogonal symmetry must permute these four points. Their orthogonal stabilizer consists of coordinate permutations and sign changes with product one. Indeed these 24 transformations give distinct permutations of a spanning tetrahedron. The absolute coordinates of the off-axis representative at $Y$ differ by more than $1/12$ and remain distinct at $X_*$. Odd coordinate permutations take its ordered absolute values outside the three cyclic orders occurring in the orbit. This rules out every orientation-reversing symmetry and completes the symmetry assertion in §1.
