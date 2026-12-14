# A reduced route for sixteen charges on the unit sphere

14 December 2026. Partial result. Here an exclusion applies to potential global minimizers. The global list of remaining graphs is open.

## 1. Scope and normalization

Write $t_{ij}=x_i\cdot x_j$, $f(t)=(2-2t)^{-1/2}$ and $E=\sum_{i<j}f(t_{ij})$. A global minimizer exists by compactness, with infinite energy assigned at a collision. Use $U=92.911655302545$ for the upper bound proved below and $U_0=92.911655303$ for the looser threshold used by most exclusions.

We prove $t_{ij}<b=19/25$ for **every** configuration with $E\le U_0$ in §5 below. Thus the owner's previous (SEP) theorem for stable stationary configurations is no longer needed. Define the contact graph by $t_{ij}\ge a=3/10$. Every interval proof allows equality on either side of the threshold.

The small certificates and the larger candidate-cell certificates use [the existing exact inequality](../exact/STATEMENT.md). In particular the rational bound applies to the energy **plus** the polynomial printed in each pair record. We check zero coefficients on exclusions for ordinary energy, the full penalty identity on the inner box and the exact linear coefficients on the two four-point inequalities. Solver status is never a hypothesis.

## 2. A self-contained local conclusion

The explicit reference $P$ consists of the four normalized sign vectors with product of signs one and the twelve images of the normalization of $(1,u,v)$ under cyclic coordinate permutations and those same sign changes. Take the following decimals exactly.

$$
u=0.36818862454788703962,\qquad v=-0.26741635543370547561 .
$$

Write $p_i$ for its rows. The permutation in [local.py](local.py) fixes the labels used by the inner certificate. Directly by sign cancellation and cyclic permutation, $P^TP=(16/3)I$. We define the exact candidate by the local minimization below. The reference itself need not be exactly stationary.

### The slice

Put $\rho=10^{-5}$ and use the linear space
$$
V=\{h\in(\mathbb R^3)^{16}: h_i\perp p_i,\quad \sum_i p_i\times h_i=0\},
\qquad X_i(h)=p_i\sqrt{1-\|h_i\|^2}+h_i .
$$
Infinitesimal rotations of $P$ have three independent tangent directions. Their orthogonal complement in the tangent space is precisely $V$, of dimension 29. All norms on tuples here are Euclidean.

Let $F(h)=E(X(h))$. The fixed point interval calculation in local.py uses denominator $10^{38}$, outward integer divisions and integer square roots. It proves
$$
 E(P)<U,\qquad \min_{i<j}|p_i-p_j|>0.82,\qquad
 \|DF(0)\|<7\cdot10^{-16},\qquad D^2F(0)|_V> (8/25) I .
$$
For the last check, let $G_i$ and $H$ be the ambient gradient blocks and Hessian of $E$ at $P$. The Hessian per difference vector $z$ is $3zz^T/|z|^5-I/|z|^3$. The interval checker takes the 48 positive pivots of
$$
 H-\operatorname{diag}_i((p_i\cdot G_i+8/25)I)
  +1024\operatorname{diag}_i(p_ip_i^T)+R^TR,\qquad Rh=\sum_i p_i\times h_i.
$$
Both added squares vanish on $V$. The normal gradient correction follows by twice differentiating $X$. Each component of the projected tangent gradient is bounded by $10^{-16}$.

### Quantitative neighborhood

For $\|h\|\le\rho$ write $s=\sqrt{1-\|h_i\|^2}\ge 99/100$. The first three derivative norms of $X_i$ on its block are bounded respectively by
$$
 1+\rho/s\le1.01,\qquad
 1/s+\rho^2/s^3\le2,\qquad
 3\rho/s^3+3\rho^3/s^5\le1 .
$$
For $z=X_i-X_j$ the corresponding norms on the two-block space are all bounded by $2$. For the first derivative use $1.01\sqrt2<2$. For the second, the sum of products of two block norms is bounded by the product of the two-block norms by Cauchy-Schwarz. For the third, first bound one block norm by its two-block norm. Also $|z|>0.82-4\rho>4/5$.

For $g(z)=1/|z|$, the first three derivative norms are at most $|z|^{-2}$, $2|z|^{-3}$, $24|z|^{-4}$, hence below $2,4,60$. Indeed the Hessian has radial eigenvalue $2|z|^{-3}$ and tangential eigenvalue $-|z|^{-3}$. Its derivative has three terms each bounded by $3|z|^{-4}$ on unit inputs and one bounded by $15|z|^{-4}$. The third-order chain rule for a pair therefore gives
$$
 \|D^3(g\circ z)\|\le 60\cdot2^3+3\cdot4\cdot2\cdot2+2\cdot2=532.
$$
For unit directions $a,b,c$, write $a_{ij}$ for the restriction to blocks $i,j$, and similarly for $b,c$. Since $\sum_{i<j}\|a_{ij}\|^2=15$ and $\|c_{ij}\|\le1$, we have $\sum_{i<j}\|a_{ij}\|\|b_{ij}\|\|c_{ij}\|\le15$. Integrating the third derivative on the segment from zero to $h$ yields
$$
 D^2F(h)|_V\succeq (8/25-15\cdot532\rho)I = (1201/5000)I > (1/5)I .
$$
On the boundary $F(h)-F(0)\ge\rho^2/10-7\cdot10^{-16}\rho>0$. There is exactly one critical point $h_*$ in the ball, its interior minimizer. Also $\|h_*\|\le 5\|DF(0)\|$. Put $X_*=X(h_*)$.

Simultaneous tetrahedral rotations and induced label permutations preserve the slice, $P$, and $F$. Uniqueness forces $X_*$ to be fixed by all of them. The four axis points remain fixed by their order-three stabilizers, the other twelve are a single orbit. This identifies the chiral tetrahedral candidate, with both spatial orientations allowed. It is also a full critical point. Indeed tangent vectors from the slice at $X_*$ and infinitesimal rotations span the tangent space. In detail the slice directions satisfy $R\,DX(h_*)k=0$ and $DX$ is injective by tangent projection onto the planes of the $p_i$. On rotation directions $\omega\times X_i$ the map $R$ at $P$ is $(32/3)I$ by the tight frame identity, and its change in operator norm is at most $\sum_i|X_i-p_i|\le8\rho$. Thus it is invertible there. The same slice proof identifies any stationary root of the two-parameter family sufficiently close to $P$ after alignment. No externally asserted radius of uniqueness is used.

### The bridge from the inner certificate

[local.py](local.py) with the option `--inner` directly invokes [check16.py](../exact/check16.py) on the sharp file `near-r-30-d120-b120-D6-c0030.cert.json.gz`. It checks against the actual box $N^+$ and reads the exact rational added polynomials. It proves
$$
 E(Y)-\tfrac3{1000}\sum_{i<j}(t_{ij}-\tau_{ij})^2\ge B>92.91165530254478,
 \qquad \max_{i<j}|p_i\cdot p_j-\tau_{ij}|<10^{-12}.
$$
Every endpoint of the box is more than $1/100$ from the reference value. If $E(Y)\le U$, the norm of the off-diagonal differences from $P$, counted once per pair, is at most
$\sqrt{(U-B)/(3/1000)}+\sqrt{120}\cdot10^{-12}<8.600011\cdot10^{-6}$.

Choose the alignment of $Y$ for which $P^TY$ is symmetric positive semidefinite by a singular value decomposition. Write $D=Y-P$, $A=D^TP$, $M=D^TD$ and $C=P^TP$. Then $A$ is symmetric and $A\succeq-C$. The elementary Gram comparison of [STRATEGY.md, §10.11](../STRATEGY.md) gives
$$
 \|YY^T-PP^T\|_F^2
 =\operatorname{tr}(M+\sqrt2 A)^2+
   \operatorname{tr} M\big((4-2\sqrt2)A+2C\big)
 \ge 2(\sqrt2-1)(16/3)\|D\|_F^2 .
$$
Since the left side is twice the single-count norm squared, the aligned tuple has $\|D\|_F<\rho$. Its tangent projections $h_i=y_i-(p_i\cdot y_i)p_i$ have norm at most $\|D\|_F$, the radial signs are positive, and $Rh=0$ by symmetry of $P^TY$. Thus $F(h)\ge F(h_*)$ with equality only at $h_*$. The reference and $X_*$ are both in the inner box by the verified clearance.

### A closed branch of the global problem

[outer.py](outer.py) first checks the rational cover of the candidate graph cell, including all relabelings, with [covercheck.py](../top30/covercheck.py). It then verifies each of the 96 exclusion inequalities in exact arithmetic, matching its intervals to that very cover. They are all strictly above $U_0$. Consequently any configuration subject to $t_{ij}\le b$ with the candidate contact graph is either above $U$ or has, after relabeling, energy at least $E(X_*)$ with equality only up to congruence. This statement does not assume stationarity. It gives the entire candidate branch, leaving the global graph selection problem.

The stored outer witnesses were made by removing columns of small norm from the factors of squares and rounding the remaining entries and shares. Arbitrary such changes leave valid squares. Every residual is still charged by the exact checker, so the correctness of [compact.py](compact.py) is immaterial. The savings in bytes are measured separately from savings in numbers of solves.

## 3. Two four-point inequalities and the resulting plane maps

Here and below suppose $E\le U_0$ and all distinct products are at most $b$. Draw contacts by their minor great-circle arcs. No vertex is on the interior of a contact arc since $2\arccos b>\arccos a$ (equivalently $2b^2-1<a$). Distinct incident edges cannot overlap.

**Lemma 1.** If the arcs $02,13$ cross, all six pairs of the four vertices are contacts.

**Proof.** If a side is missing, number the four endpoints so that $01$ is missing. At the intersection the two positive spans meet. Thus some nonzero nonnegative vector is in the kernel of the Gram matrix of $(x_0,-x_1,x_2,-x_3)$. Set $u=t_{03},v=t_{12},w=t_{23}$. That signed Gram matrix dominates, entry by entry,
$$
 A(u,v,w)=\begin{pmatrix}
 1&-a&a&-u\\-a&1&-v&a\\a&-v&1&-w\\-u&a&-w&1
 \end{pmatrix}.
$$
If $u+v+3w/2\le81/32$, increase the three coordinates, never past $b$, until equality. The resulting plane section is a triangle in the coordinates $b-u,b-v,b-w\ge0$. At the three corners the matrices are positive definite by the rational pivots in [geometry.py](geometry.py). Hence they are positive definite throughout the triangle by convexity. Increasing the coordinates only decreased the quadratic form on the nonnegative orthant. This contradicts the kernel vector. In particular $u,v\ge101/160$ and $w\ge809/1200$ from the strict reverse inequality and the upper bounds.

We can now apply the first four-point certificate since the other five pairs are contacts. It gives
$$
 E+\tfrac58(81/32-u-v-3w/2)\ge92.926611269719342.
$$
The added expression is negative, a contradiction. This proves the claim without any assumption that the contact graph is planar. $\square$

**Lemma 2.** The short spherical triangle of three mutual contacts has empty interior of vertices.

**Proof.** If $x_0$ is in the triangle of $x_1,x_2,x_3$, it is the normalization of a convex combination of them. Its products $u,v,w$ with them are at least $a$ since the unnormalized vector has norm at most one. For the Gram matrix of $(-x_0,x_1,x_2,x_3)$ the same comparison applies, now with first row $(1,-u,-v,-w)$ and off-diagonal entries $a$ in the other three rows and columns away from the first. On $u+v+w=17/8$, $u,v,w\le b$, the three corners are permutations of $(121/200,b,b)$ and give positive definite matrices. Thus $u+v+w>17/8$. The second certificate gives
$$
 E+\tfrac12(17/8-u-v-w)\ge92.949956044996467 ,
$$
again impossible. $\square$

The inequalities have four singletons and one class of size 12. The two certificates together are under 76 kB and geometry.py verifies their precise interval and correction terms. In particular the factor $3/2$ occurs only on the edge opposite the missing side.

**Lemma 3.** A contact graph is obtained from a simple graph embedded on the sphere by inserting both diagonals in selected quadrilateral faces. All other contact triangles are faces. Each inserted pair of diagonals corresponds to exactly one $K_4$.

**Proof.** The five-vertex graphs $K_5$ and $K_5$ minus an edge are excluded by the two open patterns ending in `1eeeeef` and `1ce6eef` in [link-witnesses.txt](link-witnesses.txt). Thus two distinct four-cliques cannot share three vertices. A four-clique lies in a hemisphere by positivity of products. In a central projection to a plane its vertices are in convex position by Lemma 2, so precisely its two diagonals cross. A diagonal of a four-clique has no further common neighbor of its endpoints. Indeed two such neighbors on the same side of the great circle of the edge either give a vertex in a contact triangle or a crossing of incident sides of the two triangles. To see the dichotomy, project centrally in the hemisphere of one endpoint (all four products with it are positive apart from the trivial self product, which is one). For triangles on the same base with both apices above it, one apex lies in the other triangle or two non-base sides cross. Collinearity along an edge is excluded by separation. The crossing would give a four-clique by Lemma 1, sharing three vertices with the first. The original two common neighbors of a diagonal lie on opposite sides, so the assertion follows.

Every crossing is therefore the unique crossing on each of its two edges. A side of a four-clique cannot be another clique's diagonal by the common-neighbor assertion. Its four sides are uncrossed, and the quadrilateral is empty by splitting into two contact triangles. Remove every crossing pair. These empty quadrilaterals are now faces. Every triangle of the remaining graph is facial on its short side by Lemma 2. No triangle belongs to two four-cliques and exactly four triangles were removed per four-clique. $\square$

**Counting consequence.** Write $m,T,q,c$ for the numbers of contacts, contact triangles, four-cliques and connected components. The planar graph after deletion has $m-2q$ edges and the same components. It has $T-4q$ designated triangles and $q$ designated quadrilaterals. There are
$$
 h=m+q-T-15+c
$$
other faces by Euler's formula. Counting boundary walks with multiplicity, they have $2m+4q-3T$ sides in total. Each has at least four. Indeed the graph has minimum degree at least two after deletion, as follows also from the links below. The only other possibility would be the long side of a triangular cycle with all remaining vertices on its short side, impossible by Lemma 2. Thus
$$
 2m-60+4c\le T\le m+q-15+c,
 \qquad m\le45-3c+q .
$$
No connectivity or 3-connectivity assumption may be silently added. For example, in the connected case with no four-cliques the total excess of remaining face lengths over four is $T-2m+56$. Each vertex of degree $d$ incident to $q_v$ four-cliques and $t_v$ triangles has $d-q_v$ surviving edges and $d+q_v-t_v$ corners on the remaining faces. The removed edges incident to it had disjoint pairs of sides in its link in the sense that their triangles there share no edge. Even without that last observation, minimum degree two after deletion follows since any deleted edge lies in a quadrilateral with two distinct retained sides at the vertex.

## 4. Small local graph witnesses

The link of a vertex is the graph induced on its contact neighbors. The program [links.py](links.py) starts with just the vertex, adds one neighbor at a time with **every** subset of previous neighbors and tests induced forbidden patterns. A closed vertex in a witness must have no neighbors outside that witness. Thus at an intermediate step one may only use open witnesses. When testing a finished link one may close its center. For deduplication, equality of a key gives an explicit common adjacency matrix. In a cone all universal vertices are interchangeable, so forgetting the identity of the center until closure loses no extension. Conversely the algorithm never needs a guarantee that nonidentical keys are nonisomorphic. An open link of size eight is impossible, which also excludes every larger link by restriction.

| Number of neighbors | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Open cones | 1 | 1 | 2 | 4 | 9 | 14 | 18 | 3 | 0 |
| Surviving completed links | 0 | 0 | 0 | 3 | 7 | 11 | 15 | 3 | 0 |

Only 42 exact inequalities were needed for this table. [replay.py](replay.py) derives each cell from its key and checks the actual rational intervals and the vanishing added polynomials. The small witnesses are included. The table gives necessary conditions. It makes no claim that the 39 links can occur. The next step removes entire degree classes by a different argument.

## 5. A certificate with one distinguished vertex

For a fixed degree $d$, label one vertex as class 0, its neighbors as class 1 and the rest as class 2, with sizes $(1,d,15-d)$. Only the two intervals involving class 0 are split, into $[a,b]$ and $[-1,a]$. Other products range over $[-1,b]$. There are seven unordered types of triples. No hypothesis on edges among the neighbors is required.

Here is the certificate identity used by [degree/check.py](degree/check.py). It uses the two groups of roots from [the earlier sampled model](../red/tq2.py). For a class $i$ let $g(i)=\mathbf1_{i\ne0}$. Take positive semidefinite matrices $F_{g,k}$ and $Z_n$ given by rational factors, and define
$$
 S_i(u,v,t)=\sum_k Q_k(u,v,t)\,T(u)^t F_{g(i),k}T(v),\qquad
 Q_k=\Re\big(t-uv+i\sqrt{1-u^2-v^2-t^2+2uvt}\big)^k ,
$$
where $T$ is the Chebyshev column starting at index zero and truncated to the block size. The program computes $Q_k$ by its real polynomial recurrence. For each actual root the sum of $S_i$ over all ordered endpoints, including coincidences and the root itself, is nonnegative by the tangent-plane complex powers argument in [the typed inequality](../exact/STATEMENT.md). The sum of $(Z_n)_{ij}P_n(t)$ over all ordered pairs, including the diagonal, is nonnegative by the spherical harmonic addition formula.

Separate the coincident endpoints and roots. For a pair of classes $e=(i,j)$ the remaining potential is
$$
 L_e(w)= f(w)-2\sum_n (Z_n)_{ij}P_n(w)
  -\sum_{s\in(i,j)}[2S_s(1,w,w)+S_s(w,w,1)] ,
$$
where repeated classes are counted twice. Split $L_e$ among the possible third classes. For an unordered triple type $A$ containing $e$, the multiplicity $m_{e,A}$ is the size of the third class minus its occurrences in $e$. All shares $h_{e,A}$ except one are stored as univariate Chebyshev polynomials on the pair interval. The last is determined by $\sum_A m_{e,A}h_{e,A}=L_e$. If the sum of the three shares on each triple minus twice the three distinct rooted terms is at least $c_A-\epsilon_A$, summation gives
$$
 E\ge\sum_A N_A(c_A-\epsilon_A)
   -\sum_i n_i\left(S_i(1,1,1)+\sum_n (Z_n)_{ii}\right).
$$
Here $N_A=\prod_i\binom{n_i}{\#_A i}$. The powers on the diagonal give the displayed trace terms. This proves the formula without relying on search accuracy.

### Turning the continuum inequalities into rational checks

For $x=(25t+3)/22\in[-1,1]$ set $r=4854314511/10^{10}$ and $s=(1+r)/2$. The affine function $(1-2rx+r^2)/s^2$ dominates $2-2t$ by checking both endpoints. By the Legendre generating function and $|P_j(x)|\le1$,
$$
 f(t)\ge s\left(\sum_{j=0}^{24}r^jP_j(x)-r^{25}/(1-r)\right).
$$
Only the residual shares use this replacement and their multipliers are positive. After affine changes to a unit cube the program expands the slack minus $c_A$ and the Gram determinant in exact rational polynomials. It converts each power $x^j$ to degree-24 Bernstein coefficients $\binom{i}{j}/\binom{24}{j}$ (zero if $i<j$) in each variable. It checks all degrees. The slack coefficients are rounded down and determinant coefficients up to fixed binary grids.

[degree/bern.cpp](degree/bern.cpp) splits cubes by de Casteljau at one half, rounding each average in the same direction. If the two integer tensors are $p,D$, the test is
$$
 p_i+\ell\ge \lambda D_i\quad\text{for all }i,\qquad \lambda\ge0 .
$$
The nonnegative Bernstein weights sum to one. At any feasible point the interpolated upper determinant is nonnegative. Hence the slack is at least $-\ell$ in its own grid units, even if the two scales differ. The least possible $\lambda$ comes from the negative $p_i+\ell$ entries, which must have $D_i<0$. The other inequalities are tested by cross multiplication. If necessary the algorithm increases $\ell$ at depth 45. A box previously checked remains valid at larger loss. The initial absolute integer bounds $2^{61}$ persist by averaging, the loss never exceeds $2^{61}$, and the products fit signed 128-bit integers. The program requires arithmetic right shift as specified in C++20. No floating calculation enters acceptance.

### Separation with no stationarity hypothesis

First, [degree/initial.py](degree/initial.py) gives $t<4/5$ for every distinct pair. Its Legendre polynomial $h=\sum c_nP_n$ has $c_n\ge0$ for $n>0$. It proves $f\ge h$ everywhere and $f\ge h+0.09283889$ for $t\ge4/5$ by testing $1-sh(1-s^2/2)$ and the corresponding shifted polynomial on $[0,2]$ and $[0,1265/2000]$, where $s=\sqrt{2-2t}$. The latter interval extends past $\sqrt{2/5}$. There are twelve univariate terminal intervals. By the addition formula a violation of the cutoff would give
$$
 E\ge120c_0-8\sum_{n>0} c_n+0.09283889=92.91243881 >U_0 .
$$
For the improvement use the same seven-type argument specialized to **two classes** of sizes 2 and 14. Class 0 consists of the endpoints of a hypothetical pair in $[19/25,4/5]$, all other intervals are $[-1,4/5]$. Now the only triple types are 001, 011, 111. Use the same polynomial estimate for $f$ with $x=(10t+1)/9$ and $r=5194938532/10^{10}$, valid up to $4/5$. [pair.json](certs/pair.json) yields $E>92.9120658890$ after all losses, in 18,331 nodes. This proves the claimed separation. There is no circular dependence on contact counts or geometry.

### Results

| Distinguished degree | Kernel degrees, distinguished / other | Triples of classes | Bernstein tree nodes | Certified strict lower bound |
|---|---|---:|---:|---:|
| 3 | 9 / 12 | 7 | 83,091 | 92.9118293566 |
| 7 | 8 / 10 | 7 | 8,377 | 92.9124553025 |

Both are entirely excluded. No terminal slack loss was needed. With §4, **every vertex of the contact graph of a minimizer has degree 4, 5 or 6**. The two high-degree certificates contain about 31 kB together. The computational saving comes from applying them just once per degree, regardless of how the other fifteen points are labeled. In particular every later branch can use the narrower range without another solve. The same degree restriction holds throughout the sublevel $E\le U_0$.

### At least 35 edges

The same argument with one class of size 16 gives a further constraint. [degree/edges.py](degree/edges.py) replaces the pair potential by
$$
 f(t)+\frac{11}{1000}\big(\mathbf1_{t\ge a}-34/120\big).
$$
Distribute each remaining pair term evenly among the fourteen third vertices. The three-point expression is symmetric. After permuting the three products it suffices to check four boxes indexed by the number $j$ of contacts in the triple. The added contribution in one triple is $11j/14000-34\cdot11/560000$. At a threshold both closed boxes are checked, so any consistent edge designation at equality works. For the one remaining root group use the same sum-of-squares argument, with all 16 diagonal root terms subtracted. [m35.json](certs/m35.json) gives
$$
 E+\frac{11}{1000}(m-34)>92.9123845021
$$
with 2,114 Bernstein nodes and zero loss. Consequently $m\ge35$. In particular at least one vertex has degree five or six.

## 6. The global search with fewer certificates

An $n$-point pattern consists of an induced graph $H$ and a set $C$ of closed vertices. No vertex outside $H$ may touch $C$. Its cell has $n$ singleton labels and, when nonempty, one class of size $16-n$. Every known edge has interval $[a,b]$, every known nonedge $[-1,a]$, every remaining pair $[-1,b]$. A pattern need only have **one** realization as a subpattern in order to exclude a state. The injection has to preserve both edges and nonedges and to take every required closed vertex to a closed vertex with no additional neighbors. The matches in [frontier.py](graph/frontier.py) are checked in Python, including these last two conditions. [find.cpp](graph/find.cpp) finds candidates quickly. A negative answer to an embedding query never discards a state.

### Root choice and closure propagation

Let $d_i$ be a vertex degree, $L_i$ its link, $e_i$ the number of edges of $L_i$ and $l_{ij}$ the degree of $j$ in that link. Begin with a vertex minimizing
$$
 r_i=100d_i-10e_i+\frac12\sum_{j\in L_i}l_{ij}^2
$$
and, among minimizers, maximizing $\sum_{j\in L_i}d_j$. This is an integer score by parity. Any minimizer of the energy admits this choice of labels. It gives precedence to small degrees, then rewards triangles distributed around the center. No assertion about which star a minimizer must have is implicit in this choice.

For every open vertex $i$, inject its present neighbors into **every** permissible final link, including all their orderings. The link induced on these images must be the one presently seen. A presently closed neighbor of $i$ cannot touch a future neighbor of $i$. Also the added neighbors must fit in the remaining $16-n$ slots. For a closed vertex no added neighbors are allowed. Once the root is closed its score is fixed and one may forbid every smaller score. This is just a lookup in a table of graphs on at most six vertices.

* If the list at a vertex is empty the state is impossible.
* If every remaining link at $i$ is already full, $i$ is closed. Iterate, since this can force other vertices to close.
* Let $l_i,h_i$ now be the minimum and maximum possible final degrees in the lists. For a closed vertex tied with the closed root, cancel their common neighbors. The maximum possible sum over the root's remaining neighbors, computed with $h_i$, must be at least the minimum for the tied vertex, computed with $l_i$.
* If $s=16-n$, $m_H=|E(H)|$, and $D=\sum_{i\in H}(h_i-\deg_H i)$, then
$$
 70\le 2m_H+\min\{2D+s(s-1),D+6s\}.
$$
Indeed at most $D$ edges can join the two parts, and the degree sum on the outside is at most $6s$. This is only a necessary condition, so possible overcounting of mutually incompatible choices is harmless.

The table contains the **actual** final links at every stage along a valid chain. In particular closure propagation is exact for purposes of exclusion. It is safe to forget propagated closures afterwards and derive them again.

### Finite induction

Use the original breadth-first current-vertex rule. If the current vertex has no unlabelled neighbor, close it. Otherwise label one such neighbor, enumerating every possible subset of open vertices to which it is joined, including the current vertex. If everything is closed, allow a new point with no contacts to the current patch. This last rule avoids reliance on connectedness. At 16 points all vertices are closed. Every step increases the number of labels or closed vertices. State deduplication retains the colors closed, current and root. Equal codes encode identical adjacency and color data in some order. Even if a canonicalizer failed to merge isomorphic graphs, this could only add work. The propagation and root tests are repeated after each step.

At 11 points keep the resulting patterns and forget the current vertex and root. The root is among their closed vertices since it has at most six contacts. The second pass in [lookahead.py](graph/lookahead.py) considers **every** possible root of least score among them. To refute a state, find an open vertex that cannot close and for which **every** admissible one-neighbor extension is impossible. The impossibility of each child can in turn be proved by the same rule. The search caps are limits on finding proofs. Reaching a cap always keeps a branch. If a surviving pattern contains another surviving pattern, keep the latter, which has the larger cell. This may leave more graphs than necessary but never loses a minimizer.

The search for exclusions first removed redundant large patterns having a smaller excluded subpattern. Such a reduction is only a convenience for choosing witnesses. The actual replay starts from a single vertex and the explicit list [patterns.txt](results/patterns.txt), with no dependence on any solver decision or queue order. The induction is conditional only on the inequalities for the witnesses used. [recheck.py](graph/recheck.py) recomputes them in exact arithmetic from the handoff data. The local high-degree and link proofs are additional inputs.

### What the comparison measures

The following runs used the same frozen pool of 21,859 nonredundant historical exclusion keys. The first uses the original minimum-degree rule, without the new degree or link information. The second uses the score above, the link table, the two degree exclusions, and the edge budget. Both stop on first reaching eleven labels. They count actual checked pattern matches, without charging the solvers used to search for them.

| Rule | Kept states at ten labels | Distinct exclusions used | Distinct entering patterns at eleven |
|---|---:|---:|---:|
| Minimum degree only | 5,017 | 20,804 | 10,657 |
| Score and propagation | 3,079 | 12,535 | 6,570 |

These are matched replays. The historical count of 5,064 at ten used the exclusions available **then**. See [baseline.out](results/baseline.out) and [graph-replay.txt](results/graph-replay.txt). The full comparison does not imply the same percentage gain in time on later levels.

The second pass needs a total pool of only 12,841 historical witnesses including the first pass. With that pool, the two-step rule removes 576 and 261 further patterns, and inclusion reduces 5,733 to [5,506](results/frontier-11.txt). Existing solutions in the pause data can close additional patterns without new SDP searches. Here a floating solution never suffices. It must first be converted to a certificate and rechecked with the exact pattern.

All 12,841 historical exclusions were recomputed from the actual certificate files, with exact comparisons to the required pattern intervals and zero added polynomials. Their SHA-256 digests matched the handoff manifest. The exact pass used 14,252,502,732 bytes of certificate inputs. See [the lower bounds and digests](results/pattern-replay.txt). Of the 5,506 patterns still exposed, 369 had saved but as yet uncertified excluding solutions. Their [new exact inequalities](results/recovered.txt) reduce the list to **[5,137 eleven-label patterns](results/remaining-11.txt)**. In particular every configuration of energy at most $U_0$ admits a labeling matching at least one of these patterns. The purely combinatorial reduction from 10,657 to 5,506 is 48.3%. Including the recovered exclusions gives 51.8%. These counts describe the size of one cover of the sublevel. They are not counts of distinct full graphs or of necessary solver calls.

### How to continue the proof

For each remaining pattern, keep extending and closing by the same rules. One may restart from the single vertex with the enlarged witness list, increasing the stopping level. Alternatively start from each listed pattern with **every possible minimizing root among its closed vertices**, retaining the tie rule, and use any current open vertex. A discarded subpattern need not occur in the smaller list under the original choice of labels. To use the second formulation without reintroducing a root assumption after containment pruning, either retain the root through pruning, or drop the root-score comparisons entirely in the continuation. The latter is always safe. The root rule from the start is valid only for a root known to realize the extremum.

On fully labelled graphs compare by isomorphism with completed top covers. For an unmatched graph exclude its whole cell by an exact inequality or split the cell into an exhaustive rational cover. If the only nonexcluded possibility is the candidate graph, §2 gives the unconditional theorem. In particular the 24 sampled alternatives are never used as a completeness assertion. This is a finite reduction, with a large remaining computation. It is not a proof that a fixed relaxation degree will suffice on every new cell.

## 7. A four-connectivity theorem

**Theorem.** In the entire sublevel $E\le U_0$ the contact graph $G$ is 4-vertex-connected. Its uncrossed skeleton $H$ from Lemma 3 is 3-vertex-connected. This part is independent of the much larger eleven-label census. It has a separate replay using only the 42 link witnesses, [699 old exclusions](results/connectivity.txt) and [six new ones](results/cut-extra.txt). One of the 699 is also a link witness.

**Small side of a cut.** If the theorem on $G$ fails, choose a smallest vertex separator $S$, including the possibility of the empty set. Put $k=|S|\le3$. Take a smallest component $A$ of $G-S$ and let $B$ be the remaining vertices off $S\cup A$. Necessarily $A,B$ are nonempty, $|A|\le|B|$, and each vertex of $S$ touches both $A$ and $B$. Indeed restoring any one separator vertex must connect all the components by minimality. The induced patch $A\cup S$ has
$$
 n=|A|+k\le \lfloor(16+k)/2\rfloor\le 9
$$
vertices, and $A$ is closed. In particular every vertex of $A$ has its complete link in the patch. It has at least four neighbors so $n\ge5$.

**Finite classification.** [separators.py](graph/separators.py) lists the possible induced graphs up to nine vertices by deleting a minimum-degree vertex in reverse. If the smaller graph has minimum degree $l$, then the new vertex need only have degree at most $l+1$, since an old vertex of degree $l$ gains at most one. Every subset of this size or smaller is tried and the added vertex is required to attain the new minimum. This rule reaches an isomorphic copy of every graph needed. Partial links must be induced subgraphs of the complete links in §4 with degrees 4 to 6. Only the new vertex and its neighbors need this test on addition. At size nine at most three vertices can have internal degree below four. The program tries every choice of $S$ consistent with the size bound, full links on $A$ and contacts from $S$ to $A$. Requiring $A$ to be connected is unnecessary. The resulting overcount is safe.

| $k$ | Tested patch and separator choices | Left by the direct containment test |
|---:|---:|---:|
| 0 | 45 | 0 |
| 1 | 460 | 0 |
| 2 | 40,017 | 2 |
| 3 | 140,682 | 31 |

The last column counts distinct marked patterns. This first check uses 615 historical witnesses, so connectedness is already proved before continuing. The residual list is [separators.txt](results/separators.txt).

**Completion.** [finish_cuts.py](graph/finish_cuts.py) uses the same link propagation without the extremal root rule. Initially every separator vertex still requires a neighbor in $B$. At any stage a vertex with such a requirement cannot close. Choose one open vertex, give it all its additional neighbors one at a time, and try the closing branch whenever permitted. A new point may meet any subset of the open vertices that includes the current vertex. Until it closes, one may take its future neighbors in decreasing order of their masks on the labels present when this vertex was chosen. The positions of all later labels are free and the masks used for sorting refer to the unchanged older labels. Ties are allowed and all edges to newly added vertices are still tried. This does not assume a geometric ordering.

A proper patch with all vertices closed is impossible by connectedness. Every other exclusion leaf uses the checked injections, a link test or a required attachment. A surviving full graph causes a hard failure. The face-count inequalities play no role in this computation. The six new nine-label inequalities are included as ordinary certificates. They replace long completion searches. On the 33 patterns the completion proof takes 887 calls with the recorded order, invoking 118 distinct pattern keys. The union with the first 615 has size 705. The input of 699 historical certificates suffices by itself for the first stage, and the six new inputs are added only in the second. The rational inequalities are replayable without the remote archive. This proves the theorem on $G$.

**Passage to the skeleton.** Replace any removed diagonal by either of its two paths of length two on the boundary of its quadrilateral. This works even after deleting one vertex. After deleting two vertices $p,q$, replacement fails only for the diagonal opposite the deleted diagonal $pq$ in a single four-clique. There is at most one such clique, since no diagonal occurs twice. Thus if $H-\{p,q\}$ were disconnected, deleting at most one edge from $G-\{p,q\}$ would disconnect it. This is impossible since that graph remains connected on deleting any one vertex, has more than two vertices and therefore has no bridge. This proves the assertion on $H$. In particular its faces have simple boundary cycles. The spherical geometry of §3 singles out the triangular faces and distinguishes the quadrilaterals with crossings.

## 8. A map enumeration as an alternative to large labelled searches

For the full problem, enumerate simple 3-connected sphere maps on sixteen vertices up to reversal and relabeling, with vertex degrees 3 through 6. For each, mark a subset of its quadrilateral faces and add the two diagonals to each marked face. Reject repeated edges, forbidden links, a cut of size at most three in the resulting graph, and failures of the edge, triangle or incidence counts. All four-cliques must come from the marked faces. The number of marked faces is at most eight, since each link in the table has at most two triangles and a four-clique contributes one to four links. Every triangle of the skeleton must be facial. A further exact filter is that a surviving graph must admit at least one pattern from the verified eleven-label list. Any forbidden subpattern at any location still excludes it. The drawing lemmas and §7 justify this direction of enumeration. They make no assumption that every sphere map found is realizable by coordinates.

This gives a second way to finish (ENUM). There is **no claim of a completed census of these general maps**. The attraction is that the search can be performed with graph operations, before paying for any further analytic bounds on cells. One can also combine the methods by imposing these tests inside a labelled search. The counts in §6 were obtained without a general map generator.

### Test case with only triangles

When all links are cycles of length 4 through 6, there is no four-clique and every contact edge lies in two facial triangles. Connectedness and the cyclic links give a triangulation, hence 42 edges and at least one vertex of degree six. Conversely a triangulation without separating triangles has cyclic links. For this branch [triangulations.py](graph/triangulations.py) builds a six-wheel and fills the disk outside it. Choose a boundary vertex. Its new neighbors in the disk form a fan. Those already on the boundary must occur in boundary order by noncrossing. The others can be assigned fresh names in order. Try all choices with at most six total neighbors. The fan divides the remaining region into disks bounded by successive old boundary segments and reversed portions of the new path. A boundary of length three must be empty since the initial hub is strictly outside it and there are no separating triangles. A boundary of length two means just the edge. For a vertex incident with several remaining disks defer the lower-degree requirement until the last disk. This proves exhaustiveness without a triangulation database.

The all-cycle-link list has 153 representatives before testing exclusions, with counts $2,5,30,50,55,8,3$ for zero through six degree-four vertices. The bound on multiplicity of degree-four vertices here is a property of that list. With minimum degree five the only two representatives are the candidate and the graph called `g012` in the project. The fact that both exist as combinatorial possibilities is one reason the tetrahedral configuration cannot be concluded from Euler's formula. Testing the 12,841 historical patterns leaves 66 cases in the full all-cycle-link branch, including the candidate. This branch is an illustration of the method, not asserted to exhaust all contact graphs.
