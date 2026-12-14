# Five harmonic degrees suffice for the last graph tests

Let $t_{ij}=x_i\cdot x_j$, $r_{ij}=\sqrt{2-2t_{ij}}$, $f(t)=(2-2t)^{-1/2}$ and $U_0=92.911655303$. Energy is counted once per unordered pair. This stage uses the contact graph, the proved stationary intervals and a collection of explicitly checked inequalities on boxes. It does not impose any symmetry on the points.

## A separable lower bound

Write $P_l$ for the Legendre polynomial with $P_l(1)=1$. By the spherical harmonic addition formula on the unit sphere, choose a real vector $Y_l(x)$ with
$$
Y_l(x)\cdot Y_l(y)=P_l(x\cdot y).
$$
For each $l=1,\ldots,5$, take a real matrix $F_l$ with sixteen columns. Set $Z_l=F_l^T F_l$. We have
$$
0\le \sum_{l,k}\left\|\sum_i(F_l)_{ki}Y_l(x_i)\right\|^2
=\sum_l\operatorname{tr}Z_l+2\sum_{i<j}\sum_l(Z_l)_{ij}P_l(t_{ij}).
$$
On any set where the chords belong to intervals $I_{ij}\subset(0,\infty)$ this proves
$$
\boxed{\displaystyle
E\ \ge\ -\sum_l\operatorname{tr}Z_l+
  \sum_{i<j}\min_{r\in I_{ij}}
  \left[\frac1r-2\sum_l(Z_l)_{ij}P_l(1-r^2/2)\right].}
$$
This is the matrix form of the two-point bound from [the earlier strategy, Lemma 8](../../STRATEGY.md). Knowing the full graph before searching for the matrices makes the minima quite effective. There are only 120 independent one-variable tests per leaf. A single set of factors is enough on 52,135 of the 53,765 graphs routed here. On the other boxes short and long chords can require different matrices, even when both satisfy the same contact test.

The only dependence on criticality is in the input boxes. Every leaf inequality is valid for **all** point sets in its box. Negative matrix entries off the diagonal are allowed. There is no assumption of independence of the Gram entries. Enlarging to a product of intervals can only make the lower bound weaker.

## Domains and labels

[The interval generator](../solve/tight.py) uses the [stationary inequalities](../stationary/README.md). When the graph is complete as a specification of all 120 contact decisions, every label can be treated as closed. A contact has interval $[3/10,717/1000]$, a noncontact $[-1,3/10]$. If $i,j$ have no common neighbor, intersect the former with $[1/2,1]$ or the latter with $[-1,-3/20]$. If there are $m>0$ common neighbors, also intersect with
$$
 t_{ij}\ge 2m(3/10)^2/(1+(m-1)717/1000)-1.
$$
Only the latter bound for noncontacts alters an interval. To see the formula, take the inner product of $x_i+x_j$ with the sum of the $m$ common neighbors and use Cauchy-Schwarz. The sum has norm squared at most $m(1+(m-1)717/1000)$.

The keys used in the map list have sixteen zero color bits. These encode uncolored graphs. The code explicitly enables closure of all sixteen labels when reconstructing their intervals. For a named slab, [cell.py](../top/cell.py) reconstructs the symmetric adjacency matrix in the original labeling and compares it with the key. [remaining.py](../top/remaining.py) takes rational intersections with the actual slab. This is safe even if a point is exactly at the threshold. In using a slab or its image, one starts with the designated graph and relabels by an automorphism of that graph. A threshold equality can never invalidate the closed interval covering that designation.

## Arithmetic of a leaf

Each $F_l$ has integer entries divided by $2^{15}$. For the stored data the numbers of rows are $(9,3,4,3,2)$. There are 336 signed 16-bit integers per leaf. The verifier forms
$G_l=2^{30} Z_l$ by ordinary integer scalar products. Thus the positivity argument requires no numerical eigenvalue test.

Given a product interval $[u,v]$, [certify.py](certify.py) rounds the lower endpoint of $[\sqrt{2-2v},\sqrt{2-2u}]$ down and the upper endpoint up on a grid of $10^{-9}$, checking both comparisons by squaring. Divide the resulting interval into $2^h$ equal, closed segments. The single-box files use $h=4$ and the branching files use $h=5$. The segment indices refer to increasing **chord** length.

On each segment form degree $2d+1=11$ Bernstein coefficients of the polynomials
$$
 1,\quad -2rP_l(1-r^2/2)\ (1\le l\le d),\quad r.
$$
All coefficients $b_j(r)$ of the last polynomial are strictly positive. For any polynomial $A$ of the same or lower degree,
$$
 \frac{A(r)}r=\sum_j
 \frac{b_j(r)B_j(r)}{\sum_k b_k(r)B_k(r)}
 \frac{b_j(A)}{b_j(r)},
$$
where $B_j$ are the Bernstein basis functions in the segment coordinate. This is a convex combination. A lower bound on every coefficient ratio therefore bounds the entire quotient, even at segment endpoints.

For each of the first $d+1$ polynomials tabulate $a_l=\lfloor 2^{26} b_j(A_l)/b_j(r)\rfloor$ with exact rationals. A lower bound in units of $2^{-56}$ for a single pair is the least, over its allowed segments and all their Bernstein indices, of
$$
 2^{30} a_0+\sum_{l=1}^d (G_l)_{ij} a_l+\sum_{l=1}^d\min(0,(G_l)_{ij}).
$$
The last sum charges one unit of possible coefficient rounding error for every negative multiplier, with its magnitude. Sum over pairs, subtract $2^{26}\sum_l\operatorname{tr}G_l$ and round **down** to units of $2^{-42}$. [minimum.cpp](minimum.cpp) performs these integer operations. The Python verifier requires this lower bound to be strictly above $U_0$.

Each Gram entry has magnitude at most $16\cdot 2^{30}$. The C++ test enforces $2^{30}+\sum_l|(G_l)_{ij}|<2^{34}$ per pair and the table generator requires $|a_l|\le 2^{28}$. Hence the 64-bit inner products in the table scan have magnitude below $2^{62}$. The Gram computations, sizes and rounding charges also fit signed 64-bit integers. The total including the trace fits in signed 128-bit arithmetic. A nonpositive or excessively large final sum is rejected before scaling and conversion. The accepted certificates use a little-endian host.

[The audit](audit.py) separately builds all table entries from
$$
 P_l(1-r^2/2)=\sum_{m=0}^l(-1)^m\binom{l}{m}\binom{l+m}{m}r^{2m}/4^m.
$$
For a segment $[a,b]$ and degree $n$, the $i$-th coefficient of $r^k$ is $[z^k]\,(1+az)^{n-i}(1+bz)^i/\binom nk$. This follows by expanding the Bernstein representation of $(1+rz)^n$. The audit compares the tables entry by entry and spot-checks the compiled kernel against arbitrary-precision integer sums.

## Exhaustiveness and binary format

All files are gzip streams. [finish.py](finish.py) starts with two distinct sets of keys obtained from [the complete partition](../partition.py) and [the verified covers](../top/verify.py). A file can remove a key only once. An unknown key, duplicate, malformed record, omitted tree, insufficient bound or nonempty final set fails verification.

* A single-box stream starts with the ASCII line `N16-zonal-1`. Each record contains a line with the key, degree and depth, followed by one unsigned byte per degree giving the row count, then the factors in degree, row and column order.
* A tree stream starts with `N16-zonal-branches-1`. Each record has an ASCII line containing its key and then a preorder binary tree. The one-byte tag 120 is followed by 672 bytes of factors at a leaf. Any other valid tag is a pair index 0 through 119 in lexicographic order $i<j$. Its next byte is the split index $m$. If the current pair has elementary segments numbered $a$ through $b-1$, the verifier requires $a<m<b$ and recursively consumes the two subtrees with segment ranges $[a,m)$ and $[m,b)$. The other 119 ranges stay unchanged. These index ranges partition the allowed segments, whose physical intervals include their endpoints. Induction proves coverage. The recursion depth cap rejects oversized inputs.
* [branches.py](branches.py) reconstructs all initial domains from graph keys and cell files. Tree records supply no domain endpoints or asserted objective values. The maximum depth in this proof is 112.

| File group | Graphs or slabs | Checked leaves |
|---|---:|---:|
| fast and additional | 52,135 | 52,135 |
| additional-trees and additional-end | 70 | 780 |
| second | 1,506 | 37,057 |
| third | 46 | 43,588 |
| fourth | 8 | 37,437 |
| slabs | 8 | 39,220 |
| g004 | 1 | 22,713 |
| g007 | 1 | 30,488 |
| **Total** | **53,775** | **263,418** |

The earlier eleven-label disjunction is unnecessary. In particular 14,807 graphs previously handled by additional historical or recovered patterns were given their own short proofs. They account for the three files beginning with `additional`. This simplifies the premises of the final proof.

## Search, outside the trusted calculation

[fast.cpp](fast.cpp) optimizes the real factors directly. It samples each interval, smooths the maximum of the negative bracket by a quadratic penalty on simplex weights and uses a limited-memory quasi-Newton search. [split.py](split.py) chooses a split from the spread of the near-minimizers of a pair term and starts each child at its parent's factors. [parallel.py](parallel.py) schedules batches of seven levels so that a single difficult slab can use many workers. Only the integer replay determines if a leaf is valid. In particular solver convergence, the sampling grid, the split heuristic, and the correctness of the scheduling code are immaterial to the implication. A limit hit during search leaves the corresponding case unresolved until a complete tree is obtained.

The initial pass on 38,958 graphs [took 14.9 seconds](fast.log) on ten workers after compilation and table setup, leaving 1,560. The [second](second-run.log) and [third](third-run.log) passes took 62.3 and 127.1 seconds after setup on eleven workers. The last two slabs [took 97.4 seconds](parallel.log) together on nine workers. These timings describe individual generation passes, including unsuccessful cases in each pass. They exclude the older work, the mathematical searches, and the time to replay all certificates.
