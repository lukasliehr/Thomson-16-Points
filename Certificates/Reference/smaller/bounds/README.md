# Graph inequalities for sixteen charges

The threshold is $a=3/10$. The starting facts are [the separation and drawing lemmas](../../reduction/PROOF.md). Write $b=19/25$, $f(t)=(2-2t)^{-1/2}$ and $U_0=92.911655303$. Energy counts each pair once. The checks in §§1–4 use $t_{ij}=x_i\cdot x_j\le b$ for distinct labels. The sharper stationary separation is required in §5.

**For every stationary configuration with $E\le U_0$ the contact graph is planar and has no four-clique.** In particular this applies to global minimizers. The full graph is then a simple 4-connected sphere map. Separate inequalities about edge counts, degrees and face sizes apply even without stationarity.

## Verifying the results

Use the Python environment of the [earlier exact checks](../../reduction/README.md), with assertions enabled, and a C++20 compiler. From the N16 directory run

```bash
bash smaller/bounds/verify.sh
```

[check_cross.py](check_cross.py) proves the new exclusion. [check_stats.py](check_stats.py) and [check_faces.py](check_faces.py) handle the counts. The three verifiers read only the local rational data and reuse [check.py](../../reduction/degree/check.py) and [bern.cpp](../../reduction/degree/bern.cpp) for the numerical estimates. For each stored factor the checker divides its entries by the stated power of two and multiplies the resulting matrix by its transpose. Floating point is used solely to display numbers in the verifiers.

## 1. Geometry of a crossing

Suppose a four-clique exists. By [§3 of the reduction](../../reduction/PROOF.md) it is a convex quadrilateral with both diagonals in the graph and their short arcs crossing. Write $s_i$ for the four side products and $u,v$ for the two diagonal products. Let $p=13/20=(1+a)/2$. We claim that
$$
 G=\sum_{i=1}^{4}\left(s_i-p+\frac{25}{16}(s_i-p)^2\right)-p(u+v-2a)\ge 0.
$$

Choose the cyclic labels $0,1,2,3$ on this quadrilateral, with $u=t_{02}$ and $v=t_{13}$. At the crossing, a convex combination $y$ of $x_0,x_2$ with weights $(1\pm A)/2$ is a positive multiple of a convex combination $z$ of $x_1,x_3$ with weights $(1\pm B)/2$. Both $|A|,|B|$ are at most one. Set $r=(1+u)/2$, $s=(1+v)/2$. Thus
$$
 y\cdot z=\|y\|\|z\|=\sqrt{(r+(1-r)A^2)(s+(1-s)B^2)}.
$$

**Bounding the weights.** The point $x$ with the larger coefficient in $y$ has
$$
 \frac{x\cdot y}{\|y\|}=\frac{r+(1-r)|A|}{\sqrt{r+(1-r)A^2}}
 =\frac{x\cdot z}{\|z\|}\le \frac b{\sqrt p}.
$$
The square of the middle fraction involving $A$ is $1-r(1-r)(1-|A|)^2/(r+(1-r)A^2)$, increasing in both $r\ge p>1/2$ and $|A|$. At $r=p$ and $|A|=21/50$ the square exceeds $b^2/p$, as checked by the first rational comparison in `geometry()`. Thus $A^2,B^2\le h=(21/50)^2$ by symmetry.

**Lower estimate.** Put $X=A^2$, $Y=B^2$, $L=X+Y+XY$, $c=4/25$. Then
$$
 \sqrt{(p+(1-p)X)(p+(1-p)Y)}\ge p+cL.
$$
After squaring, the difference is
$$
 [p(1-p)-2cp](X+Y)+[(1-p)^2-2cp]XY-c^2 L^2.
$$
The second coefficient is negative. Use $XY\le h(X+Y)/2$ and $L^2\le 2h(1+h/2)^2(X+Y)$. The resulting coefficient of $X+Y$ is positive by the last rational comparison in `geometry()`. As $u,v$ increase from $a$, either partial derivative of $4\|y\|\|z\|$ with $A,B$ fixed is at least $(1-h)\sqrt p>p$. For example, the derivative in $u$ is $(1-X)\|z\|/\|y\|$. It follows that
$$
 4y\cdot z\ge 4p+4cL+p(u+v-2a).
$$

**Upper estimate.** The four factors multiplying the side products in $4y\cdot z$ are $(1\pm A)(1\pm B)$ with the four independent sign choices. They sum to four. Their differences from one sum to zero and have sum of squares $4L$. With $V=\sum (s_i-p)^2$, Cauchy-Schwarz and a square give
$$
 4y\cdot z\le\sum s_i+2\sqrt{LV}\le\sum s_i+4cL+\frac{V}{4c}.
$$
Comparison proves the claim, since $1/(4c)=25/16$.

## 2. Kernel identities

At any root $x_i$, write $\zeta_j$ for the complex coordinate of the orthogonal projection of $x_j$ in an orthonormal tangent frame, for $j\ne i$. For $u=t_{ij}, v=t_{ik}, w=t_{jk}$ set $Q_l(u,v,w)=\operatorname{Re}((\zeta_j\overline{\zeta_k})^l)$, where the power is taken before the real part. More explicitly use $Q_0=1$, $Q_1=w-uv$ and
$$
 Q_l=2(w-uv)Q_{l-1}-(1-u^2)(1-v^2)Q_{l-2}.
$$
When the endpoints coincide, $Q_l(u,u,1)=(1-u^2)^l$. In the following formulas the pair name is part of the argument of any feature, multiplier or kernel.

For a root of class $A$ or $B$ and features $\phi_l(u)$ of each outgoing pair, use
$$
 S_i(u,v,w)=\sum_l Q_l(u,v,w)\phi_l(u)^t F_{i,l}\phi_l(v),
 \qquad F_{i,l}\succeq 0 .
$$
The sum of $S_i$ over all ordered endpoints $j,k\ne i$, allowing $j=k$, is nonnegative. It is the sum of the Hermitian quadratic forms on $\sum_{j\ne i}\zeta_j^l\phi_l(t_{ij})$. The root itself never occurs as an endpoint. Summing over roots therefore produces one diagonal kernel per endpoint of each pair and twice the three rooted terms on every distinct triple.

For every degree $l\ge 1$ use a PSD matrix $Z_l$ on the classes. The Legendre addition formula gives
$$
 2\sum_{i<j}(Z_l)_{a_i,a_j}P_l(t_{ij})\ge -\sum_i(Z_l)_{a_i,a_i}
$$
where $a_i$ is the class of $i$. See also the [typed certificate statement](../../exact/STATEMENT.md).

## 3. Crossing certificate

The four vertices of the quadrilateral have class $A$ and the remaining twelve class $B$. The pair names $S,D,X,Y$ mean respectively a side, a diagonal, a pair joining classes, and a pair inside $B$. Their multiplicities are $4,2,48,66$. The $S,D$ intervals are $[a,b]$. Both other intervals are $[-1,b]$. The triple counts and root order are as follows. In each row the first root is common to the first two pairs, the second is common to the next two, and the third is common to the last and first pairs.

| Pair names | Count | Root order |
|---|---:|---|
| SSD | 4 | AAA |
| SXX | 48 | ABA |
| DXX | 24 | ABA |
| XXY | 264 | ABB |
| YYY | 220 | BBB |

For a root with maximum order $K$, the feature vector at order $l$ starts with $T_0(t),\ldots,T_{K-l}(t)$, Chebyshev polynomials on the actual product. At order zero append the pair's box coordinate in the slot for its name, zero elsewhere. At order one append the corresponding indicator. The slots are $S,D$ for a root of class $A$ and $X$ for a root of class $B$. There are no additional slots at higher orders. The box coordinate is $z=(2t-\mathrm{lo}-\mathrm{hi})/(\mathrm{hi}-\mathrm{lo})$ on the designated interval.

**Stationarity.** The tangent gradient at every root vanishes, so with $q=f^3$,
$$
 \sum_{k\ne i} q(t_{ik})\zeta_k=0.
$$
Multiply by $\sum_{j\ne i}\lambda_{i,p_{ij}}(t_{ij})\overline{\zeta_j}$ and take the real part. Here $p_{ij}$ denotes the pair name. The coefficients in `st` give the multiplier in the Chebyshev basis of its box starting at order zero. The diagonal $j=k$ contributes $\lambda_{i,p}(t)(1+t)f(t)/2$. The two orders at a triple rooted at $i$ contribute
$$
 R_i(u,v,w)=(w-uv)(\lambda_{i,p}(u)q(v)+\lambda_{i,p'}(v)q(u)).
$$
The sum of these pair and triple terms is zero.

Write $g_p(t)=t-p_0+(25/16)(t-p_0)^2$ on sides and $-p_0(t-a)$ on diagonals with $p_0=13/20$, and zero on other pairs. Its sum is $G$ above. The input multiplier $\mu$ is nonnegative. For pair $ij$ of name $p$ use the remaining potential
$$
 L_p(t) = f(t)\left(1+\frac{1+t}{2}(\lambda_{i,p}(t)+\lambda_{j,p}(t))\right)
 -\mu g_p(t)-S_i(t,t,1)-S_j(t,t,1)-2\sum_l (Z_l)_{a_i,a_j}P_l(t).
$$
Distribute this among triple types. By symmetry of the quadrilateral, for a given pair $p$ the number of triples of type $T$ containing it is $m_{p,T}=N_T\cdot\#_T p/N_p$. All nonresidual shares $h_{p,T}$ are Chebyshev sums starting at order one in the box coordinate. The residual share for $S,D,X,Y$ is respectively in $SXX,DXX,XXY,YYY$, defined by $\sum_T m_{p,T}h_{p,T}=L_p$.

For each triple, the verifier proves
$$
 \sum_{p\text{ in }T} h_{p,T} + \sum_{i\text{ in }T}(R_i-2S_i)\ge C_T-\epsilon_T.
$$
Repeated pair names contribute once for each occurrence. Summing and using §2 and stationarity gives
$$
 E\ge E-\mu G\ge \sum_T N_T(C_T-\epsilon_T)-\sum_l(4(Z_l)_{AA}+12(Z_l)_{BB}).
$$
The [certificate](certs/no-crossing.json) gives a right side above **92.9130011337**. In the exact check all five losses $\epsilon_T$ vanish. This contradicts $E\le U_0$. By [the first drawing lemma](../../reduction/PROOF.md) any crossing would have produced just such a four-clique. Hence the contact graph is planar.

### Arithmetic of the stationary terms

Write $s=\sqrt{2-2t}$ and $J=1+(1+t)(\lambda_{i,p}+\lambda_{j,p})/2$. For each pair interval the polynomials $H,Q$ in `approx` have degree at most 24 and 23 respectively in the box coordinate. The checker uses univariate Bernstein subdivision from [initial.py](../../reduction/degree/initial.py) to prove
$$
 J-s(H-\delta)\ge 0,\qquad s^3(Q-\eta)\le 1\le s^3(Q+\eta)
$$
on the entire chord interval with its endpoints rounded outwards by integer square roots. The tolerances $\delta,\eta$ are the given nonnegative dyadics `ep`, `er`. Thus $H-\delta$ is a lower bound for $fJ$, and $|Q-q|\le\eta$. In each ordered term of $R_i$ charge the error $\eta\sum_r|\lambda_r|$, valid since $|w-uv|\le1$ and the Chebyshev basis is bounded by one. The resulting triple inequalities have degree at most 24 per coordinate and are checked as in [§5 of the previous proof](../../reduction/PROOF.md), using dyadic Bernstein subdivision with a nonnegative Gram determinant multiplier.

## 4. Counting edges and triangles

Write $m$ for the number of contact edges, $T$ for the number of triangles and $d_i$ for the degree at vertex $i$. Use
$$
 W=\sum_i\binom{d_i}{2},\qquad H=T-2m+56,\qquad n_4=\#\{i:d_i=4\}.
$$
With $4\le d_i\le6$ from [the earlier proof](../../reduction/PROOF.md), $n_4=W-10m+240$ by checking the three degree values. In the 4-connected planar map of a stationary configuration, $H$ is the sum of face lengths minus four over the nontriangular faces, by Euler's formula. Without the stationarity restriction, the same count from [§3 of the reduction](../../reduction/PROOF.md) holds on deleting the crossing pairs and omitting the marked quadrilaterals.

These checks use one class of size sixteen. Split at $a$ and write $e=0$ on $[-1,a]$, $e=1$ on $[a,b]$. At the threshold the graph designation chooses the slot. The vector of radial features in §2 consists of two lists of Chebyshev polynomials starting at order zero, evaluated at the box coordinate for the designated interval. Set the other list to zero. The first list for harmonic $l$ has the length given by entry $l$ of `noncontact`, the second fills the remaining rows of the corresponding root matrix. Write $z_l\ge0$ for the one-class Legendre multipliers.

On a triple with $j$ contact edges let $P$ denote
$$
 \sum_{t\text{ in triple}} \frac{f(t)-2S(t,t,1)-2\sum_l z_l P_l(t)}{14}
 -2\sum_{\text{roots}} S(u,v,w)
 +\alpha\frac{j}{14}+\beta\mathbf1_{j=3}+\gamma\binom{j}{2}+\frac{\delta}{560}-c.
$$
Here $\alpha,\beta,\gamma,\delta$ are the four `linear` entries divided by the common scale. There are four triple boxes after sorting the three pair designations. Each pair belongs to fourteen triples, and every two incident contact edges belong to exactly one triple. Therefore proving $P\ge-\epsilon$ on all four boxes yields
$$
 E+\alpha m+\beta T+\gamma W+\delta\ge 560(c-\epsilon)-16\sum_l z_l.
$$
For $f$ the checker uses the same polynomial minorant as [§5 of the previous proof](../../reduction/PROOF.md). The six witnesses below apply to the entire sublevel, even to nonstationary configurations. All comparisons are rational. Each tabulated margin is rounded down.

| Input | Added expression with positive multipliers $r,s$ | Conclusion | Margin above $U_0$ |
|---|---|---|---:|
| [m36](certs/m36.json) | $r(m-35)$ | $m\ge36$ | 0.003414129 |
| [h1](certs/h1.json) | $r(2-H)$ | $H\le1$ | 0.006959871 |
| [n4](certs/n4.json) | $r(10-n_4)$ | $n_4\le9$ | 0.000229606 |
| [m37h](certs/m37h.json) | $r(m-36)+s(1-H)$ | $m\ge37$ if $H=1$ | 0.003134349 |
| [m43h](certs/m43h.json) | $r(44-m)+s(1-H)$ | $m\le43$ if $H=1$ | 0.000650971 |
| [n4h](certs/n4h.json) | $r(9-n_4)+s(1-H)$ | $n_4\le8$ if $H=1$ | 0.000622650 |

Consequently in a minimizing map every nontriangular face is a quadrilateral, with at most one exception that may be a pentagon. If $H=0$, the number of quadrilaterals is $42-m$. If $H=1$, the number of quadrilaterals is $40-m$, since $T=2m-55$ in this case.

## 5. Stronger counts at stationarity

The last three witnesses require [the separate stationary bound](../stationary/check.py) $t_{ij}\le717/1000$. They apply after exclusion of crossings, so every edge has at most two common neighbors. Indeed each such neighbor produces an empty triangular face on one of the two sides. There is only one face on each side.

[check_faces.py](check_faces.py) uses the one-class scheme of §4, with this tighter upper endpoint, together with the stationarity multipliers and exact polynomial estimates of §3. Since a pair has the same multiplier in both directions, the pair coefficient $J$ is now $1+(1+t)\lambda_e(t)$. In addition the certificate subtracts several expressions with a nonnegative total. Write $e\in\{0,1\}$ for the current pair's contact designation, $j$ for the number of contacts in its triple, and $r=j-e$. Multiply each of the following expressions by a separate nonnegative polynomial of the current pair product, dependent also on $e$.

| Multiplier name | Coefficient in a triple | Sum over the 14 triples on the fixed pair $uv$ |
|---|---|---|
| min | $2(e-4)/14+r$ | $d_u+d_v-8$ |
| max | $2(6-e)/14-r$ | $12-d_u-d_v$ |
| common, only for $e=1$ | $2/14-\mathbf1_{r=2}$ | $2-\#(N(u)\cap N(v))$ |

Each polynomial is a sum of squares in the Chebyshev basis of the designated interval. This proves that the global lower bound of §4 is still valid. No common-neighbor bound for noncontacts is used. Each of the [quadrilateral](certs/quadrilaterals.json) and [two](certs/pentagon-a.json) [pentagon](certs/pentagon-b.json) files supplies one linear inequality. For every integer $n_4$ above the claimed maximum through nine, the checker substitutes $W=n_4+10m-240$ and $T=2m-56+H$. It requires at least one of the three exact bounds for $E$ to be strictly above $U_0$.

| Maximum $n_4$ | $m=36$ | 37 | 38 | 39 | 40 | 41 | 42 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $H=0$ | 9 | 8 | 7 | 7 | 6 | 5 | 4 |
| $H=1$ | impossible | 6 | 6 | 5 | 4 | impossible | impossible |

Entries marked impossible use §4 and the face counts there. The table gives necessary conditions only. See [the full local replay](replay.txt). The external inputs required before using this table are the earlier separation, graph and degree lemmas and the tighter stationary separation. The script in this directory verifies the additional inequalities.

## 6. Projecting the existing enumeration SDP

[project.py](project.py) is an optional floating search tool for ordinary typed certificates. It eliminates the linear moment equalities dual to triple constants and univariate shares. One pivot per repeated share suffices. Writing the relation as $A y_I+D y_J=c$, it substitutes $y_I=A^{-1}(c-D y_J)$ and reconstructs the omitted dual coefficients with the transposed inverse. The final vectors have the original layout. In full mode the intended model is unchanged, apart from removing numerical noise. Sparse modes such as `a1` keep all root features and restrict the Gram matrices proving positivity on triples. In `a1` the unweighted squares use only pure or multilinear monomials, and each box weight uses squares of affine functions. In `e1` the unweighted squares use only degree at most two. The determinant block is unchanged. Every dropped row of a Gram factor is zero when lifted. All solver results require fresh verification.

Run with NumPy, SciPy and Clarabel. From N16, this example uses the old upper endpoint for comparison. The default on graph keys is the stationary bound $717/1000$. For custom pair intervals pass the existing JSON configuration instead of a key.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
scratch=$(mktemp -d)
key=11.00000001111.1002483120820a0320c19982e8384
python3 smaller/bounds/project.py "$key" --D 6 --mode a1 --top 19/25 \
    --save "$scratch/sol.npz" --config-out "$scratch/cell.json"
PYTHONPATH=src python3 exact/mkcert.py "$scratch/cell.json" "$scratch/w.cert.json.gz" \
    --sol "$scratch/sol.npz" --refine 0
python3 exact/check16.py "$scratch/w.cert.json.gz"
```

This example was an already recovered exclusion. In a one-thread local pilot on its original cell the unprojected degree-four model took 61.7 seconds at tolerance $10^{-8}$ and the full projected model 37.0 seconds at $3\cdot10^{-8}$. The respective estimated margins were $-0.003568$ and $-0.003605$. Degree six in mode `a1` reduced 21,699 variables to 13,126 and returned a positive estimated margin of 0.02914 in 569 seconds. The ordinary exact checker accepted the lifted witness without refinement at $B\ge 92.940771677540394$. These timings are individual examples at the stated tolerances. They do not predict a campaign-wide speedup.
