# Stationary pair bounds for 16 charges

These restrictions require stationarity and $E\le U_0=92.911655303$. They apply to every global minimizer. Two independent pieces of the earlier sublevel proof give a competitor below $U_0$ and $t<19/25$ for each pair. The following strengthens that cutoff to $717/1000$ and proves a gap for pairs without a common contact. The method is adapted from [the parallel N15 pair argument](../../../N15/reduction/analytic/README.md). All verification code needed here is included.

## Derivation

Fix unit points $X,Y$, $t=X\cdot Y$. Let $Z$ be the other 14 points. For $z\in Z$ put $a=X\cdot z$, $b=Y\cdot z$ and
$$
 f(t)=(2-2t)^{-1/2},\qquad R(z)=(b-ta)f'(a)+(a-tb)f'(b).
$$
Vary the two anchors in the tangent directions $Y-tX$ and $X-tY$. Since $2(1-t^2)f'(t)=(1+t)f(t)$,
$$
 (1+t)f(t)+\sum_Z R(z)=0 .
$$
We may add any scalar $c$ times this equation to $E$.

The JSON data give a degree-11 polynomial $h=\sum h_l P_l$ in standard Legendre polynomials with $h_l\ge0$ for $l>0$. The checker proves $1-rh(1-r^2/2)\ge0$ on $[0,2]$, so $h\le f$ on the whole pair domain. In the frame along $X+Y,X-Y$ and their orthogonal complement write $(u,v,w)$ for the coordinates of $z$, with the frame vectors normalized. Put
$$
 p=(1+t)/2,\quad q=(1-t)/2,\quad A=(a+b)/2=\sqrt p\,u,\quad B=(a-b)/2=\sqrt q\,v,
 \qquad D=pq-qA^2-pB^2=pq\,w^2 .
$$
The addition formula is $\Phi_l(z)\cdot\Phi_l(z')=P_l(z\cdot z')$, where the coordinates are real and imaginary parts of $\gamma_{lm}P_l^{(m)}(u)(v+iw)^m$ for $0\le m\le l$, with $\gamma_{lm}^2=(1+[m>0])(l-m)!/(l+m)!$. The superscript is an ordinary derivative. Thus the energy on $Z$ is at least
$$
 91h_0-7\sum_{l>0}h_l+\tfrac12\sum_{l>0}h_l\|\sum_Z\Phi_l(z)\|^2.
$$

For the stored coefficients $d_{lm}$ (even $m$ only and $h_l>0$), use the real coordinate weights $d_{lm}p^{l/2}q^{m/2}/\gamma_{lm}$. Completing squares in the last sum yields $\sum_Z L(z)-C(t)$ as its lower bound, where
$$
 L(z)=\sum d_{lm}p^{l/2}q^{m/2}P_l^{(m)}(u)\operatorname{Re}(v+iw)^m,
 \qquad C(t)=\sum\frac{d_{lm}^2p^l q^m}{2h_l\gamma_{lm}^2}.
$$
The powers clear every square root by parity. In the code the factors of $d_{lm}$ are
$$
 \sum_{i\ge m} [x^i]P_l(x)\,\frac{i!}{(i-m)!} A^{i-m}p^{(l-i)/2},
 \quad
 \sum_{j=0}^{m/2}(-1)^j\binom m{2j}B^{m-2j}p^{m/2-j}D^j.
$$
Only nonzero polynomial coefficients are included. Define
$$
 M(t)=(1+c(1+t)) f(t)+91h_0-7\sum_{l>0}h_l-C(t)-U_0 .
$$
It suffices to show $M(t)+14[f(a)+f(b)+L(z)+cR(z)]>0$ for each other point. Averaging proves $E>U_0$ on the excluded interval.

## Exact evaluation

On each interval $[t_0,t_1]$ use the Taylor expansion of $f(t)$ through order three at $t_0$ with $f(t_0)$ rounded down to a multiple of $10^{-14}$ by integer square root. Discarded terms in the expansion are nonnegative, and $c\ge-1/2$ ensures a nonnegative multiplier. Write $r=|X-z|,s=|Y-z|$ and multiply by $r^3s^3>0$. Since $f'(a)=1/r^3$, this is a polynomial in $r,s,t$. Convert each variable to the Bernstein basis of its interval. Strict positivity of every coefficient layer in $t$ follows by exact midpoint subdivision in $r,s$ using integer arithmetic.

* [check.py](check.py) uses [separation.json](separation.json) with $t\in[0.717,0.76]$ and $r,s\in[0.69282,2]$. It verifies the 22 layers with 327 rectangles.
* [gap.py](gap.py) covers $[-0.15,0.50]$ with 80 closed intervals from [ranges.json](ranges.json). For a pair with **no common contact** every $z$ has $a<0.3$ or $b<0.3$. The summand is symmetric in the two anchors. It suffices to use $r\ge1.183215956$, $s\ge0.752329$, from $a\le0.3$ and the new upper bound on $b$. The checker verifies the interval endpoints, both chord roundings and all inequalities with 19,143 rectangles. The witness field `t` denotes the search point. The exact calculation uses the actual lower and upper endpoints in each row.

Consequently any pair with no common contact has product **below −0.15 or above 0.50**. In a labelled pattern this condition is known whenever one endpoint is closed and the two rows have disjoint support. A contact must then be in $[0.50,0.717]$ and a noncontact in $[-1,-0.15]$. If $k\ge1$ distinct common neighbors are known instead, Cauchy-Schwarz against their sum gives
$$
 t\ge\frac{2k(0.3)^2}{1+(k-1)0.717}-1 .
$$
Indeed their sum has squared norm at most $k(1+(k-1)0.717)$ and dot product at least $2k(0.3)$ with $X+Y$. These implications are applied by [tight.py](../solve/tight.py), including the special case of a closed center whose neighbors are all closed. They are valid for every occurrence in a complete configuration.

## Replay

From the N16 folder run `python3 -B smaller/stationary/check.py` and `python3 -B smaller/stationary/gap.py`. Only the standard library is needed. The numerical search scripts use SciPy, NumPy and Clarabel. No numerical solver output is trusted. [Replay log](replay.txt)
