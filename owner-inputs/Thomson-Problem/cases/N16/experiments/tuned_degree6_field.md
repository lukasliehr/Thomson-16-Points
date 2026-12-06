# A candidate-tuned N16 stationary field at D15

Let \(X_*\) be the certified stationary tetrahedral configuration and define

\[
W_p(x)=\sum_{z\in X_*}(x\cdot z)^p\bigl(z-(x\cdot z)x\bigr).
\]

These fields are tangent and tetrahedrally equivariant. At each fixed
tetrahedron vertex its order-three stabilizer forces every \(W_p\) to
vanish. On the free twelve-point orbit, it suffices to impose vanishing
at its representative \(x_0=(a,b,c)\).

The two vectors \(W_3(x_0),W_2(x_0)\) form a tangent basis. This is checked
rigorously over the entire isolating parameter box: the determinant of
their last two components lies in an Arb interval centered at

\[
0.00087405850655266178679
\]

with radius below \(5\cdot10^{-90}\), and \(a>0\). Define the exact numbers
\(\alpha,\beta\) by those two component equations

\[
W_5(x_0)=\alpha W_3(x_0)+\beta W_2(x_0).
\]

Tangency and \(a>0\) give the first component as well. Equivariance then
gives vanishing at all sixteen vertices for

\[
g(t)=t^5-\alpha t^3-\beta t^2.
\]

The verified parameter-box enclosures give
\(\alpha=-2.13775048329\ldots<0\) and
\(\beta=-1.66427384360\ldots<0\). These coefficients are fixed at \(X_*\);
they are not retuned when differentiating the surrounding family.

## Why the two family derivative dependencies still vanish

For any configuration \(X\), the sum over all anchors of the actual first
variation is the energy gradient paired with the aggregate field \(W_g\).
At \(X_*\), both the full energy gradient and \(W_g\) are zero. The
derivative of their pairing is consequently zero in every direction.
Thus root-only vanishing suffices. Vanishing throughout the two-parameter
family is not required.

The envelope errors vanish to first order at every candidate pair product,
because all twelve interior contacts are interpolated twice. Therefore
the upper-bound polynomials also annihilate candidate evaluation and both
family-parameter derivative functionals.

## Valid polynomial bounds

The construction combines signed upper bounds for powers 5, 3 and 2 with
the positive coefficients \(1,-\alpha,-\beta\). For odd \(p=3,5\), put

\[
C_+=(u+v)(u^p+v^p),\qquad C_-=(u-v)(u^p-v^p).
\]

Both are nonnegative for real \(u,v\), by monotonicity and oddness of the
power function. The Coulomb identity is

\[
\phi'(t)A_p=\phi(t)C_+/4-\psi(t)C_-/2,\qquad
\psi(t)=(1+t)\phi'(t).
\]

The anchor split uses
\[
p_u=u^{p-1}(1+u)^2/4,\qquad
q_u=u^{p-1}(1-u^2)/4,
\]
so \(p_u-q_u=u^p(1+u)/2\), with both terms nonnegative on \([-1,1]\).

For power 2, write \(S=u^2+v^2\), \(d=u-v\), \(w=u+v\), and
\(w_\pm=(3+t)/4\pm w/2\). Gram positivity gives \(w_\pm\ge0\).
The signed bounds follow from
\[
\phi'A_2=\phi Sw/4-\psi d^2w/2.
\]
The anchor factor \(u^2(1+u)/2\) is nonnegative. Each combined polynomial
is symmetrized with anchor coefficient \(1/7\).

The envelope degrees and node multisets are:

| Power | Degree | Lower extra conditions | Upper extra conditions |
|---|---:|---|---|
| 5 | 24 | \(-1\), simple | \(89/100\), simple |
| 3 | 26 | \(-1\) simple, \(\eta_L\) double | \(89/100\) simple, \(\eta_U\) double |
| 2 | 27 | \(-1\) double, \(\eta_L\) double | \(-1\) and \(89/100\) simple, \(\eta_U\) double |

Every row also includes the twelve doubled candidate contacts. The
Hermite remainder signs give genuine lower and upper bounds on the
certified pair domain. Extra doubled nodes may exceed its upper endpoint,
provided they remain below 1. The common node multisets allow the direct
\(\psi\) interpolants to be computed as \(2I(\phi')-I(\phi)/2\).
The geometric factors have degrees 6, 4 and 3, respectively, so every
resulting column has total degree at most 30.

## Bounded screen and controls

The script tuned_degree6_field.py chooses upper and lower extra nodes
independently on a fourteen-node grid. For the exported D15 functional,
the best combined positive and negative signed columns pair to

\[
1.03899134361\cdot10^{-7},
\qquad
-1.00490170317\cdot10^{-7}.
\]

The negative sign supplies a new numerical cut, but its scale is much
smaller than the remaining margin \( -2.10709\cdot10^{-6}\). No new SDP
has been run using these columns.

The candidate value and two derivative residuals are below
\(4.2\cdot10^{-139}\), and the direct expanded coefficient pairings agree
within \(8\cdot10^{-144}\). Separate pointwise bounds on test Gram triples
and the aggregate inequalities on a stationary octagonal antiprism pass.
The report contains the Arb tuning enclosures, the complete columns, all
selected node choices and source hashes. It is saved with the log in
experiments/logs/tuned-degree6-field-D15.*.

Only the denominator and sign enclosures are rigorous arithmetic checks
in this screen. The coefficient, dual and stationarity residuals are
numerical controls; global optimality remains open.
