# N16 Coulomb stationary cuts at D14

The candidate has twelve distinct interior contact values and no antipodal
contact. The rigorous pair reduction in pair_localization.md gives
r=89/100 for every relevant global minimizer. The saved D14 separator is
read from minorant-response-D14.json; no new SVD or large matrix assembly
is needed for the preliminary screens.

## Degree budget and sign proofs

Write C for the twelve contacts and C[2] for double interpolation. All
derivatives of phi are positive below1. Directly interpolating
psi=(1+t)phi'=2phi'-phi/2 is also valid: for m>=1,
psi^(m)=(1+t)phi^(m+1)+m*phi^m>0 on[-1,1). The following node multisets
give the maximal envelope degrees compatible with D14:

| Use | Lower nodes | Upper nodes | Degree |
|---|---|---|---:|
| Constant anchor | C[2],(-1)[2],eta_L[2] | C[2],(-1)[1],r[1],eta_U[2] | 27 |
| Linear/joint anchor | C[2],(-1)[1],eta_L[2] | C[2],r[1],eta_U[2] | 26 |

Every extra node is distinct from the other nodes in its own interpolation
problem and lies below1. It may lie above r: its squared remainder factor
does not change the sign, and the derivative in the Hermite remainder
remains positive on the larger interpolation interval. Thus the retained
lower extra node97/100 is legitimate despite r=89/100.

Constant geometric factors have degree1, while linear/joint factors have
degree2, so each final polynomial has degree at most28. For linear/joint
columns the phi and phi' node multisets agree separately on each side.
Consequently their psi interpolants are exactly2Ld-Lphi/2 and2Ud-Uphi/2.

## Stationary fields and normalization

For anchor z and pair x,y put u=z dot x, v=z dot y, t=x dot y. A tangent
field g(u)(z-u*x), with the anchor velocity zero, has pair first-variation
factor A=g(u)(v-ut)+g(v)(u-vt). At a stationary configuration each anchor's
sum of actual pair variations vanishes.

For g=1, Coulomb reduces the off-anchor variation to phi(t)(u+v)/2 and
the repeated-anchor term to phi(u)(1+u)/2. The constant columns use twice
this normalization. With s>0, put T_s=s/4+(1+t)/(2s). Gram positivity and
the arithmetic-geometric mean inequality give T_s>=|u+v|/2. The signed
upper bounds therefore use

    B_epsilon=(Uphi-Lphi)T_s+epsilon*(Uphi+Lphi)(u+v)/2,
    h_plus=Uphi(u)(1+u), h_minus=-Lphi(u)(1+u).

For g(u)=u+lambda, the sharper joint decomposition is

    phi'(t)A=phi(t)*[(u+v+lambda)^2-lambda²]/4
              -psi(t)*(u-v)^2/2.

It gives the two upper bounds

    Bplus=Uphi*(u+v+lambda)^2/4-Lphi*lambda²/4-Lpsi*(u-v)^2/2,
    Bminus=Upsi*(u-v)^2/2+Uphi*lambda²/4-Lphi*(u+v+lambda)^2/4.

The retained anchor split is
p=(1+u+lambda)^2/4 and q=(1-u²+lambda²)/4, both nonnegative on[-1,1],
with p-q=(u+lambda)(1+u)/2. Use hplus=Uphi*p-Lphi*q and
hminus=Uphi*q-Lphi*p. In both families the final polynomial is

    K=Sym[B+h/7],

because2/(N-2)=1/7. Its ordered-triple sum is twice the sum of the bounded
anchored variations, and is nonnegative at a stationary configuration.

Every tetrahedral family here has centroid zero and isotropic second
moment. Therefore the aggregate anchor velocity vanishes at each vertex
throughout the family for every g=u+lambda (and g=1). Double interpolation
at all contact values makes the envelope errors and their first parameter
derivatives vanish at the candidate. This proves all three dependencies:
candidate evaluation and both family-parameter derivatives.

## Full joint PSD blocks

Write K(lambda)=K0+lambda*K1+lambda²*K2. Its homogeneous matrix polynomial
has entries K0,K1/2,K2. For alpha!=0 its quadratic form equals
alpha²*K(beta/alpha); the alpha=0 case follows by continuity. Its aggregate
at every localized stationary configuration is therefore positive
semidefinite. This permits an arbitrary PSD2x2 multiplier, rather than
selecting finitely many lambda rays. In the prepared svec map the three
columns are K0,K1/sqrt2,K2; the coordinate multiplier is
(C00,sqrt2*C01,C11). This gives the correct trace pairing.

## Numerical results and preparation

The screen scanned thirteen extra-node choices independently on both sides.
Among1014 signed-family screens, the constant negative column at s=1/2
paired to-3.50224231524e-6. The two signed joint matrices had negative
dual eigenvalues about-7.65705e-7 and-9.88508e-7. A finite negative ray
g=u+4 paired to-7.24719914552e-6. The baseline numerical margin was
-5.00897563766e-6. Scalar rays can be rescaled; their raw magnitudes are
not estimates of the next SDP margin.

The prepared input keeps every ordinary matrix and the target unchanged,
then adds three zero-margin blocks of orders1,2,2: the negative constant
column and both signed domain-anchor joint matrices. The retained extra
nodes are upper-9/10 and lower97/100 for the constant/negative joint,
and upper-9/10 and lower93/100 for the positive joint. It has865 rows,
rank862, and42097 packed Gram coordinates. Coefficient matrices occupy
291,311,240 bytes. Preparation took9s on one GCP core with606MiB peak RSS.

Every retained direct polynomial expansion matched the shortcut dual
pairing within1e-90. Candidate-value and both parameter-gradient residuals
were below8.1e-99 at100 decimal digits. An independent numerical stationary
octagonal antiprism at height.50856203334 has maximum pair dot.782859319,
inside the verified domain; all auxiliary aggregate matrices were positive
there, with smallest joint eigenvalue above6.26e-6. These are numerical
controls, not a replacement for the analytic argument or a rigorous
certificate reconstruction.

Files:

* probe_stationary_coulomb.py and logs/stationary-coulomb-D14.json contain
  the node choices, all retained scalar/matrix coefficient columns and
  input/source hashes.
* prepare_stationary_coulomb.py and logs/stationary-face-D14.pkl.report.json
  record the dependency, packing, and stationary-test controls.
* The full input is work/research-20260920/stationary-face-D14.pkl on GCP.

The two-core bounded native run finished after46 iterations in1159.7s,
with4.19GiB peak RSS. It used RHS scale10000, tolerance1e-10, released the
input during the solve, and saved a thin result. Its margin was
-4.577054552467348e-6, an improvement of about8.62% over the ordinary
baseline, but still negative. The solver returned phasepFEAS; this is not
an optimality or infeasibility certificate. The scaled primal-dual gap
was2.27245e-5, or2.27245e-9 in the original objective units.

The independent audit_stationary_result.py reconstructs every returned
matrix in the unchanged input coordinates and checks the thin-result input
hash. Every packed-coordinate discrepancy was exactly zero in binary64.
The full row-scaled coefficient residual was9.72e-12. The two joint
auxiliary matrices were positive semidefinite numerically, with smallest
eigenvalues1.70e-10 and5.57e-10; the constant scalar was1.06e-10 and
effectively inactive. The direct dual target pairing was-4.57932700672e-6,
and the weighted dual trace was0.99999999878. Some direct dual block
eigenvalues were as low as-2.55e-10, so the returned functional is only a
proposal for further numerical screens.

The result, direct functional, log, and independent audit are preserved in
experiments/logs/stationary-sdpa-D14.* and stationary-result-audit.*.
The prepared input SHA256 is
d8e29d09a430c889be193705143fa7c5e0c518ce9c58cf2b03eb7653eff8a5d8;
the launch adapter SHA256 is
b67d4f79a9e1326dffd9c315e1244f79b1edebd8fad7e2ecae3bea125ee1b594.
Global optimality remains open.
