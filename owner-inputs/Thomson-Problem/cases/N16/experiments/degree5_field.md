# A stationary direction from the absent tetrahedral harmonic of degree5

This supplies an analytic D15 stationary inequality, not an optimality certificate.
It applies to every finite unit configuration invariant under the proper
tetrahedral group used in tetra_model.py.

For a configuration Z define S_k(x)=sum_(z in Z)(z dot x)^k and
M=sum_z z1*z2*z3. Even coordinate sign changes annihilate every Cartesian
moment whose three exponent parities differ. Hence at degree3 only the
monomial of exponents(1,1,1) survives, giving

    S3(x)=6M*x1*x2*x3.

At degree5 only permutations of(3,1,1) survive. Cyclic symmetry makes the
three corresponding moments equal. The checker constructs the four fixed
vertices and twelve signed cyclic images of (a,b,c), then derives

    sum_z z1^3*z2*z3 = sum_z z1*z2^3*z3
                     = sum_z z1*z2*z3^3 = M/3.

The multinomial coefficient is20, so

    S5(x)=(20/3)M*x1*x2*x3*(x1²+x2²+x3²).

On S², S5=(10/9)S3. The aggregate anchored field for g=t^m is
W_g=grad_S² S_(m+1)/(m+1). Consequently

    W_(t^4)=(2/3)W_(t²),
    W_g=0 for g(t)=t^4-(2/3)t².

To check the constrained derivative directly, set
F=S5/5-(2/9)S3. The checker forms
Pi_i=(x1²+x2²+x3²)*partial_i F-x_i*(x dot grad F), and reduces each Pi_i
modulo both a²+b²+c²-1 and x1²+x2²+x3²-1. Each remainder is zero, while
the Euclidean gradient is not the zero polynomial. Thus this holds everywhere
on S² and throughout the candidate's full two-parameter family, without
tuning coefficients to the root. All aggregate actual first variations
therefore vanish, as do their parameter derivatives.

## A small uniform tangent-field bound

Put z=t². The tangent velocity magnitude is
z*|z-2/3|*sqrt(1-z). It is strictly below1/10 on[0,1]:

* For z in[0,1/5] or[7/15,2/3], the quadratic z(2/3-z) is at most7/75,
  already less than1/10.
* For z in[1/5,7/15], it is at most1/9 and sqrt(1-z)<=sqrt(4/5).
  Their product is less than1/10 because4/405<1/100.
* For z in[2/3,1], set w=z-2/3. Since z<=1, the magnitude is at most
  w*sqrt(1/3-w), whose maximum is2/27 at w=2/9.

The Gram determinant identities

    Gamma=(1-u²)(1-t²)-(v-ut)²
         =(1-v²)(1-t²)-(u-vt)²

and the speed bound give |A|<=1/5 for
A=g(u)(v-ut)+g(v)(u-vt) on the Gram domain. The polynomials

    P=1/10+A/2, Q=1/10-A/2

are nonnegative on the Gram domain, and P-Q=A. Their degree is6.

The checker also derives the distance-variable Coulomb rule from
d=2(1-t): if phi=d^(-1/2), then d phi'(t)=phi(t). For every envelope pair
L<=phi'<=U and P,Q>=0, it verifies the signed identities

    U P-L Q=phi' A+(U-phi')P+(phi'-L)Q,
    U Q-L P=-phi' A+(U-phi')Q+(phi'-L)P.

The anchored factors satisfy the same decomposition after replacing A by
g(u)(1-u^2)=hp-hq. These are aggregate signed identities; the checker makes
no pointwise nonnegativity claim about either signed column.

## Degree30 certificate columns

At the twelve interior candidate contacts, degree24 envelopes for phi'
are available: the lower uses an additional simple condition at-1,
and the upper an additional simple condition at the certified r=89/100.
The twelve double contacts and one endpoint give 25 Hermite conditions. Hence
Uphi'*P-Lphi'*Q and its swapped counterpart have degree at most30. The exact
checker certifies this contact count and degree budget; the envelope remainder
signs are checked separately during numerical preparation.

The anchor first-variation factor is

    g(u)(1-u²)=u^4(1-u²)-(2/3)u²(1-u²).

The two displayed factors are nonnegative on[-1,1] and enter with opposite
signs, giving a degree6 anchor split with the same derivative envelopes. Add the anchor term
with coefficient1/7 and symmetrize. The resulting signed columns have
nonnegative triangle sums at stationary configurations inside the
certified pair domain. All envelope errors vanish to first order at the
candidate contacts, so both columns preserve candidate evaluation and
both family-parameter derivatives. They fit D15 exactly.

## Independent checks and preparation

The N07 researcher independently reviewed the harmonic identity, all three
speed estimates, envelope signs, degree count and anchor normalization, and
found no gap. The script `prepare_degree5_field.py` also checks the speed
bound directly in exact rational arithmetic. For (z=t^2), it proves

    1/100-z²(z-2/3)²(1-z)>0

with four Bernstein cells, the intervals of length (1/4) partitioning
([0,1]). Their coefficient lower bounds are respectively (143/76800),
(127/115200), (47/7200), and (1/225).

Both constructed columns have total degree 30. At 120 decimal digits their
candidate-value and two family-derivative residuals are below (1.5e-119).
Independent direct polynomial evaluations agree with the factored formulas
within (2.2e-121). On a separately computed stationary octagonal antiprism
inside the certified pair domain, both aggregate columns are positive,
about (5.024e-5). These coefficient and stationarity checks are numerical
controls; they do not supply a global certificate.

The ordinary D15 face was prepared in 46 seconds on one GCP core, with
4.21 GiB peak RSS. It has 1041 coefficient rows, rank 1038, and 79,612
packed Gram coordinates. The least retained singular value is (1.968e-11),
while the three omitted singular values are about (8.46e-16); the scaled
target range residual is (9.34e-20). Adding the two new scalar blocks gives
`work/research-20260920/degree5-face-D15.pkl` on GCP. The reports and logs
are preserved in `experiments/logs/`.

The nine zero-margin D14 stationary and cutoff blocks were then carried
forward by matching their exact monomial labels and setting all new-degree
coefficients to zero. The coefficient copies and added zeros were checked
entrywise. Together with the two new scalar blocks, the combined proposal
has 79,644 Gram coordinates and the same rank 1038. Its scaled target range
residual is (1.41e-19). The six-core bounded native solve was launched on
GCP at 18:29:48 UTC on 20 September 2026, with a 30-minute initial budget,
18 GiB virtual-memory cap, RHS scale (10^4), tolerance (10^{-10}), and
at most 60 iterations. Input and launch hashes are preserved in
`logs/combined-sdpa-D15.launch.txt`. No outcome or positivity claim is
inferred from this launch.

The run subsequently finished normally in 578 seconds and 36 iterations,
with 9.46 GiB peak RSS. Its margin remained negative,

    lambda=-2.1070862392440703e-6.

The solver reported `pdOPT`, but this is a numerical status, not a rigorous
infeasibility conclusion. The retained equation residual was (1.63e-10)
and the full row-scaled residual (4.16e-12). An independent audit found
zero coefficient-coordinate and symmetry discrepancies; the smallest
auxiliary primal eigenvalue was (5.43e-7). The direct dual target pairing
agreed with the margin to (2.8e-20), its weighted trace was
(1.00000000543), and its smallest block eigenvalue was about (-6.16e-11).

The negative new degree5 column was active, with coefficient about .3057;
the positive one had coefficient about (9.82e-5). A numerical all-minorant
response also remains negative. Every sharp degree30 polynomial has the
form (H_{23}+W_{24}q_6). The positive Gauss--Radau rule for the exported
functional had endpoint (-1) and three interior nodes approximately
(-.91904,.84513,.95559). Its attained support value was
(-2.10508873160e-6), only slightly above the fixed-minorant pairing.
The moment residual was below (9e-150); this remains a numerical
diagnostic, not a certified obstruction.

The solver, audit and minorant-response evidence is saved under
`logs/combined-*` and `logs/minorant-response-D15.*`. The corresponding
response script reads the exported functional directly, so it does not
reconstruct a trace normalization that would be invalid for zero-margin
auxiliary blocks. No N16 global optimum has been proved.
