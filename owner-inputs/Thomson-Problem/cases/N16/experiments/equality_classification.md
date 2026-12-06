# Conditional classification of equality for N16

This argument does not establish global optimality. It gives uniqueness
provided a future sharp certificate supplies the contact set and exact F0
kernel stated below. The finite geometric checks already pass in Arb.

Let X=T union P be the candidate defined by the unique stationary parameter
root in proofs/stationary-root.json. Here T is the regular tetrahedron
{s/sqrt3: s in S}, S the four sign vectors with product+1, and P is the
twelve-point orbit of x0=(a,b,c) under cyclic permutations and even sign
changes. Let C be its twelve distinct pair products, with the labels of
tetra_model.py. There is no antipodal contact.

The two vertex profiles, excluding the vertex itself, are:

| Contact label | Fixed tetrahedron profile | Moving profile |
|---|---:|---:|
| tet=-1/3 | 3 | 0 |
| Each of cross0,...,cross3 | 3 | 1 |
| Each of half0,...,half2 | 0 | 1 |
| Each of third0,...,third3 | 0 | 2 |

Both profiles have multiplicity0 at-1 and multiplicity1 at the
self-product1. Write
m_T,m_P for their power-moment vectors in degrees0 through14.

**Conditional proposition.** Suppose Y consists of16 distinct points on
S², every pair product belongs to C union{-1}, E(Y)=E(X), and every vertex power-moment
vector of degrees0 through14 belongs to span{m_T,m_P}. Then Y is congruent
to X, up to an orthogonal transformation and relabelling.

## Integer profiles and the four fixed vertices

The fourteen nodes C union{-1,1} are distinct. The square Vandermonde matrix
with powers0 through13 is invertible. Thus a moment relation
m_y=alpha*m_T+beta*m_P also holds for the multiplicity vectors. The
self-product multiplicity gives alpha+beta=1. Since both candidate profiles
have multiplicity0 at-1, Y has no antipodal pairs. The multiplicity at half0
is beta, so beta is a nonnegative integer. The multiplicity at tet is
3alpha, so alpha>=0. Hence beta is either0 or1. Each vertex has exactly
one of the two displayed profiles.

Their vertex potentials V_T,V_P satisfy V_P-V_T>1/10, as rigorously checked
throughout the isolating parameter box. If p vertices have fixed profile,
then

    E(Y)-E(X)=(p-4)(V_T-V_P)/2.

Energy equality therefore gives p=4. Each fixed-profile vertex has exactly
three tet-neighbors. A moving-profile vertex has none, so these neighbors
are precisely the other three fixed-profile vertices. Their Gram matrix
has diagonal1 and off-diagonal-1/3. After an orthogonal transformation
they are exactly T.

## Twenty-four possible moving positions

Each fixed-profile vertex meets every moving-profile vertex at a cross
contact, since its other three neighbors already account for its tet
contacts. Consequently any moving vertex has cross contacts with all four
points of T. Its profile gives multiplicity1 for each cross value, so
the four values occur exactly once.

The map x -> (t dot x)_(t in T) is injective because T spans R³. Therefore
there are at most4!=24 possible positions, one for each assignment of the
four distinct cross values to T. Every permutation of the tetrahedron
extends to an orthogonal transformation, since it preserves its Gram
matrix. Applying these transformations to x0 realizes all24 assignments.
They are distinct because the four cross values are distinct.

The determinant+1 tetrahedral subgroup has order12, and its orbit P+
is exactly P. The other coset gives the mirror orbit P- obtained, for
example, by interchanging the last two coordinates. These two orbits are
disjoint and together contain all24 possible positions. The terminology
only distinguishes these two sets; orthogonal congruence allows reflection.

## Excluding a mixture of the two orbits

The Arb check equality_support_probe.py verifies all144 pairs
(x,y) in P+ times P-. For every such pair and every contact c in C,

    |x dot y-c|>1/400.

The check uses the full exact dyadic parameter box, so it holds at the
isolated root. Hence Y cannot contain a point of each orbit, because all
its pair products must belong to C. All twelve moving points lie in one
orbit. Distinctness and the orbit size force the whole orbit to occur.
If it is P-, the coordinate reflection maps Y to X; if it is P+, Y=X.
This proves the conditional proposition.

## Required certificate hypothesis

The numerical ordinary F0 face has ambient order15 and projected order13.
If an exact certificate verifies that projected basis has rank13 and its
corrected Gram matrix is positive definite, its kernel is exactly the
two-dimensional span of m_T,m_P. The usual moment equality condition then
supplies the assumed vertex-moment relation. The current degree28 Hermite
minorant interpolates all twelve candidate contacts twice and-1 with
multiplicity5. Its remainder has factor(t+1)^5 times the twelve squared
contact factors, so its equality set is C union{-1}. This explains why the
Vandermonde step includes the otherwise absent antipodal contact: the F0
profiles force its multiplicity to be zero. These hypotheses are not proved
by the current support check or by a numerical SDP proposal.

The support report is experiments/logs/equality-support.report.json. It
verifies the profiles exactly from the label table, the distinct contacts,
the potential gap, and all cross-orbit exclusions in512-bit Arb arithmetic.
The observed potential gap is about.1195605 and the smallest cross-orbit
separation is about.00255848. Both rational lower bounds above are checked
explicitly. Source hashes and the root-data hash are recorded in the report.

The N07 researcher independently reviewed the classification and finite
checks, including the antipodal endpoint in the Vandermonde step. No gap
was found within the stated conditional scope. The support script rejects
Python optimization modes that would disable its assertions.
