# Independent review of N16 harmonic separation

The generic verifier's N16 branch, its fresh prerequisite chain, and the
final manuscript statement were reviewed independently. No mathematical
or coefficient-normalization gap was found. This is a static review of
the successful exact computation, not a second execution. The conclusion
is pair separation on the energy sublevel, not global optimality.

The prerequisite script freshly verifies the degree-eight lower certificate
and its certificate hash. It constructs an explicit dyadic-parameter
tetrahedral configuration. The geometry helper gives unit vectors and
checks the pair-label multiplicities through its exact signed-coordinate
action and label table. Its twelve contact values lie strictly below 1,
so the verified energy upper bound `92.911655303` is an actual competitor
bound. No stationarity assertion is needed for this step. The harmonic
checker requires the resulting scalar cutoff `89/100`, the same exact
upper bound, and the same lower-certificate hash.

For a distinguished pair there are fourteen incident triangles. The
summed lower certificate gives their SOS sum with coefficient `3/14`
and the two endpoint moment quadratic forms with coefficient `1/2`.
After completing the square and multiplying by `14/3`, the neighbor terms
have coefficient `14/3`; distributing each pair constant among fourteen
triangles gives coefficient `1/3`. This matches both the generic code and
the manuscript's substitution in the N14 formula. The two self terms
occur only for the zeroth harmonic. For positive harmonics the partner
term is `(1-t^2)^k v(t)`, and the two kernel permutations implement the
correct endpoint tangent frames. All tangent denominators are nonzero
on the tested interval.

The fresh lower verifier certifies positive definiteness of every moment
matrix. The nine rational inverse actions are checked by exact residuals.
Subtracting all moment terms, including the off-diagonal trace factor two,
leaves the complete nonnegative SOS polynomial. The Bernstein cover accepts
only a positive witness lower bound or a negative Gram determinant;
unfinished or unresolved cells prevent success. Thus the recorded
37-node, 19-leaf cover proves pair dots strictly below `4/5` on the
stated sublevel. The squared-distance bound `2/5` is correct.

The manifest binds the frozen witness, exact threshold and upper bound,
successful prerequisite and cover flags, geometry sources, lower verifier,
and Bernstein helper. It explicitly retains `global_optimality_proved:false`.
No mutable canonical report hash is used in this review.

Reviewed stable SHA256 values:

- Generic verifier: `f978a171d33d7884bf96ca92308233aa72db5610502d24f02926595d412e60e6`.
- N16 witness: `cb1fbf223711ee487b0ae446316670f4746e5c73bcbdf80ceec16578d50a5ca8`.
- N16 TeX: `ee4525d98e49d58d832b22426f1622d7c03e4dd2f30d28977f21aed35bf519d2`.
