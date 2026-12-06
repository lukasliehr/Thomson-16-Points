# Independent review of the N16 stationary and local result

The parent agent reviewed `experiments/tetra_model.py`,
`experiments/verify_stationary.py`, the dyadic root proposal, and the analytic
argument in `NOTES.md`. No gap was found in the local result. This review
does **not** establish global optimality.

The independent 1024-bit rerun on GCP passed. Its report, log and accepted
source hashes are `local_independent_1024.report.json`,
`local_independent_1024.log`, and `local_independent_1024.sources.sha256`.
The root contraction, symmetry checks and 29-dimensional Hessian positivity
all passed; the verifier took 0.0074 seconds.

The reviewed implications are:

1. The signed cyclic coordinate transformations are the 12 orientation-preserving
   tetrahedral symmetries. The symbolic pair-label construction reduces
   products of coordinates correctly, and the 120 pair multiplicities agree
   with the explicit coordinates.
2. The second-order jets implement the product and chain rules, including
   the reciprocal and square-root derivatives. The matrix C used in the
   contraction is a fixed dyadic proposal. The verified strict inclusion and
   derivative norm imply a unique fixed point in the closed box by Banach's
   theorem. Since C times the Jacobian is within norm one of the identity,
   C is invertible; the fixed point is exactly a zero of the energy gradient.
3. The stabilizer of each fixed tetrahedral vertex rotates its tangent plane
   nontrivially, so its invariant tangential force is zero. The generic orbit
   has 12 vertices. Its seed chart has rank two, so the two parameter derivative
   equations annihilate both tangential components of its force. Group
   invariance propagates this stationarity to the whole configuration.
4. Each pair contributes the stated Euclidean Coulomb Hessian together with
   the spherical radial correction. The interval LDL calculation has positive
   pivots on a 29-dimensional principal minor. The deleted rotation-coordinate
   determinant is nonzero, proving transversality to the 3-dimensional rotation
   orbit. At the stationary point, the remaining Hessian positivity implies
   strict local minimality modulo rotations.

The candidate is chiral. Interchanging its two free coordinate ratios gives
an orientation-reversed branch with the same energy. Any future global
uniqueness statement must distinguish orthogonal congruence from congruence
by rotations. The present theorem concerns only the certified local branch.
