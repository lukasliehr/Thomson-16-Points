# N16 SOS cuts on the certified pair domain

The verified scalar-defect localization gives every pair dot product less
than (r=89/100) for any configuration whose energy is no larger than the
candidate upper bound. On its triple Gram domain the following weights
are nonnegative:

* (r-u);
* ((r-u)\det G);
* ((r-u)(r-v)(r-t));
* (3r-u-v-t).

Here (G) is the three-point Gram matrix. Symmetrized polynomial squares
with these weights can be used after this localization. They do not have
to be nonnegative on the larger, unlocalized Gram domain.

The script `probe_pair_domain.py` adapts the existing N16 face probe, using
an **unweighted** sampled square metric for conditioning. This matters
because the sampled triples need not satisfy the cutoff. It also tests the
ordinary weights (1,1-u^2,\det G) as numerical controls. All candidate
kernel projections and eigenvectors remain floating proposals.

The input functional comes from the completed stationary D14 run, whose
negative margin is (-4.57705455247\cdot10^{-6}). That run ended in phase
`pFEAS`, so its dual is a diagnostic proposal rather than a certified
separator. The strongest new normalized eigenvalues were

| Weight and symmetry block | Least eigenvalue |
|---|---:|
| ((r-u)\det G), even | (-9.57228\cdot10^{-8}) |
| (r-u), even | (-7.98271\cdot10^{-8}) |
| Product, trivial | (-1.91854\cdot10^{-8}) |
| Product, standard | (-9.45643\cdot10^{-9}) |

The sum weight gave no negative directions. Ordinary-weight controls were
no smaller than (-4.17\cdot10^{-10}), with determinant controls above
(-5\cdot10^{-12}). Direct coefficient pairings of retained atoms matched
their matrix pairings to about (2\cdot10^{-13}) or better. These comparisons
support further numerical exploration; they do not certify an exact face
or a lower bound.

`prepare_pair_domain.py` retains at most three directions below
(-10^{-9}) in each useful block and allows all cross terms. The six PSD
orders are (3,1,3,1,3,2), totaling 23 packed coefficients. Their margin
weights are zero. Reprojection leaves a maximum floating generator
residual (1.14\cdot10^{-12}). The small sampled conditioning matrices
have eigenvalues within (10^{-9}) of 1. Preparation took 49 seconds on
one GCP core under a 5 GiB virtual-memory cap.

The auxiliary data are stored remotely as
`work/research-20260920/pair-domain-subspaces-D14.pkl`.
`merge_pair_domain.py` appends them to the unchanged ordinary and
stationary blocks and checks the expected rank of 862 among 865 rows.
Its output is `work/research-20260920/stationary-pair-domain-face-D14.pkl`.
Reports, logs, exact weight provenance and source hashes are preserved in
`experiments/logs/`.

The separate envelope response screen used the latest dual at 120 decimal
digits. A refined 19-node grid gave a best joint normalized eigenvalue of
(-4.21534\cdot10^{-9}), using upper extra node (-.97) and lower extra
node (.91). The constant negative pairing was
(-5.15274\cdot10^{-9}). These are much smaller than the remaining margin;
the retained direct polynomial expansions agree with the shortcut pairings
to better than (10^{-90}). They are not included in the prepared cutoff
augmentation, which already keeps the original signed joint blocks.

Global optimality and rigorous infeasibility both remain unproved.

## Bounded augmented solve

The two-core native solve completed 46 iterations in 553 seconds, with
4.20 GiB peak RSS. It used a 12 GiB virtual-memory cap, a 1800-second
deadline, RHS scale (10^4), tolerance (10^{-10}), and at most 60
iterations. The result remained negative at

\[
\lambda=-4.574208429637455\cdot10^{-6},
\]

only about (0.062\%) better than the preceding stationary solve. Its
phase was `pFEAS`, with primal-dual gap (1.556\cdot10^{-9}) in original
objective units. The independent coordinate audit reconstructed every
returned block with zero discrepancy, confirmed numerical PSD of all
zero-margin blocks, and found a full row-scaled residual
(6.265\cdot10^{-13}). The direct dual target pairing was
(-4.575764406999\cdot10^{-6}), with weighted trace (0.999999999678).
The result is a negative numerical proposal, not a certified obstruction.

The launch input SHA256 is
`ddd79df7f8b97e1788e9e4e577c369bd3965b7673b05fd11439a5150be4a5284`;
the launch adapter SHA256 is
`f916101b2e786c9454f4779e94b3db0baab8dddb2e26d6dc731f343e7f759dbf`.
The launch record, solver report, full log, exported functional and audit
are saved in `logs/stationary-pair-domain-*`.
