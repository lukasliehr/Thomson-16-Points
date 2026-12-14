# Thomson 16 on the unit sphere

14 December 2026 · [Proof manuscript](smaller/PROOF.md) · [Verification guide](smaller/README.md) · [Main replay](smaller/results/full-replay.txt) · [New energy argument](smaller/zonal/README.md)

## Audit revision

Use `N16-proof-audited.tar` for the corrected copy. [The second audit](recheck/README.md) found an arithmetic error in the local third-derivative comparison. The corrected bound is 532 and the verified Hessian lower bound on the slice is 0.2402, above the required 0.2. The correction changes no certificate or theorem. The original archive is retained for comparison.

## Result

The proposed computer-assisted proof leaves **only the chiral tetrahedral configuration**, unique up to orthogonal transformations and relabeling. It covers the full sixteen-point problem. The verification is an ordinary mathematical argument with executable exact checks. It awaits independent human review and has no proof-assistant formalization.

The four unit vectors along the tetrahedron axes are joined by a twelve-point orbit of a vector proportional to
$(1,0.368188624547887\ldots,-0.267416355433705\ldots)$. The exact root is defined by a strictly convex local problem. For Coulomb energy with unordered pairs counted once, the [refined enclosure](smaller/results/identify.txt) puts the minimum in the open interval between the following decimal and that decimal plus $10^{-100}$.

```text
92.9116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437646
```

With the [verification dependencies](reduction/requirements.txt) installed, run from N16

```bash
bash smaller/verify.sh 8
```

No Worldstream connection, original release download, optimization package or unfinished enumeration is required.

## Measured computation

The [complete global proof replay](smaller/results/full-replay.txt) passed in **15 minutes 5 seconds** with eight workers. It checked the surviving graph list and every required arithmetic certificate from local files, including all 5,601 compressed historical objects. The [hundred-place energy check](smaller/results/identify.txt) passed separately. The portable verification command runs both and checks the file manifest.

Regenerating the new witnesses from the full graph list and ten slab domains took **5 minutes 30 seconds** on nine local workers on an Intel Core i5-13500. Including comparison, the process took 5 minutes 34 seconds wall time and used about 46 CPU-minutes. [Every one of the 53,775 records matched](smaller/results/regeneration.txt), including the exact split trees and the integer factors.

The 5 minute 30 second search starts after the graph census and assumes the earlier inequalities and candidate localization. Their original discovery and the complete verification are separate costs. The graph census itself took [137 seconds for the slowest of eight shards](smaller/results/full-replay.txt). The separate, one-time conversion of the historical files took [455 seconds](smaller/history/summary.txt) and is already included locally.

## Why the reduction works

An energy minimizer exists and is stationary. Adding exact identities from the tangent gradient to harmonic lower bounds makes the contact graph much more rigid. Put an edge at dot product at least $3/10$. In any minimizer, every product of distinct points is below $717/1000$. Two points of that minimizer without a common contact have dot product below $-3/20$ or above $1/2$. Most importantly, stationarity excludes every crossing four-clique. Combined with the earlier geometric results this gives a four-connected plane graph with vertex degrees four through six. It has 36 through 42 edges, and its faces are triangles and quadrilaterals apart from at most one pentagon.

With these facts the computation starts from ten possible vertex neighborhoods. It generates an explicit overcover of completed graphs. Once the labels and pair intervals are known, one can bound the energy by just five harmonic degrees, with 21 rows of factors and 120 one-variable inequalities per box. The numerical search works directly on those factors. The exact verifier takes integer dot products and rational Bernstein bounds. A box that needs refinement is covered by both branches of a recorded interval split.

| Proof stage | Result |
|---|---:|
| Complete graph keys from the direct planar census | 68,205 |
| Removed by additional degree and face bounds | 14,415 |
| Named graph cells, including the candidate | 25 |
| Other full graph cells | 53,765 |
| Other full graphs excluded without a split | 52,135 |
| Other full graphs excluded by complete trees | 1,630 |
| Named alternative graphs excluded | 24 |
| Unresolved graphs or slabs | **0** |

For the named alternatives, a new whole-graph inequality handles g012. The other 23 graphs have 50 ordinary strict exclusions and ten slabs assigned to the new bound. The two longest slab proofs, g004 and g007, use 22,713 and 30,488 leaves. The candidate itself has 96 outer inequalities and a sharp inner certificate, followed by a local convexity and uniqueness proof.

The ten new zonal files together have **263,418 leaf inequalities in 164,379,095 bytes**. The earlier graph exclusions are still part of the proof. Counting overlaps just once gives 6,579 such files, including 5,601 converted from the original server evidence. Their conversion alone reduced 6,316,141,028 bytes to 1,065,391,717 bytes. The arithmetic was recomputed on the compressed objects.

## Relation to the old campaign

The [earlier account](REDUCTION.md) describes the pause at level eleven, the Worldstream and handoff status, and the previous 5,137-pattern reduction. It is a historical record. The original enumeration stayed paused. I read existing evidence on Worldstream and carried out all new work locally. The present proof uses a direct planar census and checks every alternative that census leaves. The intermediate 136-pattern grouping and the pilot scheduling experiments no longer enter the proof.

The timing of a fresh search for the new inequalities is distinct from the cost of discovering the mathematics, generating the historical inequalities, or replaying the complete proof. [The timing record](smaller/results/regeneration.txt) and [the verification instructions](smaller/README.md) specify these scopes.
