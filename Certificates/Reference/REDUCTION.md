# Thomson 16 — a smaller certificate route

14 December 2026, Europe/Berlin. **The global theorem is open.** I verified a smaller cover of all possible minimizers, closed the local proof independently of the missing local-radius file, and obtained additional restrictions on the full contact graph.

[Mathematical argument](reduction/PROOF.md) · [Verification guide](reduction/README.md) · [Remaining patterns](reduction/results/remaining-11.txt) · [Pattern decision history](reduction/results/remaining-status.tsv)

## What is now proved by the new calculations

Use the single-count Coulomb energy and join two points when their dot product is at least 0.3. All the following restrictions apply throughout the sublevel $E\le92.911655303$, including nonstationary configurations.

* All distinct products are below 0.76. The new proof uses a univariate polynomial and a certificate with one marked pair.
* **Every vertex has degree 4, 5 or 6. There are at least 35 edges.** Two certificates with a distinguished vertex exclude degrees 3 and 7. A one-class inequality counts edges. The three data files together take about 37 kB. A separate set of 42 small exclusion witnesses gives the initial degree range and possible links.
* **The graph is 4-vertex-connected.** All contact triangles have empty interiors. Two crossing contact arcs must be the diagonals of a complete quadrilateral. Removing both diagonals from each four-clique leaves a simple 3-connected sphere map with marked quadrilateral faces. This gives another route to a full graph list.
* **The candidate graph is settled.** After a new exact check of its 96 outer cells, the sharp inner inequality puts any challenger within the radius of a direct convexity proof. The local checker also supplies an upper bound and verifies the labeling and penalty centers. The tetrahedral critical configuration is unique in this branch, up to orthogonal maps and relabeling, among configurations achieving energy no larger than its own. Its energy lies strictly between 92.91165530254478 and 92.911655302545.
* Every candidate for a global minimizer admits one of **5,137 partial patterns on eleven labels**. The labels include closed vertices with no neighbors among the five remaining points. This list is a cover. It may have many unrealizable entries.

The proofs are ordinary mathematical arguments with exact computer checks. They have not had an independent human review or a formal verification.

## How much smaller

| Comparison with the same historical witness pool | Minimum-degree rule | New root and link rules |
|---|---:|---:|
| States after ten labels | 5,017 | 3,079 |
| Historical exclusions actually used to reach eleven labels | 20,804 | 12,535 |
| Distinct patterns on entering level 11 | 10,657 | 6,570 |

After testing two further moves and removing inclusions, 5,506 patterns remain, a **48.3% reduction** from 10,657. This step brings the historical witness count to 12,841. I streamed these witnesses from Worldstream and recomputed every bound locally, checking each cell against its graph and matching the handoff SHA-256 manifest. The smallest certified lower bound in this pass was 92.911753971362403. A further 369 recoveries from existing saved solutions bring the count to 5,137. This is a reduction at the eleven-label stage only. The cost of the later levels remains unknown.

The candidate's 96 ordinary exclusion certificates shrank from 511,535,385 to 59,090,403 bytes after dropping small square terms and rounding, followed by exact verification. This saves proof data. It does not undo the cost of the original solver searches.

## The earlier project and the remote run

I checked `worldstream:~/Extrapolation/N16` on 14 December. The supervisor stopped cleanly on 5 December at 11:03 CET, with all four stop files still present. No project solver or supervisor was active at inspection. The source check reported all 43 pinned files unchanged. I left Worldstream paused. All new code and outputs are local.

* The [handoff](../Thomson-16-Points/HANDOFF.md) and its private repository were at commit `594fa07` on main when checked. No independent progress on the colleague's server was verified. The [Oscar test](oscar-speedtest-2026-12-13/README.md) was a benchmark.
* [The original enumeration](STATE.md) completed levels 1 through 10. Level 11 had kept 2,268 states, with 8,738 requests still queued. It reported 29,127 stored patterns and about 3,069 process-hours. The 8,738 requests are a queue snapshot and cannot be compared one-for-one with the new cover sizes.
* I reconciled the [two certification ledgers](../Thomson-16-Points/cert). At the pause 28,631 of 29,396 excluded pattern/degree pairs had success records. The remaining 765 comprised 640 saved degree-six solutions and 125 older solves to recover. This accounting includes other trials at the same threshold. The 369 new verifications are local, drawn from the 640, and do not change the historical ledgers.
* The live top-level check confirmed 148 of 160 cells reported certified, including all 96 for the candidate. The twelve open cells are spread over g002 (1), g004 (1), g005 (4), g007 (1), g011 (3) and g012 (2). The 24 sampled alternatives have never been proved exhaustive.

## What remains

I would next enumerate the **3-connected sphere maps** from the four-connectivity theorem and intersect those with the 5,137 patterns. This would test the remaining combinatorial possibilities before generating further costly SDP witnesses. A complete map enumeration still has to account for every admissible marked quadrilateral and for all nontriangular faces. An existing fallback is to keep extending the smaller pattern cover, with the qualifications about root choice in [§6](reduction/PROOF.md).

For the special case in which every vertex link is a cycle, a separate disk-filling enumeration gives 153 representatives. The historical witnesses leave 66. With minimum degree five only two possible triangulations remain, the candidate and g012. These counts are **not** a classification of the general case. All 25 sampled graphs still admit one of the 5,137 patterns, which is an important check on the coverage and shows that the outstanding top cells still matter.
