# Local link queries and stronger projections

## Checking the tables

[Kernel.lean](../../LeanCode/N16/Graph/LinkTable/Kernel.lean) reads an induced link in the triangular bit order of the graph checker. The second input mask records neighbours certified closed. An entry records degree bits 4 through 6, the tie bit for a complete row, bounds on three times degree minus incident triangles, and a bit for each possible projection of a further neighbour.

```bash
lake build N16.Graph.LinkTable.Sound
lake build N16.Graph.Propagate.Sound
lake build N16.Graph.Propagate.StrongPart
```

[Scan.lean](../../LeanCode/N16/Graph/LinkTable/Scan.lean) checks every ordered injective list cut from a complete star. It tests every allowed subset of closed neighbours and every extension by an unused neighbour. The degree-six terminal table ignores the closed mask. The source tables are compacted by sharing identical degree-five rows and identical terminal costs. Their compression has no effect on the statement of [LinkTable.sound](../../LeanCode/N16/Graph/LinkTable/Sound.lean).

To regenerate the lookups and their verification modules, run `python3 -B scripts/linktable/search.py`, followed by `python3 -B scripts/linktable/cert.py`. These read the existing representatives in [Stars.lean](../../Certificates/Graph/Stars.lean). The propagation theorem uses the lower and upper degree limits, both remaining-edge budget estimates, the bound on degree-four vertices, the two possible aggregate costs and the secondary priority comparison when label zero is full.

## Common-neighbour rule

Two nonadjacent labels have at most three common neighbours. If there are three, they span exactly two edges.

* [FourCommon](../../Certificates/LinkTable/FourCommon.lean) uses classes of sizes 2, 4 and 10. Only the nonedge and the eight incidences to the common neighbours are prescribed.
* The original five-point cone with code 504 excludes zero edges. Three edges would give a four-clique.
* For exactly one edge, name its endpoints u,v and the isolated neighbour w. Choose the endpoint u with u·w at least v·w. A fourth neighbour z of u exists by the degree bound. It cannot contact v since the edge uv already has two common neighbours.
* [Sphere.lean](../../LeanCode/N16/Graph/Propagate/Strong/Sphere.lean) resolves all directions on the tangent circle at u. The direction of z lies in the cone between the two anchor directions. This implies that z contacts w and at least one of the anchors. Contact with both would give a fourth common neighbour. Contact with just one gives the [Chain](../../Certificates/LinkTable/Chain.lean) configuration with triangular code 22782.

The two polynomial witnesses are checked in [Typed.lean](../../LeanCode/N16/Graph/Propagate/Strong/Typed.lean). To reproduce the two generated sources from the archived integer factors, use `python3 -B scripts/linktable/typed.py`. It performs a byte comparison by default. The optional `--write` replaces the two generated modules. Generation uses NumPy, SciPy, python-flint and gmpy2. Verification needs only Lean and the project dependencies.

The 24-bit ticket in [common.hpp](common.hpp) contains six low-to-high nibbles i,j,a,b,c,d. The pair i<j is a nonedge, and a<b<c are common neighbours. If d=15 the checker computes their three adjacency bits. Otherwise d must be a fourth common neighbour with c<d. A newly proposed point is labelled n. [Strong.lean](../../LeanCode/N16/Graph/Propagate/Strong.lean) checks the current and proposed rows. [StrongPart](../../LeanCode/N16/Graph/Propagate/StrongPart.lean) reuses the selective projection operations of LocalPart and proves the same Cleared and Excluded statements.

## Separate alternative source pages

`stronggen.py` compiles a separate C++20 program and uses the existing fan generator's seed order and input libraries. Its default range is the half-open interval [200,628), with 32 seeds per complete page. The production variant adds the strengthened tests to the original mode-7 tests, giving mode 39. The default destination is `Certificates/Fan/StrongSource`. Existing baseline pages are read only.

```bash
python3 -B scripts/linktable/stronggen.py --lo 200 --hi 628 -j 7
python3 -B scripts/linktable/audit.py --lo 200 --hi 628
```

These two scripts have different roles. Generation uses the configured Worldstream build host. The audit checks compressed-stream integrity, seed ids, priority order and framing. Mathematical acceptance of a program requires its Lean theorem.

The callable `strongpick.page(keys, pg, threshold=1050, only=None, path=dir_large, score=score, score39=None)` selects a proof source independently for every requested seed. It preserves the original definition of a short proof and leaves ids below 6400 on their original source. Both cost callbacks receive the integer log record. The original source wins ties. `strongpick.choices` returns the selection without generating files. The CLI writes to an explicitly chosen directory.

```bash
python3 -B scripts/linktable/strongpick.py --lo 200 --hi 201 --dest /tmp/selected-fan
```

The released [graph evaluator](../graph/README.md) applies the same selection to the production proof programs.
