# Stationary graph census without crossings

For stationary configurations in the energy sublevel the new [crossing exclusion](../../bounds/check_cross.py) rules out four-cliques. The [count inequalities](../../bounds/check_stats.py) then restrict face sizes severely. This census uses both results as hypotheses along with [the earlier degree, link, geometry and connectivity results](../../../reduction/PROOF.md). Its scope is **stationary configurations**, including global minimizers. For the stronger requirement of covering the whole previous sublevel, use [the general census](../README.md).

The resulting [list of full graphs](results/graphs.txt.gz) has **68,205 keys**. There are 53,192 with only triangles and quadrilaterals, and 15,013 with one pentagon. Only four have minimum degree five. Those are exactly `g000`, `g004`, `g007`, and `g012`. All 25 sampled graphs are in the list. The combinatorial tests do not guarantee geometric realizability or small energy.

| Contacts | No pentagon | One pentagon |
|---:|---:|---:|
| 36 | 6,493 | 0 |
| 37 | 14,624 | 6,948 |
| 38 | 16,613 | 5,851 |
| 39 | 10,799 | 1,955 |
| 40 | 3,911 | 259 |
| 41 | 686 | 0 |
| 42 | 66 | 0 |

## Reproduce the result

Run from N16 using Python 3 with assertions enabled and a C++20 compiler. The numeric argument sets the number of shards. The first command is the direct proof of combinatorial coverage given the analytic results, four-connectivity and the selected exclusion inequalities. The others are comparisons.

```bash
bash smaller/maps/planar/replay.sh 3
bash smaller/maps/planar/replay.sh 3 full
bash smaller/maps/planar/replay.sh 2 eleven
```

All three commands compare sorted output to the same compressed list. The uncompressed SHA-256 digest is `05ae7a92bc10a6b0d06307476180f8dcd388d68bfddd68f7833540a1515cb907`. The `full` mode uses the same ten starting stars with the 13,257-pattern exclusion pool of the earlier census. The `eleven` mode uses that entire pool and the earlier 5,733 [eleven-label inputs](../results/roots-11.txt), before containment pruning. It also checks the equality with the [independently filtered](filter.py) 207,331-row general census. The direct computation has no dependency on either of those larger graph lists or the previous breadth-first enumeration.

## Witnesses and verification scope

The [direct run with the full pool](results/full.txt) visited 261,328,268 states and used [6,132 individual inequalities](results/witnesses.txt). Its longest of three shards took 174 seconds. The [eleven-label comparison](results/eleven.txt) took 50 seconds on two cores after its starting set was available. The [selected-pool replay](results/direct.txt) starts from only the ten stars and supplies only those 6,132 inequalities. It took 198 seconds for the slowest shard. It selected 6,130 distinct matches because shortening the witness index can change which of several valid injections is used first. The replay lists retain all 6,132 inputs. All timings refer to the combinatorial searches on this machine.

Of the selected keys, [531 have local files](results/local.txt) and [5,601 need the archive](results/archived.txt). The latter comprise 3,190 degree-four inequalities and 2,411 degree-six inequalities, all previously checked in [the historical replay](../../../reduction/results/pattern-replay.txt). The comparison to 12,841 historical patterns for the earlier frontier concerns the proof dependency. Both pools use solutions that already existed. Separate inputs still include the degree, geometry, link and four-connectivity proofs, the new stationarity exclusion and graph-count inequalities. The local list includes some witnesses shared with those proofs. I [rechecked all 531 local files](results/local-replay.txt) in exact arithmetic, including the compact versions of earlier exclusions. The [smallest verified local bound](results/local-summary.txt) exceeded 92.91169065. For the other 5,601 inputs I matched the earlier exact replay digests to the handoff manifest.

An independent arithmetic replay should follow [the earlier verification instructions](../../../reduction/README.md) for the common results, verify the new [bounds](../../bounds/) and check these two batches with the previous exact checker. With the archived certificates restored at `$snapshot`, run

```bash
d=smaller/maps/planar/results
python3 reduction/graph/recheck.py "$d/local.txt" --data reduction --workers 3
python3 reduction/graph/recheck.py "$d/archived.txt" --data "$snapshot" \
  --manifest "$snapshot/data/data-files.sha256" --workers 3
```

## Why ten initial stars suffice

Use the graph and score of [§6 of the earlier proof](../../../reduction/PROOF.md). A four-clique in this sublevel would necessarily have crossing diagonals by the empty-triangle lemma, so the stationarity exclusion allows discarding every such clique. All contact edges are thus drawn without crossings and every triangle is a face. Four-connectivity gives simple induced face cycles.

For a vertex with degree \(d\) and link degrees \(l_j\), the root score is
\[
r=100d+\tfrac12\sum_j(l_j^2-10l_j).
\]
Choose a vertex minimizing this score, then maximizing the degree sum on its neighbors among ties. Its degree is four or five. Indeed there are at most 42 edges in a simple plane graph on sixteen vertices, so some degree is at most five. In an induced link each neighbor touches at most two other neighbors, since the incident edge can have only its two facial triangles. Thus \(92d\le r\le100d\), and the degree classes are strictly ordered.

Among the [complete links](../../../reduction/links.txt) of degrees four and five, keep all those without a triangle in the link, equivalently without a four-clique in the cone over it. This gives five stars for each degree. Take the root closed and leave the other vertices open. This choice includes a relabeling of every minimizer. The score need only be known for this one closed center. The same rule among all originally closed vertices applies when comparing from the eleven-label starting list.

## Disk extension and pruning

The [program](planar.cpp) implements the insertion argument in [the general proof](../README.md) with no hidden apices. Begin each prescribed induced star or patch at one of its triangles. The sole initial hole is its long side. Insert the remaining prescribed vertices in a connected order using their exact old neighbor sets. Every missing vertex with an old neighbor must lie in a single hole. The spokes of the new vertex attach to distinct vertices of the hole's boundary, choosing one occurrence of each. Any adjacent pair of attachments must be a single step on the boundary because its triangle with the new vertex is facial. Conversely, for coverage it suffices to try all such possibilities, preserving their cyclic order. Each boundary segment and its two spokes gives a new hole, except that a segment of one edge gives an empty triangle. This argument allows repeated occurrences and bridges in an incomplete drawing. The code checks the prescribed graph for four-cliques immediately. During insertion an old triangle among new neighbors would require all three corners of the initial triangle, a case explicitly rejected. The link table for pruning likewise omits every link containing a triangle.

On a completed graph with \(m\) edges and \(T\) triangles, Euler's formula gives
\[
H=T-2m+56=\sum_{F:\,|F|\ge4}(|F|-4).
\]
The verified bounds are \(m\ge36\), \(H\le1\) and at most nine degree-four vertices. If \(H=1\) we have \(37\le m\le43\) and at most eight degree-four vertices. The upper endpoint 43 is redundant by planarity. Consequently only quadrilaterals and at most one pentagon are possible among the nontriangle faces.

Any nonempty hole must have at least four distinct open boundary vertices. Otherwise their deletion would separate its missing vertices from an already closed vertex. This uses absence of crossings. Inactive holes with fewer than four open vertices must therefore be final faces. A hole with a repeated vertex, a chord or length above five requires a new vertex. So does every five-cycle except possibly one, and that exception requires the pentagon count constraints to be attainable. These requirements add because a missing vertex belongs to only one hole. If an old vertex is closed at a corner of a hole, the preceding and following vertices must be distinct and nonadjacent, since the corner survives in a final induced polygon. Vertices absent from all potentially nonempty holes can be closed.

The other pruning checks are exactly the link, extremal root and degree-budget arguments in the earlier enumeration, with the new edge and degree-four limits. For each open vertex considered for closure, either close it or add a new neighbor. Within a fan of such neighbors sort the masks on labels present when that fan began in decreasing order, trying all ties. The arbitrary labeling of the new vertices permits this. No limit is placed on the number of states. [The witness index](../stars.hpp) verifies each positive injection including all induced pairs and requested closures. Some checks are deferred to the first occurrence of a complete adjacency matrix. All complete keys are checked for four-connectivity. Only equal relabeled adjacency matrices are merged.
