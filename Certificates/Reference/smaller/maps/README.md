# Extending induced patches by plane maps

This is a **cover** of the possible full contact graphs on the energy sublevel in [the reduction](../../reduction/PROOF.md). Realizability and energetic exclusion of the remaining graphs are separate questions. The enumeration uses integer operations and existing witnesses. It requires no new SDP solutions.

## Result

The list contains **207,331 distinct full graph keys**, including all 25 sampled graphs and exactly the [66 independently generated triangulations](../../reduction/results/triangulations-left.txt). Only 848 have minimum degree five or higher. Each has between 35 and 46 contacts and at most four four-cliques. The [verification output](results/replay.txt) includes the joint distribution. The SHA-256 digest of the sorted uncompressed list is `f16a26fdff077057e2269374e71b73f16d86d27e25324a27f507b37c37b502d4`.

| Four-cliques | Graph keys |
|---:|---:|
| 0 | 87,425 |
| 1 | 89,998 |
| 2 | 27,371 |
| 3 | 2,449 |
| 4 | 88 |

The three shards together visited 472,565,561 states from size eleven onward. They reached 716,450 leaves passing the link, face and witness tests at sixteen labels before deduplication and the final cut test. The matching routine used 12,371 distinct exclusion keys. The first run of the map search took about 230 seconds on three local cores at low priority.

## Reproduction

From the N16 directory, first follow [the reduction verification guide](../../reduction/README.md), especially the checks of the eleven-label reduction and four-connectivity. The following replay takes those inequalities and the starting list [enter-11.txt](../../reduction/results/enter-11.txt) as hypotheses. It uses Python 3 with assertions enabled and a C++20 compiler. The final argument gives the number of parallel shards.

```bash
bash smaller/maps/replay.sh 3
```

[inputs.py](inputs.py) checks the omitted starting states by replaying the two-step rule. The script constructs the union of the 12,841 historical patterns, the 369 recoveries, the six extra small-cut witnesses and the 42 link witnesses. There are 13,257 distinct keys, with one overlap. [map.cpp](map.cpp) reads the original [links.txt](../../reduction/links.txt) and this union. Runs have independent starting patterns, so their outputs can be combined by sorted union. [The list](results/graphs.txt.gz) uses the graph keys of [enum16.py](../../src/enum16.py). The colors are zero throughout. Each row represents a full graph.

## Preserving the root rule

Start with the 6,570 eleven-label states at entry, with all their original closure sets. For each of the 837 states omitted in [roots-11.txt](results/roots-11.txt), the two-step test of [§6](../../reduction/PROOF.md) is verified for every possible root of least score among its closed vertices. Thus a surviving minimizer admits at least one of the remaining 5,733 states **with a globally optimizing root among its closed vertices**. This uses the states before dropping contained patterns. Even if a contained state has the same induced graph, passing to fewer closed vertices could lose that property.

For a vertex of degree \(d\) with link edge count \(e\) and link degrees \(l_j\), the score is
\[
r=100d-10e+\tfrac12\sum_j l_j^2.
\]
The root minimizes this score, then maximizes the sum of its neighbors' degrees among ties. At every step the minimum score among the originally closed vertices must be the global minimum. Enumerate all orders of each allowable link with degree 4 to 6. For every prefix and every possible subset of closed neighbors in the prefix, keep the possible final degrees and the maximum score at each such degree. A neighbor already closed cannot be adjacent to a missing neighbor. At lookup, discard degrees with maximum score below the required minimum and apply the degree and remaining-space restrictions. If a vertex can no longer gain neighbors, close it and iterate. For each possible original root compare its upper bound on the degree sum with the lower bound for each tied closed vertex, canceling common neighbors. At least one choice must survive. Also use the 35-edge budget of §6. All these conditions hold along the actual chain of restrictions of any minimizer that starts with such a root.

## What is drawn during the enumeration

Use the conclusions of [§§3 and 7](../../reduction/PROOF.md). In the following argument draw the actual minor great-circle arcs of a hypothetical configuration. For any connected **induced** patch, delete precisely the two diagonals of every four-clique all of whose vertices already occur. Every crossing in this patch is thereby removed. A diagonal with one or both endpoints of its crossing partner still missing stays in the drawing. The drawing remains connected because each removed diagonal has a two-edge detour around its quadrilateral. All fully present four-cliques give marked quadrilateral faces. Every triangle of the resulting plane graph bounds an empty face on its short side.

Store only the boundary walks of the other faces, called holes. These are topological disks when one distinguishes incidences along the boundary. One way to see this is to cut along a spanning tree, then add each remaining edge in turn, splitting a disk into two. A cut vertex can occur several times. A bridge contributes two steps. The first state is a triangle of the given input with just its long side left as a hole. Reversing the orientation is immaterial. Every input contains such a triangle and has a connected contact graph, both checked during the run. Until the input has been built, take each next label with at least one previous neighbor and use its **exact** old neighbor set. The choice of order at this stage is deterministic. A triangle growing into a four-clique is covered by the same insertion rule.

## Insertion lemma

Let \(x\) be any missing vertex touching the current patch. It lies in one hole \(F\), since the short triangles and fully marked quadrilaterals are empty. In the new drawing, let \(R\) be the old neighbors joined to \(x\) by retained edges.

* Each retained edge from \(x\) stays in \(F\) up to its endpoint. Crossing any existing edge would make the new edge a deleted diagonal. The attachments use distinct old vertices, each at a particular occurrence on the boundary of \(F\).
* Any contact from \(x\) deleted as a diagonal crosses an old edge \(uv\). The two sides \(xu,xv\) are retained, so \(R\) is nonempty even in this case. The other diagonal endpoint \(z\) is the apex of the old triangle \(uvz\) across that boundary step. Indeed the four-clique is convex and empty, with \(x\) and \(z\) on opposite sides of \(uv\). The old edge \(uv\) has only one common old neighbor \(z\), since its two final common neighbors are \(x,z\). Likewise \(z\) touches exactly \(u,v\) in \(R\) by the same assertion about \(xz\). Two such apices cannot be adjacent. Otherwise one supplies a common neighbor on the other's diagonal, so a diagonal would also be a side. There are at most two such apices by the link table.
* If two members \(u,v\) of \(R\) are old contacts, their chosen occurrences must be consecutive on \(F\). When \(xuv\) already belongs to a fully present four-clique after insertion, both \(xu\) and \(xv\) are retained, so \(uv\) is the old diagonal just described. Otherwise the short triangle \(xuv\) is facial. Its old side \(uv\) is present because a previously deleted diagonal cannot have another common neighbor. This forces the same boundary step. In the initial triangle, attaching to all three corners by retained edges is impossible because the four vertices would form a four-clique.
* The retained spokes split the cut-open disk in boundary order. The new walks consist of \(x\) and the old boundary segment between successive attachment occurrences, including both endpoints. With one spoke use the entire walk back to its starting occurrence. A segment of one step gives an empty triangle, or joins the old triangle across that step to make a marked quadrilateral by removing their common diagonal. Store neither face. All longer segments give the new holes. Other holes stay unchanged. In particular removing a diagonal in this operation consumes a short triangle on its far side and never merges two old holes.

The code enumerates every nonempty choice of up to six attachment occurrences with these incidence tests. It tries every allowed subset of the opposite apices, taking their union with \(R\) as the new contact neighbors. The split into new holes is independent of which one-step segments were marked. This explains why recording the holes and the induced contact graph suffices for coverage, even though different drawings can have the same records. The counting bounds on walk storage can also be seen by starting with a spanning tree, whose only boundary has length \(2n-2\), and inserting the remaining edges. In a simple graph each insertion splits a face without increasing the largest boundary length. At \(n\ge4\), let \(m_H,f,h\) count retained edges, all faces and holes respectively. Euler's identity gives \(h\le n-2\) by combining \(4h+3(f-h)\le2m_H\) and \(h\le f=m_H-n+2\). The program checks the storage limits by assertions.

## Pruning from the final map

The final uncrossed skeleton is simple and 3-connected. Every face has a simple boundary. Each unmarked face of length at least four is induced even in the full contact graph. To see this, suppose two nonconsecutive corners are contacts. If their edge is retained, join them by an interior arc in that face and return along the alleged chord. For a deleted diagonal, return by an interior arc of its marked quadrilateral instead. The resulting simple closed curve separates the two boundary paths, each of which has internal vertices. It meets the skeleton only at the two corners and possibly the chord itself. Deleting the two corners disconnects the skeleton, a contradiction.

Consequently any current hole whose walk repeats a vertex or has a contact chord requires at least one missing vertex inside it. In fact insertion in a different hole leaves this walk unchanged. If a closed vertex is on a hole, the two vertices immediately before and after it on the walk must be distinct and nonadjacent. No further spoke or new marked quadrilateral can touch the closed vertex. Its current corner therefore remains a corner on a final unmarked polygon of length at least four. These tests are made on occurrences, including those on walks with repeated vertices.

The possible old neighbors of any missing point in a given hole are bounded above by the open vertices on that walk and possible open triangle apices across steps with both ends open. This follows by inserting that point first if it touches the current patch. With \(s\) points missing, a hole with fewer than \(4-(s-1)\) such old vertices cannot provide the degree of any new point. Close each old vertex absent from the union of the remaining sets and repeat the link checks. While any points are missing, at least four current vertices must stay open because the nonempty set of closed vertices would otherwise be separated from the missing points by at most three vertices.

## Exhaustion and witnesses

After the initial patch, choose any open vertex. Try closing it whenever its degree and link allow this. If it has an unseen neighbor, insert one by the lemma and continue with the chosen vertex until it closes. In this fan of new neighbors their masks on the labels already present at the **start** of the fan may be taken in nonincreasing order. Those masks are fixed in the final graph and the new labels are free. All ties and all contacts with later labels are tried. Each operation increases the number of vertices or the number of closures. All vertices are closed at sixteen.

[stars.hpp](stars.hpp) indexes a witness with a closed center adjacent to all other closed witness vertices by its exact link, the closed neighbors and their link types. All orders realizing the link are tried when indexing a witness. A trie checks the remaining open labels. Other witnesses are searched with an ordinary adjacency trie on completed graphs. For every hit, the program constructs the original witness injection and rechecks every adjacency, nonadjacency and required closure against the host. A missed hit can only enlarge the result. For complete graphs we test deletion of every triple, which also detects smaller cuts at this order of graph. Deduplication stores the entire relabeled adjacency matrix, so a hash collision cannot discard a different graph. Equal outputs always give an isomorphism by construction.

This argument proves that at least one labeled representative of every possible minimizer's graph survives. No geometric feasibility or exclusion is inferred just from the presence of a row in the output.


## Independent reverse check

[rotations.cpp](rotations.cpp) takes only the completed graph keys. For each four-clique choose one of the three opposite edge pairs as the deleted diagonals, requiring exactly two common neighbors of each diagonal. List the triangles of the retained graph together with the marked quadrilaterals. At each vertex try all cyclic orders of its retained neighbors with the required pairs consecutive. A chosen order assigns one of two orientations to every required face touching that vertex. Propagate consistent orientations across the graph. Reversing all orders gives the same test, so fix one orientation at vertex zero.

Trace each oriented edge once by following its successor in the local cyclic order on arrival. Require simple face walks, all marks present, every other face induced in the full contact graph, and the sphere identity \(16-m_H+f=2\). This gives a separate check that every stored key has at least one such combinatorial map. The forward proof of coverage does not require the reverse checker to find every map. All 207,331 keys passed. All but one have a single successful choice of diagonal assignments and cyclic orders up to simultaneous reversal on the fixed labels. The smallest possible largest unmarked face sizes from three through seven occur on 483, 132,281, 71,664, 2,900 and 3 keys respectively.
