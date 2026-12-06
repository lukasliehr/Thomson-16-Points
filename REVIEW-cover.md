# Review of the cover check, of 10.5 (b) / 10.10 and of Lemma 13

*1 December 2026, 09:45 to 10:30. Reviewer: a second Claude session, not a person. Everything of mine is in
`review-cover/`; no existing file was changed. Stopped early at the coordinator's request; what was not done is
listed at the end.*

## Verdict

| Piece | Error found | |
|---|---|---|
| 1. `top30/covercheck.py` | **no** | Both forms are sound: `COVER VERIFIED` implies the containment. Reviewed in full: the version of 09:31 (334 lines). **The file was changed twice while I worked** (10:17:36 and 10:18:42; now 388 lines, sha256 `59a56b7c…`); of the present version I read only the new functions `covered` / `find` (sound) and ran three commands. |
| 2. 10.5 (b) and 10.10 | **yes, one wrong figure** | "64 to 1,024 products" is 2 to 1,024. The arguments (slabs, splitting a slab), the count of 29 orbits, the 29 files and the final inference are correct. |
| 3. Lemma 13 (10.11) | **no** | Statement, every line of the proof and the numbers are correct. |

Findings: **critical 0, major 0, minor 4, notes 6.** No hole in the cover was found: with the files on this
machine, `W` is contained in the union of the images of `N⁺` and of the 95 cells, and each of the 24 other cells is
covered by its list. This was confirmed by a second exact method of mine that uses neither the nested boxes nor
the layer and core argument.

## Findings

### Minor

**M1. The program changed during the review; the results of 10.10 belong to an earlier version.**
`top30/covercheck.py` had 334 lines (14,522 bytes, 09:31) when I read it and when I ran everything below except
where noted. At 10:17:36 it had 367 lines (sha256 `414f8b4d…`), at 10:18:42 it had 388 lines (sha256
`59a56b7c8e304c8583b6bacb6920cb056e243aa355e5d1d72279617afdc091b9`). The change: a test box that no single image
contains is no longer a failure; the new function `covered` takes away an overlapping image and tests what is
left, recursively. I read that function: it returns True only when every part lies in one image, so it is
sound, and it is the same method as my own `review-cover/exact_cover.py`. But 10.10 says "300 lines" and gives
results of the old version, and my 371 differential trials ran on the old version. *Needed:* name the version
(checksum) in 10.10, and run `review-cover/mutate_test.py` again on the final one (8 minutes for 200 trials).
On the present version I ran: the command of 10.10 (`COVER VERIFIED`, 95 needed); one slab replaced by its two
exact halves (`VERIFIED`, correct); the same with a gap of 2/10000 between the halves, a real hole (`COVER NOT
VERIFIED`, correct): `python3 review-cover/subdiv_test.py`.

**M2. 10.10, "(64 to 1,024 products for these graphs)" is wrong.** The program reports 2 (g022), 4 (g017, g024),
8 (g018, g020, g023), 16 (g019, g021), 32 (g008, g014, g015), then 64 to 1,024. No effect on the result.
Reproduction: for each graph `python3 covercheck.py --graph cfg/gNNN-whole.json --cells …` (cells of
`try/acells.txt`), line "products of pieces".

**M3. Nothing ties the files that the cover check read to the cells that are certified.** This is the one thing
missing between the box statement and the statement about configurations; the mathematics is complete (a
configuration whose Gram matrix lies in `g.C` is, relabelled, a configuration of `C`; the energy does not change).
The certificates are on the server only; `check16.py --cfg` compared them with the server's copy of each file;
its report records the path and name of that file, not a checksum; and one certified cell has another name than
the cell of the list (`onion-th3_10-k1-p0_1-hi`; its box is identical to `onion-th3_10-b12_15-p0_1-hi`, which I
verified here). *Needed for the assembly:* run the cover check on the intervals stored in the certificates, or
record a checksum of every configuration file in both outputs. (The inner certificate does match: I ran
`exact/check16.py` here on `exact/certs/near-r-30-d120-b120-D6-c0030.cert.json.gz` with `--cfg` on the file
that the cover check takes as `--near`: intervals equal, `Ẽ − B ≤ 4.552189·10⁻¹⁰`.)

**M4. Core check (3), a one-point interval.** The test "no pair can be beyond both cuts at once" is
`max(lo1, lo2) < min(hi1, hi2)`. If the first box of the chain has an interval `[a, a]` at a cut pair, `N⁺` lies
wholly above `a` and `N⁻` wholly below, the test passes although `x_p = a` is beyond both cuts. I could not make a
wrong `COVER VERIFIED` out of it: check (1) (the first box is mapped to itself) and `N⁻ = g.N⁺` force the same
at the pair `g p ≠ p`, so every point has two different such pairs and falls under a box `V(p, q)`. So the
program is sound, but the argument in its head does not say why in this case. Reasoned, not run. The files of
10.10 have no such interval. *Suggested:* refuse `lo = hi` in `load` (the certificate format requires `lo < hi`).

### Notes

* **N1.** If `N⁺` and `N⁻` cut different sets of pairs, the program prints the FAIL line and then ends with
  `KeyError` at `lo2, hi2 = cm[i]` instead of `COVER NOT VERIFIED`. Exit status 1, no wrong verdict. Reproduced:
  `--near "review-cover/mut/nearsym/near-near_cell:_the_12_pairs_of_the_orbit_of_(0,_4)_cut_by_1_10000_on_side_lo.json"`
  with the other arguments of 10.10.
* **N2.** `load` reads `F(str(v))` and so accepts decimals and floats that `check16.py` refuses; a key written
  twice in a JSON object is resolved silently (last one) by both programs. All ends of the present files are
  strings `p/q`.
* **N3.** "All 95 cells are needed" and "every cell is needed" are true, but not by what the program prints
  (a cell counts as needed when it is the first image found for a test box). I tested the statement itself: no
  cell of the 95, and none of the 119 cells of the other graphs, lies in the union of the images of the others
  (`review-cover/needed_test.py`).
* **N4.** `top30/try/slabnames.txt` begins with a Python error message (`ValueError: invalid literal for int() …
  'theta'`); the command of 10.10 filters it with `grep onion`. The 66 names suffice (the cover is verified).
* **N5.** Lemma 13: `κ = 0.672804`; the text's 0.67281 is rounded up (harmless, it is an upper bound). The remark
  "the ratio of the two sides is at most 0.73" depends on the sample: with arbitrary and relabelled
  configurations I see 0.765 for the squared sides, never above 1. The first-order constant is exactly
  `√(3/16) = 0.4330` (the smallest nonzero eigenvalue of the linearisation is 16/3).
* **N6.** 10.10, last inference: "and the inner certificate on `N⁺`" is not needed for (CELL₃₀); it belongs to (IN).

## What I verified, and how

**Piece 1, logic (version of 09:31).** *Layers:* a point of `Q_j` outside `Q_{j−1}` has a pair strictly beyond
an end of `Q_{j−1}`, so `Q_j` reaches beyond on that side and the point lies in the closed box `A(j, p, side)`;
by induction `W ⊂ Q_0 ∪ ⋃ A`. *Core:* a point of `Q_0` outside `N⁺` and `N⁻` has a pair beyond each cut; either
two different pairs (then it lies in a `V(p, q)`) or one pair beyond both, which the test excludes exactly for
intervals of positive length (M4 for the rest). Closed ends everywhere, so boundary points are covered twice.
*Images:* any permutation gives a valid image for the energy argument, so missing or wrong automorphisms could
only make the check fail; `image` puts `C[a, b]` at `(g a, g b)` as the head says. *Integers:* one common
denominator, exact. `<` and `<=` are right in `inside`, in the layers and in `cuts`. *Second form:* the pieces
cover each interval of `W`, each product lies in one image; trivially sound. Code against the head line by
line: no difference except N1, N2.

**Piece 1, runs.** The four rows of the table of 10.10 reproduce (old list, represented by the 20 files with
first pair (0,1): 144 FAIL lines; 95 cells: verified; split slab with the chain through 0.17: verified, 96
cells; either half left out: 12 FAIL lines). All 24 graphs: verified, as stated.

**Piece 1, independent tests** (`review-cover/`, own loader, own automorphism search, own images):

* `exact_cover.py`: an exact decision by subdivision, without nested boxes. Candidate: covered (1,412 images,
  2,885 nodes, 1,443 leaves, 13 s). With cells left out (old torn list; one slab; one torn cell; one slab of the
  last shell): not covered, each with a witness point that I tested against every image. All 24 graphs: covered.
* `sample_cover.py`: membership by the definition (relabel the point, test the cell). Candidate: 4,800,000
  points in eight regimes (uniform, pieces, ends, sparse, shells, at the cuts, torn, one pair out), none
  uncovered. Other graphs: all 24, 200,000 points each, none uncovered. The sampler finds the old list's hole
  and a missing slab; a single missing torn class it finds only in the regime built for it, so the exact
  decision, not the sampling, is the evidence.
* `mutate_test.py`: 371 trials, each with 1 to 3 changes in copies of the files (an end moved in or out, a cell
  left out, a cell replaced by a wrong image), `covercheck.py` against the truth decided exactly: verified and
  covered 30, not verified and not covered 240, not verified but covered 101 (the old program was conservative),
  **verified but not covered 0**, crashes 0.
* `near_sym_test.py` (14 cases, stopped): the near cell changed so that it keeps two images. Cut moved in by
  1/10000: still verified and covered (the torn cells overlap `N⁺` by exactly 1/10000); by 2/10000 and more: not
  verified, not covered; cut moved out: verified; a gap between `N⁺` and `N⁻`: FAIL "beyond both cuts".
* `family_test.py`: the test boxes that the program asks for, recorded from the program itself, together with
  `N⁺` and `N⁻`, cover `W` (three chains).

**Piece 2.** *Slabs and the split:* the argument is correct, also when different slabs are split at different
radii (take the violated pair with the largest radius). On the files: split of the slab `p0_8-hi`, of
`p0_8-lo`, of both: covered, without any chain; each half left out: not covered (`split_test.py`).
*Orbits* (`orbits.py`, from the files alone): 24 swapped pairs, one orbit with trivial stabiliser; the rule
(fixing: `(gp, gq)`, exchanging: `(gq, gp)`) is a group action; **29 orbits, 17 of 24 and 12 of 12**; 11 with
both pairs in one class, 9 and 9 mixed; the 12 small orbits each have an exchanging involution; the 29 files are
one per orbit, their names agree with their boxes and with `tornall.txt`. The naive action gives 23; the old
list hits 20 orbits, three twice, and misses 144 ordered pairs. Each torn file is `T(p, q)` enlarged by 1/10000
at both cuts. *Final inference:* complete, see M3 and N6.

**Piece 3.** By hand: the nine terms of `tr (VΔᵀ + ΔVᵀ + ΔΔᵀ)²` give `2 tr A² + 4 tr AB + tr B² + 2 tr BC`;
the completion of the square; `A ⪰ −C`; the alignment by the singular value decomposition; `PᵀP = 16/3`; the
factor 2 (so `κ² = 3/(16(√2 − 1))`). Numbers: `1.5174·10⁻⁷`, `3.895·10⁻⁴`, `2.621·10⁻⁴` (text 2.63, rounded up),
factor 15.3, sum of distances `1.05·10⁻³`, factor 14.8 with `τ` off by `10⁻⁶`. Numerically (`rigid_check.py`):
`PᵀP − 16/3` is `2·10⁻¹⁵` for the candidate file; `τ` of the near cell is its Gram matrix and lies in `N⁺`;
60,000 configurations and 3,000 random pairs `U, V`: no violation. *Asserted, not proved in the text:* that `X*`
is exactly invariant under T (true for the stationary configuration of the owner's enclosure, not for `τ`; the
text names that link as open); that T acts irreducibly; the triangle inequality behind "plus κ times the
distance of `τ` from `G*`" (correct, in the norm over pairs); Lemma 6 and its norm (the owner's).

## Not done, or not possible

* The present version of `covercheck.py` beyond `covered` / `find` and three runs (M1).
* `near_sym_test.py` was ended after 14 of about 30 cases: the changed first box of the chain (four cases), the
  shift of all torn cells, and the remaining orbits of the near cell did not run.
* M4 was not tried with files. The second form was not attacked with changed files (logic, 24 runs, the exact
  decision and sampling only).
* The certificates and configuration files on the server; `try/rigid.py` on the server (replaced by my own).
* Outside the task: (ENUM) and `F₁₆`, Theorem 1 and `check16.py`, Lemma 6, the link from `τ` to `G*`.

Copies of changed files remain in `review-cover/mut/` (260 kB); outputs in `review-cover/out/`.
