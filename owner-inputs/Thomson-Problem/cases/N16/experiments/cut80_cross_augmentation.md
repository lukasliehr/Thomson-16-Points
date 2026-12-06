# D15 augmentation with the certified (4/5) pair cutoff

This is a numerical response and native-SDPA experiment. It does not give an
exact certificate or an infeasibility result.

The degree-eight harmonic separation proof upgrades the relevant pair domain
to (t<4/5). I reran the existing localizer response against the saved full
D15 dual functional, replacing the old (89/100) cutoff by (4/5). The
strongest normalized response eigenvalues were

| block | least response eigenvalue |
|---|---:|
| `W[cutoff|even]` | (-4.6347616266\,10^{-6}) |
| `W[cutoff-product|std]` | (-3.2620278151\,10^{-6}) |
| `W[cutoff-product|triv]` | (-2.7516320235\,10^{-6}) |
| `W[cutoff-det|even]` | (-1.8293834012\,10^{-7}) |

The old (89/100) response had only about (10^{-7}) in the strongest
cutoff-even direction. I therefore prepared the three blocks whose response
eigenvalues were below (-10^{-6}): cutoff-even (three directions),
cutoff-product-trivial (two), and cutoff-product-standard (two). Their
unweighted metric eigenvalues stayed in `[0.99368, 1.00000005]`, and the
largest generator residual was (1.89\,10^{-11}). One repaired all-field
cross-Gram column was appended as a 1-by-1 zero-margin block; its response
pairing was (-8.4009671965\,10^{-9}), with candidate and two parameter
derivative residuals below (8.0\,10^{-122}).

The merged D15 map has 79,657 packed Gram coordinates (79,644 in the saved
full map plus 13 auxiliary coordinates). The row-normalized coefficient map
has rank 1,038, a range residual (5.54\,10^{-20}), and its singular tail
ends with (1.96895\,10^{-11}) followed by three values below
(8.46\,10^{-16}). The merge used peak RSS 4.24 GiB and took 2:04.

The bounded native run used the documented standard OpenBLAS SDPA backend on
GCP, six threads, RHS scale (10^4), tolerance (10^{-10}), and at most 50
iterations. It returned `pdOPT` at iteration 37 after 607 s of solver time
(10:09.7 wall time, 9.86 GiB peak RSS):

```text
lambda                  -2.0916866959960027e-6
primal objective         2.715376602893954e-1 (scaled)
dual objective           2.715376602893954e-1 (scaled)
primal feasibility       4.5790926606059656e-11
dual feasibility         7.0181914940579284e-11
duality gap              1.1102230246251565e-16
```

The preceding combined D15 run had margin (-2.1070862392440703\,10^{-6}),
so this augmentation improves the margin by only (1.5399543\,10^{-8})
(0.73%) and does not cross zero. An independent coordinate audit found zero
packed-coordinate discrepancy, row-scaled residual (1.3854\,10^{-11}),
and direct dual pairing (-2.0916866959960137\,10^{-6}). The unscaled
coefficient residual is 578.6 because of the row scaling; no exact recovery
was attempted. Several direct-dual auxiliary eigenvalues are at the
(10^{-10}) numerical level, including (-6.9\,10^{-11}) for the cross
column, so this remains a search diagnostic.

The response and prepared input are saved on the GCP worker as
`work/research-20260920/pair-domain-D15-cut80.json`,
`pair-domain-D15-cut80.pkl`, and
`combined-cut80-cross-D15.pkl`; the native result and independent audit are
`combined-cut80-cross-D15-sdpa.pkl` and
`combined-cut80-cross-D15-sdpa.audit.json`.

The principal provenance hashes are:

```text
combined-face-D15.pkl
  18e493953ba1487bcb82ac08e8c3b112c08fad19070ae346a0b4628b3b15c6fd
pair-domain-D15-cut80.pkl
  94d9c192d769fa5f1f3d39056f65e7ac6bf9e1f286c51440fc83476418899da8
cross-gram-localized-D15-cut80.json
  54ba5c29d557bb5555903a7f5c63f0e297a6b83298969a0019fff1fbc4deb699
combined-cut80-cross-D15.pkl
  5a75e8bed13a919b53a8a151fe6e3a7bf535e80fe26366a42f3921212e95dbdc
combined-cut80-cross-D15-sdpa.pkl
  a002116d366155b0dca58c65a2c33b96ed79d5c38b8ada4a505797ddb8ee12ee
```

The stronger cutoff produces large negative response directions, but this
small augmentation is nearly exhausted by the existing D15 face and only
changes the native margin at the (10^{-8}) level. Repeating the same
three-block screen is therefore low value; a new structural family or a
larger, deliberately compressed set of the remaining cutoff directions would
be needed to pursue the missing (2.09\,10^{-6}).
