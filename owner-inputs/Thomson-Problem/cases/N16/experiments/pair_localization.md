# Rigorous N16 pair localization

The existing D8 certificate proves the exact lower bound

    L=816911099627355/8796093022208.

The rational parameter centre in proofs/stationary-root.json defines an
actual tetrahedral configuration. Its pair formulas and multiplicities,
checked by the exact label table, give an Arb energy enclosure below

    U=92911655303/1000000000.

This upper witness does not depend on the parameter centre being stationary.
All computed pair products are strictly between-1 and1, so the witness has
16 distinct points. Put Delta=U-L.

Reverification of the full lower certificate establishes H<=phi and that
the sum of its nonnegative pair defects phi(t)-H(t) is at most Delta for
every configuration of energy at most U. In particular each defect is at
most Delta. The exact rational polynomial

    P(t)=1-(2-2t)*(H(t)+Delta)^2

has strictly positive Bernstein coefficients on[89/100,1]. A single
interval suffices; no subdivision or floating positivity test is used.
For t<1 this implies |H(t)+Delta|<phi(t), hence
phi(t)-H(t)>Delta. Consequently every pair product in the energy sublevel
is strictly less than89/100. This includes any global minimizer, since
the rational-centre configuration is an admissible upper witness.

The script pair_localization.py reruns the full input certificate verifier,
checks the rational-centre upper witness, and proves the polynomial
positivity using the already reviewed rational Bernstein helper from N07.
All source/input hashes and the exact positive coefficients are retained
in logs/pair-localization.report.json. The check took2.74s on one GCP core.
It proves a domain reduction, not global optimality of the candidate.

From the repository root:

```sh
PYTHONPATH=numerics:cases/N16/experiments:cases/N07/experiments python \
  cases/N16/experiments/pair_localization.py \
  cases/N16/experiments/logs/pair-localization.report.json
```
