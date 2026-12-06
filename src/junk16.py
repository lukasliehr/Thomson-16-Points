"""Configurations of the bulk {t_max <= 0.76} (hard-wall random walks from random starts, some relaxed part of the way):
sources of patterns that a certificate has to exclude.  usage: junk16.py OUT.npy [n=12] [seed=0]"""
import sys
import numpy as np
import geo16 as g
out = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 12
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
Xs, _ = g.load_candidate()
E0 = g.energy(g.relax(Xs))
res = []
while len(res) < n:
    Y = g.normalize(rng.normal(size=(16, 3)))
    for it in range(6000):
        Z = g.normalize(Y + 0.04 * rng.normal(size=Y.shape))
        tz, ty = (Z @ Z.T)[g.IU].max(), (Y @ Y.T)[g.IU].max()
        if tz <= max(ty, 0.76):
            Y = Z
    if (Y @ Y.T)[g.IU].max() > 0.76:
        continue
    # partial relaxation: a few gradient steps for every second configuration (excess between that of X* and of the bulk)
    if len(res) % 2 == 1:
        for it in range(int(rng.integers(5, 60))):
            e, gr = g.energy_grad_flat(Y.ravel())
            Y = g.normalize(Y - 0.01 * gr.reshape(16, 3))
    A = g.contact(Y, 0.40)
    print(len(res), "excess %.4f" % (g.energy(Y) - E0), "tmax %.3f" % (Y @ Y.T)[g.IU].max(), "degrees", sorted(A.sum(1).tolist()))
    res.append(Y)
np.save(out, np.array(res))
