"""Numerical dual cuts from additional nonnegative triple localizers.

The forced kernels and eigenvectors here are floating search proposals.
No optimality or infeasibility certificate is asserted.
"""
import argparse
import itertools
import json
import time
from pathlib import Path
from types import SimpleNamespace

import mpmath as mp
import numpy as np
import scipy.linalg as la
import cand_common as CC
import pipeline2 as P2
import tetra_model as model
import tp_core as TP


def extra_weights():
    add, mul, sc = TP.padd, TP.pmul, TP.pscale
    one, u, v, t = TP.ONE, TP.U, TP.V, TP.T
    plus = [add(one, x) for x in (u, v, t)]
    minus = [add(one, x, -1) for x in (u, v, t)]
    squares = [add(one, mul(x, x), -1) for x in (u, v, t)]
    return {
        'gram-sum': (add(sc(one, 3), sc(add(add(u, v), t), 2)), 1, 'S3'),
        'gram-flip': (add(sc(one, 3), sc(add(add(u, v, -1), t, -1), 2)), 1, 'Z2'),
        'det-plus': (mul(TP.DET, plus[0]), 4, 'Z2'),
        'det-minus': (mul(TP.DET, minus[0]), 4, 'Z2'),
        'det-square': (mul(TP.DET, squares[0]), 5, 'Z2'),
        'pair-square': (mul(squares[1], squares[2]), 4, 'Z2'),
        'triple-plus': (mul(mul(plus[0], plus[1]), plus[2]), 3, 'S3'),
        'triple-minus': (mul(mul(minus[0], minus[1]), minus[2]), 3, 'S3'),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('functional'); ap.add_argument('root'); ap.add_argument('output')
    ap.add_argument('--weights', nargs='+', default=['gram-sum', 'gram-flip', 'det-plus', 'det-minus'])
    ap.add_argument('--atoms', type=int, default=8)
    ap.add_argument('--cut-threshold', type=float, default=1e-10)
    args = ap.parse_args(); t0 = time.time(); mp.mp.dps = 100
    data = json.loads(Path(args.functional).read_text()); D = data['D']
    y = np.array([float(v) for v in data['functional']])
    root = json.loads(Path(args.root).read_text())
    vals = model.node_values(mp.sqrt, mp.mpf(root['u']), mp.mpf(root['v']))
    table = model.label_table()
    triangles = sorted({(table[i][j], table[i][k], table[j][k])
                        for i, j, k in itertools.permutations(range(16), 3)})
    mod = SimpleNamespace(N=16, LABELS=model.LABELS, MINUS_ONE=None, label_table=lambda: table)
    TP.WEIGHTS.update(extra_weights())
    problem = TP.Problem(16, D, weights=args.weights, kmax=0)
    assert len(y) == len(problem.rows)
    blocks = []
    for B in problem.blocks:
        if B.kind != 'sos':
            continue
        cols = []
        for tau in triangles:
            uvw = [vals[t] for t in tau]
            g = CC.poly_eval(TP.WEIGHTS[B.weight][0], *uvw, P2.CTX)
            if abs(g) < mp.mpf('1e-70'):
                continue
            assert g > 0
            cols.append([CC.poly_eval(q, *uvw, P2.CTX) for q in B.basis])
        V = np.array(cols, dtype=float).T
        Q, R, piv = la.qr(V, mode='full', pivoting=True)
        diag = abs(np.diag(R)); rank = sum(diag > max(diag.max(initial=0), 1e-100)*1e-11)
        Z = Q[:, rank:]; n = Z.shape[1]
        if not n:
            blocks.append({'name': B.name, 'face_order': 0}); continue
        M = np.zeros((B.order, B.order))
        for (i, j), entry in B.entries.items():
            M[i, j] = M[j, i] = sum(float(c)*y[r] for r, c in entry.items())
        G = Z.T@P2.sample_gram(mod, B, nconf=120)@Z
        ev, U = la.eigh((G+G.T)/2)
        ev = np.maximum(ev, ev.max()*1e-12); Z = Z@(U/np.sqrt(ev))
        restricted = Z.T@M@Z
        eig, evec = la.eigh((restricted+restricted.T)/2)
        row = {'name': B.name, 'order': B.order, 'generator_rank': int(rank),
               'face_order': n, 'least_normalized_eigenvalues': eig[:6].tolist(),
               'largest_normalized_eigenvalue': float(eig[-1])}
        print(json.dumps(row), flush=True)
        atoms = []
        for ii in range(min(args.atoms, len(eig))):
            if eig[ii] >= -args.cut_threshold:
                continue
            vec = Z@evec[:, ii]; column = np.zeros(len(y))
            for (i, j), entry in B.entries.items():
                factor = vec[i]*vec[j]*(1 if i == j else 2)
                for r, c in entry.items():
                    column[r] += factor*float(c)
            atoms.append({'name': B.name, 'weight': B.weight,
                          'basis_coefficients': vec.tolist(),
                          'symmetric_column': column.tolist(),
                          'dual_eigenvalue': float(eig[ii]),
                          'coefficient_pairing': float(y@column)})
        row['atoms'] = atoms; blocks.append(row)
    Path(args.output).write_text(json.dumps({'N': 16, 'D': D, 'blocks': blocks,
        'source_functional': args.functional, 'elapsed_seconds': time.time()-t0,
        'global_optimality_proved': False, 'rigorous_infeasibility_proved': False}, indent=2)+'\n')


if __name__ == '__main__':
    main()
