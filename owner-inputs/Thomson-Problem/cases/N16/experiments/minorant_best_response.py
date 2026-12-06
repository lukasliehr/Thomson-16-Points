"""Numerical Radau support-function response to a saved N16 native dual.

Every sharp degree-28 polynomial is H23+W24*q, deg(q)<=4. A positive
Gauss--Radau rule for the induced functional on q bounds every such
minorant; Hermite interpolation at -1 and the two interior Radau nodes
attains that bound. This script is diagnostic, not a rigorous certificate.
"""
import argparse
import json
import pickle
import time
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy.linalg as la

import tetra_model as model
from pipeline2 import hermite_coeffs
from tp_core import sorted_triples


def mul(p, q):
    out = [mp.mpf(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def evaluate(p, t):
    out = mp.mpf(0)
    for a in reversed(p):
        out = out*t+a
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input')
    ap.add_argument('output')
    ap.add_argument('--cache')
    ap.add_argument('--dps', type=int, default=140)
    args = ap.parse_args()
    t0 = time.time()
    mp.mp.dps = args.dps
    p = pickle.load(open(args.input, 'rb'))
    mats = p['mats']; D = p['report']['D']; rank = p['report']['rank']
    assert D == 14
    A = np.hstack([m[0] for m in mats])
    rs = np.maximum(la.norm(A, axis=1), 1e-100)
    U, s, _ = la.svd(A/rs[:, None], full_matrices=False)
    R = (U[:, :rank]/s[:rank]).T
    As = [R@(Ab/rs[:, None]) for Ab, nf, iu, fac, Z in mats]
    br = R@(p['b']/rs)
    tr = sum(Ab[:, iu[0] == iu[1]].sum(axis=1)
             for Ab, (_, nf, iu, fac, Z) in zip(As, mats))
    Q = la.qr(tr[:, None], mode='full')[0][:, 1:]
    ywhite = tr/(tr@tr)-Q@p['sdpa_y']
    y = (R.T@ywhite)/rs
    pairing = float(ywhite@br)
    print('Recovered functional', pairing, 'saved margin', p['sdpa_result']['lambda'], flush=True)
    assert abs(pairing-p['sdpa_result']['lambda']) < 1e-9
    evs = []
    for Ab, (_, nf, iu, fac, Z) in zip(As, mats):
        v = (ywhite@Ab)/fac
        M = np.zeros((nf, nf)); M[iu] = v; M[(iu[1], iu[0])] = v
        evs.append(float(la.eigvalsh((M+M.T)/2)[0]))
    print('Dual block minimum eigenvalue', min(evs), flush=True)
    u, v = map(mp.mpf, p['parameters'])
    E = model.energy(mp.sqrt, u, v)
    contacts = list(model.node_values(mp.sqrt, u, v).values())
    H = hermite_coeffs([(t, 2) for t in contacts], 23)
    W = [mp.mpf(1)]
    for t in contacts:
        W = mul(W, [t*t, -2*t, mp.mpf(1)])
    ids = {r: i for i, r in enumerate(sorted_triples(2*D))}
    ym = list(map(lambda v: mp.mpf(float(v)), y))

    def functional(coeff, subtract_energy=False):
        out = ym[0]*(coeff[0]-(E/120 if subtract_energy else 0))
        for j in range(1, len(coeff)):
            out += ym[ids[(0, 0, j)]]*coeff[j]/3
        return out

    moments = [functional([mp.mpf(0)]*j+W) for j in range(5)]
    nu = [moments[j]+moments[j+1] for j in range(4)]
    H0 = mp.matrix([[nu[i+j] for j in range(2)] for i in range(2)])
    H1 = mp.matrix([[nu[i+j+1] for j in range(2)] for i in range(2)])
    eigenvalues = [mp.eigsy(H0-H1, eigvals_only=True), mp.eigsy(H0+H1, eigvals_only=True)]
    result = {'N': 16, 'D': D, 'decimal_precision': args.dps,
              'recovered_dual_target': pairing, 'saved_margin': p['sdpa_result']['lambda'],
              'dual_block_min_eigenvalues': evs,
              'functional': list(map(lambda v: repr(float(v)), y)),
              'moments': list(map(str, moments)),
              'radau_localizer_eigenvalues': [[str(v) for v in ev] for ev in eigenvalues],
              'global_optimality_proved': False, 'rigorous_infeasibility_proved': False}
    if min(v for ev in eigenvalues for v in ev) > 0:
        L = mp.cholesky(H0); Li = L**-1
        Jac = Li*H1*Li.T; Jac = (Jac+Jac.T)/2
        etas = list(mp.eigsy(Jac, eigvals_only=True))
        vweights = list(mp.lu_solve(mp.matrix([[t**j for t in etas] for j in range(2)]), mp.matrix(nu[:2])))
        weights = [w/(1+t) for w, t in zip(vweights, etas)]
        nodes = [mp.mpf(-1)]+etas
        weights = [moments[0]-sum(weights)]+weights
        assert all(-1 < t < 1 for t in etas) and min(weights) > 0
        error = max(abs(moments[j]-sum(w*t**j for w, t in zip(weights, nodes))) for j in range(5))
        upper = functional(H, True)
        for w, t in zip(weights, nodes):
            upper += w*((2-2*t)**mp.mpf('-.5')-evaluate(H, t))/evaluate(W, t)
        best = hermite_coeffs([(mp.mpf(-1), 1)]+[(t, 2) for t in contacts+etas], 28)
        attained = functional(best, True)
        result.update({'radau_nodes': list(map(str, nodes)), 'radau_weights': list(map(str, weights)),
                       'radau_moment_residual': str(error),
                       'all_minorants_support_bound': str(upper),
                       'attaining_hermite_functional': str(attained),
                       'best_response_coefficients': list(map(str, best))})
        print('Radau nodes', list(map(float, nodes)), flush=True)
        print('Support bound', mp.nstr(upper, 30), 'attained', mp.nstr(attained, 30), flush=True)
    else:
        print('Radau localizers not positive; no support conclusion.', flush=True)
    result['elapsed_seconds'] = time.time()-t0
    Path(args.output).write_text(json.dumps(result, indent=2)+'\n')
    if args.cache:
        np.savez(args.cache, R=R, rs=rs, Q=Q, tr=tr)


if __name__ == '__main__':
    main()
