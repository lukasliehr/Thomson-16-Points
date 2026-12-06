"""Prepare small N16 cutoff SOS subspaces, without launching an SDP.

All ranks, projections and positivity diagnostics are numerical proposals.
The weights use the independently verified pair-dot cutoff 89/100.
"""
import argparse, copy, hashlib, itertools, json, pickle, sys, time
from pathlib import Path
from types import SimpleNamespace
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'numerics'))
import mpmath as mp
import numpy as np
import scipy.linalg as la
import cand_common as CC
import pipeline2 as P2
import tp_core as TP
import tetra_model as model
from probe_pair_domain import cutoff_weights


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('probe'); ap.add_argument('root'); ap.add_argument('output')
    ap.add_argument('--threshold', type=float, default=1e-9)
    args = ap.parse_args(); started = time.time(); mp.mp.dps = 100
    data = json.loads(Path(args.probe).read_text()); assert data['N'] == 16
    D = data['D']; weights = cutoff_weights(); TP.WEIGHTS.update(weights)
    selected = {b['name']: [a for a in b.get('atoms', [])
                            if a['dual_eigenvalue'] < -args.threshold]
                for b in data['blocks']}
    root = json.loads(Path(args.root).read_text())
    values = model.node_values(mp.sqrt, mp.mpf(root['u']), mp.mpf(root['v']))
    table = model.label_table()
    triangles = sorted({(table[i][j], table[i][k], table[j][k])
                        for i, j, k in itertools.permutations(range(16), 3)})
    mod = SimpleNamespace(N=16, LABELS=model.LABELS, MINUS_ONE=None,
                          label_table=lambda: table)
    problem = TP.Problem(16, D, weights=list(weights), kmax=0)
    mats = []; metadata = []
    for B in problem.blocks:
        atoms = selected.get(B.name, [])
        if B.kind != 'sos' or not atoms:
            continue
        columns = []
        for tau in triangles:
            uvw = [values[t] for t in tau]
            g = CC.poly_eval(TP.WEIGHTS[B.weight][0], *uvw, P2.CTX)
            if abs(g) < mp.mpf('1e-70'):
                continue
            assert g > 0
            columns.append([CC.poly_eval(p, *uvw, P2.CTX) for p in B.basis])
        V = np.asarray(columns, dtype=float).T
        Q, R, _ = la.qr(V, mode='full', pivoting=True)
        diag = abs(np.diag(R))
        rank = int(sum(diag > max(diag.max(initial=0), 1e-100)*1e-11))
        face = Q[:, rank:]
        directions = np.array([a['basis_coefficients'] for a in atoms]).T
        directions = face @ (face.T @ directions)
        metric_block = copy.copy(B); metric_block.weight = '1'
        G = P2.sample_gram(mod, metric_block, nconf=120)
        metric = directions.T @ G @ directions
        ev, U = la.eigh((metric+metric.T)/2)
        keep = ev > max(ev.max(initial=0), 1e-100)*1e-10
        Z = directions @ (U[:, keep]/np.sqrt(ev[keep])); n = Z.shape[1]
        if not n:
            continue
        iu = (np.array([i for j in range(n) for i in range(j+1)]),
              np.array([j for j in range(n) for i in range(j+1)]))
        fac = np.where(iu[0] == iu[1], 1., np.sqrt(2.))
        A = np.zeros((len(problem.rows), len(fac)))
        for row, M in P2.dense_rows(B).items():
            A[row] = (Z.T @ M @ Z)[iu]*fac
        mats.append((A, n, iu, fac, Z))
        record = {'name': B.name, 'weight': B.weight, 'order': B.order,
                  'face': n, 'candidate_generator_rank': rank, 'margin_weight': 0.,
                  'maximum_generator_residual': float(np.max(abs(V.T @ Z))),
                  'dual_eigenvalues': [a['dual_eigenvalue'] for a in atoms],
                  'conditioning_eigenvalues': ev.tolist()}
        metadata.append(record); print(json.dumps(record), flush=True)
    sources = [Path(__file__), Path(args.probe), Path(args.root),
               ROOT/'cases/N16/experiments/probe_pair_domain.py',
               ROOT/'cases/N16/experiments/probe_localizers.py',
               ROOT/'cases/N16/experiments/tetra_model.py',
               ROOT/'numerics/tp_core.py', ROOT/'numerics/pipeline2.py']
    report = {'N': 16, 'D': D, 'blocks': metadata,
              'domain_requirement': 'Every pair dot <=89/100',
              'normalization': 'Unweighted sampled polynomial-square metric',
              'gram_coordinates': sum(n*(n+1)//2 for _, n, *_ in mats),
              'threshold': args.threshold, 'global_optimality_proved': False,
              'elapsed_seconds': time.time()-started,
              'source_sha256': {str(p.relative_to(ROOT) if p.is_absolute() else p):
                               hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
    with open(args.output, 'wb') as f:
        pickle.dump({'N': 16, 'D': D, 'mats': mats, 'blocks': metadata, 'report': report}, f)
    Path(args.output+'.report.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
