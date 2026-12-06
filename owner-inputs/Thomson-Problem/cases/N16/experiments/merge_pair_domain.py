"""Append N16 localized subspaces to an unchanged prepared stationary face."""
import argparse, hashlib, json, pickle, time
from pathlib import Path
import numpy as np
import scipy.linalg as la
from native_result_io import load_result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('base'); ap.add_argument('auxiliary'); ap.add_argument('output')
    args = ap.parse_args(); started = time.time()
    p = load_result(args.base)
    with open(args.auxiliary, 'rb') as f:
        aux = pickle.load(f)
    assert p['report']['N'] == aux['N'] == 16
    assert p['report']['D'] == aux['D'] == 14
    assert all(b['margin_weight'] == 0 for b in aux['blocks'])
    mats = list(p['mats']) + aux['mats']
    A = np.hstack([m[0] for m in mats])
    rs = np.maximum(la.norm(A, axis=1), 1e-100)
    U, singular, _ = la.svd(A/rs[:, None], full_matrices=False)
    rank = 862; target = p['b']/rs
    report = dict(p['report'], blocks=p['report']['blocks']+aux['blocks'],
                  rank=rank, expected_rank=rank,
                  singular_tail=singular[-12:].tolist(),
                  range_residual=float(la.norm(target-U[:, :rank]@(U[:, :rank].T@target))),
                  gram_coordinates=sum(len(m[3]) for m in mats),
                  pair_domain_subspaces=aux['report'],
                  base_input_unchanged=True, global_optimality_proved=False,
                  elapsed_seconds=time.time()-started,
                  merge_source_sha256={path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
                                       for path in (args.base,args.auxiliary,__file__)})
    assert singular[rank-1] > singular[rank]*100
    proposal = dict(p, mats=mats, report=report)
    with open(args.output, 'wb') as f:
        pickle.dump(proposal, f)
    Path(args.output+'.report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('blocks','pair_domain_subspaces')},indent=2))


if __name__ == '__main__':
    main()
