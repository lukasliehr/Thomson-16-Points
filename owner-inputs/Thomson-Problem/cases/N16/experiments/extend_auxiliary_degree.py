"""Embed saved N16 D14 zero-margin blocks into a prepared D15 problem.

The embedding only copies binary64 coefficients to the identical monomial
labels and fills newly available degrees with zero; it changes no polynomial.
"""
import argparse, hashlib, json, pickle, time
from pathlib import Path
import numpy as np
import scipy.linalg as la
from native_result_io import load_result
from tp_core import sorted_triples


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('base');ap.add_argument('old');ap.add_argument('output')
    args=ap.parse_args();started=time.time()
    p=load_result(args.base);old=load_result(args.old)
    assert p['report']['N']==old['report']['N']==16
    assert p['report']['D']==15 and old['report']['D']==14
    rows=sorted_triples(30);oldrows=sorted_triples(28);lookup={e:i for i,e in enumerate(rows)}
    indices=np.array([lookup[e] for e in oldrows]);missing=np.ones(len(rows),dtype=bool);missing[indices]=False
    assert len(set(indices))==len(oldrows) and all(rows[j]==e for e,j in zip(oldrows,indices))
    mats=list(p['mats']);metadata=list(p['report']['blocks']);checks=[]
    for meta,(A,n,iu,fac,Z) in zip(old['report']['blocks'],old['mats']):
        if meta.get('margin_weight',1.)!=0:continue
        expanded=np.zeros((len(rows),A.shape[1]));expanded[indices]=A
        assert np.array_equal(expanded[indices],A) and not np.count_nonzero(expanded[missing])
        mats.append((expanded,n,iu,fac,Z))
        metadata.append(dict(meta,source_D=14,coefficient_embedding_from_degree=28))
        checks.append({'name':meta['name'],'order':n,'copied_coordinates':len(fac),
                       'exact_row_embedding_checked':True})
    assert len(checks)==9 and sum(c['copied_coordinates'] for c in checks)==30
    A=np.hstack([m[0] for m in mats]);rs=np.maximum(la.norm(A,axis=1),1e-100)
    U,s,_=la.svd(A/rs[:,None],full_matrices=False);rank=len(rows)-3
    assert rank==1038 and s[rank-1]>100*s[rank]
    b=p['b']/rs
    report=dict(p['report'],blocks=metadata,rank=rank,expected_rank=rank,
                gram_coordinates=sum(len(m[3]) for m in mats),singular_tail=s[-12:].tolist(),
                range_residual=float(la.norm(b-U[:,:rank]@(U[:,:rank].T@b))),
                embedded_auxiliary_checks=checks,stationary_auxiliary_count=11,
                elapsed_seconds=time.time()-started,global_optimality_proved=False,
                extension_sha256={path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
                                  for path in (args.base,args.old,__file__)})
    with open(args.output,'wb') as f:pickle.dump(dict(p,mats=mats,report=report),f)
    Path(args.output+'.report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('blocks','degree5_metadata')},indent=2))


if __name__=='__main__':main()
