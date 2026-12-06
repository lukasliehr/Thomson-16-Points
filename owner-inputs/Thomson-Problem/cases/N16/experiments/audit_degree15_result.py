"""Independent numerical coordinate and PSD diagnostics for N16 proposals.

This verifies thin-result input hashes through the shared loader and rebuilds
all returned matrices from unchanged input coordinates. It is not a proof.
"""
import argparse,hashlib,json,time
from pathlib import Path
import numpy as np
from native_result_io import load_result


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('result');ap.add_argument('report')
    args=ap.parse_args();started=time.time();p=load_result(args.result)
    assert p['report']['N']==16 and p['report']['D']==15
    margin=float(p['sdpa_result']['lambda']);x=np.asarray(p['sdpa_x']);packed=np.asarray(p['sdpa_w'])
    y=np.asarray(p['dual_functional']);residual=-p['b'].copy();xoff=woff=0;blocks=[]
    mismatch=0.;dual_trace=0.
    for meta,(A,nf,iu,fac,Z) in zip(p['report']['blocks'],p['mats']):
        weight=float(meta.get('margin_weight',1.))
        C=x[xoff:xoff+nf*nf].reshape(nf,nf)+weight*margin*np.eye(nf);xoff+=nf*nf
        symmetry_error=float(np.max(abs(C-C.T)));assert symmetry_error<1e-10
        w=C[iu]*fac;saved=packed[woff:woff+len(w)];woff+=len(w)
        err=float(np.max(abs(w-saved)));mismatch=max(mismatch,err)
        assert np.allclose(w,saved,rtol=1e-12,atol=1e-12)
        residual+=A@w
        dualentries=(y@A)/fac;M=np.zeros((nf,nf));M[iu]=dualentries;M[(iu[1],iu[0])]=dualentries
        dual_trace+=weight*float(np.trace(M))
        block={'name':meta['name'],'order':nf,'margin_weight':weight,
               'coordinate_max_discrepancy':err,
               'matrix_symmetry_error':symmetry_error,
               'primal_min_eigenvalue':float(np.linalg.eigvalsh((C+C.T)/2)[0]),
               'direct_dual_min_eigenvalue':float(np.linalg.eigvalsh((M+M.T)/2)[0])}
        if weight==0:block['auxiliary_matrix']=C.tolist()
        blocks.append(block)
    assert xoff==len(x) and woff==len(packed)
    rs=np.sqrt(sum(np.sum(A*A,axis=1) for A,*_ in p['mats']));rs=np.maximum(rs,1e-100)
    report={'N':16,'D':15,'unchanged_input_coordinate_check_passed':True,
            'rhs_scale':p['sdpa_result']['rhs_scale'],'lambda':margin,
            'maximum_coordinate_discrepancy':mismatch,
            'full_float_coefficient_max_residual':float(np.max(abs(residual))),
            'full_float_row_scaled_max_residual':float(np.max(abs(residual/rs))),
            'direct_dual_pairing_with_target':float(y@p['b']),
            'direct_dual_target_minus_margin':float(y@p['b'])-margin,
            'weighted_direct_dual_trace':dual_trace,'blocks':blocks,
            'source_sha256':{path:hashlib.sha256(Path(path).read_bytes()).hexdigest() for path in
                             ('cases/N16/experiments/audit_degree15_result.py','numerics/native_result_io.py',args.result)},
            'input_sha256':p['sdpa_result']['input_sha256'],
            'numerical_diagnostic_only':True,'global_optimality_proved':False,
            'elapsed_seconds':time.time()-started}
    Path(args.report).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))


if __name__=='__main__':main()
