"""Check sharp stationary columns and append a compact N16 D14 auxiliary cone.

Numerical preparation only. Ordinary faces/target are kept unchanged.
Full joint2x2 blocks have zero margin weight and svec offdiagonal K1/sqrt2.
"""
import argparse
from collections import Counter
import hashlib,itertools,json,pickle,time
from pathlib import Path
import mpmath as mp
import numpy as np
from native_result_io import load_result
from tp_core import sorted_triples
import tetra_model as model


def triangle_counts(table):
    return Counter(tuple(sorted((table[i][j],table[i][k],table[j][k])))
                   for i,j,k in itertools.combinations(range(len(table)),3))


def functionals(nodes,counts,rows,derivatives=False):
    total=sum(counts.values());maxdegree=max(max(e) for e in rows)
    values={label:node.v if derivatives else node for label,node in nodes.items()}
    powers={label:[x**k for k in range(maxdegree+1)] for label,x in values.items()}
    if derivatives:
        dpowers={label:[[mp.mpf(0)]+[k*powers[label][k-1]*nodes[label].g[j]
                                    for k in range(1,maxdegree+1)] for j in range(2)] for label in values}
    out=[[],[],[]] if derivatives else [[]]
    for exponents in rows:
        sums=[mp.mpf(0)]*len(out)
        for perm in set(itertools.permutations(exponents)):
          a,b,c=perm
          for (x,y,z),count in counts.items():
            A,B,C=powers[x][a],powers[y][b],powers[z][c]
            sums[0]+=count*A*B*C
            if derivatives:
                for j in range(2):
                    sums[j+1]+=count*(dpowers[x][j][a]*B*C+A*dpowers[y][j][b]*C+A*B*dpowers[z][j][c])
        for column,value in zip(out,sums):column.append(value/total)
    return out


def antiprism():
    def gradient(h):
        same=[mp.cos(mp.pi*k/4) for k in range(1,8)]
        cross=[mp.cos(mp.pi*(2*k+1)/8) for k in range(8)]
        return 8*sum(2*h*(1-c)/(2-2*(h*h+(1-h*h)*c))**mp.mpf('1.5') for c in same)-8*sum(
            2*h*(1+c)/(2-2*(-h*h+(1-h*h)*c))**mp.mpf('1.5') for c in cross)
    h=mp.findroot(gradient,(mp.mpf('.4'),mp.mpf('.6')),tol=mp.mpf('1e-90'))
    assert 0<h<1 and abs(gradient(h))<mp.mpf('1e-80')
    nodes={f'S{k}':h*h+(1-h*h)*mp.cos(mp.pi*k/4) for k in range(1,5)}
    nodes.update({f'C{k}':-h*h+(1-h*h)*mp.cos(mp.pi*k/8) for k in (1,3,5,7)})
    table=[[None]*16 for _ in range(16)]
    for i in range(16):
      for j in range(i):
        if i//8==j//8:
            k=(i-j)%8;label=f'S{min(k,8-k)}'
        else:
            # i is on the lower ring (angle shifted by pi/8).
            k=(2*(i%8-j)+1)%16;label=f'C{min(k,16-k)}'
        table[i][j]=table[j][i]=label
    return h,nodes,triangle_counts(table),abs(gradient(h))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('baseline');ap.add_argument('screen');ap.add_argument('output')
    args=ap.parse_args();started=time.time();mp.mp.dps=100
    screen=json.loads(Path(args.screen).read_text());assert screen['N']==16 and screen['D']==14
    root=json.loads(Path('cases/N16/proofs/stationary-root.json').read_text())
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf('1e-90'))
    U=model.Jet(u,[mp.mpf(1),mp.mpf(0)]);V=model.Jet(v,[mp.mpf(0),mp.mpf(1)])
    nodes=model.node_values(lambda x:x.sqrt(mp.sqrt),U,V)
    rows=sorted_triples(28)
    L=functionals(nodes,triangle_counts(model.label_table()),rows,True)
    h,other_nodes,other_counts,stationarity_error=antiprism()
    cap=mp.mpf('0.89');assert max(other_nodes.values())<cap
    other=functionals(other_nodes,other_counts,rows)[0]
    selected=('constant--1','joint-domain-1','joint-domain--1')
    auxiliary=[];checks=[]
    for key in selected:
        item=screen['best'][key];joint=item['family']=='joint'
        columns=[list(map(mp.mpf,c)) for c in item['quadratic_columns']] if joint else [list(map(mp.mpf,item['column']))]
        residuals=[[abs(mp.fsum(a*b for a,b in zip(ell,col))) for ell in L] for col in columns]
        assert max(x for rr in residuals for x in rr)<mp.mpf('1e-65')
        actual=[mp.fsum(a*b for a,b in zip(other,col)) for col in columns]
        if joint:
            eigen=list(mp.eigsy(mp.matrix([[actual[0],actual[1]/2],[actual[1]/2,actual[2]]]),eigvals_only=True))
            assert min(eigen)>0
            iu=(np.array([0,0,1]),np.array([0,1,1]));fac=np.array([1.,np.sqrt(2.),1.])
            A=np.array([[float(c) for c in col] for col in columns]).T
            A[:,1]/=np.sqrt(2.);nf=2
            # svec convention: the rank-one Gram(1,lambda) gives K(lambda).
            for lam in (-2.,0.,3.):
                packed=np.array([1.,np.sqrt(2.)*lam,lam*lam])
                expected=np.array([float(columns[0][i]+lam*columns[1][i]+lam*lam*columns[2][i]) for i in range(len(rows))])
                assert np.max(abs(A@packed-expected))/max(1.,np.max(abs(expected)))<1e-14
        else:
            assert actual[0]>0;eigen=actual;nf=1;iu=(np.array([0]),np.array([0]));fac=np.ones(1)
            A=np.array([[float(c)] for c in columns[0]])
        metadata={k:v for k,v in item.items() if k not in ('column','quadratic_columns')}
        metadata.update(name='stationary-'+key,order=nf,face=nf,rank=0,margin_weight=0.,
                        stationary_only=True,normalization='ordered triple average; anchor factor1/7',column_scale=1.)
        auxiliary.append(((A,nf,iu,fac,np.eye(nf)),metadata))
        checks.append({'name':metadata['name'],'candidate_value_gradient_residuals':[[str(x) for x in rr] for rr in residuals],
                       'antiprism_aggregate_eigenvalues':list(map(str,eigen))})
    baseline=load_result(args.baseline)
    assert baseline['report']['N']==16 and baseline['report']['D']==14
    for key in ('sdpa_result','sdpa_x','sdpa_w','sdpa_y','dual_functional'):baseline.pop(key,None)
    baseline['mats']=list(baseline['mats']);baseline['report']=dict(baseline['report'])
    baseline['report']['blocks']=list(baseline['report']['blocks'])
    for mat,meta in auxiliary:baseline['mats'].append(mat);baseline['report']['blocks'].append(meta)
    assert baseline['report']['rank']==len(rows)-3
    baseline['report'].update(expected_rank=len(rows)-3,expected_dependencies=3,
                             stationary_auxiliary_count=len(auxiliary),ordinary_faces_unchanged=True)
    baseline['report']['gram_coordinates']=sum(len(mat[3]) for mat in baseline['mats'])
    baseline['report']['stationary_metadata']={
        'screen_sha256':hashlib.sha256(Path(args.screen).read_bytes()).hexdigest(),
        'baseline_sha256':hashlib.sha256(Path(args.baseline).read_bytes()).hexdigest(),
        'pair_cap':'89/100','selected':list(selected),'auxiliary_checks':checks}
    with open(args.output,'wb') as stream:pickle.dump(baseline,stream)
    report={'N':16,'D':14,'prepared_stationary_input':args.output,'ordinary_faces_unchanged':True,
            'auxiliary_orders':[mat[1] for mat,_ in auxiliary],'checks':checks,
            'antiprism_height':str(h),'antiprism_max_dot':str(max(other_nodes.values())),
            'antiprism_stationarity_residual':str(stationarity_error),
            'input_matrix_bytes':sum(mat[0].nbytes for mat in baseline['mats']),
            'rows':len(rows),'rank':baseline['report']['rank'],
            'gram_coordinates':baseline['report']['gram_coordinates'],
            'global_optimality_proved':False,'elapsed_seconds':time.time()-started,
            'source_sha256':{p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in
                             ('cases/N16/experiments/prepare_stationary_coulomb.py',args.screen,args.baseline)}}
    Path(args.output+'.report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))


if __name__=='__main__':main()
