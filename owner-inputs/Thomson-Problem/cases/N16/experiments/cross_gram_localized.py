"""Localized small SOS screen of the full N16 stationary scalar-field kernel.

This is a dual-response diagnostic, not a global SDP or a proof. Polynomial
identity residuals from the small solver are removed algebraically before
the retained columns are evaluated at high precision.
"""
import argparse, hashlib, json, time
from fractions import Fraction as F
from pathlib import Path
import clarabel
import mpmath as mp
import numpy as np
import scipy.sparse as sp
import tetra_model as model
from tp_core import ONE, U, V, T, padd, pmul, pscale, sorted_triples, sym_rows
from pipeline2 import hermite_coeffs
from probe_stationary_coulomb import derivative_interpolant
from prepare_stationary_coulomb import functionals, triangle_counts, antiprism
from tuned_degree6_field import tune, power, univariate, eval_poly


def monomials(nvars, degree):
    if nvars == 1:
        return [(i,) for i in range(degree+1)]
    return [(i,j) for total in range(degree+1) for i in range(total+1)
            for j in [total-i]]


def gram_polynomial(matrix, basis):
    result = {}
    for i, a in enumerate(basis):
        for j, b in enumerate(basis):
            e = tuple(x+y for x,y in zip(a,b))
            result[e] = result.get(e,mp.mpf(0)) + matrix[i][j]
    return result


def canonical_gram(poly, basis):
    n=len(basis); answer=[[mp.mpf(0) for _ in range(n)] for _ in range(n)]
    choices={}
    for i,a in enumerate(basis):
        for j,b in enumerate(basis):
            if i<=j: choices.setdefault(tuple(x+y for x,y in zip(a,b)),(i,j))
    for e,c in poly.items():
        if not c: continue
        i,j=choices[e]
        if i==j: answer[i][j]+=c
        else: answer[i][j]+=c/2;answer[j][i]+=c/2
    return answer


def poly3(poly,anchor=False):
    return {(e[0],0,0) if anchor else (*e,0):c for e,c in poly.items() if c}


def multiply(a,b):
    result={}
    for e,c in a.items():
        for f,d in b.items():
            g=tuple(x+y for x,y in zip(e,f));result[g]=result.get(g,mp.mpf(0))+c*d
    return result


def weighted_gram(matrix,block):
    return multiply(gram_polynomial(matrix,block['basis']),block['weight'])


def main():
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('functional');ap.add_argument('output')
    args=ap.parse_args();started=time.time();mp.mp.dps=120
    data=json.loads(Path(args.functional).read_text());assert data['N']==16 and data['D']==15
    rows=sorted_triples(30);dual=dict(zip(rows,map(mp.mpf,data['functional'])))
    rootpath=Path('cases/N16/proofs/stationary-root.json');root=json.loads(rootpath.read_text())
    u,v=mp.findroot(lambda u,v:tuple(model.energy_jet(mp.sqrt,u,v).g),
                   (mp.mpf(root['u']),mp.mpf(root['v'])),tol=mp.mpf('1e-105'))
    alpha,beta,_,_,_=tune(mp.sqrt,u,v)
    fields=[[mp.mpf(1)],[mp.mpf(0),mp.mpf(1)],
            [mp.mpf(0),mp.mpf(0),-mp.mpf(2)/3,mp.mpf(0),mp.mpf(1)],
            [mp.mpf(0),mp.mpf(0),-beta,-alpha,mp.mpf(0),mp.mpf(1)]]
    contacts=list(model.node_values(mp.sqrt,u,v).values());cap=mp.mpf(89)/100
    low=[(t,2) for t in contacts]+[(mp.mpf(-1),1)]
    high=[(t,2) for t in contacts]+[(cap,1)]
    L=hermite_coeffs(low,24);H=hermite_coeffs(high,24)
    Ld=derivative_interpolant(low);Hd=derivative_interpolant(high)
    env={'L':L,'U':H,'Ls':[2*a-b/2 for a,b in zip(Ld,L)],
         'Us':[2*a-b/2 for a,b in zip(Hd,H)]}
    targets=[]
    for g in fields:
        gu,gv=univariate(g,0),univariate(g,1)
        cpplus=pmul(padd(U,V),padd(gu,gv))
        cpminus=pmul(padd(U,V,-1),padd(gu,gv,-1))
        anchor=pscale(pmul(gu,padd(ONE,U)),F(1,2))
        targets.append([{e[:2]:c for e,c in cpplus.items()},
                        {e[:2]:c for e,c in cpminus.items()},
                        {(e[0],):c for e,c in anchor.items()}])
    pair=lambda p:mp.fsum(c*dual[e] for e,c in sym_rows(p).items())
    bases=[monomials(2,3),monomials(2,3),monomials(1,3)]
    # Positive/negative SOS terms: U_phi P+ - L_phi Q+,
    # U_psi Q- - L_psi P-, and U_phi Pa - L_phi Qa.
    types=[('U',mp.mpf(1)/4),('L',-mp.mpf(1)/4),
           ('Ls',-mp.mpf(1)/2),('Us',mp.mpf(1)/2),
           ('U',mp.mpf(1)/7),('L',-mp.mpf(1)/7)]
    blocks=[]
    for group in range(3):
        nvars=1 if group==2 else 2
        one={(0,)*nvars:mp.mpf(1)}
        wx={(0,)*nvars:cap,(1,)+(0,)*(nvars-1):cap-1,(2,)+(0,)*(nvars-1):-mp.mpf(1)}
        weights=[('1',one,3),('(1+u)(r-u)',wx,2)]
        if nvars==2:
            wy={(0,0):cap,(0,1):cap-1,(0,2):-mp.mpf(1)}
            weights += [('(1+v)(r-v)',wy,2),('product',multiply(wx,wy),1)]
        for label,weight,degree in weights:
            for sign in (1,-1):
                blocks.append({'group':group,'sign':sign,'weight':weight,'label':label,
                               'basis':monomials(nvars,degree)})
    objective_matrices=[]
    for block in blocks:
        group=block['group'];name,factor=types[2*group+(0 if block['sign']==1 else 1)]
        basis=block['basis'];anchor=group==2;n=len(basis)
        matrix=np.zeros((n,n))
        for i,a in enumerate(basis):
            for j,b in enumerate(basis):
                e=tuple(x+y for x,y in zip(a,b));poly=poly3(multiply({e:factor},block['weight']),anchor)
                matrix[i,j]=float(pair(pmul(univariate(env[name],0 if anchor else 2),poly)))
        objective_matrices.append(matrix)
    ju=model.Jet(u,[mp.mpf(1),mp.mpf(0)]);jv=model.Jet(v,[mp.mpf(0),mp.mpf(1)])
    ell=functionals(model.node_values(lambda z:z.sqrt(mp.sqrt),ju,jv),
                    triangle_counts(model.label_table()),rows,True)
    _,othernodes,counts,_=antiprism();other=functionals(othernodes,counts,rows)[0]
    records=[]
    indices=[];offsets=[];variable_count=0
    for block in blocks:
        n=len(block['basis']);ij=[(i,j) for j in range(n) for i in range(j+1)]
        indices.append(ij);offsets.append(variable_count);variable_count+=len(ij)
    coefficient_offset=variable_count;variable_count+=4
    for active in ([0,1],[0,1,2],[0,1,3],[0,1,2,3]):
        equalities=[];rhs=[]
        for j in range(4):
            if j not in active:
                row=np.zeros(variable_count);row[coefficient_offset+j]=1
                equalities.append(row);rhs.append(0.)
        row=np.zeros(variable_count)
        for k,ij in enumerate(indices):
            for a,(i,j) in enumerate(ij):
                if i==j:row[offsets[k]+a]=1
        equalities.append(row);rhs.append(1.)
        for group,canonical_basis in enumerate(bases):
            for e in monomials(len(canonical_basis[0]),6):
                row=np.zeros(variable_count)
                for k,block in enumerate(blocks):
                    if block['group']!=group:continue
                    basis=block['basis']
                    for a,(i,j) in enumerate(indices[k]):
                        exponent=tuple(x+y for x,y in zip(basis[i],basis[j]))
                        diff=tuple(x-y for x,y in zip(e,exponent))
                        coefficient=block['weight'].get(diff,0)
                        if coefficient:
                            factor=1. if i==j else np.sqrt(2.)
                            row[offsets[k]+a]=float(coefficient)*factor*block['sign']
                for k in range(4):row[coefficient_offset+k]=-float(targets[k][group].get(e,0))
                equalities.append(row);rhs.append(0.)
        objective=np.zeros(variable_count)
        for k,(matrix,ij) in enumerate(zip(objective_matrices,indices)):
            for a,(i,j) in enumerate(ij):objective[offsets[k]+a]=matrix[i,j]*(1 if i==j else np.sqrt(2.))
        A=[sp.csc_matrix(np.array(equalities))];b=[np.array(rhs)]
        cones=[clarabel.ZeroConeT(len(rhs))]
        for k,ij in enumerate(indices):
            n=len(blocks[k]['basis']);selector=sp.lil_matrix((len(ij),variable_count))
            selector[:,offsets[k]:offsets[k]+len(ij)]=-sp.eye(len(ij))
            A.append(selector.tocsc());b.append(np.zeros(len(ij)));cones.append(clarabel.PSDTriangleConeT(n))
        settings=clarabel.DefaultSettings();settings.max_iter=200;settings.verbose=False
        settings.max_threads=1;settings.tol_gap_abs=1e-9;settings.tol_gap_rel=1e-9;settings.tol_feas=1e-10
        solution=clarabel.DefaultSolver(sp.csc_matrix((variable_count,variable_count)),objective*1e9,
                                       sp.vstack(A,format='csc'),np.concatenate(b),cones,settings).solve()
        status=str(solution.status);assert status in ('Solved','AlmostSolved'),status
        x=np.array(solution.x);value=solution.obj_val
        grams=[]
        for k,ij in enumerate(indices):
            n=len(blocks[k]['basis']);matrix=np.zeros((n,n))
            for a,(i,j) in enumerate(ij):matrix[i,j]=matrix[j,i]=x[offsets[k]+a]/(1 if i==j else np.sqrt(2.))
            grams.append(matrix)
        coeff=[mp.mpf(str(z)) for z in x[coefficient_offset:]]
        for j in range(4):
            if j not in active:coeff[j]=mp.mpf(0)
        repaired=[[[mp.mpf(str((X[i,j]+X[j,i])/2)) for j in range(len(X))]
                   for i in range(len(X))] for X in grams];repairs=[]
        for group,basis in enumerate(bases):
            difference={}
            for k,block in enumerate(blocks):
                if block['group']!=group:continue
                for e,c in weighted_gram(repaired[k],block).items():
                    difference[e]=difference.get(e,mp.mpf(0))+block['sign']*c
            target={}
            for k,c in enumerate(coeff):
                for e,a in targets[k][group].items():target[e]=target.get(e,mp.mpf(0))+c*a
            residual={e:target.get(e,0)-difference.get(e,0) for e in set(target)|set(difference)}
            correction=canonical_gram(residual,basis)
            first=next(k for k,block in enumerate(blocks) if block['group']==group)
            for i in range(len(basis)):
                for j in range(len(basis)):repaired[first][i][j]+=correction[i][j]
            shifts=[]
            for k,block in enumerate(blocks):
                if block['group']!=group or block['sign']!=1:continue
                eigenvalues=[np.linalg.eigvalsh(np.array(M,float)) for M in repaired[k:k+2]]
                shift=max(0.,-min(x[0] for x in eigenvalues))+1e-10;shifts.append(shift)
                for M in repaired[k:k+2]:
                    for i in range(len(M)):M[i][i]+=mp.mpf(str(shift))
            difference={}
            for k,block in enumerate(blocks):
                if block['group']!=group:continue
                for e,c in weighted_gram(repaired[k],block).items():
                    difference[e]=difference.get(e,mp.mpf(0))+block['sign']*c
            identity=max(abs(target.get(e,0)-difference.get(e,0)) for e in set(target)|set(difference))
            assert identity<mp.mpf('1e-110')
            assert all(np.linalg.eigvalsh(np.array(repaired[k],float))[0]>0
                       for k,block in enumerate(blocks) if block['group']==group)
            repairs.append({'group':group,'pre_repair_identity_error':str(max(map(abs,residual.values()))),
                            'common_diagonal_shifts':shifts,'post_repair_identity_error':str(identity)})
        off={};anchor={}
        for block,matrix in zip(blocks,repaired):
            group=block['group'];name,factor=types[2*group+(0 if block['sign']==1 else 1)]
            poly=poly3(weighted_gram(matrix,block),group==2)
            term=pscale(pmul(univariate(env[name],0 if group==2 else 2),poly),factor)
            if group==2:anchor=padd(anchor,pscale(term,7))
            else:off=padd(off,term)
        polynomial=padd(off,pscale(anchor,F(1,7)))
        assert max(map(sum,polynomial))<=30
        sym=sym_rows(polynomial);column=[sym.get(e,mp.mpf(0)) for e in rows]
        actual_pair=mp.fsum(c*dual[e] for e,c in zip(rows,column))
        dependencies=[mp.fdot(L0,column) for L0 in ell]
        assert max(map(abs,dependencies))<mp.mpf('1e-95')
        aggregate=mp.fdot(other,column);assert aggregate>0
        g=[sum(c*fields[j][p] for j,c in enumerate(coeff) if p<len(fields[j])) for p in range(6)]
        controls=[]
        for strings in (('.1','.2','.3'),('-.7','-.4','.76'),('.6','-.2','-.3')):
            a,b,t=map(mp.mpf,strings);ga=mp.polyval(g[::-1],a);gb=mp.polyval(g[::-1],b)
            actual=(2-2*t)**mp.mpf('-1.5')*(ga*(b-a*t)+gb*(a-b*t))
            anchoractual=(2-2*a)**mp.mpf('-.5')*ga*(1+a)/2
            offgap=eval_poly(off,(a,b,t))-actual
            anchorgap=eval_poly(anchor,(a,b,t))-anchoractual
            assert offgap>0 and anchorgap>0
            controls.append({'point':strings,'off_gap':str(offgap),'anchor_gap':str(anchorgap)})
        record={'active_field_indices':active,'status':status,'raw_normalized_pairing':value/1e9,
                'repaired_pairing':str(actual_pair),'kernel_coefficients':list(map(str,coeff)),
                'field_coefficients':list(map(str,g)),'repairs':repairs,
                'candidate_value_gradient_residuals':list(map(str,dependencies)),
                'antiprism_aggregate':str(aggregate),'pointwise_controls':controls,
                'column':list(map(str,column)),
                'gram_matrices':[[list(map(str,row)) for row in M] for M in repaired]}
        records.append(record)
        print(json.dumps({k:v for k,v in record.items() if k not in ('column','gram_matrices')}),flush=True)
    sources=[Path(__file__),Path(args.functional),rootpath,
             Path('cases/N16/experiments/tuned_degree6_field.py'),Path('cases/N16/experiments/tetra_model.py'),
             Path('cases/N16/experiments/probe_stationary_coulomb.py'),
             Path('cases/N16/experiments/prepare_stationary_coulomb.py'),
             Path('numerics/tp_core.py'),Path('numerics/pipeline2.py')]
    output={'N':16,'D':15,'threshold':'89/100','envelope_degree':24,
            'basis':['1','t','t^4-(2/3)t^2','t^5-alpha*t^3-beta*t^2'],
            'alpha':str(alpha),'beta':str(beta),'results':records,
            'global_optimality_proved':False,'numerical_diagnostic_only':True,
            'normalization':'sum of twenty localized SOS Gram traces equals 1 before repair',
            'blocks':[{k:v for k,v in block.items() if k!='weight'} for block in blocks],
            'elapsed_seconds':time.time()-started,
            'source_sha256':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
    Path(args.output).write_text(json.dumps(output,indent=2)+'\n')


if __name__=='__main__':main()
