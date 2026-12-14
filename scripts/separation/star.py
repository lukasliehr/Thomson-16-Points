"""Generate exact sparse typed witnesses for a prescribed vertex degree.

Supply a compressed normal form as input. All emitted data are rechecked
in Lean, including the choice of sparse rows and columns.
"""
import gzip
import json
import sys
from pathlib import Path
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "typed")]
import nf
import emit
from emit import hx, lst
from nf import K, L


def read(d):
    f = json.loads(gzip.decompress((HERE / f"star{d}.json.gz").read_bytes()))
    for key in ["box", "bounds", "Kpoly", "shares", "Y"]:
        f[key] = {tuple(x): list(map(Q, y)) if key == "bounds" else y for x, y in f[key]}
    f["last"] = {p: 2 for p in f["box"]}
    f["pen"] = {p: None for p in f["box"]}
    for group in f["types"]:
        a, b, c = group["type"]
        pairs = [(a, b), (a, c), (b, c)]
        for w in group["weights"]:
            kind = w["kind"]
            if kind == "det":
                w["gens"] = [K.detGen]
            elif kind == "one":
                w["gens"] = []
            else:
                j = int(kind[2])
                iv = nf.ival(*f["bounds"][pairs[j]])
                w["gens"] = [(K.loGen if kind.startswith("lo") else K.hiGen)(iv, *nf.VARS[j])]
    return f


def arg(n):
    return f"({hx(n)})" if n > 0xffff else hx(n)


def sparse(d, f):
    """Choose supporting monomials before spreading, fill the other digits with their bias."""
    P = d["P"]
    bias = 1 << (P.w0 - 1)
    groups = []
    for i, typ in enumerate(f["types"]):
        a,b,c = typ["type"]
        pairs = [(a,b),(a,c),(b,c)]
        rows = []
        for j, w in enumerate(typ["weights"]):
            mul = d["protos"][i]["weights"][j][4]
            cols = [col for col in w["cols"] if any(col)]
            if not cols:
                continue
            mon = d["mons"][w["delta"]]
            keep = sorted({k for col in cols for k,val in enumerate(col) if val})
            delta = max(sum(mon[k]) for k in keep)
            def slot(t):
                return P.W * (t[0] + P.k1*t[1] + P.k2*t[2])
            pos = [slot(mon[k]) for k in keep]
            miss = sum(bias << slot(t) for t in d["mons"][delta] if slot(t) not in pos)
            cd = L.pack_digits([col[k] if k < len(col) else 0 for col in cols for k in keep], P.w0, bias)
            kind = w["kind"]
            if kind == "det":
                gens = "[detGen]"
            elif kind == "one":
                gens = "[]"
            else:
                h = int(kind[2])
                u,v = pairs[h]
                gens = "[%sGen (dom.iv %d %d) %d %d %d]" % (kind[:2],u,v,*nf.VARS[h])
            rows.append(f'sparse {gens} {delta} {len(cols)} {len(keep)*P.w0} {arg(miss)} {lst(map(str,pos))} {arg(cd)} {arg(mul)}')
        X = d["xs"][i]
        ss = lst(rows)
        groups.append(f"""noncomputable def tg{i} : List CAP.Wsos.TyX :=
  [⟨{a}, {b}, {c}, {ss},
   {hx(X.c2p)}, {hx(X.c2n)}, {hx(X.Np)}, {hx(X.Nn)}⟩]

theorem tys_ok{i} : N11.Circ.tysOk params {d['Q']} cert tg{i} = true := by decide +kernel
""")
    return """open CAP CAP.Wsos

/-- Each column is stored on the support of the factor.
All unsupported monomials receive the digit encoding zero. -/
noncomputable def sparse (g : List Gen) (delta rank width missing : Nat) (positions : List Nat)
    (cd mul : Nat) : Weight :=
  ⟨g, delta, rank, fun i => Nat.add missing
    (spreadDot params.w0 (mask params.w0) positions (Nat.shiftRight cd (Nat.mul width i)) 0), mul⟩

""" + "\n".join(groups) + "\n"


def generate(degree, write):
    # Optional untrusted acceleration of the reference calculation.
    try:
        from gmpy2 import mpz
        K.mulM = lambda M,a,b: (mpz(a)*b) & M
        K.sqSum = lambda a,b,c,r: sum((mpz(c(i)&a)-b)**2 for i in range(r))
        L.spread_dot = lambda W,w,ss,x: sum(((mpz(x)>>(w*j))&K.mask(w))<<(W*s) for j,s in enumerate(ss))
    except ImportError:
        pass
    f = read(degree)
    d = nf.build(f, group=1, spread="dot")
    target = 92911655303, 10**9
    print("degree",degree,"lower bound",float(d["bound"]),d["P"],flush=True)
    assert d["bound"] > Q(*target)
    ns = "N16.Separation.Star" + str(degree)
    body = emit.body_of(d,target,ns)
    body = body[:body.index("noncomputable def bn0")] + body[body.index("/-- The domain of the certificate"):]
    body = body[:body.index("/-- The eight weights")] + sparse(d,f) + body[body.index("/-- The triple types of the certificate"):]
    out = emit.module_text([body],f"# Sparse degree-{degree} exclusion witness")
    out = out.replace("CAP.Transport.Hex","CAPNumeral.Hex").replace("python N11/ParallelResearch1/cert/emit.py","python scripts/separation/star.py")
    out = out.replace("set_option maxHeartbeats 0","set_option maxHeartbeats 0\nset_option Elab.async false")
    path = ROOT / "Certificates" / "Separation" / f"Star{degree}.lean"
    if write:
        path.write_text(out)
    else:
        assert path.read_text()==out
    print(path, len(out), "bytes")


if __name__ == "__main__":
    generate(int(sys.argv[1]), "--write" in sys.argv)
