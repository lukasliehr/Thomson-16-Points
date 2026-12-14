"""The Lean module of a typed certificate on the two-sphere in the normal form (`cert/nf.py`), and the statement
module of a list of certificates.

`body_of(d, target, namespace)` gives the declarations of a certificate: the parameters, the factors of the rooted
blocks (`ys`), the data of the certificate in rows (`cert : CAP.Wsos.Cert`, with the Gram matrices), the functions
that place the entries of a column (not trusted: the checker masks their values), the domain (`dom`), the
witnesses of the sign conditions (`signs`), the triple types in groups (`tg<j>`, with the columns as terms), the
tables of the constants, and the theorems

    grams_ok    : N11.Circ.gramsOk params cert ys Q = true
    signs_ok    : N11.Circ.signsOk2 params cert dom sP (N11.Circ.signOfRows signs) = true
    pens_ok     : N11.Circ.pensZeroR signs = true                     (if no pair type has a polynomial pen)
    tys_ok<j>   : N11.Circ.tysOk params Q cert tg<j> = true
    tables_ok   : N11.Circ.tablesOk params cert xs = true
    dom_ok      : CAP.Wsos.domOk params cert dom xs = true
    bound_ok    : N11.Circ.boundOk3 params cert xs (constOfRows cPt) (constOfRows cNt) sP cmul tp tq = true
    pat_ok      : N11.Circ.patOk N k pat params.q cert dom = true     (for the certificate of a pattern on `k` points)

each closed by an evaluation in the kernel. A module imports `N11.ParallelResearch1.Circ.Kernel` and
`N11.ParallelResearch1.Circ.GraphKernel` (`Init` and kernel modules of the library) and the reader of large numerals.

The layout follows the rules for many instances of the write-up: few definitions (a definition costs about two
milliseconds, so the numerals of a group are terms of one definition), one kernel evaluation over a list for a
group of triple types, and tables in rows (a lookup in a list costs the kernel a number of steps proportional to
the index).
"""
import os

GEN = "python N11/ParallelResearch1/cert/emit.py"
KERNEL = ("N11.ParallelResearch1.Circ.Kernel", "N11.ParallelResearch1.Circ.GraphKernel")


def hx(x):
    return f'hex% "{x:x}"' if x > 0xffff else str(x)


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def gen_lit(g):
    return "⟨%d, %s⟩" % (g.deg, lst(f"⟨{hx(tm.cp)}, {hx(tm.cn)}, {tm.e1}, {tm.e2}, {tm.e3}⟩" for tm in g.terms))


def sign_lit(S):
    p = S.pen
    return (f"⟨⟨{S.pp.D}, {S.pp.W}, {S.pp.aH}, {S.pp.V}, {S.pp.s}⟩, {hx(S.Hp)}, {hx(S.sc)}, "
            f"⟨{hx(p.a0p)}, {hx(p.a0n)}, {hx(p.a1p)}, {hx(p.a1n)}, {hx(p.a2p)}, {hx(p.a2n)}⟩, {hx(S.lam0)}, "
            f"{lst(hx(c) for c in S.cuts)}⟩")


def rows(t, f=hx):
    """A table in rows as a term."""
    return lst(lst(f(x) for x in row) for row in t)


def rows3(t):
    return lst(lst(lst(hx(x) for x in r2) for r2 in r1) for r1 in t)


def body_of(d, target, namespace, pattern=None):
    """The declarations of a certificate (without imports and options), in the namespace `namespace`.
    `pattern = (N, k, g)`: the certificate is that of the pattern `g` on `k` labelled points among `N`."""
    P, T = d["P"], d["tables"]
    Q = d["Q"]
    slot = lambda e: e[0] + P.k1 * e[1] + P.k2 * e[2]
    b = (f"noncomputable def params : CAP.Wsos.Params :=\n  ⟨{P.W}, {P.k1}, {P.k2}, {P.slots}, {P.D}, {P.d}, {P.m}, {P.q}, "
         f"{P.rb}, {P.wG}, {P.wP}, {P.w0}, {P.wN}, {P.aP}, {P.aF}⟩\n\n")
    b += ("/-- The factors of the rooted blocks: for every class and every `k` the columns of an integer matrix `Y`. -/\n"
          "noncomputable def ys : List (List (List Nat)) :=\n  "
          + lst("\n    " + lst(lst(hx(c) for c in cols) for cols in byk) for byk in d["roots"]) + "\n\n")
    b += (f"/-- The data of the certificate that belong to classes, to pairs of classes and to shares, in rows; the Gram\n"
          f"matrices of the rooted blocks. The class `{Q}` is the index class of the root; it has no points. -/\n"
          f"noncomputable def cert : CAP.Wsos.Cert :=\n  N11.Circ.certOfRows {lst(str(x) for x in T['n'])}\n"
          f"    {rows(T['box'], lambda x: f'⟨{x.rho}, {x.cp}, {x.cn}⟩')}\n"
          f"    {rows(T['H'])}\n    {rows3(T['p'])}\n"
          f"    {lst([lst(hx(g) for g in gk) for gk in d['grams']])}\n    {rows(T['last'], str)}\n\n"
          f"theorem grams_ok : N11.Circ.gramsOk params cert ys {Q} = true := by\n  decide +kernel\n\n")
    for dl, mons in d["mons"].items():
        b += f"noncomputable def bn{dl} : Nat := {hx(d['Bn'][dl])}\n"
        kind, plan = d["plans"][dl]
        if kind == "mul":
            for nm, x in zip(("ka", "ma", "kb", "mb"), plan):
                b += f"noncomputable def {nm}{dl} : Nat := {hx(x)}\n"
            b += (f"noncomputable def sp{dl} (x : Nat) : Nat :=\n"
                  f"  Nat.land (Nat.mul (Nat.land (Nat.mul x ka{dl}) ma{dl}) kb{dl}) mb{dl}\n")
        elif kind == "pdep":
            term = "x"
            for i, (mv, sh) in enumerate(plan):
                term = f"CAP.Wsos.stage ({hx(mv)}) {sh} ({term})"
            b += f"noncomputable def sp{dl} (x : Nat) : Nat := {term}\n"
        else:
            b += f"noncomputable def ps{dl} : List Nat := {lst(str(P.W * slot(e)) for e in mons)}\n"
            b += f"noncomputable def sp{dl} (x : Nat) : Nat := CAP.Wsos.spreadDot {P.w0} (CAP.mask {P.w0}) ps{dl} x 0\n"
    b += (f"\n/-- The domain of the certificate: the interval `[(lp - ln) / ld, (hp - hn) / hd]` of every pair type. -/\n"
          f"noncomputable def dom : CAP.Wsos.Dom :=\n  N11.Circ.domOfRows\n"
          f"    {rows(T['iv'], lambda I: f'⟨{I.lp}, {I.ln}, {I.ld}, {I.hp}, {I.hn}, {I.hd}⟩')}\n"
          f"\n/-- The scale of the pair polynomials: the pair polynomial is `Hs / 2 ^ sP`. -/\n"
          f"noncomputable def sP : Nat := {d['sP']}\n"
          f"\n/-- The witnesses of the sign conditions of the pair types, in rows. -/\n"
          f"noncomputable def signs : List (List N11.Circ.Sign2) :=\n  {rows(d['signs'], sign_lit)}\n"
          f"theorem signs_ok : N11.Circ.signsOk2 params cert dom sP (N11.Circ.signOfRows signs) = true := by\n  decide +kernel\n")
    if d.get("pens_zero"):
        b += ("/-- No pair type has a polynomial `pen`: the potential is the Coulomb potential. -/\n"
              "theorem pens_ok : N11.Circ.pensZeroR signs = true := by\n  decide +kernel\n")
    d3, d2, d1 = P.d, P.d-1, P.d-2
    r3, r2, r1 = (len(d["mons"][dl]) for dl in (d3, d2, d1))
    fn = "N11.Circ.stdW" if P.d==3 else f"N16.Typed.weights{P.D}"
    b += (f"\n/-- The eight weights of a triple type (`N11.Circ.stdW`): `1`, the end points of the intervals of its three\n"
          f"variables, the Gram determinant; `cd` and `mul` are their packed columns and multipliers. -/\n"
          f"noncomputable def sw (a b c : Nat) (cd mul : List Nat) : List CAP.Wsos.Weight :=\n"
          f"  {fn} dom {P.w0} sp{d3} sp{d2} sp{d1} bn{d3} bn{d2} bn{d1} {r3} {r2} {r1} a b c cd mul\n\n")
    for j, g in enumerate(d["groups"]):
        items = []
        for i in g:
            pr, X = d["protos"][i], d["xs"][i]
            a, bb, c = pr["type"]
            assert [(dl, r) for _, dl, r, _, _ in pr["weights"]] == [(d3, r3)] + [(d2, r2)] * 6 + [(d1, r1)]
            cds = lst(hx(cd) for _, _, _, cd, _ in pr["weights"])
            muls = lst(hx(mul) for _, _, _, _, mul in pr["weights"])
            items.append(f"⟨{a}, {bb}, {c}, sw {a} {bb} {c} {cds}\n      {muls},\n"
                         f"      {hx(X.c2p)}, {hx(X.c2n)}, {hx(X.Np)}, {hx(X.Nn)}⟩")
        b += (f"noncomputable def tg{j} : List CAP.Wsos.TyX := [\n    " + ",\n    ".join(items) + "]\n"
              f"theorem tys_ok{j} : N11.Circ.tysOk params {Q} cert tg{j} = true := by\n  decide +kernel\n\n")
    xs_term = f"tg{len(d['groups']) - 1}"
    for j in range(len(d["groups"]) - 2, -1, -1):
        xs_term = f"tg{j} ++ ({xs_term})"
    b += (f"/-- The triple types of the certificate. -/\n"
          f"noncomputable def xs : List CAP.Wsos.TyX := {xs_term}\n\n"
          f"/-- The constants of the triple types, as tables in rows (the constant is `cPt - cNt`). -/\n"
          f"noncomputable def cPt : List (List (List Nat)) := {rows3(T['cP'])}\n"
          f"noncomputable def cNt : List (List (List Nat)) := {rows3(T['cN'])}\n\n"
          f"/-- The conditions on the tables. -/\n"
          f"theorem tables_ok : N11.Circ.tablesOk params cert xs = true := by\n  decide +kernel\n\n"
          f"/-- The domain of the checker contains the domain of the certificate. -/\n"
          f"theorem dom_ok : CAP.Wsos.domOk params cert dom xs = true := by\n  decide +kernel\n\n"
          f"/-- A common multiple of the products of the multiplicities of the triple types. -/\n"
          f"noncomputable def cmul : Nat := {hx(d['M'])}\n\n"
          f"/-- The target `tp / tq`. -/\n"
          f"noncomputable def tp : Nat := {hx(target[0])}\nnoncomputable def tq : Nat := {hx(target[1])}\n\n"
          f"/-- The bound of the certificate exceeds `{target[0]} / {target[1]}`. -/\n"
          f"theorem bound_ok : N11.Circ.boundOk3 params cert xs (N11.Circ.constOfRows cPt) (N11.Circ.constOfRows cNt)\n"
          f"    sP cmul tp tq = true := by\n  decide +kernel\n")
    if pattern is not None:
        N, k, g = pattern
        b += (f"\n/-- The pattern of the labelled points: the bit `b (b - 1) / 2 + a` belongs to the pair `a < b`. -/\n"
              f"noncomputable def pat : Nat := {hx(g)}\n\n"
              f"/-- The domain of the certificate is that of the pattern `pat` on {k} labelled points among {N} points. -/\n"
              f"theorem pat_ok : N11.Circ.patOk {N} {k} pat params.q cert dom = true := by\n  decide +kernel\n")
    return f"namespace {namespace}\n\n" + b + f"\nend {namespace}\n"


def module_text(bodies, doc):
    return ("module\n\n" + "".join(f"public import {m}\n" for m in KERNEL) + "import CAP.Transport.Hex\n\n"
            + f"/-!\n{doc}\n\nThis file is generated by `{GEN}`. Do not edit.\n-/\n\n"
            + "set_option maxRecDepth 10000000\nset_option maxHeartbeats 0\n\n@[expose] public section\n\n"
            + "\n".join(bodies))


def emit(d, out, name, target, prefix="N11G", pattern=None):
    """One module with one certificate; returns the path."""
    os.makedirs(out, exist_ok=True)
    text = module_text([body_of(d, target, f"{prefix}.{name}", pattern)],
                       f"# A typed certificate on the two-sphere in the normal form: {d['name']}")
    path = os.path.join(out, name + ".lean")
    with open(path, "w") as f:
        f.write(text)
    return path


def entry_of(d, name, target, N=11, pattern=None):
    """What the statement module needs to know about a certificate."""
    P = d["P"]
    return dict(module=name, q=P.q, Q=d["Q"], d=P.d, D=P.D, N=N, groups=len(d["groups"]),
                pens_zero=bool(d.get("pens_zero")), target=target, name=d["name"], k1=P.k1, k2=P.k2, pattern=pattern)


def holds_text(e):
    """The theorems `layout`, `tyall`, `holds`, `minorant` of a certificate (inside its namespace, with
    `CAP.Wsos` and `N11.Circ` open)."""
    Q = e["Q"]
    layout = "N11.Circ.layoutInj_6" if e["D"]==6 else f"N16.Typed.layoutInj_{e['D']}"
    chain = f"tysOk_holds layout tg{e['groups'] - 1} tys_ok{e['groups'] - 1}"
    for j in range(e["groups"] - 2, -1, -1):
        chain = f"tyAll2_append (tysOk_holds layout tg{j} tys_ok{j}) ({chain})"
    return (f"theorem layout : LayoutInj params.D params.k1 params.k2 := {layout}\n\n"
            f"theorem tyall : ∀ X ∈ xs, TyHolds2 params (tyOf2 {Q} cert X) :=\n  {chain}\n\n"
            f"/-- The hypotheses of the typed bound on the data of the certificate. -/\n"
            f"theorem holds : CertHolds2 params {Q} cert xs :=\n"
            f"  certHolds2_of (by decide +kernel) tables_ok (gramsOk_sound grams_ok) tyall\n\n"
            f"/-- The sign conditions: on the interval of every pair type the pair polynomial plus the polynomial `pen` is at\n"
            f"most the Coulomb potential. -/\n"
            f"theorem minorant : Minorant2 params cert dom sP (signOfRows signs) :=\n"
            f"  minorant2_of_signs (by decide +kernel) signs_ok\n\n")


def statement(entries, prefix="N11G", imports=(), block=None):
    """The statement module of a list of certificates. For every certificate: the hypotheses of the typed bound
    (`holds : N11.Circ.CertHolds2 params Q cert xs`), the sign conditions (`minorant`), and the theorem of the
    certificate: `energy` (the Coulomb energy on the domain exceeds the target) if no pair type has a polynomial
    `pen`, and `potential` (the sum of the potentials exceeds the target) otherwise. For the certificate of a
    pattern (`e["pattern"] = (N, k, g)`) also `excl : N11.Circ.ExclQ tp tq N k pat`: no configuration with energy
    at most the target has `k` points with the pattern. If all certificates are those of patterns on the same
    number of points with the same target, the module has the theorem `block` in the namespace `block` (the name of
    the block): every pattern of the list of the module is excluded. The module ends with the axioms of the theorem
    of every certificate."""
    mods = ["N11.ParallelResearch1.Circ.Cell", "N11.ParallelResearch1.Circ.Layout"] + list(imports) + [e["module"] for e in entries]
    body = ""
    for e in entries:
        ns = f"{prefix}.{e['module']}"
        body += f"namespace {ns}\n\nopen CAP.Wsos N11.Circ\n\n" + holds_text(e)
        tp, tq = e["target"]
        if e["pens_zero"]:
            body += (f"/-- **The theorem of the certificate `{e['name']}`.** For {e['N']} distinct points of the unit sphere of `ℝ³` with\n"
                     f"classes such that the inner product of every pair lies in the interval of its pair type (`dom`), the Coulomb\n"
                     f"energy exceeds `{tp} / {tq}`. -/\n"
                     f"theorem energy {{cls : Fin {e['N']} → ℕ}} {{x : Fin {e['N']} → EuclideanSpace ℝ (Fin 3)}}\n"
                     f"    (hS : InSource2 params.q cert dom cls x) :\n"
                     f"    (tp : ℝ) / tq < ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), 1 / ‖x i - x j‖ :=\n"
                     f"  coulomb2_gt_rows holds dom_ok minorant pens_ok (boundOk3_imp holds bound_ok) hS\n")
            if e.get("pattern"):
                N, k, g = e["pattern"]
                body += (f"\n/-- **The exclusion of the pattern `pat` = {g} on {k} points.** No configuration of {N} distinct unit vectors of\n"
                         f"`ℝ³` with all inner products at most `73/100` and with Coulomb energy at most `{tp} / {tq}` has {k} points\n"
                         f"with this pattern. -/\n"
                         f"theorem excl : ExclQ tp tq {N} {k} pat :=\n"
                         f"  excl_of_rows holds dom_ok minorant pens_ok (boundOk3_imp holds bound_ok) pat_ok\n")
        else:
            body += (f"/-- **The theorem of the certificate `{e['name']}`.** For {e['N']} distinct points of the unit sphere of `ℝ³` with\n"
                     f"classes such that the inner product of every pair lies in the interval of its pair type (`dom`), the sum of\n"
                     f"the potentials `1 / √(2 - 2 t) - pen t` of the pairs exceeds `{tp} / {tq}`. -/\n"
                     f"theorem potential {{cls : Fin {e['N']} → ℕ}} {{x : Fin {e['N']} → EuclideanSpace ℝ (Fin 3)}}\n"
                     f"    (hS : InSource2 params.q cert dom cls x) :\n"
                     f"    (tp : ℝ) / tq < ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),\n"
                     f"      potV sP (signOfRows signs) (cls i) (cls j) (inner ℝ (x i) (x j)) :=\n"
                     f"  energy2_gt_fin holds dom_ok minorant (boundOk3_imp holds bound_ok) hS\n")
        if e.get("ones"):
            N = e["N"]
            body += (f"\n/-- The certificate has {N} classes of one point: its domain is the cell `dom.iv`. -/\n"
                     f"theorem ones_ok : onesOk {N} params.q cert dom = true := by\n  decide +kernel\n")
            if e["pens_zero"]:
                body += (f"\n/-- **The energy on the cell of the certificate.** If the points of a configuration of {N} distinct unit\n"
                         f"vectors of `ℝ³`, numbered by `p`, have their inner products in the intervals `dom.iv`, then the Coulomb energy\n"
                         f"exceeds `{tp} / {tq}`. -/\n"
                         f"theorem cell {{x : Fin {N} → EuclideanSpace ℝ (Fin 3)}} (hx : Sep x) {{p : ℕ → Fin {N}}} (hp : InjOn' p {N})\n"
                         f"    (hin : InCell {N} dom.iv x p) : EnergyGt tp tq x :=\n"
                         f"  cell_of_rows holds dom_ok minorant pens_ok (boundOk3_imp holds bound_ok) ones_ok hx hp hin\n")
            elif e.get("pen"):
                pn = e["pen"]
                body += (f"\n/-- The centres of the polynomials `pen`, times `2 ^ {pn['tb']}`: 26 bits for every pair, bit 0 the sign. -/\n"
                         f"noncomputable def taus : Nat := {int(pn['taus'])}\n\n"
                         f"/-- The polynomial `pen` of every pair is `({pn['cn']} / {pn['cd']}) (t - τ)²`. -/\n"
                         f"theorem pens_are : pensAre {N} {pn['cn']} {pn['cd']} {pn['tb']} taus sP signs = true := by\n  decide +kernel\n\n"
                         f"/-- **The penalized energy on the cell of the certificate.** If the points of a configuration of {N} distinct\n"
                         f"unit vectors of `ℝ³`, numbered by `p`, have their inner products in the intervals `dom.iv`, then the Coulomb\n"
                         f"energy minus `({pn['cn']} / {pn['cd']}) ∑ (t_ij - τ_ij)²` exceeds `{tp} / {tq}`; `τ_ij` is the centre of the numbers of the\n"
                         f"points `i`, `j`. -/\n"
                         f"theorem conf {{x : Fin {N} → EuclideanSpace ℝ (Fin 3)}} (hx : Sep x) {{p : ℕ → Fin {N}}} (hp : InjOn' p {N})\n"
                         f"    (hin : InCell {N} dom.iv x p) :\n"
                         f"    (tp : ℝ) / tq < energy x - ({pn['cn']} : ℝ) / {pn['cd']} * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),\n"
                         f"      (inner ℝ (x i) (x j)\n"
                         f"        - tauV taus {pn['tb']} (min (clsOf p {N} i) (clsOf p {N} j)) (max (clsOf p {N} i) (clsOf p {N} j))) ^ 2 := by\n"
                         f"  have h := conf_of_rows holds dom_ok minorant (boundOk3_imp holds bound_ok) ones_ok pens_are hx hp hin\n"
                         f"  push_cast at h\n  exact h\n")
        body += f"\nend {ns}\n\n"
    pats = [e.get("pattern") for e in entries]
    if block and all(pt is not None and e["pens_zero"] for pt, e in zip(pats, entries)) \
            and len({(pt[0], pt[1], e["target"]) for pt, e in zip(pats, entries)}) == 1:
        (N, k, _), (tp, tq) = pats[0], entries[0]["target"]
        term = "all_nil"
        for e in reversed(entries):
            term = f"all_cons {prefix}.{e['module']}.excl\n    ({term})"
        body += (f"namespace {prefix}.{block}\n\nopen N11.Circ\n\n"
                 f"/-- The patterns of the certificates of this module, in their order, are excluded. -/\n"
                 f"theorem block : ∀ g ∈ [{', '.join(str(pt[2]) for pt in pats)}],\n"
                 f"    ExclQ {tp} {tq} {N} {k} g :=\n  {term}\n\nend {prefix}.{block}\n\n"
                 f"/-- info: '{prefix}.{block}.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
                 f"#guard_msgs in\n#print axioms {prefix}.{block}.block\n")
    for e in entries:
        nm = f"{prefix}.{e['module']}." + (("excl" if e.get("pattern") else ("cell" if e.get("ones") else "energy"))
                                           if e["pens_zero"] else ("conf" if e.get("ones") and e.get("pen") else "potential"))
        body += (f"/-- info: '{nm}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
                 f"#guard_msgs in\n#print axioms {nm}\n")
    return ("module\n\n" + "".join(f"public import {m}\n" for m in mods)
            + f"\n/-!\n# Typed certificates on the two-sphere: the theorems of the certificates\n\n"
              f"This file is generated by `{GEN}`. Do not edit.\n-/\n\n"
            + "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n@[expose] public section\n\n" + body)
