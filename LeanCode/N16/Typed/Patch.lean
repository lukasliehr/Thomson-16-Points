module
public import N16.Typed.Sound
public import N16.Graph.Extension
public import N11.ParallelResearch1.Circ.Layout

/-!
# Energy exclusion of an induced contact patch

A closed label has no neighbours in the residual class. The sign of a
nonedge uses the strict direction of the threshold test. The certificates
may consequently use closed intervals even at equality.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Typed
open Finset CAP CAP.Wsos N11.Circ

theorem layoutInj_4 : LayoutInj 4 11 15 := layoutInj_of_ok (by decide +kernel)
theorem layoutInj_8 : LayoutInj 8 37 45 := layoutInj_of_ok (by decide +kernel)

def contact : Ival := ⟨3,0,10,19,0,25⟩
def absent : Ival := ⟨0,1,1,3,0,10⟩
def unrestricted : Ival := ⟨0,1,1,19,0,25⟩

noncomputable def patchOk (G : Graph.Patch) (q : ℕ) (C : Cert) (Dm : Dom) : Bool :=
  Nat.blt G.n q && Nat.beq (Nat.add (C.n G.n) G.n) 16
    && allN (fun c => Nat.ble c G.n || Nat.beq (C.n c) 0) q
    && allN (fun a => Nat.beq (C.n a) 1) G.n
    && allN (fun b => allN (fun a => ivalBeq (Dm.iv a b)
      (cond (adjG G.edges a b) contact absent)) b) G.n
    && allN (fun a => ivalBeq (Dm.iv a G.n) (cond (tbit G.closed a) absent unrestricted)) G.n
    && ivalBeq (Dm.iv G.n G.n) unrestricted && List.isEmpty Dm.cuts

private theorem contact_bounds (t : ℝ) (hl : 3/10 ≤ t) (hu : t ≤ 19/25) :
    contact.lo ≤ t ∧ t ≤ contact.hi := by
  norm_num [contact,Ival.lo,Ival.hi]
  exact ⟨hl,hu⟩

private theorem absent_bounds (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 3/10) :
    absent.lo ≤ t ∧ t ≤ absent.hi := by
  norm_num [absent,Ival.lo,Ival.hi]
  exact ⟨hl,hu⟩

private theorem free_bounds (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 19/25) :
    unrestricted.lo ≤ t ∧ t ≤ unrestricted.hi := by
  norm_num [unrestricted,Ival.lo,Ival.hi]
  exact ⟨hl,hu⟩

theorem patch_source {G : Graph.Patch} {q : ℕ} {C : Cert} {Dm : Dom}
    (h : patchOk G q C Dm = true) {x : Family} (hx : Minimum x)
    {p : ℕ → Fin 16} (hg : Graph.Fits x p G) :
    InSource2 q C Dm (clsOf p G.n) x := by
  simp only [patchOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hq,hk⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  rw [Nat.blt_eq] at hq
  have lab : Labelling q C (clsOf p G.n) := by
    refine labelling_of hg.inj hq (fun a ha => Nat.eq_of_beq_eq_true ((allN_iff _ _).mp h1 _ ha))
      (Nat.eq_of_beq_eq_true hk) ?_
    intro c gc cq
    have e := (allN_iff _ _).mp h0 c cq
    rw [Bool.or_eq_true, Nat.ble_eq,Nat.beq_eq] at e
    omega
  refine ⟨lab,hx.1.1,hx.1.2,?_,?_⟩
  · intro i j ij le
    have bot := inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
    have top := hx.capped i j ij
    rcases Nat.lt_or_ge (clsOf p G.n j) G.n with hj | hj
    · have hi := lt_of_le_of_lt le hj
      have ei := clsOf_lt hi
      have ej := clsOf_lt hj
      have ne : clsOf p G.n i ≠ clsOf p G.n j := fun e => ij (by rw [← ei,← ej,e])
      have lt := lt_of_le_of_ne le ne
      have hadj := hg.adj _ _ hi hj ne
      rw [ei,ej] at hadj
      rw [ivalBeq_eq ((allN_iff _ _).mp ((allN_iff _ _).mp h2 _ hj) _ lt)]
      cases e : adjG G.edges (clsOf p G.n i) (clsOf p G.n j)
      · exact absent_bounds _ bot (le_of_not_ge (fun ge => Bool.false_ne_true (e.symm.trans (hadj.mpr ge))))
      · exact contact_bounds _ (hadj.mp e) top
    · have ej := le_antisymm (clsOf_le (p := p) (k := G.n) j) hj
      rw [ej]
      rcases Nat.lt_or_ge (clsOf p G.n i) G.n with hi | hi
      · rw [ivalBeq_eq ((allN_iff _ _).mp h3 _ hi)]
        cases e : tbit G.closed (clsOf p G.n i)
        · exact free_bounds _ bot top
        · apply absent_bounds _ bot
          apply le_of_not_ge
          intro ge
          have cf := hg.closed _ hi e
          have ei := clsOf_lt hi
          unfold Graph.FullAt at cf
          rw [ei] at cf
          obtain ⟨a,ha,ea⟩ := cf _ ge
          have ha' := clsOf_chosen hg.inj ha
          rw [ea,ej] at ha'
          omega
      · have ei := le_antisymm (clsOf_le (p := p) (k := G.n) i) hi
        rw [ei,ivalBeq_eq h4]
        exact free_bounds _ bot top
  · intro i j l _ _ _ gen hgen
    rw [List.isEmpty_iff.mp h5] at hgen
    simp [findCuts] at hgen

theorem patch_exclusion {G : Graph.Patch} {P : Params} {Q : ℕ} {C : Cert}
    {xs : List TyX} {Dm : Dom} {sP M tp tq : ℕ} {z : Legendre.Blocks}
    {sg : ℕ → ℕ → Sign2} {x : Family}
    (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hz : Legendre.ok z P.q = true)
    (hs : signsOk P C Dm z sP sg = true) (hb : boundOk2 P C xs sP M tp tq = true)
    (ht : targetOk z P.q C.n sP tp tq = true)
    (hg : patchOk G P.q C Dm = true) (hx : Minimum x) : ¬Graph.Realizes x G := by
  rintro ⟨p,hp⟩
  exact (excludes H hdom hz hs hb ht (patch_source hg hx hp)).not_ge hx.sublevel

end N16.Typed
