module
public import N16.Graph.Fan.Fast
/-!
# Independently replayable pieces of a continuation

Large searches are split at internal vertices. Every subtree has its
exact starting board in the theorem statement. When two pieces are
joined, a kernel equality check compares every field of that board.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP
set_option maxHeartbeats 1500000

def Cleared (r : Nat) (s : Snapshot) : Prop :=
  ∀ {X : Family} {p : ℕ → Fin 16} {keys : List ℕ},
    Context X r keys Tail.blockers Tail.complete → s.Holds X p r → InCatalogue (contacts X) keys

def Excluded (r : Nat) (P : Patch) : Prop :=
  ∀ {X : Family} {p : ℕ → Fin 16} {keys : List ℕ},
    Context X r keys Tail.blockers Tail.complete → Fits X p P → Best X (LinkTable.root r) (p 0) →
      InCatalogue (contacts X) keys

variable {r : ℕ} {s : Snapshot} {P : Patch}

theorem Cleared.replay (pr : Proof) (h : freeze s (rapid Tail.blockers Tail.complete r pr) = true) :
    Cleared r s := by
  intro X p keys ctx st
  rw [freeze_eq,rapid_eq] at h
  exact verify_sound ctx pr st h

theorem Cleared.propagate (h : Cleared r (s.next r)) : Cleared r s :=
  fun ctx st => h ctx (st.propagate_ok ctx).2.1

theorem Cleared.filter (h : Cleared r (s.keepRows (screen r s))) : Cleared r s := by
  rw [screen_eq] at h
  exact fun ctx st => h ctx (st.propagate_ok ctx).2.2

theorem Cleared.prune (n data : ℕ) (h : Cleared r (s.trim (removals Tail.blockers r s data n))) :
    Cleared r s := by
  rw [removals_eq] at h
  intro X p keys ctx st
  apply h ctx (p := p)
  exact st.trim fun _ hy e => Bool.false_ne_true ((erased_false ctx st hy data n).symm.trans e)

theorem Cleared.close (w : ℕ) (ok : (Nat.blt w s.size && Nat.beq (s.hits w) 0) = true)
    (h : Cleared r (s.shut w)) : Cleared r s := by
  rw [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  exact fun ctx st => h ctx (st.close ok.1 ok.2)

theorem Cleared.split (w m : ℕ) (ok : cut s w m = true)
    (hl : Cleared r (s.extend m)) (hu : Cleared r (s.trim (pow m))) : Cleared r s := by
  intro X p keys ctx st
  simp only [cut,Bool.and_eq_true,Nat.blt_eq] at ok
  by_cases occ : ∃ y, ¬Labelled p s.size y ∧ maskOf X p s.size y = m
  · obtain ⟨y,hy,e⟩ := occ
    have hh := st.extend ok.1.1.1 hy
    rw [e] at hh
    exact hl ctx hh
  · refine hu ctx (p := p) (st.trim ?_)
    intro y hy e
    rw [tbit_eq_testBit,pow_eq,Nat.testBit_two_pow,decide_eq_true_iff] at e
    exact occ ⟨y,hy,e.symm⟩

theorem Cleared.lone (ok : (Nat.blt s.size 14 && Nat.beq s.rows 1) = true)
    (h : Cleared r (s.extend 0)) : Cleared r s := by
  intro X p keys ctx st
  rw [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨y,hy⟩ := fresh st
  have eq := st.fits.admits y hy
  rw [ok.2,tbit_eq_testBit,show (1:ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_iff] at eq
  have hd := st.extend ok.1 hy
  change 0 = maskOf X p s.size y at eq
  rw [←eq] at hd
  exact h ctx hd

def equal (u v : Snapshot) : Bool :=
  Nat.beq u.size v.size && Nat.beq u.patch.edges v.patch.edges &&
  Nat.beq u.patch.closed v.patch.closed && Nat.beq u.matrix v.matrix &&
  Nat.beq u.facts.edges v.facts.edges && Nat.beq u.facts.tri v.facts.tri &&
  Nat.beq u.rows v.rows

theorem Cleared.join {u : Snapshot} (hu : Cleared r u) (ok : equal s u = true) :
    Cleared r s := by
  have he : s = u := by
    rcases s with ⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩
    rcases u with ⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩
    simp only [equal,Snapshot.size,Snapshot.matrix,Bool.and_eq_true,Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
    rfl
  rw [he]
  exact @hu

noncomputable def initial (P : Patch) (R : ℕ) := Snapshot.mk P (prepare P R) (all P.n)
noncomputable def startOk (P : Patch) (R : ℕ) :=
  Nat.beq P.n 11 && Nat.blt P.edges (pow (pairs P.n)) && Nat.blt P.closed (pow P.n) && fitsBoard P R

theorem Excluded.start (R : ℕ) (h0 : startOk P R = true) (h : Cleared r (initial P R)) :
    Excluded r P := by
  intro X p keys ctx hf hb
  simp only [startOk,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,pow_eq] at h0
  obtain ⟨⟨⟨hn,he⟩,hc⟩,hr⟩ := h0
  obtain ⟨blank,ok⟩ := prepared hr hn
  exact h ctx (p:=p) ⟨State.start hf,hb,hn.ge,hn.le.trans (by decide),ok,blank,he,hc⟩

theorem Excluded.direct (R : ℕ) (proof : Proof) (h : execute r P R proof = true) :
    Excluded r P := by
  rw [execute_eq] at h
  exact fun ctx hP hB => run_sound ctx hP hB h

end N16.Graph.Fan
