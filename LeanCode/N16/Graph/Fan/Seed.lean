module
public import N16.Graph.Fan.Trace
public import Certificates.Graph.Tail.Data
/-!
# Replay from an eleven-label patch

The initial adjacency, edge count and triangle count are checked before
starting the extension. Every incoming row is initially permitted.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos N16.Cover
set_option maxHeartbeats 1500000

noncomputable def prepare (P : Patch) (R : ℕ) : Record :=
  ⟨R,sumN (fun j => sumN (fun i => (adjG P.edges i j).toNat) j) P.n,
    sumN (fun k => sumN (fun j => sumN (fun i =>
       (adjG P.edges i j && adjG P.edges i k && adjG P.edges j k).toNat) j) k) P.n⟩

noncomputable def fitsBoard (P : Patch) (R : ℕ) : Bool :=
  every (fun i => every (fun j =>
    sameB (tbit (slot 16 R i) j)
      (Nat.blt i P.n && Nat.blt j P.n && (i != j) && adjG P.edges i j)) 16) 15

theorem prepared {P : Patch} {R : ℕ} (h : fitsBoard P R = true) (hn : P.n = 11) :
    Blank P.n R ∧ Accurate P (prepare P R) := by
  have eq (i j : ℕ) (hi : i<15) (hj : j<16) :=
    sameB_iff.mp ((every_iff _ _).mp ((every_iff _ _).mp h _ hi) _ hj)
  have he : Blank P.n R := by
    intro i j hi hj e
    rw [eq i j hi hj] at e
    simp only [Bool.and_eq_true,Nat.blt_eq] at e
    exact e.1.1
  have hb (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  refine ⟨he,he.clean,?_,?_,?_⟩
  · intro i j hi hj
    change tbit (slot 16 R i) j = _
    rw [eq i j (by omega) (by omega),Nat.blt_eq.mpr hi,Nat.blt_eq.mpr hj]
    rfl
  · simp only [prepare,sumN_eq,Tail.edges,hb]
  · simp only [prepare,sumN_eq,Tail.triangles,hb]

noncomputable def run (r : Nat) (P : Patch) (R : Nat) (pr : Proof) : Bool :=
  Nat.beq P.n 11 && Nat.blt P.edges (pow (pairs P.n)) && Nat.blt P.closed (pow P.n) &&
    fitsBoard P R && verify Tail.blockers Tail.complete r pr ⟨P,prepare P R,all P.n⟩

theorem run_sound {x : Family} {p : ℕ → Fin 16} {r : ℕ} {P : Patch} {R : ℕ} {pr : Proof}
    {catalogue : List ℕ} (ctx : Context x r catalogue Tail.blockers Tail.complete)
    (h : Fits x p P) (hb : Best x (LinkTable.root r) (p 0)) (hr : run r P R pr = true) :
    InCatalogue (contacts x) catalogue := by
  simp only [run,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,pow_eq] at hr
  obtain ⟨⟨⟨⟨hn,he⟩,hc⟩,hf⟩,hv⟩ := hr
  obtain ⟨blank,ok⟩ := prepared hf hn
  exact verify_sound ctx pr (p:=p) ⟨State.start h,hb,hn.ge,hn.le.trans (by decide),ok,blank,he,hc⟩ hv

#print axioms run_sound
end N16.Graph.Fan
