module
public import N16.Graph.Fan.Query
public import Certificates.Cones.All

/-!
# A short rejection certificate for an induced complete bipartite graph

The five low nibbles are i,j,a,b,c, followed by 15. The first pair
is a nonedge, the other three are mutually nonadjacent common neighbours.
When testing a proposed new row, index P.n denotes the new label.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP
set_option maxHeartbeats 1500000

def test23 (n R i j a b c : ℕ) : Bool :=
  let v := Nat.land (slot 16 R i) (slot 16 R j)
  Nat.blt i j && Nat.blt j n && Nat.blt a b && Nat.blt b c && Nat.blt c n &&
    !(tbit (slot 16 R i) j) && tbit v a && tbit v b && tbit v c &&
    !(tbit (slot 16 R a) b) && !(tbit (slot 16 R a) c) && !(tbit (slot 16 R b) c)

noncomputable def invalidNow (P : Patch) (R cert : ℕ) : Bool :=
  Nat.beq (dig cert 5) 15 &&
    test23 P.n R (dig cert 0) (dig cert 1) (dig cert 2) (dig cert 3) (dig cert 4)

noncomputable def invalid (P : Patch) (R m cert : ℕ) : Bool :=
  invalidNow (P.add m) (insert P.n R m) cert

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {R cert : ℕ}

private theorem five {i j a b c : Fin 16} (hx : Minimum x)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hi : contacts x i j = false)
    (ha : contacts x i a = true ∧ contacts x j a = true)
    (hb : contacts x i b = true ∧ contacts x j b = true)
    (hc : contacts x i c = true ∧ contacts x j c = true)
    (h₁ : contacts x a b = false) (h₂ : contacts x a c = false)
    (h₃ : contacts x b c = false) : False := by
  let q : ℕ → Fin 16
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => i
    | _ => j
  have pair (u v : ℕ) (uv : u < v) (hv : v < 5) :
      q u ≠ q v ∧ adjG 504 u v = contacts x (q v) (q u) := by
    have hu := uv.trans hv
    have flip := (Sectors.simple_contacts x).sym
    have yes {l k : Fin 16} (h : contacts x l k = true) :
        k ≠ l ∧ true = contacts x l k := ⟨(contacts_iff.mp h).1.symm,h.symm⟩
    have no {l k : Fin 16} (n : l ≠ k) (h : contacts x l k = false) :
        l ≠ k ∧ false = contacts x k l := ⟨n,(h.symm.trans (flip l k))⟩
    interval_cases u <;> interval_cases v <;> first
      | omega
      | exact no ab h₁
      | exact no ac h₂
      | exact no bc h₃
      | exact no ij hi
      | exact yes ha.1
      | exact yes ha.2
      | exact yes hb.1
      | exact yes hb.2
      | exact yes hc.1
      | exact yes hc.2
  apply hx.avoidsCones ⟨5,504,0⟩ (by simp [forbiddenCones])
  refine ⟨q,?_,?_,?_⟩
  · intro l k hl hk e
    rcases lt_trichotomy l k with h|h|h
    · exact ((pair l k h hk).1 e).elim
    · exact h
    · exact ((pair k l h hl).1 e.symm).elim
  · intro l k hl hk ne
    change adjG 504 l k = true ↔ _
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [(pair l k lt hk).2,(Sectors.simple_contacts x).sym,contacts_iff]
      exact and_iff_right (pair l k lt hk).1
    · rw [adjG_symm _ ne,(pair k l lt hl).2,contacts_iff]
      exact and_iff_right (pair k l lt hl).1.symm
  · intro l hl h
    rw [show (⟨5,504,0⟩ : Patch).closed = 0 from rfl,tbit_eq_testBit,Nat.zero_testBit] at h
    contradiction

private theorem check23_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R)
    (i j a b c : ℕ) : test23 P.n R i j a b c = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  simp only [test23,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ij,hj⟩,ab⟩,bc⟩,hc⟩,ni⟩,aa⟩,bb⟩,cc⟩,n₁⟩,n₂⟩,n₃⟩ := t
  have hi := ij.trans hj
  have hb := bc.trans hc
  have ha := ab.trans hb
  have ne {u v : ℕ} (uv : u < v) (hv : v < P.n) : p u ≠ p v :=
    fun e => uv.ne (h.inj _ _ (uv.trans hv) hv e)
  have both {v : ℕ} (hv : v < P.n) (hh :
      tbit (Nat.land (slot 16 R i) (slot 16 R j)) v = true) :
      contacts x (p i) (p v) = true ∧ contacts x (p j) (p v) = true := by
    change tbit (slot 16 R i &&& slot 16 R j) v = true at hh
    rwa [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,
      adjacency h r hi hv,adjacency h r hj hv,Bool.and_eq_true] at hh
  rw [adjacency h r hi hj] at ni
  rw [adjacency h r ha hb] at n₁
  rw [adjacency h r ha hc] at n₂
  rw [adjacency h r hb hc] at n₃
  exact five hx (ne ij hj) (ne ab hb) (ne (ab.trans bc) hc) (ne bc hc) ni
    (both ha aa) (both hb bb) (both hc cc) n₁ n₂ n₃

theorem invalidNow_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R) (cert : ℕ) :
    invalidNow P R cert = false := by
  rw [invalidNow,check23_false hx h r,Bool.and_false]

theorem invalid_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R)
    (clean : Clean P.n R) (hn : P.n ≤ 14) (he : P.edges < 2 ^ pairs P.n)
    (hc : P.closed < 2 ^ P.n) {y : Fin 16} (hy : ¬Labelled p P.n y) (cert : ℕ) :
    invalid P R (maskOf x p P.n y) cert = false :=
  invalidNow_false hx (h.add hy he hc)
    (r.add clean (by omega) he (nbCode_lt _ _)) cert

end N16.Graph.Fan
