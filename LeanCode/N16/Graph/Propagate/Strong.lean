module
public import N16.Graph.Propagate.K23
public import N16.Graph.Propagate.Strong.Obstruction

/-!
# A local rejection with at most six labels

The low digits contain the nonedge i<j and the common neighbours a<b<c.
A high digit 15 tests that the triple spans exactly two edges. Any
other high digit is a fourth common neighbour d, with c<d.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset
set_option maxHeartbeats 1500000

def two (x y z : Bool) : Bool :=
  cond x (xor y z) (y && z)

def reject (n R i j a b c d : ℕ) : Bool :=
  let v := Nat.land (slot 16 R i) (slot 16 R j)
  Nat.blt i j && Nat.blt j n && Nat.blt a b && Nat.blt b c && Nat.blt c n &&
    !(tbit (slot 16 R i) j) && tbit v a && tbit v b && tbit v c &&
    cond (Nat.beq d 15)
      (!(two (tbit (slot 16 R a) b) (tbit (slot 16 R a) c) (tbit (slot 16 R b) c)))
      (Nat.blt c d && Nat.blt d n && tbit v d)

noncomputable def strongInvalidNow (P : Patch) (R cert : ℕ) : Bool :=
  reject P.n R (dig cert 0) (dig cert 1) (dig cert 2) (dig cert 3) (dig cert 4) (dig cert 5)

noncomputable def strongInvalid (P : Patch) (R m cert : ℕ) : Bool :=
  strongInvalidNow (P.add m) (insert P.n R m) cert

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {R cert : ℕ}

private theorem triple_two (hx : Minimum x) {i j a b c : Fin 16}
    (ij : i ≠ j) (ne : contacts x i j = false) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : Strong.Common x i j a) (hb : Strong.Common x i j b) (hc : Strong.Common x i j c)
    (hn : contacts x a b = false → contacts x a c = false → contacts x b c = false → False) :
    two (contacts x a b) (contacts x a c) (contacts x b c) = true := by
  cases e : contacts x a b <;> cases f : contacts x a c <;> cases g : contacts x b c
  · exact (hn e f g).elim
  · exact (Strong.no_single hx ij ne ab.symm ac.symm hb hc ha g (Strong.rev e) (Strong.rev f)).elim
  · exact (Strong.no_single hx ij ne ab bc.symm ha hc hb f e (Strong.rev g)).elim
  · rfl
  · exact (Strong.no_single hx ij ne ac bc ha hb hc e f g).elim
  · rfl
  · rfl
  · exact (hx.noFour (Sectors.four_contacts ha.1 g hb.1 hc.1 e f)).elim

private theorem not_four (hx : Minimum x) {i j a b c d : Fin 16}
    (ij : i ≠ j) (ne : contacts x i j = false)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : Strong.Common x i j a) (hb : Strong.Common x i j b)
    (hc : Strong.Common x i j c) (hd : Strong.Common x i j d) : False := by
  let T : Finset (Fin 16) := {a,b,c,d}
  have e : T.card = 4 := by simp [T,ab,ac,ad,bc,bd,cd]
  have sub : T ⊆ adjacent (contacts x) i ∩ adjacent (contacts x) j := by
    intro k hk
    simp only [mem_inter,adjacent,mem_filter,mem_univ,true_and]
    simp only [T,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> assumption
  have h := (card_le_card sub).trans (FourCommon.maximum hx ij ne)
  omega

private theorem reject_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R)
    (i j a b c d : ℕ) (weak : (Nat.beq d 15 && test23 P.n R i j a b c) = false) :
    reject P.n R i j a b c d = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  simp only [reject,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ij,hj⟩,ab⟩,bc⟩,hc⟩,ni⟩,aa⟩,bb⟩,cc⟩,bad⟩ := t
  have hi := ij.trans hj
  have hb := bc.trans hc
  have ha := ab.trans hb
  have neq {u v : ℕ} (uv : u < v) (hv : v < P.n) : p u ≠ p v :=
    fun e => uv.ne (h.inj _ _ (uv.trans hv) hv e)
  have both {v : ℕ} (hv : v < P.n) (hh :
      tbit (Nat.land (slot 16 R i) (slot 16 R j)) v = true) :
      Strong.Common x (p i) (p j) (p v) := by
    change tbit (slot 16 R i &&& slot 16 R j) v = true at hh
    rw [tbit_eq_testBit,Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,
      adjacency h r hi hv,adjacency h r hj hv,Bool.and_eq_true] at hh
    exact hh
  have ni' := ni
  rw [adjacency h r hi hj] at ni'
  cases hd : Nat.beq d 15
  · rw [hd,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq] at bad
    obtain ⟨⟨cd,hd'⟩,dd⟩ := bad
    exact not_four hx (neq ij hj) ni' (neq ab hb) (neq (ab.trans bc) hc)
      (neq (ab.trans (bc.trans cd)) hd') (neq bc hc) (neq (bc.trans cd) hd') (neq cd hd')
      (both ha aa) (both hb bb) (both hc cc) (both hd' dd)
  · rw [hd,cond_true,adjacency h r ha hb,adjacency h r ha hc,
      adjacency h r hb hc,Bool.not_eq_true'] at bad
    apply (show true ≠ false by decide)
    refine (triple_two hx (neq ij hj) ni' (neq ab hb) (neq (ab.trans bc) hc)
      (neq bc hc) (both ha aa) (both hb bb) (both hc cc) ?_).symm.trans bad
    intro e f g
    apply (show true ≠ false by decide)
    refine Eq.trans ?_ weak
    symm
    simp only [test23,hd,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',
      adjacency h r ha hb,adjacency h r ha hc,adjacency h r hb hc]
    exact ⟨trivial,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ij,hj⟩,ab⟩,bc⟩,hc⟩,ni⟩,aa⟩,bb⟩,cc⟩,e⟩,f⟩,g⟩⟩

theorem strongInvalidNow_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R) (cert : ℕ) :
    strongInvalidNow P R cert = false :=
  reject_false hx h r _ _ _ _ _ _ (invalidNow_false hx h r cert)

theorem strongInvalid_false (hx : Minimum x) (h : Fits x p P) (r : Matrix P R)
    (clean : Clean P.n R) (hn : P.n ≤ 14) (he : P.edges < 2 ^ pairs P.n)
    (hc : P.closed < 2 ^ P.n) {y : Fin 16} (hy : ¬Labelled p P.n y) (cert : ℕ) :
    strongInvalid P R (maskOf x p P.n y) cert = false :=
  strongInvalidNow_false hx (h.add hy he hc)
    (r.add clean (by omega) he (nbCode_lt _ _)) cert

/-- info: 'N16.Graph.Fan.strongInvalid_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strongInvalid_false
end N16.Graph.Fan
