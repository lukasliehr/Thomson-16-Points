module
public import N16.Graph.Tail.Board

/-!
# Masked boards for excluded patches and complete catalogue entries
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Cover N16.Separation.Net

def must (c : ℕ) := Nat.land c (mask 256)
def care (c : ℕ) := Nat.shiftRight c 256
def accepts (c x : ℕ) := Nat.beq (Nat.land x (care c)) (must c)

def Safe (A : Adj) (catalogue : List ℕ) (c : ℕ) : Prop :=
  ∀ (x : ℕ) (p : Equiv.Perm (Fin 16)),
    (∀ i j, bit x i j = A (p i) (p j)) → accepts c x = true → InCatalogue A catalogue

abbrev Library := ℕ → ℕ
def Valid (A : Adj) (catalogue : List ℕ) (lib : Library) : Prop :=
  ∀ k, Safe A catalogue (lib k)

theorem never (A : Adj) (catalogue : List ℕ) : Safe A catalogue 1 := by
  intro x p h hc
  change Nat.beq (x &&& 0) 1 = true at hc
  rw [Nat.and_zero] at hc
  exact False.elim (Bool.false_ne_true hc)

theorem required_bit {c x : ℕ} (h : accepts c x = true) {i j : Fin 16}
    (hi : bit (care c) i j = true) : bit x i j = bit (must c) i j := by
  have he : x &&& care c = must c := Nat.eq_of_beq_eq_true h
  rw [← he]
  simp only [bit,slot_and,tbit_eq_testBit,Nat.testBit_and] at hi ⊢
  rw [hi,Bool.and_true]

noncomputable def certified (P : Patch) (c : ℕ) :=
  Nat.ble P.n 16 &&
  every (fun i => every (fun j => Nat.beq i j ||
    (tbit (slot 16 (care c) i) j && sameB (tbit (slot 16 (must c) i) j) (adjG P.edges i j))) P.n &&
    (!tbit P.closed i || every (fun j => Nat.blt j P.n ||
      (tbit (slot 16 (care c) i) j && !tbit (slot 16 (must c) i) j)) 16)) P.n

theorem excluded_safe {A : Adj} {P : Patch} {c : ℕ} (catalogue : List ℕ)
    (hc : certified P c = true) (bad : ∀ v, ¬ Matches A v P) :
    Safe A catalogue c := by
  intro x p hx he
  rw [certified,Bool.and_eq_true,Nat.ble_eq] at hc
  let q : Fin P.n → Fin 16 := fun i => ⟨i.val,i.isLt.trans_le hc.1⟩
  have inj : Function.Injective q := fun _ _ h => Fin.ext (congrArg (fun u : Fin 16 => u.val) h)
  exfalso
  apply bad (p 0)
  refine ⟨p ∘ q,p.injective.comp inj,fun _ e => congrArg p (Fin.ext e),?_,?_⟩
  · intro i j hn
    have row := (every_iff _ _).mp hc.2 i i.isLt
    rw [Bool.and_eq_true] at row
    have h := (every_iff _ _).mp row.1 j j.isLt
    rw [Bool.or_eq_true] at h
    have hh := h.resolve_left fun z => hn (Fin.ext (Nat.eq_of_beq_eq_true z))
    rw [Bool.and_eq_true] at hh
    have req := required_bit he (i := q i) (j := q j) hh.1
    rw [hx] at req
    change adjG P.edges i j = A (p (q i)) (p (q j))
    rw [req]
    exact (sameB_iff.mp hh.2).symm
  · intro i hi w hw
    let j := p.symm w
    have hwp : p j = w := p.apply_symm_apply _
    by_cases hj : j.val < P.n
    · exact ⟨⟨j,hj⟩,hwp⟩
    have row := (every_iff _ _).mp hc.2 i i.isLt
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',hi,Bool.true_eq_false,false_or] at row
    have h := (every_iff _ _).mp row.2 j j.isLt
    simp only [Bool.or_eq_true,Nat.blt_eq,hj,false_or,Bool.and_eq_true,Bool.not_eq_true'] at h
    have req := required_bit he (i := q i) (j := j) h.1
    rw [hx,hwp] at req
    exact (Bool.false_ne_true (h.2.symm.trans (req.symm.trans hw))).elim

noncomputable def known (key c : ℕ) : Bool :=
  Nat.beq (care c) (mask 256) && every (fun i =>
    Nat.beq (slot 16 (must c) i) (slot 16 key (Nat.sub 15 i))) 16

theorem known_safe {A : Adj} {key c : ℕ} {catalogue : List ℕ} (hk : key ∈ catalogue)
    (hc : known key c = true) : Safe A catalogue c := by
  intro x p hx he
  rw [known,Bool.and_eq_true] at hc
  refine ⟨p,key,hk,?_⟩
  intro i j _
  have full : bit (care c) i j = true := by
    rw [bit,tbit_eq_testBit,test_slot _ _ j.isLt,Nat.eq_of_beq_eq_true hc.1,
      mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : 16*i.val+j.val < 256)]
  rw [← hx,required_bit he full,bit,
    Nat.eq_of_beq_eq_true ((every_iff _ _).mp hc.2 i i.isLt)]
  rw [tbit_eq_testBit,test_slot _ _ j.isLt]
  change tbit key (16*(15-i.val)+j.val) = _
  rw [tbit_eq_testBit]
  rfl

theorem checked_card {A : Adj} {lib : Library} {catalogue : List ℕ} (valid : Valid A catalogue lib)
    {w z i : ℕ} {p : Equiv.Perm (Fin 16)} (h : ∀ i j, bit z i j = A (p i) (p j))
    (ok : accepts (lib i) (network z w) = true) : InCatalogue A catalogue := by
  obtain ⟨σ,hs⟩ := network_sound z w
  exact valid _ _ (σ.trans p) (fun u v => (hs u v).trans (h _ _)) ok

#print axioms excluded_safe
#print axioms known_safe
end N16.Graph.Tail
