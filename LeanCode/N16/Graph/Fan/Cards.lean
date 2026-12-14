module
public import N16.Graph.Fan.New
public import N16.Graph.Tail.Check
/-! # Reusing a terminal obstruction on a partial board

Both the observed values and the mask of known entries pass through
exactly the same switches. In particular a required nonedge to a vertex
outside the patch has to be justified by closure.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Finset Tail
open N16.Separation.Net (slot_and slot_or)
set_option maxHeartbeats 1500000

def knownMask (P : Patch) :=
  Nat.lor (Nat.mul (mask P.n) (ones 16 P.n))
    (Nat.land (Nat.mul (deposit P.closed) 65535) (mask 240))

theorem known_at {P : Patch} (hn : P.n ≤ 14) (hc : P.closed < 2^P.n) {i j : Fin 16}
    (h : bit (knownMask P) i j = true) :
    i.val < P.n ∧ (j.val < P.n ∨ tbit P.closed i = true) := by
  let a := mask P.n * ones 16 P.n
  let b := deposit P.closed * 65535
  have sm : mask P.n < 2^16 := by
    rw [mask_eq]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  change tbit (slot 16 (a ||| (b &&& mask 240)) i) j = true at h
  rw [slot_or,tbit_eq_testBit,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ha|hb
  · have eq : a = packSum 16 P.n (fun _ => mask P.n) := by
      unfold a
      rw [ones_eq _ _ (by decide),←packSum_const]
    have hi : i.val < P.n := by
      by_contra! hgi
      rw [test_slot _ _ j.isLt,Nat.testBit_lt_two_pow] at ha
      · contradiction
      rw [eq]
      exact (packSum_lt 16 P.n _ (fun _ _ => sm)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [eq,slot_packSum _ _ _ (fun _ _ => sm) _ hi,mask_eq,
      Nat.testBit_two_pow_sub_one,decide_eq_true_iff] at ha
    exact ⟨hi,Or.inl ha⟩
  · rw [test_slot _ _ j.isLt,Nat.testBit_and,mask_eq,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_iff] at hb
    have hi : i.val < 15 := by omega
    have hs : P.closed < 2^15 := hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have ht : tbit P.closed i = true := by
      cases h' : tbit P.closed i
      · have hd : slot 16 (deposit P.closed) i = 0 := by rw [deposited _ _ hs hi,h'];rfl
        have eq : slot 16 b i = 0 := by
          have unit (k : ℕ) (hk : k < i.val+1) : 65535*slot 16 (deposit P.closed) k + 0*slot 16 0 k + 0 < 2^16 := by
            rw [deposited _ _ hs (by omega)]
            cases tbit P.closed k <;> norm_num
          have q := Separation.Net.slot_linear _ _ _ _ _ _ _ (by decide : 0<16) unit (by omega : i.val < i.val+1)
          simpa [b,mul_comm,hd] using q
        have he := hb.1
        rw [←test_slot _ _ j.isLt,eq,Nat.zero_testBit] at he
        contradiction
      · rfl
    refine ⟨?_,Or.inr ht⟩
    by_contra! hgi
    rw [tbit_eq_testBit,Nat.testBit_lt_two_pow
      (hc.trans_le (Nat.pow_le_pow_right (by decide) hgi))] at ht
    contradiction

def RelatedBoards (A : Adj) (R V : ℕ) :=
  ∃ σ : Equiv.Perm (Fin 16), ∀ i j, bit V i j = true → bit R i j = A (σ i) (σ j)

theorem partial_board {x : Family} {P : Patch} {p : ℕ → Fin 16} {R : ℕ}
    (h : Fits x p P) (hR : Matrix P R) (pd : padded P R) (hn : P.n ≤ 14)
    (hc : P.closed < 2^P.n) : RelatedBoards (contacts x) R (knownMask P) := by
  obtain ⟨σ,hs⟩ := split_perm (by omega : P.n≤16) h.inj
  refine ⟨σ,fun i j he => ?_⟩
  obtain ⟨hi,hj⟩ := known_at hn hc he
  rw [hs i hi]
  by_cases lt : j.val < P.n
  · rw [hs j lt]
    exact adjacency h hR hi lt
  · have ht := hj.resolve_left lt
    have miss : contacts x (p i) (σ j) = false := by
      rw [Bool.eq_false_iff]
      intro e
      obtain ⟨n,hn',en⟩ := h.closed _ hi ht _ (contacts_iff.mp e).2
      let k : Fin 16 := ⟨n,by omega⟩
      have hk := σ.injective ((hs k hn').trans en)
      exact lt (hk ▸ (show k.val < P.n from hn'))
    rw [miss,bit,tbit_eq_testBit,Nat.testBit_lt_two_pow
      ((pd i hi).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp lt)))]

theorem RelatedBoards.layer {A : Adj} {R V d r : ℕ} (h : RelatedBoards A R V)
    (ok : good d r = true) (hd : 0<d) :
    RelatedBoards A (Tail.layer R d r) (Tail.layer V d r) := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨(switchPerm ok).trans σ,fun i j hv => ?_⟩
  rw [Tail.layer,hold_eq,switch_sound _ ok hd] at hv ⊢
  exact hσ _ _ hv

theorem RelatedBoards.transport {A : Adj} {R V : ℕ} (h : RelatedBoards A R V) (w : ℕ) :
    RelatedBoards A (network R w) (network V w) := by
  unfold network
  exact ((((((h.layer (good1 w 0) (by decide)).layer (good2 w 1) (by decide)).layer
    (good4 w 2) (by decide)).layer (good8 w 3) (by decide)).layer
    (good4 w 4) (by decide)).layer (good2 w 5) (by decide)).layer (good1 w 6) (by decide)


theorem partial_safe {A : Adj} {R V c : ℕ} (h : RelatedBoards A R V)
    (safe : Safe A [] c) (bounds : subset (care c) V = true) (check : accepts c R = true) :
    False := by
  obtain ⟨σ,hs⟩ := h
  let row : ℕ → ℕ := fun i =>
    if hi : i < 16 then nbCode (fun j => ∃ j' : Fin 16, j'.val=j ∧ A (σ ⟨i,hi⟩) (σ j') = true) 16 else 0
  let Y := packSum 16 16 row
  have sm (i) (hi : i < 16) : row i < 2^16 := by
    unfold row
    rw [dif_pos hi]
    exact nbCode_lt _ _
  have py : Y < 2^256 := packSum_lt _ _ _ sm
  have real (i j : Fin 16) : bit Y i j = A (σ i) (σ j) := by
    unfold bit Y
    rw [slot_packSum _ _ _ sm _ i.isLt]
    unfold row
    rw [dif_pos i.isLt]
    apply Bool.eq_iff_iff.mpr
    rw [nbCode_bit _ _ _ j.isLt]
    exact ⟨fun ⟨k,he,e⟩ => (show k=j from Fin.ext he) ▸ e,fun e => ⟨j,rfl,e⟩⟩
  have he : Y &&& care c = must c := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 256
    · let i : Fin 16 := ⟨k/16,by omega⟩
      let j : Fin 16 := ⟨k%16,by omega⟩
      have ke : 16*i.val+j.val = k := Nat.div_add_mod k 16
      have aux (r : ℕ) : r.testBit k = bit r i j := by
        rw [bit,tbit_eq_testBit,test_slot _ _ j.isLt,ke]
      rw [Nat.testBit_and,←Nat.eq_of_beq_eq_true check]
      change _ = (R &&& care c).testBit k
      rw [Nat.testBit_and,aux Y,aux R,aux (care c)]
      cases e : bit (care c) i j
      · simp
      · have he : tbit (care c) k = true := by rw [tbit_eq_testBit,aux];exact e
        have hv : bit V i j = true := by rw [←aux,←tbit_eq_testBit]; exact subset_bit bounds he
        rw [real,hs _ _ hv]
    · have a := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hk)
      have m : must c < 2^256 := by
        unfold must
        rw [mask_eq]
        exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      rw [Nat.testBit_and,Nat.testBit_lt_two_pow (py.trans_le a),Nat.testBit_lt_two_pow (m.trans_le a),
        Bool.false_and]
  have ok : accepts c Y = true := Nat.beq_eq.mpr he
  obtain ⟨_,_,no,_⟩ := safe Y σ real ok
  exact List.not_mem_nil no

def rejects (lib : Library) (P : Patch) (R t : ℕ) : Bool :=
  let c := lib (index t)
  accepts c (network R t) && subset (care c) (network (knownMask P) t)

theorem rejects_sound {X : Family} {P : Patch} {p : ℕ → Fin 16} {R t : ℕ}
    {lib : Library} (valid : Tail.Valid (contacts X) [] lib)
    (h : Fits X p P) (hR : Matrix P R) (pd : padded P R) (hn : P.n ≤ 14)
    (hc : P.closed < 2^P.n) (hit : rejects lib P R t = true) : False := by
  rw [rejects,Bool.and_eq_true] at hit
  exact partial_safe ((partial_board h hR pd hn hc).transport t) (valid _) hit.2 hit.1

end N16.Graph.Fan
