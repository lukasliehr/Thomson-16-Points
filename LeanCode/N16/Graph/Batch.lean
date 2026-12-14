module

public import N16.Graph.Masked

/-!
# Compact verification of labeled extension tables

The focus has label one. The center at label zero is already closed.
Old open labels are a prefix after zero. Each row points each legal
attachment to one of a small number of certified subcubes.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover CAP

structure Bank where
  size : ℕ
  code : ℕ

def unpack (e : ℕ) : Patch :=
  ⟨Nat.land e 31, Nat.shiftRight e 21, Nat.land (Nat.shiftRight e 5) 65535⟩

def Bank.atIndex (b : Bank) (i : ℕ) : Patch := unpack (slot 80 b.code i)

def Bank.patches (b : Bank) : List Patch := (List.range b.size).map b.atIndex

def selectBank (bad next : Bank) (e : ℕ) : Bank := cond (excluded e) bad next

def selectPat (bad next : Bank) (e : ℕ) : Patch :=
  (selectBank bad next e).atIndex (number e)

noncomputable def inRange (bad next : Bank) (e : ℕ) : Bool :=
  Nat.blt (number e) (selectBank bad next e).size &&
    (excluded e || Nat.beq (dig (direct e) 0) 0)

noncomputable def closeOk (bad next : Bank) (P : Patch) (e : ℕ) : Bool :=
  inRange bad next e && embeds (selectPat bad next e) (P.close 1) (direct e) (reverseMap e)

def readMask (h : ℕ) := Nat.land h 65535
def readSet (h : ℕ) := Nat.land (Nat.shiftRight h 16) 65535
def readMap (h : ℕ) := Nat.shiftRight h 32

noncomputable def cubeOk (bad next : Bank) (P : Patch) (h : ℕ) : Bool :=
  let e := readMap h
  let Q := selectPat bad next e
  inRange bad next e &&
    every (fun a => marked (readMask h) P.n (dig (direct e) a)) Q.n &&
    embeds Q (P.add (readSet h)) (direct e) (reverseMap e)

structure BatchRow where
  width : ℕ
  closer : ℕ
  count : ℕ
  tokens : ℕ
  select : ℕ

def highMask (n width : ℕ) : ℕ := Nat.sub (mask n) (mask width)

def prefixOk (P : Patch) (w : ℕ) : Bool :=
  Nat.blt 1 w && Nat.ble w P.n && tbit P.closed 0 &&
    Nat.beq (Nat.land P.closed (highMask P.n w)) (highMask P.n w)

def token (R : BatchRow) (k : ℕ) := slot 176 R.tokens k

def blockOk (R : BatchRow) (j : ℕ) :=
  let k := slot 8 R.select j
  let h := token R k
  Nat.blt k R.count &&
    compatible (readMask h) (Nat.add (Nat.mul 4 j) 2) (readSet h)

noncomputable def batchOk (bad next : Bank) (P : Patch) (R : BatchRow) : Bool :=
  prefixOk P R.width &&
  Nat.blt P.edges (Nat.shiftLeft 1 (pairs P.n)) && Nat.blt P.closed (Nat.shiftLeft 1 P.n) &&
  closeOk bad next P R.closer &&
  every (fun k => cubeOk bad next P (token R k)) R.count &&
  every (blockOk R) (Nat.shiftLeft 1 (Nat.sub R.width 2))

variable {X : Family} {v : Fin 16} {bad next : Bank} {P : Patch} {p : ℕ → Fin 16}

private theorem selected {e : ℕ} (h : inRange bad next e = true)
    (avoid : Avoids X bad.patches) (hv : p 0 = v)
    (hp : Fits X (fun i => p (dig (direct e) i)) (selectPat bad next e)) :
    Reaches X v next.patches := by
  unfold inRange at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  have hm : selectPat bad next e ∈ (selectBank bad next e).patches :=
    List.mem_map.mpr ⟨number e,List.mem_range.mpr h.1,rfl⟩
  have hi := h.2
  unfold selectBank at hm
  cases he : excluded e with
  | true =>
    rw [he, cond_true] at hm
    exact (avoid _ hm ⟨_,hp⟩).elim
  | false =>
    rw [he, cond_false] at hm
    rw [he, Bool.false_or] at hi
    exact ⟨_,hm,_,(congrArg p (Nat.eq_of_beq_eq_true hi)).trans hv,hp⟩

private theorem prefix_bound {w s : ℕ}
    (h : prefixOk P w = true) (hs : admissible P 1 s = true) :
    ∃ j < Nat.shiftLeft 1 (Nat.sub w 2), s = 4*j+2 := by
  unfold prefixOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1,hw⟩,h0⟩,hh⟩ := h
  obtain ⟨hlt,ho,hc⟩ := admissible_bits hs
  have hhi : P.closed &&& highMask P.n w = highMask P.n w := Nat.eq_of_beq_eq_true hh
  have hz : s &&& highMask P.n w = 0 := by
    calc
      _ = s &&& (P.closed &&& highMask P.n w) := by rw [hhi]
      _ = 0 := by rw [← Nat.and_assoc, hc, Nat.zero_and]
  have hm : highMask P.n w = 2^P.n - 2^w := by
    change mask P.n - mask w = _
    rw [mask_eq, mask_eq]
    have := Nat.two_pow_pos w
    omega
  change s < 1 <<< P.n at hlt
  rw [Nat.one_shiftLeft] at hlt
  rw [hm] at hz
  have hl := lt_of_and_hi_eq_zero P.n w s hw hlt hz
  have he : s.testBit 0 = false := by
    have d := congrArg (fun z : ℕ => z.testBit 0) hc
    rw [tbit_eq_testBit] at h0
    simpa only [Nat.testBit_and, h0, Bool.and_true, Nat.zero_testBit] using d
  rw [tbit_eq_testBit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at ho
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at he
  norm_num at he ho
  refine ⟨s / 4, ?_, by omega⟩
  change s / 4 < 1 <<< (w - 2)
  rw [Nat.one_shiftLeft]
  have hw' : 2^w = 2^(w-2) * 4 := by
    calc
      _ = 2^(w-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ w)]
      _ = _ := by rw [pow_add]; norm_num
  rw [hw'] at hl
  omega

theorem batch_sound {R : BatchRow} (h : batchOk bad next P R = true)
    (avoid : Avoids X bad.patches) (hv : p 0 = v) (hp : Fits X p P) :
    Reaches X v next.patches := by
  unfold batchOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hprefix, he⟩, hc⟩, hclose⟩, hg⟩, hd⟩ := h
  change P.edges < 1 <<< pairs P.n at he
  change P.closed < 1 <<< P.n at hc
  rw [Nat.one_shiftLeft] at he hc
  have hw : 1 < P.n := by
    unfold prefixOk at hprefix
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hprefix
    exact hprefix.1.1.1.trans_le hprefix.1.1.2
  by_cases hh : FullAt X p P.n 1
  · unfold closeOk at hclose
    rw [Bool.and_eq_true] at hclose
    exact selected hclose.1 avoid hv (embeds_sound hclose.2 (hp.close hh))
  · unfold FullAt at hh
    push Not at hh
    obtain ⟨y,hy,hn⟩ := hh
    obtain ⟨j,hj,hj'⟩ := prefix_bound hprefix (hp.admissible hw hn hy)
    have hblock := (every_iff _ _).mp hd j hj
    unfold blockOk at hblock
    dsimp only at hblock
    rw [Bool.and_eq_true,Nat.blt_eq] at hblock
    have hs := hblock.2
    change compatible _ (4*j+2) _ = true at hs
    rw [← hj'] at hs
    have hcube := (every_iff _ _).mp hg _ hblock.1
    unfold cubeOk at hcube
    dsimp only at hcube
    rw [Bool.and_eq_true,Bool.and_eq_true] at hcube
    have hzero : pushLabel p P.n y 0 = v := by
      rw [pushLabel, if_pos (Nat.zero_lt_of_lt hw), hv]
    exact selected hcube.1.1 avoid hzero
      (masked_embedding he hc hs ((every_iff _ _).mp hcube.1.2) hcube.2 (hp.add hn he hc))

/-- A row of size at least cut is saved in the exposed frontier. -/
noncomputable def batchRows (cut : ℕ) (bad src next : Bank) :
    List BatchRow → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true)
    (fun row _ ih k =>
      (Nat.ble cut (src.atIndex k).n || batchOk bad next (src.atIndex k) row) && ih k.succ)

def Slice (cut : ℕ) (bad src next : Bank) (a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → cut ≤ (src.atIndex k).n ∨ ∃ R, batchOk bad next (src.atIndex k) R = true

theorem batchRows_sound {cut a : ℕ} {src : Bank} {rows : List BatchRow}
    (h : batchRows cut bad src next rows a = true) :
    Slice cut bad src next a (a + rows.length) := by
  induction rows generalizing a with
  | nil => intro k _ h; simp at h; omega
  | cons row rest ih =>
    change ((Nat.ble cut (src.atIndex a).n || batchOk bad next (src.atIndex a) row) &&
      batchRows cut bad src next rest a.succ) = true at h
    rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    intro k ha hb
    rcases eq_or_lt_of_le ha with e | e
    · subst k
      exact h.1.imp_right fun h' => ⟨_,h'⟩
    · rw [List.length_cons] at hb
      exact ih h.2 k e (by omega)

theorem Slice.join {cut a b c : ℕ} {src : Bank} (h : Slice cut bad src next a b)
    (g : Slice cut bad src next b c) : Slice cut bad src next a c := by
  intro k ha hk
  rcases lt_or_ge k b with hl | hl
  · exact h k ha hl
  · exact g k hl hk

def Frontier (cut : ℕ) (X : Family) (v : Fin 16) (layers : List Bank) : Prop :=
  ∃ stage ∈ layers, ∃ P ∈ stage.patches, cut ≤ P.n ∧ ∃ p, p 0 = v ∧ Fits X p P

def Transfer (cut : ℕ) (bad src : Bank) (layers : List Bank) : Prop :=
  ∀ {X : Family} {v : Fin 16}, Avoids X bad.patches → Reaches X v src.patches →
    Frontier cut X v layers

theorem transfer_cons {cut : ℕ} {src : Bank} {layers : List Bank}
    (step : Slice cut bad src next 0 src.size) (tail : Transfer cut bad next layers) :
    Transfer cut bad src (src :: layers) := by
  intro X v avoid reach
  obtain ⟨P,hm,p,hv,hp⟩ := reach
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  rcases step k (Nat.zero_le k) (List.mem_range.mp hk) with early | ⟨R,valid⟩
  · exact ⟨src,List.mem_cons_self,_,List.mem_map.mpr ⟨k,hk,rfl⟩,early,p,hv,hp⟩
  · obtain ⟨b,hb,hb'⟩ := tail avoid (batch_sound valid avoid hv hp)
    exact ⟨b, List.mem_cons_of_mem _ hb,hb'⟩

theorem transfer_empty (cut : ℕ) (bad : Bank) : Transfer cut bad ⟨0,0⟩ [] := by
  intro X v _ h
  simp [Reaches, Bank.patches] at h

end N16.Graph
