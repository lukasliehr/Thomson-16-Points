module
public import Certificates.Inner.Sharp

/-!
# An interior test for the candidate cell

Use exact rational comparisons for the competitor, the 120 penalty centres
and the inclusion in the whole graph cell. Every centre has clearance at
least 1/10. Small variations of the aligned minimum therefore stay feasible.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 200000
@[expose] public section
namespace N16.Candidate
open Cover N11.Circ LData

def fitsR (l u p n d m : Nat) : Bool :=
  Nat.blt 0 d &&
  Nat.ble (Nat.add (Nat.mul l d) (Nat.mul 10000 n))
    (Nat.add (Nat.mul (Nat.sub 10000 m) d) (Nat.mul 10000 p)) &&
  Nat.ble (Nat.add (Nat.mul (Nat.add 10000 m) d) (Nat.mul 10000 p))
    (Nat.add (Nat.mul u d) (Nat.mul 10000 n))

noncomputable def competitorAt (l u : Nat) (p q : Pt) : Bool :=
  fitsR l u (Nat.add (Nat.mul p.d q.d) (wNeg p q)) (wPos p q) (Nat.mul p.d q.d) 0

noncomputable def compareAt (i j : Nat) : Bool :=
  let l := low near i j
  let u := high near i j
  Nat.ble (low candidateWhole i j) l && Nat.ble u (high candidateWhole i j) &&
  Nat.ble u 17600 && fitsR l u (tauP taus i j) (tauN taus i j) (2^40) 1000 &&
  competitorAt l u (nthPt Upper.pts i) (nthPt Upper.pts j)

theorem checked : every (fun j => every (fun i => compareAt i j) j) 16 = true := by
  decide +kernel

theorem at_pair (i j : Fin 16) (ij : i < j) : compareAt i j = true :=
  (every_iff _ _).mp ((every_iff _ _).mp checked _ j.isLt) _ ij

theorem fitsR_sound {l u p n d m : ℕ} (hm : m ≤ 10000)
    (h : fitsR l u p n d m = true) :
    decode l + (m : ℝ) / 10000 ≤ ((p : ℝ)-n)/d ∧
    ((p : ℝ)-n)/d ≤ decode u - (m : ℝ) / 10000 := by
  simp only [fitsR,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.1.1
  have a : (l:ℝ)*d + 10000*n ≤ ((10000-m : ℕ):ℝ)*d + 10000*p := by
    exact_mod_cast (show l*d + 10000*n ≤ (10000-m)*d + 10000*p from h.1.2)
  have b : ((10000:ℝ)+m)*d + 10000*p ≤ u*d + 10000*(n:ℝ) := by
    exact_mod_cast (show (10000+m)*d + 10000*p ≤ u*d + 10000*n from h.2)
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at a
  unfold decode
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith

theorem competitorAt_sound {l u : ℕ} {p q : Pt} (h : competitorAt l u p q = true) :
    decode l ≤ inner ℝ p.vec q.vec ∧ inner ℝ p.vec q.vec ≤ decode u := by
  have hpq := h
  simp only [competitorAt, fitsR, Bool.and_eq_true, Nat.blt_eq] at hpq
  have hd : 0 < p.d * q.d := hpq.1.1
  have hp : 0 < p.d := Nat.pos_of_mul_pos_right hd
  have hq : 0 < q.d := Nat.pos_of_mul_pos_left hd
  have e := one_sub_inner hp hq
  have a := fitsR_sound (by decide : 0 ≤ 10000) h
  change decode l + ((0:ℕ):ℝ) / 10000 ≤ (((p.d*q.d + wNeg p q : ℕ):ℝ) - wPos p q) / ((p.d * q.d : ℕ):ℝ) ∧
    (((p.d*q.d + wNeg p q : ℕ):ℝ) - wPos p q) / ((p.d * q.d : ℕ):ℝ) ≤ decode u - ((0:ℕ):ℝ) / 10000 at a
  have hpos : (0:ℝ) < p.d * (q.d:ℝ) := by exact_mod_cast hd
  push_cast at a
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos] at a
  rw [eq_div_iff hpos.ne'] at e
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    linarith
  · apply le_of_mul_le_mul_right _ hpos
    linarith

theorem incumbent : InBox near Upper.competitor := by
  intro i j ij
  have h := at_pair i j ij
  simp only [compareAt, Bool.and_eq_true] at h
  exact competitorAt_sound h.2

theorem inside {X : Family} (hx : InBox near X) : InBox candidateWhole X := by
  intro i j ij
  have h := at_pair i j ij
  simp only [compareAt, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨(decode_mono h.1.1.1.1).trans (hx _ _ ij).1,(hx _ _ ij).2.trans (decode_mono h.1.1.1.2)⟩

theorem below_one (i j : Fin 16) (ij : i < j) : decode (high near i j) < 1 := by
  have h := at_pair i j ij
  simp only [compareAt, Bool.and_eq_true, Nat.ble_eq] at h
  exact lt_of_le_of_lt (decode_mono h.1.1.2) (by norm_num [decode])

theorem clearance (i j : Fin 16) (ij : i < j) :
    decode (low near i j) + 1/10 ≤ τ i j ∧ τ i j ≤ decode (high near i j) - 1/10 := by
  have h := at_pair i j ij
  simp only [compareAt, Bool.and_eq_true] at h
  have e := fitsR_sound (by decide : 1000 ≤ 10000) h.1.2
  rw [Nat.cast_pow, Nat.cast_ofNat,Nat.cast_ofNat] at e
  unfold τ tauV
  constructor <;> linarith

end N16.Candidate
