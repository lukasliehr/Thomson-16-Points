module
public import N16.Zonal.Table

/-! # Packed simultaneous comparison of all coefficients of a chord interval -/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
@[expose] public section
namespace N16.Zonal
open Finset CAP CAP.Wsos

def score (T : Table) (H : ℕ → ℕ) (k : ℕ) : ℕ :=
  row T 0 k + ∑ d ∈ range 5, H d * row T (d+1) k

def target (H : ℕ → ℕ) (m : ℕ) : ℕ :=
  m + (∑ d ∈ range 5, H d) * 2^38

theorem col_pack {T : Table} (ht : tableOK T = true) {d : ℕ} (hd : d < 6) :
    packSum 80 384 (row T d) = T.col d :=
  packSum_slot _ _ _ (Table.width ht hd)

theorem score_pack {T : Table} (ht : tableOK T = true) (H : ℕ → ℕ) :
    packSum 80 384 (score T H) = T.col 0 + sumN (fun d => H d * T.col (d+1)) 5 := by
  unfold score
  rw [packSum_add, col_pack ht (by decide),sumN_eq]
  rw [packSum_sum 80 384 (range 5) (fun d j => H d * row T (d+1) j)]
  refine congrArg (fun z : ℕ => T.col 0 + z) ?_
  refine sum_congr rfl fun d hd => ?_
  rw [packSum_mul, col_pack ht (by have := mem_range.mp hd; omega)]

theorem score_size {T : Table} (ht : tableOK T = true) {H : ℕ → ℕ}
    (hH : ∀ d, d < 5 → H d < 2 ^ 35) {k : ℕ} (hk : k < 384) : score T H k < 2^79 := by
  have a : row T 0 k < 2^77 := Table.size ht hk (by decide)
  have b : ∑ d ∈ range 5, H d * row T (d+1) k ≤ 5 * (2^35 * 2^39) := by
    calc
      _ ≤ ∑ _ ∈ range 5, (2^35 * 2^39 : ℕ) := by
        refine sum_le_sum fun d hd => Nat.mul_le_mul (hH d (mem_range.mp hd)).le ?_
        have h : row T (d+1) k < 2^39 := Table.size ht hk (by have := mem_range.mp hd; omega)
        exact h.le
      _ = _ := by simp
  unfold score
  omega

theorem window (f : ℕ → ℕ) (m n : ℕ) (hn : m+n ≤ 384)
    (hf : ∀ j, j < 384 → f j < 2^79) :
    (packSum 80 384 f >>> (80*m)) &&& mask (80*n) =
      packSum 80 n (fun j => f (j+m)) := by
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    packSum_div 80 m 384 f (by omega) (by intro j hj; have := hf j (by omega); omega)]
  exact packSum_mod _ _ _ _ (by omega) (by intro j hj; have := hf (j+m) (by omega); omega)

theorem score_ok {T : Table} (ht : tableOK T = true) {H : ℕ → ℕ} {m l u : ℕ}
    (h : boundOK T H m l u = true) {s k : ℕ} (hs : l ≤ s) (hu : s < u) (hk : k < 12) :
    target H m ≤ score T H (12*s+k) := by
  unfold boundOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hlu,hu32⟩,hm⟩,hh⟩,ge⟩ := h
  have HH : ∀ d, d < 5 → H d < 2^35 := by
    intro d hd
    have := (allN_iff _ _).mp hh d hd
    rw [Nat.blt_eq] at this
    exact this
  have m0 : m < 2^77 := hm
  have lt : target H m < 2^79 := by
    have hs' : ∑ d ∈ range 5, H d ≤ ∑ _ ∈ range 5, (2^35 : ℕ) :=
      sum_le_sum fun d hd => (HH d (mem_range.mp hd)).le
    simp at hs'
    unfold target
    omega
  let n := 12*(u-l)
  have hn : 12*l+n ≤ 384 := by unfold n; omega
  change UniPos.geTest 80 n
    (((T.col 0 + sumN (fun d => H d * T.col (d+1)) 5) >>> (80*12*l)) &&& mask (80*12*(u-l)))
    ((m + (sumN H 5 <<< 38))*ones 80 n) = true at ge
  rw [← score_pack ht H, Nat.mul_assoc 80 12 l, Nat.mul_assoc 80 12 (u-l),
      window _ (12*l) n hn (fun _ => score_size ht HH), Nat.shiftLeft_eq,
      sumN_eq, ones_eq 80 n (by decide), ← packSum_const] at ge
  have r := UniPos.geTest_sound 80 n (fun j => score T H (j+12*l))
    (fun _ => target H m) (by decide) (fun j hj => score_size ht HH (by omega))
    (fun _ _ => lt) ge (12*s+k-12*l) (by unfold n; omega)
  rwa [Nat.sub_add_cancel (by omega : 12*l ≤ 12*s+k)] at r
end N16.Zonal
