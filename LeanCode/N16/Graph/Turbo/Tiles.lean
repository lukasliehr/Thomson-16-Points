module
public import N16.Graph.Tail.Fast

/-!
# Compute degrees and triangle increments once per projection

Both statistics are applied independently to each sixteen-bit slot,
and so commute with periodic repetition. This lets the kernel compute
them before forming the product of two projection lists.
-/

@[expose] public section

namespace N16.Graph.Turbo
open N11.Circ CAP Tail Finset

def Regular (F : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :=
  ∀ m x, F m x = packSum 16 m (fun i => f (slot 16 x i)) ∧ ∀ i, f i < 65536

theorem lanes_packed {m x b : ℕ} {f : ℕ → ℕ} (h : Lanes m x b f)
    (hx : x < 2^(16*m)) : x = packSum 16 m f := by
  refine (packSum_slot _ _ _ hx).symm.trans ?_
  exact packSum_congr _ _ fun _ hi => h.read hi

theorem bound_ones (m : ℕ) : ones 16 m < 2^(16*m) := by
  rw [ones_eq _ _ (by decide)]
  exact packSum_lt _ _ _ fun _ _ => by decide

theorem tap_pack (m x : ℕ) {i : ℕ} (hi : i < 16) :
    tap m x i = packSum 16 m (fun k => one (tbit (slot 16 x k) i)) :=
  lanes_packed (tap_lanes _ _ hi) (lt_of_le_of_lt Nat.and_le_right (bound_ones _))

theorem sumN_range (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl

theorem bits_bounded (x : ℕ) : bits x < 65536 := by
  have h := (parallel_bits 1 (clean x)).le (by decide : 0 < 1)
  rw [slot_zero_of_lt 16 _ ((clean_small _).trans (by decide))] at h
  have he : bits (clean x) = bits x := by
    refine sum_congr rfl fun i hi => ?_
    rw [tbit_eq_testBit,clean_bit,decide_eq_true (mem_range.mp hi),Bool.true_and]
  omega

theorem bits_regular : Regular parallelBits bits := by
  intro m x
  refine ⟨?_,bits_bounded⟩
  rw [parallelBits,sumN_range]
  simp only [bits]
  rw [packSum_sum]
  exact sum_congr rfl fun i hi => tap_pack _ _ (by have := mem_range.mp hi;omega)

theorem both_bounded (P : Patch) (x : ℕ) : both P x < 65536 := by
  have h := (parallel_edges P 1 (clean x)).le (by decide : 0 < 1)
  rw [slot_zero_of_lt 16 _ ((clean_small _).trans (by decide))] at h
  have he : both P (clean x) = both P x := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp hj
    have hu := (mem_range.mp hi).trans hl
    rw [tbit_eq_testBit (clean x),tbit_eq_testBit (clean x),clean_bit,clean_bit,decide_eq_true hl,
      decide_eq_true hu,Bool.true_and,Bool.true_and]
  omega

theorem inner_regular (P : Patch) (m x i j : ℕ) (hi : i < j) (hj : j < 14) :
    innerTerms P m x j i = packSum 16 m (fun k =>
      if adjG P.edges i j then one (tbit (slot 16 x k) i && tbit (slot 16 x k) j) else 0) := by
  unfold innerTerms
  cases h : adjG P.edges i j
  · simp [packSum]
  · simp only [cond_true,if_true]
    exact lanes_packed
      (and_lanes (tap_lanes m x (show i < 16 by omega)) (tap_lanes m x (show j < 16 by omega)))
      (lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_right (bound_ones _)))

theorem edges_regular (P : Patch) : Regular (parallelEdges P) (both P) := by
  intro m x
  refine ⟨?_,both_bounded P⟩
  rw [parallelEdges,sumN_range]
  unfold both
  rw [packSum_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sumN_range,packSum_sum]
  exact sum_congr rfl fun i hi => inner_regular _ _ _ _ _ (mem_range.mp hi) (mem_range.mp hj)

theorem tile_bounded (w n x : ℕ) (hw : 0 < w) : tile w n x < 2^(w*n) := by
  change (x &&& mask w) * ones w n < _
  rw [ones_eq _ _ hw,←packSum_const,mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact packSum_lt _ _ _ fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)

theorem tile_regular {F : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (h : Regular F f) {w n v : ℕ}
    (hw : 0 < w) (hv : w ≤ v) (x : ℕ) :
    F (w*n) (tile (16*w) n x) = tile (16*w) n (F v x) := by
  have bound : tile (16*w) n (F v x) < 2^(16*(w*n)) := by
    rw [←mul_assoc]
    exact tile_bounded _ _ _ (by omega)
  rw [(h _ _).1]
  refine Eq.trans ?_ (packSum_slot 16 (w*n) _ bound)
  apply packSum_congr
  intro i hi
  have ha : i%w < w := Nat.mod_lt _ hw
  have hb : i/w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
  rw [← Nat.div_add_mod i w,read_tile hw hb ha,read_tile hw hb ha,(h v x).1]
  exact (slot_packSum 16 v _ (fun _ _ => (h 0 x).2 _) _ (ha.trans_le hv)).symm

theorem left_regular {F : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (h : Regular F f) (n x : ℕ) :
    F (size n) (left n x) = left n (F (n+1) x) := by
  cases n with
  | zero => rw [(h _ _).1]; simp [size,left,tile,mask_eq]
  | succ n => exact tile_regular h (Nat.succ_pos n) (Nat.le_succ _) x

theorem right_regular {F : ℕ → ℕ → ℕ} {f : ℕ → ℕ} (h : Regular F f) (n x : ℕ) :
    F (size n) (right n x) = right n (F (n+1) x) := by
  rw [show size n = (n+1)*n from Nat.mul_comm _ _]
  exact tile_regular h (Nat.succ_pos n) le_rfl x

end N16.Graph.Turbo
