module
public import N16.Separation.Net.Elevate
public import N16.Separation.Net.Tensor

/-! # A comparison of finite weighted sums by their packed values -/
@[expose] public section
namespace N16.Separation.Net.Elevate
open CAP Finset

def encode {α : Type} (w : ℕ) (s : Finset α) (a i : α → ℕ) :=
  ∑ p ∈ s, a p * 2^(w * i p)

noncomputable def value {α : Type} (s : Finset α) (a i : α → ℕ) (v : ℕ → ℝ) :=
  ∑ p ∈ s, (a p : ℝ) * v (i p)

def bySlot {α : Type} (s : Finset α) (a i : α → ℕ) (j : ℕ) :=
  ∑ p ∈ s with i p = j, a p

private theorem code_eq {α : Type} {s : Finset α} {i : α → ℕ} {m : ℕ}
    (hi : ∀ p ∈ s, i p < m) (a : α → ℕ) (w : ℕ) :
    encode w s a i = packSum w m (bySlot s a i) := by
  unfold encode packSum bySlot
  rw [← sum_fiberwise_of_maps_to (g := i) (t := range m) (fun p hp => mem_range.mpr (hi p hp))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

private theorem value_eq {α : Type} {s : Finset α} {i : α → ℕ} {m : ℕ}
    (hi : ∀ p ∈ s, i p < m) (a : α → ℕ) (v : ℕ → ℝ) :
    value s a i v = ∑ j ∈ range m, (bySlot s a i j : ℝ) * v j := by
  unfold value bySlot
  rw [← sum_fiberwise_of_maps_to (g := i) (t := range m) (fun p hp => mem_range.mpr (hi p hp))]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

private theorem fiber_bound {α : Type} {s : Finset α} {a : α → ℕ} {w : ℕ}
    (h : ∑ p ∈ s, a p < w) (i : α → ℕ) (j : ℕ) : bySlot s a i j < w :=
  lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) h

theorem compare {α β : Type} (s : Finset α) (a i : α → ℕ)
    (t : Finset β) (b j : β → ℕ) (w m : ℕ) (hw : 1 ≤ w)
    (hi : ∀ p ∈ s, i p < m) (hj : ∀ p ∈ t, j p < m)
    (ha : ∑ p ∈ s, a p < 2^(w-1)) (hb : ∑ p ∈ t, b p < 2^(w-1))
    (hδ : encode w s a i - encode w t b j < 2^(w*m))
    (hc : CAP.UniPos.geTest w m (encode w s a i) (encode w t b j) = true)
    (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) :
    value t b j v ≤ value s a i v := by
  let δ := encode w s a i - encode w t b j
  unfold CAP.UniPos.geTest at hc
  rw [Bool.and_eq_true] at hc
  have he : δ + encode w t b j = encode w s a i := Nat.eq_of_beq_eq_true hc.1
  have hm : δ &&& ((1 <<< w - 1 <<< (w-1)) * CAP.ones w m) = 0 :=
    Nat.eq_of_beq_eq_true hc.2
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, CAP.ones_eq w m hw, ← packSum_slot w m δ hδ] at hm
  have hd := CAP.slots_lt_of_and_hi w (w-1) m _ (Nat.sub_le _ _)
    (fun p _ => CAP.slot_lt w δ p) hm
  rw [code_eq hi, code_eq hj, ← packSum_slot w m δ hδ, ← packSum_add] at he
  have eq (p) (hp : p < m) : slot w δ p + bySlot t b j p = bySlot s a i p := by
    refine packSum_injective w m _ _ ?_ ?_ he p hp
    · intro l hl
      have hh := fiber_bound hb j l
      have hh' := hd l hl
      rw [CAP.two_pow_pred hw]
      omega
    · intro l _
      have hh := fiber_bound ha i l
      rw [CAP.two_pow_pred hw]
      omega
  rw [value_eq hi, value_eq hj]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (hv p)
  exact_mod_cast (show bySlot t b j p ≤ bySlot s a i p by rw [←eq p (mem_range.mp hp)];omega)

end N16.Separation.Net.Elevate
