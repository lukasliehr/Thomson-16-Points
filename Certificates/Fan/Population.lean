module
public import N16.Graph.Fan.Positions
import CAPNumeral.Hex
/-! # The row-size filter for a point outside the current patch -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ N16.Cover
noncomputable def allowed11 : Nat := hex% "100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff177f7fff7fffffff7fffffffffffffff7fffffffffffffffffffffffffffffff"
noncomputable def allowed12 : Nat := hex% "100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff177f7fff7fffffff7fffffffffffffff7ffffffffffffffffffffffffffffffe"
noncomputable def allowed13 : Nat := hex% "100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe177f7fff7fffffff7ffffffffffffffe7ffffffffffffffefffffffefffefee8"
noncomputable def allowed14 : Nat := hex% "100000000000000000000000000000001000000000000000100000001000101170000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f0000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee80000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee8000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee80000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee8000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7ffffffe0117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee80117177f177f7fff177f7fff7ffffffe177f7fff7ffffffe7ffffffefffefee8177f7fff7ffffffe7ffffffefffefee87ffffffefffefee8fffefee8fee8e880"

noncomputable def room (n : ℕ) :=
  cond (Nat.beq n 11) allowed11
    (cond (Nat.beq n 12) allowed12 (cond (Nat.beq n 13) allowed13 allowed14))

noncomputable def rowSize (n m : ℕ) : Bool :=
  !(Nat.ble (count m) 6 && Nat.ble n (Nat.add (count m) 11)) || tbit (room n) m

noncomputable def chunk (n j : ℕ) : Bool :=
  every (fun i => rowSize n (Nat.add (Nat.mul 512 j) i)) 512
theorem size11_0 : chunk 11 0 = true := by decide +kernel
theorem size11_1 : chunk 11 1 = true := by decide +kernel
theorem size11_2 : chunk 11 2 = true := by decide +kernel
theorem size11_3 : chunk 11 3 = true := by decide +kernel
theorem size11 (i : ℕ) (h : i < 4) : chunk 11 i = true := by
  interval_cases i
  · exact size11_0
  · exact size11_1
  · exact size11_2
  · exact size11_3
theorem size12_0 : chunk 12 0 = true := by decide +kernel
theorem size12_1 : chunk 12 1 = true := by decide +kernel
theorem size12_2 : chunk 12 2 = true := by decide +kernel
theorem size12_3 : chunk 12 3 = true := by decide +kernel
theorem size12_4 : chunk 12 4 = true := by decide +kernel
theorem size12_5 : chunk 12 5 = true := by decide +kernel
theorem size12_6 : chunk 12 6 = true := by decide +kernel
theorem size12_7 : chunk 12 7 = true := by decide +kernel
theorem size12 (i : ℕ) (h : i < 8) : chunk 12 i = true := by
  interval_cases i
  · exact size12_0
  · exact size12_1
  · exact size12_2
  · exact size12_3
  · exact size12_4
  · exact size12_5
  · exact size12_6
  · exact size12_7
theorem size13_0 : chunk 13 0 = true := by decide +kernel
theorem size13_1 : chunk 13 1 = true := by decide +kernel
theorem size13_2 : chunk 13 2 = true := by decide +kernel
theorem size13_3 : chunk 13 3 = true := by decide +kernel
theorem size13_4 : chunk 13 4 = true := by decide +kernel
theorem size13_5 : chunk 13 5 = true := by decide +kernel
theorem size13_6 : chunk 13 6 = true := by decide +kernel
theorem size13_7 : chunk 13 7 = true := by decide +kernel
theorem size13_8 : chunk 13 8 = true := by decide +kernel
theorem size13_9 : chunk 13 9 = true := by decide +kernel
theorem size13_10 : chunk 13 10 = true := by decide +kernel
theorem size13_11 : chunk 13 11 = true := by decide +kernel
theorem size13_12 : chunk 13 12 = true := by decide +kernel
theorem size13_13 : chunk 13 13 = true := by decide +kernel
theorem size13_14 : chunk 13 14 = true := by decide +kernel
theorem size13_15 : chunk 13 15 = true := by decide +kernel
theorem size13 (i : ℕ) (h : i < 16) : chunk 13 i = true := by
  interval_cases i
  · exact size13_0
  · exact size13_1
  · exact size13_2
  · exact size13_3
  · exact size13_4
  · exact size13_5
  · exact size13_6
  · exact size13_7
  · exact size13_8
  · exact size13_9
  · exact size13_10
  · exact size13_11
  · exact size13_12
  · exact size13_13
  · exact size13_14
  · exact size13_15
theorem size14_0 : chunk 14 0 = true := by decide +kernel
theorem size14_1 : chunk 14 1 = true := by decide +kernel
theorem size14_2 : chunk 14 2 = true := by decide +kernel
theorem size14_3 : chunk 14 3 = true := by decide +kernel
theorem size14_4 : chunk 14 4 = true := by decide +kernel
theorem size14_5 : chunk 14 5 = true := by decide +kernel
theorem size14_6 : chunk 14 6 = true := by decide +kernel
theorem size14_7 : chunk 14 7 = true := by decide +kernel
theorem size14_8 : chunk 14 8 = true := by decide +kernel
theorem size14_9 : chunk 14 9 = true := by decide +kernel
theorem size14_10 : chunk 14 10 = true := by decide +kernel
theorem size14_11 : chunk 14 11 = true := by decide +kernel
theorem size14_12 : chunk 14 12 = true := by decide +kernel
theorem size14_13 : chunk 14 13 = true := by decide +kernel
theorem size14_14 : chunk 14 14 = true := by decide +kernel
theorem size14_15 : chunk 14 15 = true := by decide +kernel
theorem size14_16 : chunk 14 16 = true := by decide +kernel
theorem size14_17 : chunk 14 17 = true := by decide +kernel
theorem size14_18 : chunk 14 18 = true := by decide +kernel
theorem size14_19 : chunk 14 19 = true := by decide +kernel
theorem size14_20 : chunk 14 20 = true := by decide +kernel
theorem size14_21 : chunk 14 21 = true := by decide +kernel
theorem size14_22 : chunk 14 22 = true := by decide +kernel
theorem size14_23 : chunk 14 23 = true := by decide +kernel
theorem size14_24 : chunk 14 24 = true := by decide +kernel
theorem size14_25 : chunk 14 25 = true := by decide +kernel
theorem size14_26 : chunk 14 26 = true := by decide +kernel
theorem size14_27 : chunk 14 27 = true := by decide +kernel
theorem size14_28 : chunk 14 28 = true := by decide +kernel
theorem size14_29 : chunk 14 29 = true := by decide +kernel
theorem size14_30 : chunk 14 30 = true := by decide +kernel
theorem size14_31 : chunk 14 31 = true := by decide +kernel
theorem size14 (i : ℕ) (h : i < 32) : chunk 14 i = true := by
  interval_cases i
  · exact size14_0
  · exact size14_1
  · exact size14_2
  · exact size14_3
  · exact size14_4
  · exact size14_5
  · exact size14_6
  · exact size14_7
  · exact size14_8
  · exact size14_9
  · exact size14_10
  · exact size14_11
  · exact size14_12
  · exact size14_13
  · exact size14_14
  · exact size14_15
  · exact size14_16
  · exact size14_17
  · exact size14_18
  · exact size14_19
  · exact size14_20
  · exact size14_21
  · exact size14_22
  · exact size14_23
  · exact size14_24
  · exact size14_25
  · exact size14_26
  · exact size14_27
  · exact size14_28
  · exact size14_29
  · exact size14_30
  · exact size14_31

theorem room_accept {n m : ℕ} (hn : 11 ≤ n) (hu : n ≤ 14)
    (hm : m < pow n) (hlt : count m ≤ 6) (hd : n ≤ count m + 11) : tbit (room n) m = true := by
  have ht : chunk n (m/512) = true := by
    rw [pow_eq] at hm
    interval_cases n
    · exact size11 _ (by omega)
    · exact size12 _ (by omega)
    · exact size13 _ (by omega)
    · exact size14 _ (by omega)
  have he := (every_iff _ _).mp ht (m%512) (by omega)
  change rowSize n (512*(m/512)+m%512) = true at he
  rw [Nat.div_add_mod,rowSize,Nat.ble_eq_true_of_le hlt,Nat.ble_eq_true_of_le hd] at he
  exact he

end N16.Graph.Fan
