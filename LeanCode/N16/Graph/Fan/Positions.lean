module
public import Certificates.Fan.Positions
public import N16.Graph.Fan.Query

/-! # The lookup gives the increasing enumeration of the set bits -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ N16.Cover
set_option maxHeartbeats 1500000

theorem pages (i : ℕ) (h : i < 64) : pagesOk i = true := by
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63

theorem lookup (s : ℕ) (h : s < 2^14) : checkOrder s = true := by
  have he := (every_iff _ _).mp (pages (s/256) (by omega)) (s%256) (by omega)
  change checkOrder (256*(s/256)+s%256) = true at he
  rw [Nat.div_add_mod] at he
  exact he

theorem union_spec (x d i : ℕ) :
    tbit (unionBits x d) i = true ↔ ∃ j < d, dig x j = i := by
  induction d with
  | zero => simp [unionBits,tbit_eq_testBit]
  | succ d ih =>
    rw [show unionBits x (d+1) = unionBits x d ||| (1 <<< dig x d) from rfl,
      Nat.one_shiftLeft,tbit_eq_testBit,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,←tbit_eq_testBit,ih,decide_eq_true_iff]
    constructor
    · rintro (⟨j,hj,e⟩|h)
      · exact ⟨j,by omega,e⟩
      · exact ⟨d,by omega,h⟩
    · rintro ⟨j,hj,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact .inl ⟨j,h,e⟩
      · exact .inr e

theorem increasing {s i j : ℕ} (h : s < 2^14) (hi : i < j) (hj : j < count s) :
    dig (positions s) i < dig (positions s) j := by
  have hx := lookup s h
  simp only [checkOrder,Bool.and_eq_true,every_iff,Nat.blt_eq] at hx
  induction j with
  | zero => omega
  | succ j ih =>
    have step := hx.2 j (by rw [Nat.pred_eq_sub_one]; omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (ih lt (by omega)).trans step
    · exact step

theorem directory {s : ℕ} (h : s < 2^14) : Order s (positions s) (count s) := by
  have hx := lookup s h
  simp only [checkOrder,Bool.and_eq_true,Nat.beq_eq] at hx
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj e
    rcases lt_trichotomy i j with l|l|l
    · exact (ne_of_lt (increasing h l hj) e).elim
    · exact l
    · exact (ne_of_lt (increasing h l hi) e.symm).elim
  · intro i hi
    have e := (union_spec _ _ _).mpr ⟨i,hi,(rfl : dig (positions s) i = _)⟩
    rwa [hx.1] at e
  · intro k hk
    rw [←hx.1] at hk
    exact (union_spec _ _ _).mp hk

theorem count_le_id {s i : ℕ} (h : s < 2^14) (hi : i < count s) :
    i ≤ dig (positions s) i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := increasing h (by omega : i < i+1) hi
    exact lt_of_le_of_lt (ih (by omega)) this

end N16.Graph.Fan
