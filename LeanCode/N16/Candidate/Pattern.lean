module
public import N16.Graph.Route
public import N16.Candidate.Branch

/-! # A comparison theorem expressed without the packed graph codes -/
set_option maxHeartbeats 0
@[expose] public section
namespace N16.Candidate
open Cover N11.Circ

def pairCheck (i j : Nat) : Bool :=
  (Nat.beq (low candidateWhole i j) 0 && Nat.beq (high candidateWhole i j) 13000 &&
    Nat.blt (high near i j) 13000) ||
  (Nat.beq (low candidateWhole i j) 13000 && Nat.beq (high candidateWhole i j) 17600 &&
    Nat.blt 13000 (low near i j))

theorem pairs_ok : every (fun j => every (fun i => pairCheck i j) j) 16 = true := by
  decide +kernel

theorem same_pattern {x y : Family} (hx : InBox near x) (hy : Valid y)
    (ht : Graph.Capped y)
    (hm : ∀ i j, i ≠ j →
      (3/10 ≤ inner ℝ (y i) (y j) ↔ 3/10 ≤ inner ℝ (x i) (x j))) :
    InBox candidateWhole y := by
  intro i j ij
  have h := (every_iff _ _).mp ((every_iff _ _).mp pairs_ok _ j.isLt) _ ij
  simp only [pairCheck,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  rcases h with ⟨⟨a,b⟩,c⟩ | ⟨⟨a,b⟩,c⟩
  · rw [a,b]
    have low := inner_ge_neg_one (hy.1 i) (hy.1 j)
    have upper : inner ℝ (x i) (x j) < 3/10 :=
      (hx i j ij).2.trans_lt ((decode_mono (show high near i j ≤ 12999 by omega)).trans_lt
        (by norm_num [decode]))
    have hh := mt (hm i j ij.ne).mp (not_le.mpr upper)
    norm_num [decode]
    exact ⟨low,le_of_not_ge hh⟩
  · rw [a,b]
    have lower : 3/10 ≤ inner ℝ (x i) (x j) :=
      (show 3/10 ≤ decode 13000 by norm_num [decode]).trans
        ((decode_mono c.le).trans (hx i j ij).1)
    norm_num [decode]
    exact ⟨(hm i j ij.ne).mpr lower,ht i j ij.ne⟩

theorem capped {x : Family} (hx : InBox near x) : Graph.Capped x := by
  have h' (i j : Fin 16) (ij : i < j) : inner ℝ (x i) (x j) ≤ 19/25 := by
    have h := at_pair i j ij
    simp only [compareAt, Bool.and_eq_true, Nat.ble_eq] at h
    exact (hx i j ij).2.trans ((decode_mono h.1.1.2).trans (by norm_num [decode]))
  intro i j ij
  rcases lt_or_gt_of_ne ij with hi | hj
  · exact h' i j hi
  · rw [real_inner_comm]
    exact h' j i hj

end N16.Candidate
