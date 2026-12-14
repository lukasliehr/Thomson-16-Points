module
public import N16.Separation.Net.Verified
public import N16.Separation.Net.Reduce

/-! # Soundness of sharded Bernstein certificates -/
@[expose] public section
namespace N16.Separation.Net

theorem Verified.good {P : Params} {x : ℕ} (h : Verified P x) : Good P x := by
  induction h with
  | done _ h => exact sound h
  | fork a h _ _ l r =>
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    exact good_fork h.1 h.2 a l r
  | lower _ _ h _ ih => exact Elevate.transfer h ih

/-- info: 'N16.Separation.Net.Verified.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Verified.good
end N16.Separation.Net
