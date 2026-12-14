module
public import N16.Graph.LinkTable.Header
public import N16.Graph.LinkTable.Projection

/-! # The finite obligations for a candidate complete star -/
@[expose] public section
namespace N16.Graph.LinkTable

def same (P Q : Patch) : Bool :=
  Nat.beq P.n Q.n && Nat.beq P.edges Q.edges && Nat.beq P.closed Q.closed

theorem same_iff (P Q : Patch) : same P Q = true ↔ P=Q := by
  cases P;cases Q
  simp [same,and_assoc]

def linkCost (P : Patch) := 3 * P.n.pred - linkCount P / 2

structure Accepted (T : Table) (r : ℕ) (P : Patch) : Prop where
  star : starOk P = true
  check : verify T P.n.pred P.edges (linkCost P) (same P (root r)) = true

end N16.Graph.LinkTable
