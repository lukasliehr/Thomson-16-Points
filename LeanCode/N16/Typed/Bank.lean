module
public import N16.Graph.Priority

/-!
# Attaching an energy proof to each decoded pattern

The earlier-root rule, the two metric obstructions and out-of-range degrees
are accounted for separately. Every other index requires its own rejection.
-/
@[expose] public section
namespace N16.Typed
open Graph

inductive Excused (x : Family) (earlier : List Patch) (P : Patch) : Prop
  | excluded (h : ¬ Realizes x P)
  | earlierRoot (h : P ∈ earlier)
  | clique (h : P = clique4)
  | threePages (h : P = book)
  | degree (h : DegreeConflict P)

inductive Accounted (x : Family) (earlier : List Patch) (b : Bank) : ℕ → Prop
  | start : Accounted x earlier b 0
  | step {n : ℕ} (prev : Accounted x earlier b n) (h : Excused x earlier (b.atIndex n)) :
    Accounted x earlier b (n+1)

theorem Accounted.get {x : Family} {earlier : List Patch} {b : Bank} {n : ℕ}
    (h : Accounted x earlier b n) {i : ℕ} (hi : i < n) :
    Excused x earlier (b.atIndex i) := by
  induction h with
  | start => omega
  | @step n _ hx ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih h
    · exact hx

theorem Accounted.premises {x : Family} {earlier : List Patch} {b : Bank}
    (h : Accounted x earlier b b.size) : TypedPremises x earlier b := by
  intro P hp he hk hb hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  cases h.get (List.mem_range.mp hi) with
  | excluded t => exact t
  | earlierRoot t => exact (he t).elim
  | clique t => exact (hk t).elim
  | threePages t => exact (hb t).elim
  | degree t => exact (hd t).elim

end N16.Typed
