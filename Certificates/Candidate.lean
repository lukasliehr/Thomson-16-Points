module
public import N16.Candidate.Pattern
public import Certificates.Typed.Outer

/-! # The candidate graph as an independent theorem -/
@[expose] public section
namespace N16.Candidate
open Cover Local LData

theorem solved :
    ∃ a b c : ℝ, Valid (tetra a b c) ∧ InBox near (tetra a b c) ∧
      L < energy (tetra a b c) ∧ energy (tetra a b c) ≤ U ∧
      (∀ i k, |tetra a b c i k - rp dat i k| ≤ 5 / 10 ^ 6) ∧
      ∀ y, Valid y → InBox candidateWhole y →
        energy (tetra a b c) ≤ energy y ∧
        (energy y = energy (tetra a b c) ↔ Congruent y (tetra a b c)) :=
  branch Typed.outer_bound

/-- info: 'N16.Candidate.solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms solved

end N16.Candidate
