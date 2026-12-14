module
public import N16.Candidate.Critical
public import Certificates.Cover.Candidate

/-! # The whole candidate graph with the closed threshold convention -/
@[expose] public section
namespace N16.Candidate
open Cover Analytic LData Local

/-- Within the candidate graph, the energy sublevel lies in the Gram tube. -/
theorem tube (ho : ∀ b ∈ outer, Exclusion b) {X : Family} (hx : Valid X)
    (hi : InBox candidateWhole X) (he : energy X ≤ U) : InTube X := by
  obtain ⟨σ,h⟩ := candidate_split hi
  have hv : Valid (X ∘ σ) := ⟨fun i => hx.1 (σ i),hx.2.comp σ.injective⟩
  have hσ := (congruent_energy (relabel_congruent X σ)).le.trans he
  rcases h with hn | ⟨b,hb,hb'⟩
  · exact ⟨σ,small_error ⟨hv.1,hn⟩ hσ⟩
  · exact False.elim ((ho b hb _ hv hb').not_ge (hσ.trans (by norm_num [U,U₀])))

/-- The minimizer exists in this branch and is unique modulo O(3) and
permutations. Other branches need no hypotheses for this assertion. -/
theorem branch (ho : ∀ b ∈ outer, Exclusion b) :
    ∃ a b c : ℝ, Valid (tetra a b c) ∧ InBox near (tetra a b c) ∧
      L < energy (tetra a b c) ∧ energy (tetra a b c) ≤ U ∧
      (∀ i k, |tetra a b c i k - rp dat i k| ≤ 5 / 10 ^ 6) ∧
      ∀ y, Valid y → InBox candidateWhole y →
        energy (tetra a b c) ≤ energy y ∧
        (energy y = energy (tetra a b c) ↔ Congruent y (tetra a b c)) := by
  obtain ⟨a,b,c,hx,lo,hi,hnear,comp⟩ := local_root
  refine ⟨a,b,c,valid hx.1,hx.1.2,lo,hi,hnear,?_⟩
  intro y hy hb
  have le (h : energy y ≤ energy (tetra a b c)) :=
    comp y hy (tube ho hy hb (h.trans hi)) h
  refine ⟨?_,fun e => le e.le,congruent_energy⟩
  exact le_of_not_gt fun h => h.ne (congruent_energy (le h.le))

end N16.Candidate
