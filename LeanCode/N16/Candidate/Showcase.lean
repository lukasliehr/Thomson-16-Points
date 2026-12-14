import Showcase
import N16.Symmetry.Conclusion
/-!
# The public statement for the candidate graph

This module can be built with only the inner and outer energy certificates.
It also records the purely analytic implication from localization.
-/
noncomputable section
namespace Thomson16

private theorem family_eq (a b c : ℝ) : X a b c = N16.tetra a b c := by
  funext i
  fin_cases i <;> rfl

private theorem energy_interval {x : N16.Family}
    (lo : N16.Precision.endpoint < N16.energy x) (hi : N16.energy x < N16.Precision.ceiling) :
    E₀ < E x ∧ E x < E₀ + 1 / 10^100 := by
  have a : E₀ = N16.Precision.endpoint := by norm_num [E₀,N16.Precision.endpoint]
  have b : E₀ + 1 / 10^100 = N16.Precision.ceiling := by norm_num [E₀,N16.Precision.ceiling]
  rw [b,a]
  exact ⟨lo,hi⟩

/-- Unconditional optimality for all configurations in the candidate branch. -/
theorem thomson_16_candidate : CandidateBranch := by
  obtain ⟨a,b,c,⟨ha,hb,hc⟩,hg,hv,hn,lo,hi,comp⟩ := N16.Precision.branch
  obtain ⟨elo,ehi⟩ := energy_interval lo hi
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  rw [family_eq]
  refine ⟨hv,N16.Candidate.capped hn,hg,elo,ehi,?_⟩
  rintro Y hY ht ⟨σ,hm⟩
  have v : N16.Valid (Y ∘ σ) := ⟨fun i => hY.1 (σ i),hY.2.comp σ.injective⟩
  have cap : N16.Graph.Capped (Y ∘ σ) := fun i j ne => ht _ _ (σ.injective.ne ne)
  have dom := N16.Candidate.same_pattern hn v cap hm
  obtain ⟨le,iff⟩ := comp _ v dom
  have e := N16.Analytic.congruent_energy (N16.Cover.relabel_congruent Y σ)
  rw [e] at le iff
  refine ⟨le, ?_, N16.Analytic.congruent_energy⟩
  intro eq
  obtain ⟨U,ρ,he⟩ := iff.mp eq
  refine ⟨U,σ.symm.trans ρ,fun i => ?_⟩
  have h := he (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact h

theorem solution_of_penalty (h : N16.PenalizedLocalization) : Solution := by
  obtain ⟨a,b,c,⟨ha,hb,hc⟩,hg,hm,hu,lo,hi⟩ :=
    N16.Precision.solution (N16.localization_of_penalty h)
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  rw [family_eq]
  exact ⟨⟨hm.1,fun Y hY => ⟨hm.2 Y hY,hu Y hY⟩⟩,N16.Symmetry.group hg,
    energy_interval lo hi⟩

/-- info: 'Thomson16.thomson_16_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson_16_candidate
/-- info: 'Thomson16.solution_of_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms solution_of_penalty
end Thomson16
