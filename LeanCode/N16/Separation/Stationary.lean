module

public import N16.Separation.Reduction
public import Certificates.Separation.UpperSigns
public import Certificates.Separation.UpperLayers
public import Certificates.Separation.LowerSigns
public import Certificates.Separation.LowerLayers

/-!
# Stationary separation at 717/1000

The first pair witness improves the unconditional upper endpoint 4/5
to 19/25. The second uses that sharper domain for the two other chords.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

@[expose] public section

namespace N16.Separation

namespace Upper

theorem checked : Checked data x y span pieces widths polyNum cuts := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    minorOK, expansion_ok, identity_ok, layers_ok, by decide +kernel⟩
  · norm_num [signed, data, K]
  · norm_num [PairData.H, data, univariate]

theorem exclude {X : Family} (hu : ∀ i, ‖X i‖ = 1) (hi : Function.Injective X)
    (bal : Balanced X) (hE : N16.energy X ≤ 92911655303/10^9)
    (i j : Fin 16) (hne : i ≠ j) : inner ℝ (X i) (X j) < 19/25 := by
  have high := initial hu hi hE
  have ht := high i j hne
  by_contra hn
  have h := not_lt.mp hn
  refine checked.contradiction hu hi bal hne hE (by linarith) ?_ ?_
  · norm_num [Span.contains,span,signed]
    constructor <;> linarith
  intro k hk
  obtain ⟨hkj,hki⟩ := others_iff.mp hk
  constructor
  · exact covers_dist (hu i) (hu k) (by decide) (by norm_num [x]) (by norm_num [x])
      (high i k hki.symm).le
  · exact covers_dist (hu j) (hu k) (by decide) (by norm_num [y]) (by norm_num [y])
      (high j k hkj.symm).le

end Upper

namespace Lower

theorem checked : Checked data x y span pieces widths polyNum cuts := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    minorOK, expansion_ok, identity_ok, layers_ok, by decide +kernel⟩
  · norm_num [signed, data, K]
  · norm_num [PairData.H, data, univariate]

end Lower

/-- All distinct inner products in an equilibrated configuration of
energy at most the threshold are strictly below 717/1000. -/
theorem stationary {X : Family} (hu : ∀ i, ‖X i‖ = 1) (hi : Function.Injective X)
    (bal : Balanced X) (hE : N16.energy X ≤ 92911655303/10^9)
    (i j : Fin 16) (hne : i ≠ j) : inner ℝ (X i) (X j) < 717/1000 := by
  have high := Upper.exclude hu hi bal hE
  have ht := high i j hne
  by_contra hn
  have h := not_lt.mp hn
  refine Lower.checked.contradiction hu hi bal hne hE (by linarith) ?_ ?_
  · norm_num [Span.contains,Lower.span,signed]
    constructor <;> linarith
  intro k hk
  obtain ⟨hkj,hki⟩ := others_iff.mp hk
  constructor
  · exact covers_dist (hu i) (hu k) (by decide) (by norm_num [Lower.x]) (by norm_num [Lower.x])
      (high i k hki.symm).le
  · exact covers_dist (hu j) (hu k) (by decide) (by norm_num [Lower.y]) (by norm_num [Lower.y])
      (high j k hkj.symm).le

end N16.Separation

/-- info: 'N16.Separation.stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Separation.stationary
