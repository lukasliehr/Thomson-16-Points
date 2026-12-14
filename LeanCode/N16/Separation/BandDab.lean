module

public import N16.Separation.GapBase
public import Certificates.Separation.BandDabSigns
public import Certificates.Separation.BandDabLayers

/-! # The marked pair interval from 3/80 to 3/40 -/

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

@[expose] public section

namespace N16.Separation.BandDab

theorem checked : Checked data x y span pieces widths polyNum cuts := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    minorOK, expansion_ok, identity_ok, layers_ok, by decide +kernel⟩
  · norm_num [signed, data, K]
  · norm_num [PairData.H, data, univariate]

theorem exclude : GapOn (3/80) (3/40) := by
  refine checked.gap (by norm_num) ?_ (by decide) (by decide)
    (by norm_num [x]) (by norm_num [y]) (by norm_num [x]) (by norm_num [y])
  intro t hl hr
  norm_num [Span.contains,span,signed]
  constructor <;> linarith

end N16.Separation.BandDab
