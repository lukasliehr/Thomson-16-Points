module
public import N16.Triples.Values

/-! # The univariate estimates used at a root and at an unordered pair -/
@[expose] public section
namespace N16.Triples

/-- On the indicated zone, the pair minorant, the derivative approximation
when a derivative is used, and the bound on the multiplier all hold.
The zero error code is reserved for estimates with no derivative term. -/
def Radial.Valid (r s : Radial) (zone : Zone) : Prop :=
  ∀ t d : ℝ, zone.Contains t → 0 ≤ d → d^2 = 2-2*t →
    r.lower.real (zone.norm t) ≤
      (1+(1+t)/2*(r.st (zone.norm t)+s.st (zone.norm t)))*(1/d) ∧
    (r.error ≠ 0 → |1/d^3-r.slope.real (zone.norm t)| ≤ (r.error:ℝ)/2^48) ∧
    |r.st (zone.norm t)| ≤ (r.limit:ℝ)/2^48

end N16.Triples
