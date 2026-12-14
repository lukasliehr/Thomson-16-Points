"""Write the Lean cover and per-band applications of the general theorem."""

from pathlib import Path
import re
from fractions import Fraction as Q

BASE = Path(__file__).resolve().parents[2]
L = BASE / "LeanCode" / "N16" / "Separation"
C = BASE / "Certificates" / "Separation"


def lean(q):
    if q < 0:
        return f"(-{lean(-q)})"
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator}/{q.denominator})"


def bands():
    out = []
    for path in C.glob("Band*.lean"):
        if path.stem.endswith(("Signs", "Layers")):
            continue
        row = next(z for z in path.read_text().splitlines() if z.startswith("def span"))
        a, b, c, d, den, _ = map(int, re.findall("[0-9]+", row))
        out.append((Q(a - b, den), Q(c - d, den), path.stem))
    out.sort()
    assert out[0][0] == Q(-3, 20) and out[-1][1] > Q(1, 2)
    assert all(x[1] == y[0] for x, y in zip(out, out[1:]))
    return out


def write():
    M = bands()
    for lo, hi, name in M:
        (L / (name + ".lean")).write_text(f"""module

public import N16.Separation.GapBase
public import Certificates.Separation.{name}Signs
public import Certificates.Separation.{name}Layers

/-! # The marked pair interval from {lo} to {hi} -/

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

@[expose] public section

namespace N16.Separation.{name}

theorem checked : Checked data x y span pieces widths polyNum cuts := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    minorOK, expansion_ok, identity_ok, layers_ok, by decide +kernel⟩
  · norm_num [signed, data, K]
  · norm_num [PairData.H, data, univariate]

theorem exclude : GapOn {lean(lo)} {lean(hi)} := by
  refine checked.gap (by norm_num) ?_ (by decide) (by decide)
    (by norm_num [x]) (by norm_num [y]) (by norm_num [x]) (by norm_num [y])
  intro t hl hr
  norm_num [Span.contains,span,signed]
  constructor <;> linarith

end N16.Separation.{name}
""")
    imports = "\n".join("public import N16.Separation." + x[2] for x in M)

    def proof(z):
        if len(z) == 1:
            return z[0][2] + ".exclude"
        n = len(z) // 2
        return f"(gap_union {proof(z[:n])} {proof(z[n:])})"

    (L / "Gap.lean").write_text(f"""module

{imports}

/-!
# An excluded interval for two charges without a common contact

The weak inequalities in the premise permit either designation when
a product is exactly the graph threshold.
-/

@[expose] public section

namespace N16.Separation

private theorem cover : GapOn {lean(M[0][0])} {lean(M[-1][1])} :=
  {proof(M)}

/-- With no common contact, the product is outside the closed interval
[-3/20,1/2] at every stationary configuration in the sublevel. -/
theorem noCommonGap {{X : Family}} (hu : ∀ i, ‖X i‖ = 1) (hi : Function.Injective X)
    (bal : Balanced X) (hE : N16.energy X ≤ 92911655303/10^9)
    (i j : Fin 16) (hne : i ≠ j)
    (hn : ∀ k, k ≠ i → k ≠ j → inner ℝ (X i) (X k) ≤ 3/10 ∨ inner ℝ (X j) (X k) ≤ 3/10) :
    inner ℝ (X i) (X j) < -(3/20) ∨ 1/2 < inner ℝ (X i) (X j) := by
  rcases lt_or_ge (inner ℝ (X i) (X j)) (-(3/20)) with h | h
  · exact Or.inl h
  right
  by_contra he
  exact cover hu hi bal hE i j hne hn h (lt_of_le_of_lt (not_lt.mp he) (by norm_num))

end N16.Separation

/-- info: 'N16.Separation.noCommonGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N16.Separation.noCommonGap
""")


if __name__ == "__main__":
    write()
