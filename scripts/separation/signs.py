"""Pack the minorant coefficient lists and prove their interval coverage."""

from pathlib import Path
import math

BASE = Path(__file__).resolve().parents[2]
C = BASE / "Certificates" / "Separation"
S = 23


def check(p, den, a, b):
    L = 1 << S
    f = [0]
    for k, c0 in enumerate(reversed(p)):
        f = [
            (L - a) * x + (L - b) * y + c0 * math.comb(k, i) * L**k
            for i, (x, y) in enumerate(zip(f + [0], [0] + f))
        ]
    sq = [0] * (2 * len(f) + 1)
    for i, x in enumerate(f):
        for j, y in enumerate(f):
            sq[i + j] += 2 * a * x * y
            sq[i + j + 1] += 2 * b * x * y
    n = 2 * len(p) - 1
    return all(q <= den**2 * L**n * math.comb(n, i) for i, q in enumerate(sq))


def split(p, den, a, b):
    if check(p, den, a, b):
        return [b]
    m = (a + b) // 2
    assert a > m > b, (a, b)
    return split(p, den, a, m) + split(p, den, m, b)


def gen(name, den, p):
    cuts = split(p, den, 2 << S, 0)
    width = 1 + max(abs(v).bit_length() for v in p)
    z = sum((v + (1 << (width - 1))) << (width * j) for j, v in enumerate(p))
    print(name, len(cuts), width, den)
    (C / (name + "Signs.lean")).write_text(f'''module

public import Certificates.Separation.{name}
public import CAP.UniPos.Kernel
import CAP.Transport.Hex

/-! # Kernel checks for the minorant of the fourteen remaining points -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
@[expose] public section

namespace N16.Separation.{name}

def widths : CAP.UniPos.Params := ⟨{(len(p) - 1) // 2},{width},{width},1024,{S}⟩
noncomputable def polyNum : Nat := hex% "{z:x}"
def cuts : List Nat := {cuts}

theorem minorOK : CAP.UniPos.check widths polyNum data.D cuts = true := by decide +kernel

end N16.Separation.{name}
''')
