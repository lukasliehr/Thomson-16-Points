"""Generate bounded-memory chunks for interpolation checks."""

from pathlib import Path

C = Path(__file__).resolve().parents[2] / "Certificates" / "Separation"


def split(name, count=12):
    p = C / (name + ".lean")
    src = (
        p.read_text()
        .split("theorem expansion_ok")[0]
        .replace("set_option Elab.async false\n", "")
    )
    src = src.replace(
        "set_option maxHeartbeats 0",
        "set_option maxHeartbeats 0\nset_option Elab.async false",
    )
    src += "theorem expansion_ok : (difference data.h data.h0 (data.modes.map Mode.feat)).check = true := by decide +kernel\n\n"
    s = []
    term = "fun j => Fast.nodeAt 1024 j data span pieces"
    for i in range(0, 23, count):
        chunk = list(range(i, min(23, i + count)))
        s.append((f"group{i}", chunk))
        src += f"private theorem group{i} : {chunk}.all ({term}) = true := by decide +kernel\n"
    src += "\ntheorem identity_ok : Fast.agrees 1024 23 data span pieces = true := by\n"
    src += "  rw [Fast.agrees, Bool.and_eq_true]\n  refine ⟨by decide +kernel, ?_⟩\n"
    chunks = " ++ ".join(str(v) for _, v in s)
    src += f"  change ({chunks}).all ({term}) = true\n"
    src += "  simp only [List.all_append, " + ", ".join(k for k, _ in s) + "]\n  rfl\n"
    src += f"end N16.Separation.{name}\n"
    p.write_text(src)


if __name__ == "__main__":
    import sys

    for name in sys.argv[1:]:
        split(name)
