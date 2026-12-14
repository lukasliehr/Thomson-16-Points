#!/usr/bin/env python3
"""Materialize the isolated, statement-only input for Comparator.

The project's proof and default build never import this generated file.
"""
from pathlib import Path
import json

root = Path(__file__).resolve().parents[1]
spec = json.loads((root / "comparator.json").read_text())
source = (root / "Showcase.lean").read_text()
assert spec["theorem_names"] == ["Thomson16.thomson_16_points"]
assert source.count("end Thomson16") == 1
body = source.replace("end Thomson16", """/-- Statement-only challenge for Comparator. -/
theorem thomson_16_points : Solution := by
  sorry

end Thomson16""")
dest = root / "Challenge.lean"
if dest.exists() and dest.read_text() != body:
    raise SystemExit(f"Refusing to overwrite an existing, different {dest}")
dest.write_text(body)
print(dest)
