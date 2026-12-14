"""Find archived inputs whether in the original tree or under Certificates/Reference."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def original(path: str) -> Path:
    primary = ROOT / path
    if primary.exists():
        return primary
    return ROOT / "Certificates/Reference" / path
