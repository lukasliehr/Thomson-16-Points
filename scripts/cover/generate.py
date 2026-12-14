"""Generate exact Lean split trees for the old named cells.

Run from any directory. The kernel recomputes both daughter boxes at every
split, checks both permutation identities, and verifies all 120 intervals at
each leaf. This program only searches for those data.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[2]
def reference(name):
    p=BASE / name
    return p if p.exists() else BASE / "Certificates/Reference" / name


TOP = reference("top30")
OUT = BASE / "Certificates/Cover"
PAIRS = [(i, j) for j in range(16) for i in range(j)]
RANK = {ij: rank for rank, ij in enumerate(PAIRS)}
NEAR = reference("cfg/near-r-30-d120-b120-D6-c0030.json")
Box = tuple[tuple[int, int], ...]
sys.setrecursionlimit(10000)


def lines(p: Path) -> list[str]:
    return [s.split()[0] for s in p.read_text().splitlines() if s.strip()]


def units(q) -> int:
    z = 10000 * (1 + Fraction(q))
    assert z.denominator == 1 and 0 <= z < 32768
    return int(z)


def read(path: Path) -> Box:
    data = json.loads(path.read_text())
    assert data["N"] == 16 and data["class_sizes"] == [1] * 16
    pairs = data["pair_bounds"]
    assert len(pairs) == 120
    result = tuple(tuple(map(units, pairs[f"{i},{j}"])) for i, j in PAIRS)
    assert all(lo < hi for lo, hi in result)
    return result


def pack(b: Box) -> int:
    assert len(b) == len(PAIRS)
    return sum((lo | (hi << 15)) << (30 * k) for k, (lo, hi) in enumerate(b))


def pack_perm(g: tuple[int, ...]) -> int:
    assert sorted(g) == list(range(16))
    return sum(v << (4 * j) for j, v in enumerate(g))


def aut(w: Box):
    """Enumerate possible relabellings. Completeness is immaterial here."""
    adj = [[False] * 16 for _ in range(16)]
    for (a, b), z in zip(PAIRS, w, strict=True):
        assert z in [(13000, 17600), (0, 13000)]
        adj[a][b] = adj[b][a] = z[0] == 13000
    degree = [sum(row) for row in adj]

    def visit(placed, available):
        if not available:
            yield tuple(placed[i] for i in range(16))
            return
        choices = {
            i: [
                x
                for x in available
                if degree[x] == degree[i]
                and all(adj[i][j] == adj[x][y] for j, y in placed.items())
            ]
            for i in range(16)
            if i not in placed
        }
        i = min(choices, key=lambda a: len(choices[a]))
        for x in choices[i]:
            yield from visit({**placed, i: x}, available - {x})

    yield from visit({}, set(range(16)))


@dataclass
class Leaf:
    idx: int
    g: int
    r: int


@dataclass
class Split:
    parent: Box
    k: int
    value: int
    left: Split | Leaf
    right: Split | Leaf


def tree(w: Box, boxes: list[Box]):
    """Peel one slab at a time, then branch if several coordinates are unresolved."""
    perms = list(aut(w))
    cells = {}
    for idx, target in enumerate(boxes):
        for g in perms:
            r = tuple(g.index(j) for j in range(16))
            image = tuple(target[RANK[tuple(sorted((r[i], r[j])))]] for i, j in PAIRS)
            cells.setdefault(image, Leaf(idx, pack_perm(g), pack_perm(r)))
    family = list(cells)
    all_images = (1 << len(cells)) - 1

    @lru_cache(None)
    def interval(k, lo, hi):
        # A bit for every image disjoint from this interval, and for every
        # image which fails to contain it. We discard boundary-only overlaps.
        disjoint, fails = 0, 0
        for num, cell in enumerate(family):
            l, h = cell[k]
            if l > lo or h < hi:
                fails |= 1 << num
                if h <= lo or hi <= l:
                    disjoint |= 1 << num
        return disjoint, fails

    counts = [0, 0]
    used = set()

    def rec(b, depth):
        counts[1] = max(counts[1], depth)
        absent, single, multiple = 0, 0, 0
        for k, (lo, hi) in enumerate(b):
            d, f = interval(k, lo, hi)
            absent |= d
            multiple |= single & f
            single |= f
        covering = all_images & ~single
        if covering:
            leaf = cells[family[(covering & -covering).bit_length() - 1]]
            counts[0] += 1
            used.add(leaf.idx)
            return leaf
        active = all_images & ~absent
        assert active
        choices = (active & ~multiple) or active
        target = family[(choices & -choices).bit_length() - 1]
        for k, (lo, hi) in enumerate(b):
            l, h = target[k]
            if lo < l or hi > h:
                v = l if lo < l else h
                assert lo < v < hi
                left = b[:k] + ((lo, v),) + b[k + 1 :]
                right = b[:k] + ((v, hi),) + b[k + 1 :]
                return Split(b, k, v, rec(left, depth + 1), rec(right, depth + 1))
        raise AssertionError("an image was missed")

    certificate = rec(w, 0)
    return certificate, (len(perms), len(cells), *counts, len(used))


def header(imports, title):
    return [
        "module",
        "",
        *imports,
        "import CAPNumeral.Hex",
        "",
        "/-!",
        "# " + title,
        "",
        "Generated by `scripts/cover/generate.py`. All arithmetic checks use Lean's kernel.",
        "-/",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        "namespace N16.Cover",
        "",
    ]


def write(folder, name, lines):
    (folder / (name + ".lean")).write_text("\n".join([*lines, "end N16.Cover", ""]))


def tree_lines(out, name, tree):
    counter = 0

    def emit(node, depth):
        nonlocal counter
        if isinstance(node, Leaf):
            return f"(.leaf {node.idx} {node.g} {node.r})"
        a, b = PAIRS[node.k]
        l, r = emit(node.left, depth + 1), emit(node.right, depth + 1)
        expr = f'(.split (hex% "{pack(node.parent):x}") {a} {b} {node.value}\n    {l}\n    {r})'
        if depth % 20:
            return expr
        constant = f"{name}Tree{counter}"
        counter += 1
        out.append(f"private noncomputable def {constant} : Tree :=\n  {expr}\n")
        return constant

    return emit(tree, 0)


def generate():
    OUT.mkdir(parents=True, exist_ok=True)
    data = header(["public import N16.Cover.Kernel"], "Exact rational endpoints of the named cells")
    data.extend(["@[expose] public section", ""])
    imports = ["public import Certificates.Cover.Inputs", "public import N16.Cover.Sound"]
    candidate = header(imports, "The candidate cover by the near box and the 96 outer cells")
    alternatives = header(imports, "The covers for the 23 other split graphs")
    names = lines(TOP / "cover/candidate.txt")
    others = lines(TOP / "try/acells.txt")
    assert len(names) == len(set(names)) == 96
    assert len(others) == len(set(others)) == 64
    total_leaves = 0

    def define(name, path):
        b = read(path)
        data.extend(
            [f"/-- `{str(path.relative_to(BASE)).removeprefix('Certificates/Reference/')}` -/", f'def {name} : Box := hex% "{pack(b):x}"', ""]
        )
        return b

    def define_list(name, entries):
        data.extend([f"def {name} : List Box :=", "  [" + ", ".join(entries) + "]", ""])

    print("graph  targets  permutations  images  leaves  maxDepth  targetsUsed", flush=True)
    for num in range(25):
        if num == 12:
            continue
        name = "candidate" if num == 0 else f"g{num:03}"
        file = lines(TOP / "cover/boxes.txt")[-1] if num == 0 else f"{name}-whole"
        w = define(name + "Whole", TOP / "cfg" / (file + ".json"))
        if num == 0:
            boxes = [define("near", NEAR)]
            entries = []
            for j, k in enumerate(names):
                entries.append(f"outer{j:03}")
                boxes.append(define(entries[-1], TOP / "cfg" / (k + ".json")))
            define_list("outer", entries)
            data.extend(["def candidateCells : List Box := near :: outer", ""])
            out = candidate
        else:
            entries, boxes = [], []
            for k in others:
                if not k.startswith(name + "-"):
                    continue
                entries.append(f"{name}Cell{len(entries):02}")
                boxes.append(define(entries[-1], TOP / "cfg" / (k + ".json")))
            define_list(name + "Cells", entries)
            out = alternatives
        t, stats = tree(w, boxes)
        print(name, len(boxes), *stats, flush=True)
        total_leaves += stats[2]
        certificate = tree_lines(out, name, t)
        out.extend(
            [
                f"private theorem {name}_checked :",
                f"    check {name}Cells {certificate} {name}Whole = true := by",
                "  decide +kernel",
                "",
                f"public theorem {name}_cover {{x : Fin 16 → EuclideanSpace ℝ (Fin 3)}}",
                f"    (hx : InBox {name}Whole x) : Covered {name}Cells x :=",
                f"  check_sound {name}_checked hx",
                "",
            ]
        )
    candidate.extend(
        [
            "public theorem candidate_split {x : Fin 16 → EuclideanSpace ℝ (Fin 3)}",
            "    (hx : InBox candidateWhole x) :",
            "    ∃ σ : Equiv.Perm (Fin 16), InBox near (x ∘ σ) ∨ ∃ C ∈ outer, InBox C (x ∘ σ) := by",
            "  obtain ⟨σ, C, hC, h⟩ := candidate_cover hx",
            "  refine ⟨σ, ?_⟩",
            "  rcases List.mem_cons.mp hC with rfl | hc",
            "  · exact Or.inl h",
            "  · exact Or.inr ⟨C, hc, h⟩",
            "",
            "#print axioms candidate_split",
            "",
        ]
    )
    alternatives.extend(["#print axioms g004_cover", ""])
    data.extend(["end", ""])
    write(OUT, "Inputs", data)
    write(OUT, "Candidate", candidate)
    write(OUT, "Alternatives", alternatives)
    print("total leaves", total_leaves)


if __name__ == "__main__":
    generate()
