"""Generate tau-track/TauTrack/Corners/Simplex/Units{p}.lean: the unit polygons of the maximal orders.

For each of the 13 levels of TernarySplit/ and each class i, the script reads the Gram matrix G and
the matrix A = N G^{-1} of the corpus lattice L{p}_i_i = I_i^{-1} I_i (TernarySplit/Q{p}Pair*.lean,
form q = 2 nrd), enumerates the vectors with q = 2 (the units of O_i) in the box |x_k| <= b_k with
2 A_kk < p (b_k + 1)^2, orders them cyclically, and asserts:

* their number is 2 w_i, with w_i = w{p} i of TernarySplit/Q{p}Orders.lean;
* their Gram matrix (u_k^T G u_l) is the circulant of a segment (2, -2), a square (2, 0, -2, 0) or a
  regular hexagon (2, 1, -1, -2, -1, 1) for w_i = 1, 2, 3.

It then writes one Lean module per level with, for each class, the list `units{p}_{i}`, the shell
identity `shell{p}_{i}` (the units are exactly the list), the count `ncard_shell{p}_{i}` = 2 w_i and
the Gram identity `gram{p}_{i}`.

Usage (from the repository root):  python scripts/numerics/convex_hulls/gen_unit_polygons.py
"""

import itertools
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TT = ROOT / "tau-track" / "TauTrack"
OUT = TT / "Corners" / "Simplex"

LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
GRAM = {1: [2, -2], 2: [2, 0, -2, 0], 3: [2, 1, -1, -2, -1, 1]}
GRAM_NAME = {1: "segmentGram", 2: "squareGram", 3: "hexagonGram"}
SHAPE = {1: "segment", 2: "square", 3: "regular hexagon"}


def parse_matrix(block, key):
    m = re.search(key + r" := !!\[([^\]]*)\]", block, re.S)
    rows = [r.strip() for r in m.group(1).split(";")]
    return [[int(x) for x in r.split(",")] for r in rows]


def read_lattices(p):
    lat = {}
    files = sorted((TT / "TernarySplit").glob(f"Q{p}Pair*.lean"))
    for f in files:
        txt = f.read_text()
        for m in re.finditer(rf"^def L{p}_(\d+)_(\d+) : EvenQuatGram {p} where(.*?)^  symm", txt, re.M | re.S):
            i, j = int(m.group(1)), int(m.group(2))
            if i == j:
                lat[i] = (parse_matrix(m.group(3), "G"), parse_matrix(m.group(3), "A"), f.stem)
    return lat, [f.stem for f in files]


def read_w(p):
    txt = (TT / "TernarySplit" / f"Q{p}Orders.lean").read_text()
    m = re.search(rf"^def w{p} : Fin \d+ → ℕ := !\[([^\]]*)\]", txt, re.M)
    return [int(x) for x in m.group(1).split(",")]


def qf(G, x):
    return sum(x[a] * G[a][b] * x[b] for a in range(4) for b in range(4))


def bil(G, x, y):
    return sum(x[a] * G[a][b] * y[b] for a in range(4) for b in range(4))


def box(p, A):
    b = []
    for k in range(4):
        bk = 0
        while not (2 * A[k][k] < p * (bk + 1) ** 2):
            bk += 1
        b.append(bk)
    return b


def cyclic_order(G, vs, w):
    target = GRAM[w]
    n = len(vs)
    for perm in itertools.permutations(range(1, n)):
        order = [0] + list(perm)
        ok = all(bil(G, vs[order[k]], vs[order[l]]) == target[(k - l) % n]
                 for k in range(n) for l in range(n))
        if ok:
            return [vs[k] for k in order]
    raise AssertionError("no cyclic order")


def lean_vecs(vs):
    return "![" + ", ".join("![" + ", ".join(str(a) for a in v) + "]" for v in vs) + "]"


HEADER = """/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def gen(p):
    lat, files = read_lattices(p)
    w = read_w(p)
    h = len(w)
    assert sorted(lat) == list(range(h)), (p, sorted(lat))
    rows = []
    for i in range(h):
        G, A, _ = lat[i]
        b = box(p, A)
        vs = [x for x in itertools.product(*[range(-bk, bk + 1) for bk in b]) if qf(G, x) == 2]
        assert len(vs) == 2 * w[i], (p, i, len(vs), w[i])
        assert w[i] in GRAM
        vs = cyclic_order(G, vs, w[i])
        rows.append((i, b, vs))
    counts = {s: sum(1 for x in w if x == s) for s in (1, 2, 3)}
    L = [HEADER]
    L += [f"import TauTrack.Corners.Simplex.UnitBasic"]
    L += [f"import TauTrack.TernarySplit.{f}" for f in files]
    L += ["", "/-!", f"# Level {p}: the unit polygons of the maximal orders", ""]
    L += [f"For each class `i` of the {h} maximal orders `O_i` of the quaternion algebra ramified at `{p}` and `∞`,",
          f"the units of `O_i` are the vectors `x` of the corpus lattice `L{p}_i_i = I_i⁻¹ I_i` with",
          "`q(x) = xᵀ G x = 2` (`q = 2·nrd`). This file proves, for every class:", "",
          f"* `shell{p}_<i>`: **the units are exactly the explicit list `units{p}_<i>`** (one finite check over",
          "  the box of `UnitBasic.abs_le_of_qf_eq`);",
          f"* `ncard_shell{p}_<i>`: **there are `2 w_i` of them**, `w_i = w{p} i`;",
          f"* `gram{p}_<i>`: **their Gram matrix is that of a segment, a square or a regular hexagon**",
          "  (`w_i = 1, 2, 3`), the list being in cyclic order.", "",
          f"At level `{p}`: {counts[1]} segments, {counts[2]} squares, {counts[3]} hexagons; weights `w = ({', '.join(map(str, w))})`.",
          "", "Classical links (recalled): M. Eichler (1955); J. Voight, *Quaternion Algebras* (2021), §11.5 and",
          "§32.6. No novelty is claimed.", "",
          "Generated by `scripts/numerics/convex_hulls/gen_unit_polygons.py`.", "-/", "",
          "open Matrix", "", f"namespace TauTrack.Corners.Simplex.Q{p}", "",
          f"open TauTrack.Corners.Simplex TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.Q{p}", ""]
    for i, b, vs in rows:
        wi = w[i]
        n = 2 * wi
        L.append(f"/-- The units of `O_{i}` (`w = {wi}`), in cyclic order. -/")
        L.append(f"def units{p}_{i} : Fin {n} → Fin 4 → ℤ := {lean_vecs(vs)}")
        L.append("")
        L.append(f"/-- **The units of `O_{i}` are exactly `units{p}_{i}`.** -/")
        L.append(f"theorem shell{p}_{i} : shell L{p}_{i}_{i}.G 2 = Set.range units{p}_{i} :=")
        L.append(f"  shell_eq_range L{p}_{i}_{i} 2 units{p}_{i} {b[0]} {b[1]} {b[2]} {b[3]} (by decide) (by decide) (by decide)")
        L.append("    (by decide) (by decide) (by decide +kernel)")
        L.append("")
        L.append(f"/-- **`O_{i}` has `2 w_{i} = {n}` units.** -/")
        L.append(f"theorem ncard_shell{p}_{i} : (shell L{p}_{i}_{i}.G 2).ncard = 2 * w{p} {i} := by")
        L.append(f"  rw [ncard_shell_of_eq_range shell{p}_{i} (by decide)]")
        L.append("  rfl")
        L.append("")
        L.append(f"/-- **The units of `O_{i}` form a {SHAPE[wi]}.** -/")
        L.append(f"theorem gram{p}_{i} : gram L{p}_{i}_{i}.G units{p}_{i} = {GRAM_NAME[wi]} := by")
        L.append("  decide +kernel")
        L.append("")
    L.append(f"end TauTrack.Corners.Simplex.Q{p}")
    L.append("")
    (OUT / f"Units{p}.lean").write_text("\n".join(L))
    print(p, "h =", h, "segments/squares/hexagons:", counts[1], counts[2], counts[3],
          "max box:", max(max(b) for _, b, _ in rows))


if __name__ == "__main__":
    for p in LEVELS:
        gen(p)
