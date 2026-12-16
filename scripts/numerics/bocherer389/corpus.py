"""Read Gram matrices from the corpus's Lean files (read-only)."""
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
GZ = REPO / "tau-track" / "TauTrack" / "GrossZagier"


def parse_mat(s):
    rows = [r.strip() for r in s.split(";")]
    return [[int(v) for v in r.split(",")] for r in rows]


def gram_defs(path):
    """{name: G} for every `def NAME : ... where\\n  G := !![...]` in a Lean file."""
    text = Path(path).read_text()
    out = {}
    for m in re.finditer(r"def (\w+) : [\w ]+ where\s*\n\s*G := !!\[([^\]]*)\]", text):
        out[m.group(1)] = parse_mat(m.group(2))
    return out


def theta37():
    return gram_defs(REPO / "tau-track" / "TauTrack" / "S52" / "Theta37.lean")


def level_family(p):
    defs = gram_defs(GZ / "PrimeLevelDuality" / f"Level{p}.lean")
    h = max(int(k.split("_")[1]) for k in defs) + 1
    return [[defs[f"g_{i}_{j}"] for j in range(h)] for i in range(h)]
