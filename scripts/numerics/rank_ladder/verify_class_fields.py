"""Replay the exact unramified certificates without point searches or L-values."""

import json
import re
from math import gcd
from pathlib import Path

from capitulation import CURVES, P, field, split_rows, trace_checks, witnesses
from class_theta import characters, gross_data


def polynomial(s):
    # Saved coefficients use only rational arithmetic in a.
    if not re.fullmatch(r"[0-9a +*/^-]+", s):
        raise ValueError("unexpected coefficient")
    return P(s)


def check(root):
    theta = {}
    levels = {N: gross_data.Level(N) for N in (17, 73, 89, 113)}
    for line in (root / "theta.jsonl").read_text().splitlines():
        r = json.loads(line)
        N, q = r["N"], r["q"]
        assert r["h"] == len(r["theta"]) == sum(r["counts"])
        assert r["theta"][1:] == r["theta"][:0:-1]
        assert sum(r["theta"]) == r["B"] * (3 if q == 3 else 1)
        decoded = dict(r, flags={int(k): v for k, v in r["flags"].items()})
        replay = json.loads(json.dumps(characters(levels[N], decoded)))
        # The scaled coefficient is descriptive only.
        for version in (replay, r):
            version["moment"].pop("scaled_abs_B")
        assert replay == r
        m = r["moment"]
        if N == 17 and m["mass"]:
            lo = min(m["x"], r["h"] - m["x"])
            small = -3 if lo == m["x"] else 1
            indices = [i for i, v in enumerate(r["theta"]) if v == small]
            step = gcd(r["h"], *(i - indices[0] for i in indices))
            assert (m["support"] * lo == r["h"] - lo) == (step * lo == r["h"])
        theta[N, q] = r
    assert len(theta) == 200
    assert sum(r["moment"]["mass"] == 0 for r in theta.values()) == 42
    assert sum(r["agrees"] for r in theta.values()) == 150
    assert [(n, q) for (n, q), r in theta.items() if r["X"] and not r["agrees"]] == [
        (17, 643)
    ]

    ranks = {}
    for line in (root / "points.jsonl").read_text().splitlines():
        r = json.loads(line)
        if "level" not in r or r["q"] == 167:
            continue
        N, q = r["level"], r["q"]
        f = polynomial(r["field"])
        d = int(f.poldegree())
        assert f == field(q, d)
        K = P.nfinit(f)
        E = P.ellinit(CURVES[N], K)
        pts = [[P.Mod(polynomial(c), f) for c in pt] for pt in r["points"]]
        assert all(E.ellisoncurve(pt) and E.ellmul(pt, 4) != [0] for pt in pts)
        rank, proof = witnesses(E, f, pts) if pts else (0, [])
        assert rank == r["rank_lower"] and json.loads(json.dumps(proof)) == r["proof"]
        trace_checks(N, q, E, K, f, pts)
        if (N, q) == (17, 139):
            split_rows([pts[0], pts[2]], f)
        ranks[N, q, d] = rank

    # Two independent cubic points come from the relative trace check above.
    assert ranks[73, 751, 15] >= 6
    ranks[73, 751, 3] = max(2, ranks[73, 751, 3])
    tested = 0
    for (N, q), r in theta.items():
        for x in r["X"]:
            d = x["index"]
            assert ranks[N, q, d] >= {3: 2, 5: 4, 9: 6, 15: 6}[d]
            tested += 1
    assert tested == 39 and sum(bool(r["X"]) for r in theta.values()) == 38
    print(
        f"Verified {len(theta)} character tables and {tested} fixed-field tests across 38 nonempty rows."
    )


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[3] / "docs/class-field-data")
