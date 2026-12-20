"""Cubic BSD diagnostics. No floating point assertions."""

from itertools import combinations

from class_orders import norms
from cubic_pairing import CURVES, DATA, P, json, setup, witnesses


def run(r):
    q = r["q"]
    f, E, W, _H, _C, _act, embed, twist, pts = setup(r)
    v = P.ellinit(CURVES[17])
    w = v.elltwist(-q)
    for pair in combinations(pts, 2):
        other = [twist(embed(X)) for X in pair]
        if (
            (q != 139 or pair[1] == pts[2])
            and witnesses(E, f, pair)[0] == 2
            and witnesses(W, f, other)[0] == 2
        ):
            break
    else:
        raise ValueError(q)
    assert all(witnesses(V, f, pts0)[1][0] == 3 for V, pts0 in [(E, pair), (W, other)])
    print(q, [pts.index(x) for x in pair], flush=True)
    print("twist", other, flush=True)
    h, _cyc, gen, _ = P.quadclassunit(-q)
    assert h == 3
    m = 26 * 17 * q
    u = [norms(P.qfbpow(gen[0], i), m) for i in range(2)]
    coeff = P("dircoef")(17, q, m, u, 1, 3, v.ellan(m))
    jet = P("diagjet")(coeff, 17 * q)[1] * P.lfun(v, 1) / 2
    for V, points, lead in [
        (E, pair, jet),
        (W, other, jet * P.lfun(w, 1) / P.lfun(v, 1)),
    ]:
        reg = P.matdet(V.ellheightmatrix(points))
        tam = V.ellglobalred()[2]
        tor = V.elltors()[0]
        factor = V.ellbsd()
        period = factor * tor**2 * P.sqrt(q) / tam
        ratio = lead / (reg * factor)
        print(
            "saturation",
            witnesses(V, f, points),
            "L2",
            lead,
            "tam",
            tam,
            "tors",
            tor,
            "period",
            period,
            "reg",
            reg,
            "ratio",
            ratio,
            flush=True,
        )


if __name__ == "__main__":
    P.set_real_precision(22)
    P("default(nbthreads,2)")
    for r in map(json.loads, (DATA / "points.jsonl").read_text().splitlines()):
        if r.get("level") == 17 and r["q"] in (643, 139, 283, 907):
            run(r)
