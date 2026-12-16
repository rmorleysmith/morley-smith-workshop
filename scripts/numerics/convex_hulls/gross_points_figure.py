"""Two small SVG figures for docs/CONVEX-HULLS.md §2 (pictures only; the checks are in gross_points.py).

1. gross_points_43.svg: the mirror-invariant simplex at p = 43 is a triangle (three sigma-orbits). Each point is the
   normalised Gross point mu_D of a fundamental D, 43 inert, |D| <= 5000, shaded by log|D|. The cross is the equilibrium
   mu_0; the two dashed lines are the hyperplanes psi^perp of the two Galois-conjugate eigenvectors of 43b1's orbit
   (a_p = +1, coefficient field Q(sqrt 2)), drawn from floating-point eigenvectors of B(2).
2. gross_points_11.svg: at p = 11 (h = 2) the displacement of mu_D along psi(11a1) against log|D|, |D| <= 10000,
   with the curves +-2 r |D|^(-1/4), r the root mean square of the displacement times |D|^(1/4) over |D| >= 1000.
   The D with t_D = 0 (e(D) exactly at the equilibrium) are drawn on the axis in the second colour.

Run from the workshop root:
    python -I scripts/numerics/convex_hulls/gross_points_figure.py tau-track/TauTrack/TernarySplit
"""
import importlib.util
import math
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("gross_points", os.path.join(HERE, "gross_points.py"))
gp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gp)
pari = gp.pari
OUT = os.path.join(HERE, "..", "..", "..", "docs", "figures", "convex-hulls")
SEQ = ["#9dc8f7", "#84b9f3", "#6aabf1", "#519ced", "#338ced", "#257de0", "#2370cd", "#1b64be", "#1757ac", "#0f4a96",
       "#0e3d7e"]
INK, INK2, ORANGE = "#191919", "#666666", "#f47230"


def shade(t):
    return SEQ[min(len(SEQ) - 1, max(0, int(t * len(SEQ))))]


def gross_points(p, X):
    h, w, diag, forms = gp.level_data(p)
    sig = gp.mirror(diag)
    reps = [[int(x) for x in pari.qfrep(gp.gmat(gp.ternary(S)[0]), X, 1)] for S in diag]
    out = {}
    for D in range(-3, -X - 1, -1):
        if not (pari.isfundamental(D) and int(pari.kronecker(D, p)) == -1):
            continue
        u = {-3: 3, -4: 2}.get(D, 1)
        m = [2 * reps[i][-D - 1] * u // w[i] for i in range(h)]
        out[D] = m
    return h, w, diag, forms, sig, out


def brandt(p, h, w, forms, l):
    R = {}
    for (i, j), S in forms.items():
        G4 = pari.matrix(4, 4, [int(2 * S[a][b]) for a in range(4) for b in range(4)])
        r = [int(x) for x in pari.qfrep(G4, 2 * l, 1)]
        R[(i, j)] = 2 * r[2 * l - 1]
    return [[Fraction(R[(min(i, j), max(i, j))], 2 * w[j]) for j in range(h)] for i in range(h)]


def svg(path, W, H, body):
    with open(path, "w") as f:
        f.write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
                f'font-family="sans-serif">\n<rect width="{W}" height="{H}" fill="#ffffff"/>\n')
        f.write("\n".join(body))
        f.write("\n</svg>\n")


# Figure 1: p = 43
h, w, diag, forms, sig, pts = gross_points(43, 5000)
orbits = sorted({tuple(sorted({i, sig[i]})) for i in range(h)})
assert len(orbits) == 3
V = {orbits[0]: (200, 52), orbits[1]: (40, 240), orbits[2]: (360, 240)}
lab = {o: (f"class {o[0]} (j = 1728, w = 2)" if w[o[0]] == 2 else
           (f"class {o[0]} (w = 1)" if len(o) == 1 else f"classes {o[0]}, {o[1]} (mirror pair)")) for o in orbits}


def place(mo):
    tot = sum(mo.values())
    return (sum(float(mo[o] / tot) * V[o][0] for o in orbits), sum(float(mo[o] / tot) * V[o][1] for o in orbits))


body = [f'<text x="200" y="18" text-anchor="middle" font-size="11" fill="{INK}">p = 43: normalised Gross points, '
        f'|D| &#8804; 5000</text>']
body.append('<polygon points="' + " ".join(f"{x},{y}" for x, y in V.values())
            + f'" fill="none" stroke="{INK2}" stroke-width="1"/>')
seen = {}
for D, m in sorted(pts.items(), key=lambda kv: kv[0]):  # large |D| first, small |D| drawn on top
    mo = {o: Fraction(sum(m[i] for i in o)) for o in orbits}
    x, y = place(mo)
    key = (round(x, 1), round(y, 1))
    if key in seen:
        continue
    seen[key] = D
    t = (math.log(-D) - math.log(3)) / (math.log(5000) - math.log(3))
    body.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.2" fill="{shade(t)}"/>')
mu0 = {o: sum(Fraction(1, w[i]) for i in o) for o in orbits}
ex, ey = place(mu0)
# the two conjugate even eigenvectors of B(2) on the invariant functions (floats, for drawing only)
B2 = brandt(43, h, w, forms, 2)
M = np.array([[float(sum(B2[o[0]][j] for j in q)) for q in orbits] for o in orbits])
vals, vecs = np.linalg.eig(M)
for k in range(3):
    if abs(vals[k] - 3) < 1e-9:
        continue
    psi = np.real(vecs[:, k])
    # the line sum_o mu_o psi_o = 0 in barycentric coordinates: intersect with the three edges
    ends = []
    for a, b in ((0, 1), (1, 2), (2, 0)):
        pa, pb = psi[a], psi[b]
        if pa * pb < 0:
            s = pa / (pa - pb)
            oa, ob = orbits[a], orbits[b]
            ends.append(((1 - s) * V[oa][0] + s * V[ob][0], (1 - s) * V[oa][1] + s * V[ob][1]))
    (x1, y1), (x2, y2) = ends[:2]
    body.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{INK2}" '
                f'stroke-width="1" stroke-dasharray="4 3"/>')
body.append(f'<path d="M{ex - 5:.1f},{ey - 5:.1f}L{ex + 5:.1f},{ey + 5:.1f}M{ex - 5:.1f},{ey + 5:.1f}'
            f'L{ex + 5:.1f},{ey - 5:.1f}" stroke="{INK}" stroke-width="2"/>')
body.append(f'<text x="{ex + 8:.1f}" y="{ey - 6:.1f}" font-size="10" fill="{INK}">equilibrium</text>')
for o, (x, y) in V.items():
    anchor = "middle" if y < 100 else ("start" if x < 200 else "end")
    body.append(f'<text x="{x:.0f}" y="{y - 8 if y < 100 else y + 16:.0f}" text-anchor="{anchor}" font-size="10" '
                f'fill="{INK}">{lab[o]}</text>')
body.append(f'<text x="200" y="284" text-anchor="middle" font-size="9" fill="{INK2}">shade: log|D| (light = small |D|)'
            f'</text>')
body.append(f'<text x="200" y="296" text-anchor="middle" font-size="9" fill="{INK2}">dashed: t_D = 0 for the two '
            f'conjugate modes of 43b</text>')
svg(os.path.join(OUT, "gross_points_43.svg"), 400, 300, body)

# Figure 2: p = 11
h, w, diag, forms, sig, pts = gross_points(11, 10000)
psi = gp.modes(11, h, w, forms)[0][2]
npsi = math.sqrt(sum(psi[i] ** 2 / w[i] for i in range(h)))
data = []
for D, m in pts.items():
    t = sum(m[i] * psi[i] for i in range(h))
    data.append((-D, t / (sum(m) * npsi), t == 0))
r = math.sqrt(np.mean([(d * a ** 0.25) ** 2 for a, d, z in data if a >= 1000]))
x0, x1, y0, y1 = 50, 385, 52, 255
lx = lambda a: x0 + (math.log(a) - math.log(3)) / (math.log(10000) - math.log(3)) * (x1 - x0)
ymax = max(abs(d) for a, d, z in data)
ly = lambda d: (y0 + y1) / 2 - d / ymax * (y1 - y0) / 2
body = [f'<text x="200" y="18" text-anchor="middle" font-size="11" fill="{INK}">p = 11: displacement along '
        f'psi(11a1), |D| &#8804; 10000</text>']
body.append(f'<line x1="{x0}" y1="{ly(0):.1f}" x2="{x1}" y2="{ly(0):.1f}" stroke="{INK2}" stroke-width="1"/>')
for sgn in (1, -1):
    path = "M" + "L".join(f"{lx(a):.1f},{ly(sgn * 2 * r * a ** -0.25):.1f}"
                          for a in np.exp(np.linspace(math.log(3), math.log(10000), 60)))
    body.append(f'<path d="{path}" fill="none" stroke="{INK2}" stroke-width="1.5" stroke-dasharray="4 3"/>')
for a, d, z in sorted(data, key=lambda t: t[2]):
    body.append(f'<circle cx="{lx(a):.1f}" cy="{ly(d):.1f}" r="{2.6 if z else 1.8}" '
                f'fill="{ORANGE if z else "#257de0"}"/>')
body.append(f'<text x="{x0 - 4}" y="{ly(0) + 3:.1f}" text-anchor="end" font-size="10" fill="{INK2}">0</text>')
for a in (10, 100, 1000, 10000):
    body.append(f'<text x="{lx(a):.1f}" y="{y1 + 16}" text-anchor="middle" font-size="10" fill="{INK2}">{a}</text>')
body.append(f'<text x="{(x0 + x1) / 2}" y="{y1 + 30}" text-anchor="middle" font-size="10" fill="{INK2}">|D| '
            f'(log scale)</text>')
body.append(f'<circle cx="60" cy="34" r="2.6" fill="{ORANGE}"/><text x="66" y="37" font-size="9" fill="{INK}">'
            f't_D = 0: e(D) at the equilibrium</text>')
body.append(f'<circle cx="270" cy="34" r="2" fill="#257de0"/><text x="276" y="37" font-size="9" fill="{INK}">'
            f't_D &#8800; 0</text>')
body.append(f'<text x="384" y="{ly(2 * r * 10000 ** -0.25) - 4:.1f}" text-anchor="end" font-size="9" '
            f'fill="{INK2}">&#177;2r|D|^(-1/4)</text>')
svg(os.path.join(OUT, "gross_points_11.svg"), 400, 300, body)
print(f"wrote gross_points_43.svg ({len(seen)} points) and gross_points_11.svg ({len(data)} points); r = {r:.3f}")
