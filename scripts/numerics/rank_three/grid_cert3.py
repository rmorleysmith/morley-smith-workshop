"""Grid certificates for sum_m a_m K3(m x) > 0 (RankThree/K3GridCert.lean), K3(y) = int_1^oo log^3 t e^{-yt} dt.

For the rank-three twist E = 37b1 (x) chi_{-139} (conductor 714877 = 37 * 139^2):

* the table of a_n(37b1), n <= M, with the witnesses of TraceTable.checkStep, cross-checked against
  PARI's ellan (the curve is passed by its coefficients);
* the twisted list v_m = (m/139) a_m(37b1), cross-checked against PARI's a_m(E) for the minimal model
  E = [0, -1, 1, -450823, 112971139];
* the constants of GridConst and the boxes of K3GridCert (H_1, ..., H_4 of the positive and negative
  parts) at the grid points, with the same fixed-point integer arithmetic as the Lean definitions;
* the final rational check tailBound3 < certLB3, recomputed with Fractions.

The fixed-point and rational helpers are those of scripts/numerics/rank_two_twist/grid_cert.py.
Floats choose truncation lengths and are printed for orientation only; every number written to
Lean is exact and is re-checked by the kernel.

Run: ~/Math/.venv/bin/python -I grid_cert3.py
"""
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "rank_two_twist"))
import grid_cert as gc  # noqa: E402

LEAN = os.path.normpath(os.path.join(HERE, "..", "..", "..", "tau-track", "TauTrack", "RankThree"))

CASES = {
    "neg139": dict(E0=(0, 1, 1, -23, -50), N=37, q=139, E=(0, -1, 1, -450823, 112971139), M=900),
}

P, D = gc.P, gc.D
vq = gc.vq


def Tq3(l, be, u, h1, h2, h3, h4):
    return l ** 3 * u * h1 + 3 * be * l ** 2 * u ** 2 * h2 + 6 * be ** 2 * l * u ** 3 * h3 + \
        6 * be ** 3 * u ** 4 * h4


def series_float(v, x, M):
    """sum_m v_m K3(m x), K3 by Gauss-Laguerre-free direct quadrature (orientation only)."""
    import numpy as np
    from scipy import integrate
    tot = 0.0
    for m in range(1, M + 1):
        if v[m] == 0:
            continue
        y = m * x
        val, _ = integrate.quad(lambda t: math.log(t) ** 3 * math.exp(-y * t), 1, np.inf, limit=200)
        tot += v[m] * val
    return tot


def run(key, check_pari=True):
    d = CASES[key]
    E0, N, q, E, M = d["E0"], d["N"], d["q"], d["E"], d["M"]
    Np = N * q * q
    tbl, wit, a2 = gc.table(E0, N, M)
    v = [gc.euler_chi(q, m) * tbl[m] for m in range(M + 1)]
    if check_pari:
        import cypari2
        pari = cypari2.Pari()
        an0 = [0] + [int(t) for t in pari.ellan(pari.ellinit(list(E0)), M)]
        anE = [0] + [int(t) for t in pari.ellan(pari.ellinit(list(E)), M)]
        assert an0 == tbl, "base table differs from PARI"
        assert anE == v, "twisted list differs from PARI's a_m(E)"
        assert int(pari.ellglobalred(pari.ellinit(list(E)))[0]) == Np
        print("PARI: tables agree, conductor", Np)
    A = max(abs(t) for t in v)
    s = Fr(math.isqrt(Np << (2 * gc.SBITS)), 2 ** gc.SBITS)
    s2 = s + Fr(1, 2 ** gc.SBITS)
    assert s * s <= Np <= s2 * s2
    ul = gc.floor_dyadic(s / (2 * gc.PI_HI), 64)
    uh = gc.ceil_dyadic(s2 / (2 * gc.PI_LO), 64)
    th = 2 * gc.PI_HI / (D * s)
    tl = 2 * gc.PI_LO / (D * s2)
    assert th <= 1
    wl = math.floor((gc.exp_taylor(-th, gc.NEXP) - gc.exp_err(-th, gc.NEXP)) * 2 ** P)
    wh = math.ceil((gc.exp_taylor(-tl, gc.NEXP) + gc.exp_err(-tl, gc.NEXP)) * 2 ** P)
    LR = []
    for k in range(D):
        y = 1 - 1 / Fr(D + k, D)
        S, Er = gc.log_series(y, gc.NLOG), gc.log_err(y, gc.NLOG)
        LR.append((gc.floor_dyadic(S - Er, gc.LOGBITS), gc.ceil_dyadic(S + Er, gc.LOGBITS)))
    x = 2 * math.pi / math.sqrt(Np)
    J = math.ceil(math.log2(60 / x))
    G = J * D
    zh0 = gc.pow_up(wh, 64, gc.gexp(0))
    assert zh0 < 2 ** P
    inv = -(-(2 ** (2 * P)) // (2 ** P - zh0))
    vs = v[1:]
    boxes, ns = [], []
    for j in range(G + 1):
        e = gc.gexp(j)
        zl, zh = gc.pow_dn(wl, 64, e), gc.pow_up(wh, 64, e)
        assert zh < 2 ** P and 2 ** (2 * P) <= (2 ** P - zh) * inv
        n = M
        zf = zh / 2 ** P
        for k in range(1, M):
            if A * zf ** (k + 1) * (inv / 2 ** P) < 2.0 ** -40:
                n = k
                break
        R = 0 if n == M else gc.mul_up(gc.mul_up(A << P, gc.pow_up(zh, 64, n + 1)), inv)
        box = {}
        for b, tag in ((True, "p"), (False, "n")):
            for sx in (1, 2, 3, 4):
                box[f"{tag}{sx}l"] = gc.horner(sx, b, zl, vs, 1, n, False)
                box[f"{tag}{sx}h"] = gc.horner(sx, b, zh, vs, 1, n, True) + R
        boxes.append(box)
        ns.append(n)

    def lam(j, l2, idx):
        return (j // D) * l2 + LR[j % D][idx]

    def gq(j):
        return Fr(gc.gexp(j), D)

    def bx(i, tag, b):
        return [vq(boxes[i][f"{tag}{sx}{b}"]) for sx in (1, 2, 3, 4)]

    low = up = Fr(0)
    for i in range(G):
        be = (lam(i + 1, gc.L2_LO, 0) - lam(i, gc.L2_LO, 0)) / (gq(i + 1) - gq(i))
        low += Tq3(lam(i, gc.L2_LO, 0), be, ul, *bx(i, "p", "l")) - \
            Tq3(lam(i + 1, gc.L2_LO, 0), be, uh, *bx(i + 1, "p", "h"))
        bt = 1 / gq(i + 1)
        up += Tq3(lam(i + 1, gc.L2_HI, 1) - 1 + gq(i) / gq(i + 1), bt, uh, *bx(i, "n", "h")) - \
            Tq3(lam(i + 1, gc.L2_HI, 1), bt, ul, *bx(i + 1, "n", "l"))
    tail = Tq3(lam(G, gc.L2_HI, 1), 1 / gq(G), uh, *bx(G, "n", "h"))
    cert = low - (up + tail)
    q1 = gc.pow_up(wh, 64, D)
    qM = gc.pow_up(wh, 64, D * (M + 1))
    tb = 6 * 1 * uh ** 4 * vq(qM) / ((M + 1) ** 2 * (1 - vq(q1)))
    print(f"{key}: N'={Np} x={x:.9f} M={M} A={A} J={J} G={G} low={float(low):.3f} "
          f"up={float(up):.3f} tail={float(tail):.4f} certLB={float(cert):.3f} "
          f"tailBound={float(tb):.3f} sum ns={sum(ns)}")
    assert tb < cert
    return dict(key=key, d=d, Np=Np, tbl=tbl, wit=wit, a2=a2, v=v, A=A, s=s, s2=s2, ul=ul, uh=uh,
                wl=wl, wh=wh, LR=LR, J=J, G=G, inv=inv, boxes=boxes, ns=ns, x=x)


if __name__ == "__main__":
    R = run("neg139")
    if "--float" in sys.argv:
        S = series_float(R["v"], R["x"], R["d"]["M"])
        print(f"sum a_m K3(m x) ~ {S:.4f}, L'''(1)/6 ~ {2 * R['x'] * S / 6:.6f}")
