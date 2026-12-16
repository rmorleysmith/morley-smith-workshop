"""Coefficient tables and grid certificates for sum_m a_m K(m x) > 0 (RankTwoTwist/GridCert.lean).

For a twist E = E0 (x) chi_{-q} of a curve E0 of prime conductor N, x = 2 pi / sqrt(N q^2):

* the table of a_n(E0), n <= M, with the witnesses of TraceTable.checkStep (a_p by Legendre sums
  with Euler's criterion, exactly as the Lean definition `traceLeg`), cross-checked against PARI;
* the twisted list v_m = (m/q) a_m(E0), cross-checked against PARI's a_m(E) for the given model E;
* the constants of GridConst (sqrt bounds, 1/x, e^{-x/D}, logs) as exact rationals;
* the boxes of GridCert at the grid points g_j = 2^(j div D) (D + j mod D)/D, computed with the
  same fixed-point integer arithmetic as the Lean definitions (powDn, powUp, hornerDn, hornerUp);
* the final rational check tailBound < certLB, recomputed with Fractions.

Floats are used only to choose truncation lengths. Every number written to Lean is exact and is
re-checked by the kernel.

Run: ~/Math/.venv/bin/python -I grid_cert.py <pair>   (pair: 19m83, 11m47, ...; writes Lean files)
"""
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.normpath(os.path.join(HERE, "..", "..", "..", "tau-track", "TauTrack", "RankTwoTwist"))

# base curve E0 (integral, conductor N), q, the twist model E (Cremona's minimal model), M
PAIRS = {
    "19m83": dict(E0=(0, 1, 1, -9, -15), N=19, q=83, E=(0, 1, 1, -64297, 6654710), M=450),
    "11m47": dict(E0=(0, -1, 1, -10, -20), N=11, q=47, E=(0, -1, 1, -22826, 2411880), M=180),
    "11m103": dict(E0=(0, -1, 1, -10, -20), N=11, q=103, E=(0, 1, 1, -109626, 25268182), M=420),
    "67m83": dict(E0=(0, 1, 1, -12, -21), N=67, q=83, E=(0, 1, 1, -84964, 9506756), M=1050),
    "67m131": dict(E0=(0, 1, 1, -12, -21), N=67, q=131, E=(0, 1, 1, -211652, 37418448), M=1700),
    "109m59": dict(E0=(1, -1, 0, -8, -7), N=109, q=59, E=(1, -1, 1, -28501, 1861954), M=820),
    "109m67": dict(E0=(1, -1, 0, -8, -7), N=109, q=67, E=(1, -1, 1, -36754, 2725454), M=1050),
}

P = 64          # fixed point scale 2^P
D = 8           # grid points per octave
NEXP = 12       # Taylor terms for exp
NLOG = 70       # series terms for log
LOGBITS = 64    # dyadic rounding of the log enclosures
SBITS = 40      # dyadic rounding of sqrt(N')
PI_LO = Fr(314159265358979323846, 10 ** 20)
PI_HI = Fr(314159265358979323847, 10 ** 20)
L2_LO = Fr(6931471803, 10 ** 10)
L2_HI = Fr(6931471808, 10 ** 10)


def b_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    return b2, b4, b6


def euler_chi(q, n):
    """GrossPrime.eulerChi."""
    r = n % q
    if r == 0:
        return 0
    return 1 if pow(r, q // 2, q) == 1 else -1


def trace_leg(b2, b4, b6, p):
    """TraceTable.traceLeg: -sum_x eulerChi p (((4x + b2)x + 2b4)x + b6 mod p)."""
    c3, c2, c1, c0 = 4 % p, b2 % p, (2 * b4) % p, b6 % p
    return -sum(euler_chi(p, (((c3 * x + c2) * x + c1) * x + c0) % p) for x in range(p))


def count_affine(a, p):
    a1, a2, a3, a4, a6 = a
    return sum(1 for x in range(p) for y in range(p)
               if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0)


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def factor(n):
    f, p = [], 2
    while n > 1:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            f.append((p, e))
        p += 1
    return f


def table(E0, N, M):
    """The table a_n(E0), n <= M, and the witnesses of TraceTable.checkStep."""
    b2, b4, b6 = b_invariants(E0)
    a2 = 2 + 1 - (count_affine(E0, 2) + 1)
    tbl = [0] * (M + 1)
    wit = [(0, 0, 0)] * (M + 1)
    tbl[1] = 1
    for n in range(2, M + 1):
        f = factor(n)
        if len(f) == 1:
            p, k = f[0]
            wit[n] = (1, p, k)
            if k == 1:
                tbl[n] = a2 if p == 2 else trace_leg(b2, b4, b6, p)
            elif p == N:
                tbl[n] = tbl[p] * tbl[p ** (k - 1)]
            else:
                tbl[n] = tbl[p] * tbl[p ** (k - 1)] - p * tbl[p ** (k - 2)]
        else:
            p, k = f[0]
            a, b = p ** k, n // p ** k
            wit[n] = (0, a, b)
            tbl[n] = tbl[a] * tbl[b]
    return tbl, wit, a2


# ---------------------------------------------------------------- fixed point, as in GridFixed

def mul_dn(a, b):
    return a * b >> P


def mul_up(a, b):
    return (a * b >> P) + 1


def pow_dn(z, f, e):
    if f == 0:
        return 0
    if e == 0:
        return 1 << P
    h = pow_dn(z, f - 1, e // 2)
    return mul_dn(mul_dn(h, h), z) if e % 2 == 1 else mul_dn(h, h)


def pow_up(z, f, e):
    if f == 0:
        return 1 << P
    if e == 0:
        return 1 << P
    h = pow_up(z, f - 1, e // 2)
    return mul_up(mul_up(h, h), z) if e % 2 == 1 else mul_up(h, h)


def part(b, v):
    return max(v, 0) if b else max(-v, 0)


def coef_dn(s, b, v, m):
    return (part(b, v) << P) // m ** s


def coef_up(s, b, v, m):
    pv = part(b, v)
    return 0 if pv == 0 else ((pv << P) // m ** s) + 1


def horner(s, b, z, vs, m, k, up):
    acc = 0
    for i in range(min(k, len(vs)) - 1, -1, -1):
        if up:
            acc = mul_up(z, coef_up(s, b, vs[i], m + i) + acc)
        else:
            acc = mul_dn(z, coef_dn(s, b, vs[i], m + i) + acc)
    return acc


def gexp(j):
    return 2 ** (j // D) * (D + j % D)


# ---------------------------------------------------------------- rationals, as in GridConst

def exp_taylor(t, n):
    return sum(t ** i / math.factorial(i) for i in range(n))


def exp_err(t, n):
    return abs(t) ** n * Fr(n + 1, math.factorial(n) * n)


def log_series(y, n):
    return sum(y ** (i + 1) / (i + 1) for i in range(n))


def log_err(y, n):
    return y ** (n + 1) / (1 - y)


def floor_dyadic(r, bits):
    return Fr(math.floor(r * 2 ** bits), 2 ** bits)


def ceil_dyadic(r, bits):
    return Fr(math.ceil(r * 2 ** bits), 2 ** bits)


def vq(a):
    return Fr(a, 2 ** P)


def Tq(l, be, u, h1, h2, h3):
    return l * l * u * h1 + 2 * be * l * u * u * h2 + 2 * be * be * u ** 3 * h3


def run(key):
    d = PAIRS[key]
    E0, N, q, E, M = d["E0"], d["N"], d["q"], d["E"], d["M"]
    Np = N * q * q
    tbl, wit, a2 = table(E0, N, M)
    v = [euler_chi(q, m) * tbl[m] for m in range(M + 1)]
    try:
        import cypari2
        pari = cypari2.Pari()
        an0 = [0] + [int(t) for t in pari.ellan(pari.ellinit(list(E0)), M)]
        anE = [0] + [int(t) for t in pari.ellan(pari.ellinit(list(E)), M)]
        assert an0 == tbl, "base table differs from PARI"
        assert anE == v, "twisted list differs from PARI's a_m(E)"
        assert int(pari.ellglobalred(pari.ellinit(list(E)))[0]) == Np
        print("PARI: tables agree, conductor", Np)
    except ImportError:
        print("cypari2 not available: PARI cross-check skipped")
    A = max(abs(t) for t in v)
    # constants
    s = Fr(math.isqrt(Np << (2 * SBITS)), 2 ** SBITS)
    s2 = s + Fr(1, 2 ** SBITS)
    assert s * s <= Np <= s2 * s2
    ul = floor_dyadic(s / (2 * PI_HI), 64)
    uh = ceil_dyadic(s2 / (2 * PI_LO), 64)
    th = 2 * PI_HI / (D * s)
    tl = 2 * PI_LO / (D * s2)
    assert th <= 1
    wl = math.floor((exp_taylor(-th, NEXP) - exp_err(-th, NEXP)) * 2 ** P)
    wh = math.ceil((exp_taylor(-tl, NEXP) + exp_err(-tl, NEXP)) * 2 ** P)
    LR = []
    for k in range(D):
        y = 1 - 1 / Fr(D + k, D)
        S, Er = log_series(y, NLOG), log_err(y, NLOG)
        LR.append((floor_dyadic(S - Er, LOGBITS), ceil_dyadic(S + Er, LOGBITS)))
    x = 2 * math.pi / math.sqrt(Np)
    J = math.ceil(math.log2(45 / x))
    G = J * D
    # grid points
    zh0 = pow_up(wh, 64, gexp(0))
    assert zh0 < 2 ** P
    inv = -(-(2 ** (2 * P)) // (2 ** P - zh0))
    vs = v[1:]
    boxes, ns = [], []
    for j in range(G + 1):
        e = gexp(j)
        zl, zh = pow_dn(wl, 64, e), pow_up(wh, 64, e)
        assert zh < 2 ** P and 2 ** (2 * P) <= (2 ** P - zh) * inv
        n = M
        zf = zh / 2 ** P
        for k in range(1, M):
            if A * zf ** (k + 1) * (inv / 2 ** P) < 2.0 ** -40:
                n = k
                break
        R = 0 if n == M else mul_up(mul_up(A << P, pow_up(zh, 64, n + 1)), inv)
        box = {}
        for b, tag in ((True, "p"), (False, "n")):
            for sx in (1, 2, 3):
                box[f"{tag}{sx}l"] = horner(sx, b, zl, vs, 1, n, False)
                box[f"{tag}{sx}h"] = horner(sx, b, zh, vs, 1, n, True) + R
        boxes.append(box)
        ns.append(n)

    def lam(j, l2, idx):
        return (j // D) * l2 + LR[j % D][idx]

    def gq(j):
        return Fr(gexp(j), D)

    def bx(i, k):
        return vq(boxes[i][k])

    low = up = Fr(0)
    for i in range(G):
        be = (lam(i + 1, L2_LO, 0) - lam(i, L2_LO, 0)) / (gq(i + 1) - gq(i))
        low += Tq(lam(i, L2_LO, 0), be, ul, bx(i, "p1l"), bx(i, "p2l"), bx(i, "p3l")) - \
            Tq(lam(i + 1, L2_LO, 0), be, uh, bx(i + 1, "p1h"), bx(i + 1, "p2h"), bx(i + 1, "p3h"))
        bt = 1 / gq(i + 1)
        up += Tq(lam(i + 1, L2_HI, 1) - 1 + gq(i) / gq(i + 1), bt, uh, bx(i, "n1h"), bx(i, "n2h"),
                 bx(i, "n3h")) - \
            Tq(lam(i + 1, L2_HI, 1), bt, ul, bx(i + 1, "n1l"), bx(i + 1, "n2l"), bx(i + 1, "n3l"))
    tail = Tq(lam(G, L2_HI, 1), 1 / gq(G), uh, bx(G, "n1h"), bx(G, "n2h"), bx(G, "n3h"))
    cert = low - (up + tail)
    q1 = pow_up(wh, 64, D)
    qM = pow_up(wh, 64, D * (M + 1))
    tb = 2 * 1 * uh ** 3 * vq(qM) / ((M + 1) * (1 - vq(q1)))
    print(f"{key}: N'={Np} x={x:.6f} M={M} A={A} J={J} G={G} low={float(low):.3f} "
          f"up={float(up):.3f} tail={float(tail):.4f} certLB={float(cert):.3f} tailBound={float(tb):.3f} "
          f"sum ns={sum(ns)}")
    assert tb < cert
    return dict(key=key, d=d, Np=Np, tbl=tbl, wit=wit, a2=a2, v=v, A=A, s=s, s2=s2, ul=ul, uh=uh,
                wl=wl, wh=wh, LR=LR, J=J, G=G, inv=inv, boxes=boxes, ns=ns)


if __name__ == "__main__":
    for key in sys.argv[1:]:
        run(key)
