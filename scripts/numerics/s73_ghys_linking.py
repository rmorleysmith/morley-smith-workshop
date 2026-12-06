r"""S73 §9.4 (F4, stage 5): Ghys's modular knots against the corpus's Rademacher function.

A unimodular lattice L = g Z^2 (g in SL(2, R); columns read as complex numbers w1, w2) maps to
(a, b) = (G4, G6)(L) up to positive constants, i.e. (w1^-4 E4(tau), w1^-6 E6(tau)) with tau = w2/w1.
The image misses the cusp curve a^3 = b^2 (Delta != 0). Weighted rescaling (s^4 a, s^6 b), s > 0,
lands on S^3, and the cusp curve meets S^3 in the trefoil (rho^2 e^{2i th}, rho^3 e^{3i th}),
rho^4 + rho^6 = 1 ([Lean] S73/HopfFlow: disc_orbit). This is SL(2, Z)\SL(2, R) = S^3 minus the
trefoil (Milnor, after Quillen).

The geodesic flow is g -> diag(e^{t/2}, e^{-t/2}) g. For hyperbolic A in SL(2, Z) with tr A > 2,
write A = P diag(lam, 1/lam) P^-1 and g0 = P^-1. Then the orbit of g0 closes at T = 2 log lam,
and this closed orbit is the modular knot k_A.

Ghys (ICM 2006, "Knots and dynamics", Thm 3.15): lk(k_A, trefoil) = Psi(A), Rademacher's
function Psi(A) = Phi(A) - 3 sgn(c(a + d)), with Phi the corpus's rademacherPhi
([Lean] S54/Rademacher.lean).

Checks:
 (1) exact: Psi(A) by Dedekind sums (fractions), and Psi of a positive word in
     L = (1 1; 0 1), R = (1 0; 1 1) equals #L - #R for every word tested;
 (2) float, printed, not asserted: the Gauss linking integral of k_A with the trefoil in S^3
     (after a stereographic projection), and the winding number of arg Delta along k_A
     (the Milnor fibre arg(a^3 - b^2) = const is a Seifert surface of the trefoil, Ghys's route).
Run: ~/Math/.venv/bin/python scripts/numerics/s73_ghys_linking.py
"""
import itertools
from fractions import Fraction as F

import numpy as np


def saw(q):
    if q.denominator == 1:
        return F(0)
    return q - (q.numerator // q.denominator) - F(1, 2)


def ded(d, c):
    return sum(saw(F(r, c)) * saw(F(d * r, c)) for r in range(1, c))


def sgn(v):
    return (v > 0) - (v < 0)


def phi(g):
    (a, b), (c, d) = g
    if c == 0:
        return F(b, d)
    return F(a + d, c) - 12 * sgn(c) * ded(d, abs(c))


def psi(g):
    (a, b), (c, d) = g
    return phi(g) - 3 * sgn(c * (a + d))


def mul(g, h):
    (a, b), (c, d) = g
    (e, f), (k, l) = h
    return ((a * e + b * k, a * f + b * l), (c * e + d * k, c * f + d * l))


Lm = ((1, 1), (0, 1))
Rm = ((1, 0), (1, 1))


def word(ws):
    g = ((1, 0), (0, 1))
    for ch in ws:
        g = mul(g, Lm if ch == 'L' else Rm)
    return g


# (1) exact: Psi = #L - #R on positive words containing both letters
count = 0
for n in range(2, 9):
    for ws in itertools.product('LR', repeat=n):
        if 'L' in ws and 'R' in ws:
            g = word(ws)
            assert psi(g) == ws.count('L') - ws.count('R'), (ws, psi(g))
            count += 1
print(f"(1) Psi(word) = #L - #R for all {count} positive words of length 2..8 with both letters "
      "[exact]")

# (2) the modular knot in S^3
NQ = 40
nn = np.arange(1, NQ + 1)
sig3 = np.array([sum(d**3 for d in range(1, k + 1) if k % d == 0) for k in nn], float)
sig5 = np.array([sum(d**5 for d in range(1, k + 1) if k % d == 0) for k in nn], float)


def reduce_basis(w1, w2):
    """Gauss reduction of an oriented basis (Im(w2/w1) > 0); the lattice is unchanged."""
    for _ in range(200):
        m = np.round((w2 / w1).real)
        w2 = w2 - m * w1
        if abs(w2) < abs(w1) - 1e-15:
            w1, w2 = w2, -w1
        else:
            return w1, w2
    raise RuntimeError("reduction did not terminate")


def g4g6(w1, w2):
    w1, w2 = reduce_basis(w1, w2)
    tau = w2 / w1
    q = np.exp(2j * np.pi * tau * nn)
    e4 = 1 + 240 * (sig3 * q).sum()
    e6 = 1 - 504 * (sig5 * q).sum()
    return e4 / w1**4, e6 / w1**6


def to_sphere(a, b):
    """The s > 0 with s^8|a|^2 + s^12|b|^2 = 1, applied with weights (4, 6)."""
    c2, c3 = abs(a)**2, abs(b)**2
    u = 1.0 / np.sqrt(c2 + c3)
    for _ in range(60):                       # Newton on f(u) = c2 u^2 + c3 u^3 - 1, u = s^4
        u -= (c2 * u**2 + c3 * u**3 - 1) / (2 * c2 * u + 3 * c3 * u**2)
    s = u**0.25
    return s**4 * a, s**6 * b


def knot(A, N=4000):
    M = np.array(A, float)
    ev, P = np.linalg.eig(M)
    order = np.argsort(-ev.real)
    ev, P = ev.real[order], P.real[:, order]
    if np.linalg.det(P) < 0:
        P[:, 1] *= -1
    P /= np.sqrt(np.linalg.det(P))
    g0 = np.linalg.inv(P)
    T = 2 * np.log(ev[0])
    pts, dl = [], []
    for t in np.linspace(0, T, N, endpoint=False):
        g = np.diag([np.exp(t / 2), np.exp(-t / 2)]) @ g0
        w1, w2 = g[0, 0] + 1j * g[1, 0], g[0, 1] + 1j * g[1, 1]
        a, b = g4g6(w1, w2)
        pts.append(to_sphere(a, b))
        dl.append(a**3 - b**2)
    return np.array(pts), np.array(dl)


def trefoil(N=2000):
    rho = 1.0
    for _ in range(60):
        rho -= (rho**4 + rho**6 - 1) / (4 * rho**3 + 6 * rho**5)
    th = np.linspace(0, 2 * np.pi, N, endpoint=False)
    return np.stack([rho**2 * np.exp(2j * th), rho**3 * np.exp(3j * th)], 1)


POLE = np.array([0.31 + 0.47j, -0.62 + 0.55j])
POLE /= np.linalg.norm(POLE)


def project(Z):
    """Stereographic projection of S^3 from POLE, after a unitary map sending POLE to (0, i)."""
    p1, p2 = POLE
    U = np.array([[np.conj(p2), -np.conj(p1)], [p1, p2]])   # rows orthonormal, U POLE = (0, 1)
    W = Z @ U.T
    W[:, 1] *= 1j                                       # pole now at (0, i)
    x1, x2, x3, x4 = W[:, 0].real, W[:, 0].imag, W[:, 1].real, W[:, 1].imag
    return np.stack([x1, x2, x3], 1) / (1 - x4)[:, None]


def gauss_link(P, Q):
    dP = np.roll(P, -1, 0) - P
    dQ = np.roll(Q, -1, 0) - Q
    mP, mQ = P + dP / 2, Q + dQ / 2
    tot = 0.0
    for i in range(0, len(mP), 500):
        D = mP[i:i + 500, None, :] - mQ[None, :, :]
        cr = np.cross(dP[i:i + 500, None, :], dQ[None, :, :])
        tot += ((D * cr).sum(-1) / np.linalg.norm(D, axis=-1)**3).sum()
    return tot / (4 * np.pi)


TRE = trefoil(8000)
K = project(TRE)
print("(2) modular knots: Psi exact; Gauss lk and arg-Delta winding are floats (not asserted)")
print(f"{'word':>8} {'A':>18} {'Psi':>4} {'wind arg Delta':>15} {'Gauss lk':>9} "
      f"{'closest approach':>17}")
for ws in ['LR', 'LLR', 'LRR', 'LLRR', 'LLLR', 'LRRR', 'LLLRR', 'LRLRR', 'LLRLR', 'LLLLR',
           'LRRRRR']:
    A = word(ws)
    pts, dl = knot(A, 8000)
    wind = np.diff(np.unwrap(np.angle(np.append(dl, dl[0])))).sum() / (2 * np.pi)
    near = min(np.linalg.norm(pts[i:i + 500, None, :] - TRE[None, ::4, :], axis=-1).min()
               for i in range(0, len(pts), 500))
    lk = gauss_link(project(pts), K)
    print(f"{ws:>8} {str(A):>18} {int(psi(A)):>4} {wind:>15.4f} {lk:>9.4f} {near:>17.1e}")
print("The arg-Delta winding is the intersection number with the Milnor fibre arg(a^3 - b^2) = 0,")
print("a Seifert surface of the trefoil. The Gauss integral is resolved when the closest approach")
print("is well above the sampling step; long runs of L or R take the knot deep into the cusp,")
print("which in S^3 is a thin neighbourhood of the trefoil.")
