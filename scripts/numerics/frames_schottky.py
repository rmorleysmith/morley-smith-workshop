"""The Jacobian test for frames: Schottky's form at the period point of the Gaussian E8 (CS-FRAMES §11.16).

A frame (E, V) with E >= 0 gives S = frameGram(E, V): integral, symmetric, symplectic, positive definite.
K = J S has K^2 = -1 and preserves S, so (Z^{2g}, S, K) is a unimodular Gaussian lattice and
A = R^{2g} / Z^{2g} with complex structure K is a principally polarized abelian variety isomorphic to
E_i^g as a variety (Beauville, arXiv:1112.2843, §1). Its period point is

    Z = X + iY,  Y = S22^{-1},  X = S12 S22^{-1}    (S = [[Y + X Y^{-1} X, X Y^{-1}], [Y^{-1} X, Y^{-1}]]),

rational in Q(i) for a frame. Schottky's form J = f4^2 - f8 (f4 = Theta_E8, f8 = Theta_D16+, through the 136 even
theta constants as in schottky_theta.py) vanishes on A_4 exactly on the closure of the Jacobian locus
(Igusa 1981).

Asserted (exact arithmetic only):
 (a) the Lean frame of Hub/GaussianE8.lean: K = J S satisfies K^2 = -1, K^T S K = S; 240 roots; the 60
     complex reflections t_r = s_r s_{Kr} commute with K and preserve S and J; they and K generate a group of
     order 46080 (Beauville's order of Aut(A); by Springer 1974 and Shephard-Todd: the group G31);
 (b) the period point: Y = S22^{-1} positive definite (leading minors), X symmetric, both rational; every
     generator fixes Z exactly in Q(i) under gamma = J t J^{-1};
 (c) on the 136 even characteristics the generators have exactly three orbits, of sizes 120, 6, 10; K fixes
     the 16 characteristics of the orbits 6 and 10 and none of the 120 (Beauville's count of vanishing
     thetanulls for an even lattice of rank 8: 2^{g/2-1}(2^{g/2} - (-1)^{g/4}) = 10);
 (d) if theta^8 is 0 on the orbit of 10, c on the orbit of 6 and c/16 on the orbit of 120, then
     J / f4^2 = 35/81 (Fraction arithmetic).
Printed cross-checks (floats, never asserted): theta^8 on each orbit; J / f4^2 at the E8 point (35/81 =
0.432098765...); J at i 1_4 and at realised frames (zero); J / f4^2 at other E8-type frames of energy 2 I_4.
With --all, every one of the 5760 frames of 2 I_4 (about 25 minutes).
"""
import itertools
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

PI = np.pi


# ---------- theta constants (vectorised version of schottky_theta.py) ----------
def even_chars(g):
    return [(a, b) for a in itertools.product((0, 1), repeat=g) for b in itertools.product((0, 1), repeat=g)
            if sum(x * y for x, y in zip(a, b)) % 2 == 0]


def theta_consts(Z, R):
    g = Z.shape[0]
    pts = np.array(list(itertools.product(range(-R, R + 1), repeat=g)))
    par = pts & 1
    res = {}
    for a in itertools.product((0, 1), repeat=g):
        v = pts + np.array(a) / 2
        t = np.exp(1j * PI * np.einsum('ni,ij,nj->n', v, Z, v))
        for b in itertools.product((0, 1), repeat=g):
            ab = sum(x * y for x, y in zip(a, b))
            if ab % 2:
                continue
            sg = 1 - 2 * ((par @ np.array(b)) % 2)
            res[(a, b)] = (1j ** ab) * np.sum(sg * t)
    return res


def R_for(Z):
    lam = np.linalg.eigvalsh(Z.imag).min()
    R = 1
    while PI * lam * (R - 0.5) ** 2 <= 40:
        R += 1
    return R


def schottky(Z):
    g = Z.shape[0]
    th = theta_consts(Z, R_for(Z))
    f4 = sum(t ** 8 for t in th.values()) / 2 ** g
    f8 = sum(t ** 16 for t in th.values()) / 2 ** g
    return f4 * f4 - f8, f4, th


# ---------- frames ----------
def gram_from_frame(Er, Ei, Vr, Vi):
    g = Er.shape[0]
    I = np.eye(g, dtype=int)
    return np.block([[(Er + Vr) // 2 + I, (Ei - Vi) // 2], [(-Ei - Vi) // 2, (Er - Vr) // 2 + I]])


def Jmat(g):
    Z = np.zeros((g, g), int)
    I = np.eye(g, dtype=int)
    return np.block([[Z, -I], [I, Z]])


def period(S):
    g = S.shape[0] // 2
    Sf = S.astype(float)
    Y = np.linalg.inv(Sf[g:, g:])
    return Sf[:g, g:] @ Y + 1j * Y


G4 = 4
Z2 = np.zeros((2, 2), int)
Ar = np.array([[1, 1], [-1, 1]]); Ai = np.array([[1, 0], [0, -1]])
Er = 2 * np.eye(4, dtype=int); Ei = np.zeros((4, 4), int)
Vr = 2 * np.block([[Z2, Ar], [Ar.T, Z2]]); Vi = 2 * np.block([[Z2, Ai], [Ai.T, Z2]])
S = gram_from_frame(Er, Ei, Vr, Vi)
J = Jmat(4)
I8 = np.eye(8, dtype=int)

# (a) complex structure, roots, complex reflections, the group
K = J @ S
assert (K @ K == -I8).all() and (K.T @ S @ K == S).all() and (K.T @ J @ K == J).all()
Sinv = -J @ S @ J
assert (S @ Sinv == I8).all()
bound = [int(np.floor(np.sqrt(2 * Sinv[i, i]) + 1e-9)) for i in range(8)]
grid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bound], indexing='ij')).reshape(8, -1).T
roots = grid[np.einsum('ni,ij,nj->n', grid, S, grid) == 2]
assert len(roots) == 240


def refl(r):
    return I8 - np.outer(r, r @ S)


gens, seen = [], set()
for r in roots:
    assert r @ S @ (K @ r) == 0
    t = refl(r) @ refl(K @ r)
    if t.tobytes() not in seen:
        seen.add(t.tobytes()); gens.append(t)
assert len(gens) == 60
for t in gens:
    assert (t @ K == K @ t).all() and (t.T @ S @ t == S).all() and (t.T @ J @ t == J).all() and (t @ t == I8).all()
group = {I8.tobytes(): I8}
frontier = [I8]
while frontier:
    new = []
    for x in frontier:
        for t in gens + [K]:
            y = x @ t
            k = y.tobytes()
            if k not in group:
                group[k] = y; new.append(y)
    frontier = new
assert len(group) == 46080
print("(a) K = J S: K^2 = -1, K^T S K = S; 240 roots; 60 complex reflections; with K they generate 46080 elements")

# (b) the period point, exactly
Ss = sp.Matrix(S.tolist())
Y = Ss[4:, 4:].inv(); X = Ss[:4, 4:] * Y
assert X == X.T and all(Y[:k, :k].det() > 0 for k in range(1, 5))
Zs = X + sp.I * Y
Js = sp.Matrix(J.tolist())
for t in gens + [K]:
    gam = Js * sp.Matrix(t.tolist()) * (-Js)
    A_, B_, C_, D_ = gam[:4, :4], gam[:4, 4:], gam[4:, :4], gam[4:, 4:]
    assert sp.simplify(A_ * Zs + B_ - Zs * (C_ * Zs + D_)) == sp.zeros(4, 4)
print("(b) Z = X + iY in M_4(Q(i)), Y > 0, X = X^T; every generator fixes Z exactly")
print("    Z =", Zs.tolist())


# (c) orbits on even characteristics
def char_act(gam, m):
    A_, B_, C_, D_ = gam[:4, :4], gam[:4, 4:], gam[4:, :4], gam[4:, 4:]
    a = np.array(m[0]); b = np.array(m[1])
    na = (D_ @ a - C_ @ b + np.diag(C_ @ D_.T)) % 2
    nb = (-B_ @ a + A_ @ b + np.diag(A_ @ B_.T)) % 2
    return tuple(int(x) for x in na), tuple(int(x) for x in nb)


chars = even_chars(4)
gams = [J @ t @ (-J) for t in gens] + [J @ K @ (-J)]
rem, orbits = set(chars), []
while rem:
    m = rem.pop(); orb = [m]; st = [m]
    while st:
        x = st.pop()
        for gam in gams:
            y = char_act(gam, x)
            assert y in chars
            if y in rem:
                rem.remove(y); orb.append(y); st.append(y)
    orbits.append(orb)
orbits.sort(key=len, reverse=True)
gK = J @ K @ (-J)
assert [len(o) for o in orbits] == [120, 10, 6]
assert [sum(char_act(gK, m) == m for m in o) for o in orbits] == [0, 10, 6]
assert 2 ** (G4 // 2 - 1) * (2 ** (G4 // 2) - (-1) ** (G4 // 4)) == 10
print("(c) orbits on the 136 even characteristics: 120 (K moves all), 10 and 6 (K fixes all)")

# (d) the value of J / f4^2 from the orbit pattern
c, r = Fraction(1), Fraction(1, 16)
s8 = 6 * c + 120 * c * r
s16 = 6 * c * c + 120 * (c * r) ** 2
ratio = 1 - (s16 / 16) / (s8 / 16) ** 2
assert ratio == Fraction(35, 81)
print("(d) theta^8 = (0, c, c/16) on the orbits (10, 6, 120) gives J / f4^2 = 35/81")

# printed cross-checks
Z = period(S)
Jv, f4, th = schottky(Z)
cmax = max(abs(v) ** 8 for v in th.values())
for o in orbits:
    vals = sorted({round(abs(th[m]) ** 8 / cmax, 10) for m in o})
    print(f"    orbit of {len(o)}: theta^8 / c = {vals}")
print(f"    E8 point: J = {Jv.real:.12f}, f4 = {f4.real:.12f}, J/f4^2 = {(Jv / f4 ** 2).real:.15f} (35/81 = {35 / 81:.15f})")
Jv0, f40, _ = schottky(1j * np.eye(4))
print(f"    i 1_4:    J = {abs(Jv0):.2e}, f4 = {f40.real:.12f}")

# other frames of 2 I_4 (enumeration as in frames_gaussian_e8.py)
Gs = [(a, b) for a in range(-1, 2) for b in range(-1, 2)]


def nrm(w): return w[0] * w[0] + w[1] * w[1]


def mulc(w, z): return (w[0] * z[0] + w[1] * z[1], w[1] * z[0] - w[0] * z[1])


def enum(g, target=3):
    W = [[None] * g for _ in range(g)]
    out = []

    def fill(i, k, rem):
        if k == g:
            if rem:
                return
            for j in range(i):
                s = [0, 0]
                for t in range(g):
                    p = mulc(W[i][t], W[j][t]); s[0] += p[0]; s[1] += p[1]
                if s != [0, 0]:
                    return
            if i + 1 == g:
                out.append([row[:] for row in W]); return
            rr = target - sum(nrm(W[i + 1][t]) for t in range(i + 1))
            if rr >= 0:
                fill(i + 1, i + 1, rr)
            return
        for w in Gs:
            if nrm(w) <= rem:
                W[i][k] = w
                if k > i:
                    W[k][i] = w
                fill(i, k + 1, rem - nrm(w))
        W[i][k] = None
        if k > i:
            W[k][i] = None
    fill(0, 0, target)
    return out


frames = enum(4)
assert len(frames) == 5760
step = 1 if "--all" in sys.argv else 96
stats = {True: [], False: []}
for W in frames[::step]:
    Wr = np.array([[W[i][j][0] for j in range(4)] for i in range(4)])
    Wi = np.array([[W[i][j][1] for j in range(4)] for i in range(4)])
    S1 = gram_from_frame(Er, Ei, 2 * Wr, 2 * Wi)
    even = all(S1[k, k] % 2 == 0 for k in range(8))
    Jv1, f41, _ = schottky(period(S1))
    stats[even].append(abs(Jv1 / f41 ** 2) if not even else (Jv1 / f41 ** 2).real)
print(f"    {len(stats[False])} realised frames (odd S): max |J/f4^2| = {max(stats[False]):.2e}")
print(f"    {len(stats[True])} E8-type frames (even S): J/f4^2 in [{min(stats[True]):.15f}, {max(stats[True]):.15f}]")
