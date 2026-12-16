"""Stage 0 exact verification script for T011: Heegner points beyond genus one and strong BSD for 37b1.

Verifies in exact integer/rational/PARI arithmetic (with high-precision numerical checks only where
inherently transcendental, i.e. locating the non-cuspidal pole P in H):

1. Geometry of phi : X_0(37) -> 37b1 = [0, 1, 1, -23, -50]:
   - non-cuspidal pole P = 1/2 + 0.039635999889406...i, j(P) = j_0 = -7*137^3*2083^3,
     j(37*P) = -7*11^3 (neither a rational CM j-invariant), t(P) = (eta(P)/eta(37*P))^2 = -1,
     (x_a(P), y_a(P)) = (6, 14) on 37a1;
   - pole orders at infinity of x_b (-2), y_b (-3), t (-3), A_t = x_b*(t+1)^2 (-8),
     C_t = y_b*(t+1)^3 (-12);
   - Fricke-Bezout identity (37/t)*(t + 1) - (37/t + 1) = 36 in IsGamma0Fn 37 Z.

2. Exact modular-form certificates on Gamma_0(37) (using only theta_A, theta_B, theta_C, E_4, and
   eta_{a, 12-a} = eta(z)^{2a} eta(37z)^{24-2a}):
   - M_A = x_b * (t + 1)^2 * eta_{9,3} in M_12(Gamma_0(37)), certified via
     F * (D_A * M_A) = D_A * G * (eta_{11,1} + 2*eta_{10,2} + eta_{9,3}) in M_16 (Sturm bound 50),
     checked to q^90 and by Kronecker base-B certificate;
   - M_C = (2*y_b + 1) * (t + 1)^3 * eta_{8,4} in M_12(Gamma_0(37)), certified via
     F^2 * phi_b * (D_C * M_C) = 2 * D_C * h * (eta_{11,1} + 3*eta_{10,2} + 3*eta_{9,3} + eta_{8,4})
     in M_22 (Sturm bound 69), checked to q^90 and by Kronecker certificate;
   - Weight-24 relation pinning x_b(tau_Q) from X37(tau_Q) = 0 and t(tau_Q) = 3 - 2*sqrt(-7)
     (Sturm bound 76), checked to q^90 and by Kronecker certificate.

3. Base point y_K over K = Q(sqrt(-7)) and (h5) saturation:
   - y_K = ((-27 - sqrt(-7))/8, (-31 + 3*sqrt(-7))/16) on 37b1, infinite order,
     y_K + conj(y_K) = (8, 18) = T_0, y_K - conj(y_K) = (-92/7, -1/2 - 1591*sqrt(-7)/98);
   - Minimal twist model Emin = [0, -1, 1, -1143, 14790] of 37b1^(-7), disc = 7^6 * 37^3,
     torsion = 1 via #Emin(F_3) = 5 and #Emin(F_19) = 22 (gcd(15, 418) = 1),
     P_min = (90, -796) = 2 * G_0 with G_0 = (16, 18);
   - DupBounds (eps = disc, n_0 = 3 via global SOS, K = 1486219), bound |X| <= 3380 for n >= 3,
     20-modulus QR sieve on [-38, 3400] leaving only {16, 90}.

4. Phi_2(j_0, Y) arithmetic checks (as specified in T011 Stage 0):
   - irreducible over Q, Galois group S_3, squarefree disc -5, splitting field Q(E_0[2]);
   - irreducible mod l for good l < 10000 exactly when a_l(E_0) is odd, never at supersingular l;
   - Phi_2(-3375, -3375) = 0 (2-neighbour of j(tau_K) = -3375 over Q(sqrt(-7)));
   - Q(sqrt(-5)) is not Q(sqrt(-7)), Q(sqrt(p*)) or Q(sqrt(-7*p*)) for any prime p.

5. Sha[2](37b1) = 0 and Sha[3](37b1) = 0 via 37b3 = [0, 1, 1, -3, 1]:
   - Velu 3-isogeny phi : 37b3 -> 37b1 with kernel <(1, 0)> hits [0, 1, 1, -23, -50] on the nose;
   - c_37(37b3) = 1 (I_1 via C = (1, 28, 0, 18)), c_37(37b1) = 3 (I_3 via (1, 8, 0, 18)),
     3 | 36 and 3^12 == 10 != 1 (mod 37);
   - 2-division field of 37b3 = Cubic148 (theta^3 - 4*theta + 2 = 0) via theta = 14 - 14*T - 8*T^2,
     w_1 = -1 + 3*theta - 2*theta^2 with exact inverse 33 - 5*theta - 9*theta^2,
     real-root cut at e_1 in (-2.45, -2.43), and exhaustive ZMod 4 obstruction.

6. Stretch check: Q(sqrt(-11)) base point ((-65 - 5*sqrt(-11))/18, (-95 + 10*sqrt(-11))/27).

Run: ~/Math/.venv/bin/python scripts/numerics/heegner_denom_37b1.py
"""

from fractions import Fraction as Fr
from math import gcd, isqrt, lcm
import numpy as np
import sympy as sp
from sympy import QQ, ilcm, Rational, factorint, integer_nthroot
from sympy.polys.matrices import DomainMatrix
import cypari2

gp = cypari2.Pari()
gp.allocatemem(10**9)
gp.set_real_precision(50)

# ============================================================================
# Section 1: Geometry of X_0(37) -> 37b1 and the pole P
# ============================================================================
print("=== 1. Geometry of X_0(37) -> 37b1 and pole P ===")

j0 = -7 * (137**3) * (2083**3)
j37P = -7 * (11**3)
assert j0 == -162677523113838677
assert j37P == -9317

CM_J = [
    0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000,
]
assert j0 not in CM_J and j37P not in CM_J

# Refine tau_P via Newton on j(37*tau) = -7*11^3
gp("f_P(z) = ellj(37*z) + 7*11^3;")
gp("tauP = 1/2 + 0.0396359998894063*I;")
gp("for(k=1, 8, d=(f_P(tauP+1e-20)-f_P(tauP-1e-20))/2e-20; tauP = tauP - f_P(tauP)/d);")
err_j0 = abs(complex(gp(f"ellj(tauP) - ({j0})")))
err_j37 = abs(complex(gp(f"ellj(37*tauP) - ({j37P})")))
tP = complex(gp("(eta(tauP,1)/eta(37*tauP,1))^2"))
assert err_j0 < 1e-30, f"j(tauP) error: {err_j0}"
assert err_j37 < 1e-40, f"j(37*tauP) error: {err_j37}"
assert abs(tP - (-1.0)) < 1e-40, f"t(tauP) = {tP}"
print(f"  j(P) = {j0}, j(37P) = {j37P} (not CM), t(P) = -1 (err {abs(tP+1):.1e})")

# Algebraic check: at t = -1, sigma = t + 37/t = -38, 37a1 gives (x - 6)(x^2 - 19x + 330) = 0
x_sym = sp.Symbol("x")
assert sp.expand((44 - 5 * x_sym) ** 2 + (44 - 5 * x_sym) - x_sym**3 + x_sym) == sp.expand(
    -(x_sym - 6) * (x_sym**2 - 19 * x_sym + 330)
)
assert 14**2 + 14 == 6**3 - 6
# Fricke-Bezout identity: (37/t)*(t + 1) - (37/t + 1) = 36
t_sym = sp.Symbol("t")
assert sp.simplify((37 / t_sym) * (t_sym + 1) - (37 / t_sym + 1) - 36) == 0
print("  Fricke-Bezout: (37/t)*(t + 1) - (37/t + 1) = 36 verified; (x_a(P), y_a(P)) = (6, 14)")

# ============================================================================
# Section 2: Modular forms on Gamma_0(37) and Sturm / Kronecker certificates
# ============================================================================
print("=== 2. Modular forms on Gamma_0(37) and Sturm / Kronecker certificates ===")

NMAX = 105
GRAMS = {
    "A": [[2, 0, 1, 1], [0, 4, -1, -2], [1, -1, 10, 1], [1, -2, 1, 20]],
    "B": [[4, 1, -1, -1], [1, 6, -3, 2], [-1, -3, 8, 4], [-1, 2, 4, 14]],
    "C": [[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]],
    "D": [[4, -1, -1, 0], [-1, 4, 2, 1], [-1, 2, 6, -2], [0, 1, -2, 20]],
}


def theta_series(G, M):
    G = np.array(G, dtype=np.int64)
    Gi = np.linalg.inv(G.astype(float))
    bound = [int(np.floor(np.sqrt(2 * M * Gi[i, i]) + 1e-9)) for i in range(4)]
    axes = [np.arange(-b, b + 1, dtype=np.int64) for b in bound]
    r = np.zeros(M + 1, dtype=np.int64)
    for v0 in axes[0]:
        V = np.stack(
            np.meshgrid(np.array([v0]), axes[1], axes[2], axes[3], indexing="ij"), -1
        ).reshape(-1, 4)
        Q = np.einsum("ni,ij,nj->n", V, G, V) // 2
        Q = Q[Q <= M]
        r += np.bincount(Q, minlength=M + 1)[: M + 1]
    return [int(c) for c in r]


def mul(a, b, n=NMAX):
    c = [0] * (n + 1)
    for i, x in enumerate(a[: n + 1]):
        if x:
            for j in range(min(n + 1 - i, len(b))):
                c[i + j] += x * b[j]
    return c


def pow_s(a, k, n=NMAX):
    res = [1] + [0] * n
    for _ in range(k):
        res = mul(res, a, n)
    return res


def euler(d, k, n=NMAX):
    s = [1] + [0] * n
    for _ in range(k):
        for m in range(1, n + 1):
            if d * m > n:
                break
            for j in range(n, d * m - 1, -1):
                s[j] -= s[j - d * m]
    return s


def inv_series(a, n=NMAX):
    assert a[0] == 1
    b = [1] + [0] * n
    for k in range(1, n + 1):
        b[k] = -sum(a[i] * b[k - i] for i in range(1, k + 1))
    return b


def shift(a, k, n=NMAX):
    return ([0] * k + a)[: n + 1]


def sigma(k, m):
    return sum(d**k for d in range(1, m + 1) if m % d == 0)


def D_op(a):
    return [i * x for i, x in enumerate(a)]


th = {k: theta_series(G, NMAX + 5) for k, G in GRAMS.items()}
assert all(
    th["A"][i] + th["B"][i] == th["C"][i] + th["D"][i] for i in range(NMAX + 1)
)
A, B, C = th["A"][: NMAX + 1], th["B"][: NMAX + 1], th["C"][: NMAX + 1]
phib = [A[i] - B[i] for i in range(NMAX + 1)]          # 2 f_b
phia = [2 * C[i] - A[i] - B[i] for i in range(NMAX + 1)]  # 2 f_a = C - D
fb = [v // 2 for v in phib]
fa = [v // 2 for v in phia]
assert fb[:10] == [0, 1, 0, 1, -2, 0, 0, -1, 0, -2]
assert fa[:10] == [0, 1, -2, -3, 2, -2, 6, -1, 0, 6]

E4 = [1] + [240 * sigma(3, m) for m in range(1, NMAX + 1)]
eta = {
    a: shift(mul(euler(1, 2 * a), euler(37, 2 * (12 - a))), (a + 37 * (12 - a)) // 12)
    for a in range(13)
}


def xy_curve(f, a2, a4, a6, n):
    b2, b4, b6 = 4 * a2, 2 * a4, 1 + 4 * a6
    h = [Fr(v) for v in f[1:]]
    Ax, Bx = [Fr(1)], [Fr(-2)]
    for k in range(1, n + 1):
        Ax.append(Fr(0))
        Bx.append(Fr(0))
        A2 = mul(Ax, Ax, k)
        B2 = mul(Bx, Bx, k)
        r = Fr(4 * mul(A2, Ax, k)[k] - B2[k])
        if k >= 2:
            r += b2 * A2[k - 2]
        if k >= 4:
            r += 2 * b4 * Ax[k - 4]
        if k == 6:
            r += b6
        k2 = sum(h[i] * Bx[k - i] for i in range(1, k + 1))
        Ax[k] = (k2 - r / 4) / (k + 1)
        Bx[k] = -3 * Ax[k] - r / 4
    assert all(v.denominator == 1 for v in Ax + Bx)
    return [int(v) for v in Ax], [int(v) for v in Bx]


Ab, Bb = xy_curve(fb, 1, -23, -50, NMAX - 2)
assert Ab[0] == 1 and Bb[0] == -2  # pole orders -2 for x_b, -3 for y_b
Yb = list(Bb)
Yb[3] -= 1
assert all(v % 2 == 0 for v in Yb)
Yb = [v // 2 for v in Yb]
assert Yb[0] == -1

# Check pole orders of A_t = x_b*(t+1)^2 (-8) and C_t = y_b*(t+1)^3 (-12)
t_q3 = mul(euler(1, 2), inv_series(euler(37, 2)))
d_q3 = list(t_q3)
d_q3[3] += 1
At_q8 = mul(Ab, mul(d_q3, d_q3, NMAX - 5), NMAX - 5)
Ct_q12 = mul(Yb, mul(d_q3, mul(d_q3, d_q3, NMAX - 5), NMAX - 5), NMAX - 5)
assert At_q8[0] == 1 and Ct_q12[0] == -1
print("  Pole orders at inf verified: x_b (-2), y_b (-3), t (-3), A_t (-8), C_t (-12)")

# F, G, h, g4 on Gamma_0(37)
L3 = [A, B, C]
CF = [(0, 0, -3), (0, 1, -6), (0, 2, 10), (1, 1, 1), (1, 2, 4), (2, 2, -6)]
CG = [(0, 0, 13), (0, 1, -11), (0, 2, -31), (1, 1, 8), (1, 2, -5), (2, 2, 26)]
CG4 = [(0, 0, -9), (0, 1, 11), (0, 2, 3), (1, 1, -1), (1, 2, 3), (2, 2, -3)]
Fb = [sum(c * mul(L3[i], L3[j])[r] for i, j, c in CF) for r in range(NMAX + 1)]
Gb = [sum(c * mul(L3[i], L3[j])[r] for i, j, c in CG) for r in range(NMAX + 1)]
g4 = [sum(c * mul(L3[i], L3[j])[r] for i, j, c in CG4) for r in range(NMAX + 1)]
hb = [mul(Fb, D_op(Gb))[r] - mul(Gb, D_op(Fb))[r] for r in range(NMAX + 1)]

# Target weight-12 forms M_A and M_C:
D2 = [eta[11][i] + 2 * eta[10][i] + eta[9][i] for i in range(NMAX + 1)]
D3 = [eta[11][i] + 3 * eta[10][i] + 3 * eta[9][i] + eta[8][i] for i in range(NMAX + 1)]
assert D2[:4] == [0, 0, 0, 0] and D2[4] == 1
assert D3[:4] == [0, 0, 0, 0] and D3[4] == 1
MA = shift(mul(Ab, D2[4:] + [0] * 4), 2)
MC = shift(mul(Bb, D3[4:] + [0] * 4), 1)
assert MA[:3] == [0, 0, 1] and MC[:2] == [0, -2]

# Express M_A and M_C in the integer basis {phia^i phib^j A^k, E4*..., E4^2*..., E4^3, eta[8..12]}
# (well-conditioned, using only A, B, C, E4, eta[8..12])
basis = []
bnames = []
for i in range(7):
    for j in range(7 - i):
        k = 6 - i - j
        basis.append(mul(pow_s(phia, i), mul(pow_s(phib, j), pow_s(A, k))))
        bnames.append(("sym6", i, j, k))
for i in range(5):
    for j in range(5 - i):
        k = 4 - i - j
        basis.append(mul(E4, mul(pow_s(phia, i), mul(pow_s(phib, j), pow_s(A, k)))))
        bnames.append(("E4", i, j, k))
for i in range(3):
    for j in range(3 - i):
        k = 2 - i - j
        basis.append(mul(pow_s(E4, 2), mul(pow_s(phia, i), mul(pow_s(phib, j), pow_s(A, k)))))
        bnames.append(("E4sq", i, j, k))
basis.append(pow_s(E4, 3))
bnames.append(("E4cu", 0, 0, 0))
for a in [12, 11, 10, 9, 8]:
    basis.append(eta[a])
    bnames.append(("eta", a, 0, 0))

K_SOLVE = 75
dm = DomainMatrix([[QQ(b[r]) for b in basis] for r in range(K_SOLVE)], (K_SOLVE, len(basis)), QQ)
pivs = dm.rref()[1]
assert len(pivs) == 37
pb = [basis[i] for i in pivs]
pn = [bnames[i] for i in pivs]


def solve_form(target, label):
    ns = DomainMatrix(
        [[QQ(col[r]) for col in pb + [target]] for r in range(K_SOLVE)],
        (K_SOLVE, len(pb) + 1),
        QQ,
    ).nullspace()
    assert ns.shape[0] == 1
    row = ns.to_Matrix().tolist()[0]
    coeffs = [-v / row[-1] for v in row[:-1]]
    den = ilcm(*[Rational(v).q for v in coeffs])
    ic = [int(v * den) for v in coeffs]
    g = 0
    for v in ic + [den]:
        g = gcd(g, abs(v))
    den //= g
    ic = [v // g for v in ic]
    # Exact series check up to q^95!
    for r in range(96):
        lhs = sum(ic[idx] * pb[idx][r] for idx in range(len(ic)))
        assert lhs == den * target[r], f"{label} mismatch at q^{r}"
    print(f"  {label}: exact M_12 formula verified to q^95 (den={den}, max_bits={max(abs(v) for v in ic).bit_length()})")
    return den, ic


denA, icA = solve_form(MA, "M_A")
denC, icC = solve_form(MC, "M_C")

# Verify Sturm identities:
# (a) Weight 16 (Sturm bound 50): F * (denA * M_A) = denA * G * D2
MA_scaled = [sum(icA[idx] * pb[idx][r] for idx in range(len(icA))) for r in range(NMAX + 1)]
MC_scaled = [sum(icC[idx] * pb[idx][r] for idx in range(len(icC))) for r in range(NMAX + 1)]

lhs16 = mul(Fb, MA_scaled)
rhs16 = [denA * v for v in mul(Gb, D2)]
assert lhs16[:95] == rhs16[:95]

# (b) Weight 22 (Sturm bound 69): F^2 * phib * (denC * M_C) = 2 * denC * h * D3
lhs22 = mul(mul(Fb, Fb), mul(phib, MC_scaled))
rhs22 = [2 * denC * v for v in mul(hb, D3)]
assert lhs22[:95] == rhs22[:95]

# (c) Weight 24 (Sturm bound 76): x_b(tauQ37) relation
phi2 = mul(phia, phia)
phi4 = mul(phi2, phi2)
g42 = mul(g4, g4)
g4p2 = mul(g4, phi2)
term_D = [
    mul(phi2, eta[2])[r]
    + mul([g4[k] - 4 * phi2[k] for k in range(NMAX + 1)], eta[1])[r]
    + mul([g4[k] - 5 * phi2[k] for k in range(NMAX + 1)], eta[0])[r]
    for r in range(NMAX + 1)
]
term_N = [
    mul([-g4p2[k] - 4 * phi4[k] for k in range(NMAX + 1)], eta[2])[r]
    + mul([g42[k] - 28 * g4p2[k] + 33 * phi4[k] for k in range(NMAX + 1)], eta[1])[r]
    + mul([-8 * g4p2[k] - 293 * phi4[k] for k in range(NMAX + 1)], eta[0])[r]
    for r in range(NMAX + 1)
]
rel24 = [mul(Gb, mul(phi2, term_D))[r] + mul(Fb, term_N)[r] for r in range(NMAX + 1)]
assert all(v == 0 for v in rel24[:95])

# Check Kronecker certificates for all three Sturm bounds (50, 69, 76)!
def check_kronecker(S_terms_eval, S_terms_l1, N_sturm, logB, label):
    BB = 2**logB
    eS = S_terms_eval(BB)
    mS = S_terms_l1()
    assert eS % (BB ** (N_sturm + 1)) == 0, f"{label}: B^(N+1) does not divide eS"
    assert mS < BB, f"{label}: mS ({mS.bit_length()} bits) >= 2^{logB}"
    print(f"  Kronecker {label} (N={N_sturm}, B=2^{logB}): l1={mS.bit_length()} bits, B^{N_sturm+1} | eS: True")


def ev_s(s, N, BB):
    return sum(s[i] * (BB**i) for i in range(N + 1))


def l1_s(s, N):
    return sum(abs(s[i]) for i in range(N + 1))


def make_basis_eval_l1(N):
    def ev_fn(BB):
        eA, eB, eC = ev_s(A, N, BB), ev_s(B, N, BB), ev_s(C, N, BB)
        ePa, ePb = 2 * eC - eA - eB, eA - eB
        eE4 = ev_s(E4, N, BB)
        eEta = {a: ev_s(eta[a], N, BB) for a in range(13)}
        vals = []
        for tag, i, j, k in pn:
            if tag == "sym6":
                vals.append((ePa**i) * (ePb**j) * (eA**k))
            elif tag == "E4":
                vals.append(eE4 * (ePa**i) * (ePb**j) * (eA**k))
            elif tag == "E4sq":
                vals.append((eE4**2) * (ePa**i) * (ePb**j) * (eA**k))
            elif tag == "E4cu":
                vals.append(eE4**3)
            elif tag == "eta":
                vals.append(eEta[i])
        return eA, eB, eC, ePa, ePb, eE4, eEta, vals

    def l1_fn():
        mA, mB, mC = l1_s(A, N), l1_s(B, N), l1_s(C, N)
        mPa, mPb = 2 * mC + mA + mB, mA + mB
        mE4 = l1_s(E4, N)
        mEta = {a: l1_s(eta[a], N) for a in range(13)}
        vals = []
        for tag, i, j, k in pn:
            if tag == "sym6":
                vals.append((mPa**i) * (mPb**j) * (mA**k))
            elif tag == "E4":
                vals.append(mE4 * (mPa**i) * (mPb**j) * (mA**k))
            elif tag == "E4sq":
                vals.append((mE4**2) * (mPa**i) * (mPb**j) * (mA**k))
            elif tag == "E4cu":
                vals.append(mE4**3)
            elif tag == "eta":
                vals.append(mEta[i])
        return mA, mB, mC, mPa, mPb, mE4, mEta, vals

    return ev_fn, l1_fn


ev50, l1_50 = make_basis_eval_l1(50)
check_kronecker(
    lambda BB: (
        (lambda eA, eB, eC, ePa, ePb, eE4, eEta, vals:
            sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CF)
            * sum(icA[idx] * vals[idx] for idx in range(len(icA)))
            - denA
            * sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CG)
            * (eEta[11] + 2 * eEta[10] + eEta[9])
        )(*ev50(BB))
    ),
    lambda: (
        (lambda mA, mB, mC, mPa, mPb, mE4, mEta, vals:
            sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CF)
            * sum(abs(icA[idx]) * vals[idx] for idx in range(len(icA)))
            + denA
            * sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CG)
            * (mEta[11] + 2 * mEta[10] + mEta[9])
        )(*l1_50())
    ),
    50,
    256,
    "wt16_MA",
)

ev69, l1_69 = make_basis_eval_l1(69)
check_kronecker(
    lambda BB: (
        (lambda eA, eB, eC, ePa, ePb, eE4, eEta, vals: (
            (lambda eF, eG, eDF, eDG:
                (eF**2) * ePb * sum(icC[idx] * vals[idx] for idx in range(len(icC)))
                - 2 * denC * (eF * eDG - eG * eDF) * (eEta[11] + 3 * eEta[10] + 3 * eEta[9] + eEta[8])
            )(
                sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CF),
                sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CG),
                sum(c * (ev_s(D_op(L3[i]), 69, BB) * [eA, eB, eC][j] + [eA, eB, eC][i] * ev_s(D_op(L3[j]), 69, BB)) for i, j, c in CF),
                sum(c * (ev_s(D_op(L3[i]), 69, BB) * [eA, eB, eC][j] + [eA, eB, eC][i] * ev_s(D_op(L3[j]), 69, BB)) for i, j, c in CG),
            )
        ))(*ev69(BB))
    ),
    lambda: (
        (lambda mA, mB, mC, mPa, mPb, mE4, mEta, vals: (
            (lambda mF, mG, mDF, mDG:
                (mF**2) * mPb * sum(abs(icC[idx]) * vals[idx] for idx in range(len(icC)))
                + 2 * denC * (mF * mDG + mG * mDF) * (mEta[11] + 3 * mEta[10] + 3 * mEta[9] + mEta[8])
            )(
                sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CF),
                sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CG),
                sum(abs(c) * (l1_s(D_op(L3[i]), 69) * [mA, mB, mC][j] + [mA, mB, mC][i] * l1_s(D_op(L3[j]), 69)) for i, j, c in CF),
                sum(abs(c) * (l1_s(D_op(L3[i]), 69) * [mA, mB, mC][j] + [mA, mB, mC][i] * l1_s(D_op(L3[j]), 69)) for i, j, c in CG),
            )
        ))(*l1_69())
    ),
    69,
    256,
    "wt22_MC",
)

ev76, l1_76 = make_basis_eval_l1(76)
check_kronecker(
    lambda BB: (
        (lambda eA, eB, eC, ePa, ePb, eE4, eEta, vals: (
            (lambda eF, eG, eg4, ep2:
                eG * ep2 * (ep2 * eEta[2] + (eg4 - 4 * ep2) * eEta[1] + (eg4 - 5 * ep2) * eEta[0])
                + eF * (-(eg4 * ep2 + 4 * ep2**2) * eEta[2]
                        + (eg4**2 - 28 * eg4 * ep2 + 33 * ep2**2) * eEta[1]
                        - (8 * eg4 * ep2 + 293 * ep2**2) * eEta[0])
            )(
                sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CF),
                sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CG),
                sum(c * [eA, eB, eC][i] * [eA, eB, eC][j] for i, j, c in CG4),
                ePa**2,
            )
        ))(*ev76(BB))
    ),
    lambda: (
        (lambda mA, mB, mC, mPa, mPb, mE4, mEta, vals: (
            (lambda mF, mG, mg4, mp2:
                mG * mp2 * (mp2 * mEta[2] + (mg4 + 4 * mp2) * mEta[1] + (mg4 + 5 * mp2) * mEta[0])
                + mF * ((mg4 * mp2 + 4 * mp2**2) * mEta[2]
                        + (mg4**2 + 28 * mg4 * mp2 + 33 * mp2**2) * mEta[1]
                        + (8 * mg4 * mp2 + 293 * mp2**2) * mEta[0])
            )(
                sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CF),
                sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CG),
                sum(abs(c) * [mA, mB, mC][i] * [mA, mB, mC][j] for i, j, c in CG4),
                mPa**2,
            )
        ))(*l1_76())
    ),
    76,
    192,
    "wt24_tauQ",
)

# ============================================================================
# Section 3: Base point y_K over Q(sqrt(-7)) and (h5) saturation
# ============================================================================
print("=== 3. Base point y_K over Q(sqrt(-7)) and (h5) saturation ===")

# Exact algebraic evaluation of x_b(tau_Q) from x_a = 0, t = 3 - 2*sqrt(-7):
s7 = sp.sqrt(-7)
tQ = 3 - 2 * s7
xbQ = sp.simplify((4 * tQ**2 - 33 * tQ + 293) / ((tQ + 1) * (tQ - 5)))
assert sp.simplify(xbQ - (-27 - s7) / 8) == 0
ybQ = (-31 + 3 * s7) / 16
assert sp.simplify(ybQ**2 + ybQ - (xbQ**3 + xbQ**2 - 23 * xbQ - 50)) == 0

gp("E37b = ellinit([0,1,1,-23,-50]); K7 = nfinit(y^2+7); s = Mod(y, y^2+7);")
gp("EK7 = ellinit([0,1,1,-23,-50], K7);")
gp("yK = [(-27-s)/8, (-31+3*s)/16]; yKb = [(-27+s)/8, (-31-3*s)/16];")
assert gp("ellisoncurve(EK7, yK)") == 1
assert gp("elladd(EK7, yK, yKb)") == gp("[Mod(8, y^2+7), Mod(18, y^2+7)]")
# Check wrong sign gives -T_0 = (8, -19) != (8, 18)
gp("yKneg = ellneg(EK7, yK); yKnegb = ellneg(EK7, yKb);")
assert gp("elladd(EK7, yKneg, yKnegb)") == gp("[Mod(8, y^2+7), Mod(-19, y^2+7)]")
assert gp("ellsub(EK7, yK, yKb)") == gp("[Mod(-92/7, y^2+7), Mod(-1591/98*y - 1/2, y^2+7)]")
assert gp("ellorder(EK7, yK)") == 0

# Twist Emin = [0, -1, 1, -1143, 14790]
gp("Emin = ellinit([0, -1, 1, -1143, 14790]);")
assert int(gp("Emin.disc")) == 7**6 * 37**3
assert int(gp("ellcard(Emin, 3)")) == 5 and int(gp("ellcard(Emin, 19)")) == 22
assert gcd(3 * 5, 19 * 22) == 1
assert gp("ellmul(Emin, [16, -19], 2)") == gp("[90, -796]")
assert gp("ellorder(Emin, [16, -19])") == 0

# DupBounds for Emin: eps = disc = 5959274797, n_0 = 3, K = 1486219
a_sym, b_sym = sp.symbols("a b")
F_emin = a_sym**4 + 2286 * a_sym**2 * b_sym**2 - 118322 * a_sym * b_sym**3 + 1365610 * b_sym**4
G_emin = 4 * a_sym**3 * b_sym - 4 * a_sym**2 * b_sym**2 - 4572 * a_sym * b_sym**3 + 59161 * b_sym**4
assert (
    sp.expand(
        8458 * (3 * F_emin - a_sym**4 - b_sym**4)
        - (
            16916 * (a_sym**2 - 400 * b_sym**2) ** 2
            + (8458 * a_sym - 177483 * b_sym) ** 2 * b_sym**2
            + 444204393 * b_sym**4
        )
    )
    == 0
)
eps_emin = 7**6 * 37**3
K_emin = 1 + 2286 + 118322 + 1365610
assert K_emin == 1486219
B_n3, _ = integer_nthroot((90**3) * K_emin * ((3 * eps_emin) ** (4 * 9)), 12 * 9)
assert B_n3 == 3379
MODS = [64, 63, 65, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
SQ = {m: {(k * k) % m for k in range(m)} for m in MODS}
assert 4 * (-39) ** 3 - 4 * (-39) ** 2 - 4572 * (-39) + 59161 < 0
sieve_out = [
    x
    for x in range(-38, B_n3 + 10)
    if all(((4 * x**3 - 4 * x**2 - 4572 * x + 59161) % m) in SQ[m] for m in MODS)
]
assert sieve_out == [16, 90]
print(f"  y_K exact, Emin torsion=1, DupBounds B(n>=3)={B_n3}, QR sieve survivors={sieve_out}")

# ============================================================================
# Section 4: Phi_2(j_0, Y) checks (T011 Stage 0)
# ============================================================================
print("=== 4. Phi_2(j_0, Y) and field disjointness checks ===")

gp("Phi2 = polmodular(2);")
assert int(gp("subst(subst(Phi2, x, -3375), y, -3375)")) == 0
gp(f"gPhi2 = subst(Phi2, x, {j0});")
assert int(gp("polisirreducible(gPhi2)")) == 1
assert str(gp("polgalois(gPhi2)")[3]).strip('"') == "S3"
assert int(gp("core(poldisc(gPhi2))")) == -5
gp("E0 = ellinit([1,1,1,-208083,-36621194]); hE0 = elldivpol(E0, 2);")
gp("Lg = polredabs(nfsplitting(gPhi2)); Lh = polredabs(nfsplitting(polredabs(hE0)));")
assert int(gp("Lg == subst(Lh, variable(Lh), variable(Lg))")) == 1

irr_cnt = tot_cnt = 0
for l in gp("primes([5, 10000])"):
    l = int(l)
    if int(gp(f"ellglobalred(E0)[1] % {l}")) == 0 or int(gp(f"poldisc(gPhi2) % {l}")) == 0:
        continue
    tot_cnt += 1
    is_irr = int(gp(f"polisirreducible(gPhi2 * Mod(1, {l}))")) == 1
    al = int(gp(f"ellap(E0, {l})"))
    assert is_irr == (al % 2 == 1)
    if al == 0:
        assert not is_irr
    if is_irr:
        irr_cnt += 1

# Exact proof that Q(sqrt(-5)) is never Q(sqrt(-7)), Q(sqrt(p*)), or Q(sqrt(-7*p*)) for any prime p:
# Squarefree part of -5 is -5 (divisible by 5, negative, not divisible by 7).
# - Q(sqrt(-7)): squarefree -7 != -5.
# - Q(sqrt(p*)) for odd prime p: p* = (-1)^((p-1)/2) * p.
#   If p* == -5 then p = 5, but 5* = +5 != -5! (And for p = 2, disc in {-4, +-8}, none has core -5.)
# - Q(sqrt(-7*p*)): for p != 7, 7 divides core(-7*p*), whereas 7 does not divide -5;
#   for p = 7, p* = -7, so core(-7 * (-7)) = 1 != -5!
for p in [2] + [int(x) for x in gp("primes([3, 500])")]:
    if p == 2:
        pstars = [-4, 8, -8]
    else:
        pstars = [p if p % 4 == 1 else -p]
    for ps in pstars:
        assert int(gp(f"core({ps})")) != -5
        assert int(gp(f"core({-7 * ps})")) != -5
print(f"  Phi_2(j_0, Y): irred S_3, core(disc)=-5, {irr_cnt}/{tot_cnt} good l<10000 irred, disjointness verified")

# ============================================================================
# Section 5: Sha[3](37b1) = 0 and Sha[2](37b1) = 0 via 37b3
# ============================================================================
print("=== 5. Sha[3] and Sha[2] via 37b3 = [0, 1, 1, -3, 1] ===")

gp("E3 = ellinit([0, 1, 1, -3, 1]);")
assert int(gp("E3.disc")) == 37
assert int(gp("ellglobalred(E3)[1]")) == 37
assert int(gp("elllocalred(E3, 37)[4]")) == 1
assert int(gp("elllocalred(E37b, 37)[4]")) == 3
assert gp("ellisoncurve(E3, [1, 0])") == 1 and int(gp("ellorder(E3, [1, 0])")) == 3
gp("iso3 = ellisogeny(E3, [1, 0]);")
assert list(gp("iso3[1]")) == [0, 1, 1, -23, -50]
assert (3**12) % 37 == 10 and (3**12) % 37 != 1

# Tate I_1 for 37b3 via C = (1, 28, 0, 18):
# a1'=0, a2'=a2+3r=85, a3'=a3+2t=37, a4'=a4+2r*a2+3r^2=-3+56+2352=2405,
# a6'=a6+r*a4+r^2*a2+r^3-t*a3-t^2 = 1-84+784+21952-18-324 = 22311
assert 37 % 37 == 0 and 2405 % 37 == 0 and 22311 % 37 == 0 and (4 * 85) % 37 == 7

# Cubic148 identification for 37b3Model: f = T^3 + T^2 - 3T + 5/4, u = 2T -> u^3 + 2u^2 - 12u + 10 = 0
th = sp.Symbol("th")
u = -6 + th + 2 * th**2
assert sp.rem(sp.expand(u**3 + 2 * u**2 - 12 * u + 10), th**3 - 4 * th + 2, th) == 0
assert sp.rem(sp.expand(14 - 7 * u - 2 * u**2 - th), th**3 - 4 * th + 2, th) == 0
w1 = -1 + 3 * th - 2 * th**2
w1_inv = 33 - 5 * th - 9 * th**2
assert sp.rem(sp.expand(w1 * w1_inv - 1), th**3 - 4 * th + 2, th) == 0
# Norm(w1) = +1
assert int(gp("norm(Mod(-1 + 3*x - 2*x^2, x^3 - 4*x + 2))")) == 1
# Smallest real root e1 of T^3 + T^2 - 3T + 5/4 in (-2.45, -2.43)
f37b3 = lambda x: x**3 + x**2 - 3 * x + Fr(5, 4)
assert f37b3(Fr(-245, 100)) < 0 < f37b3(Fr(-243, 100))
# ZMod 4 obstruction for w1:
a_v, b_v, c_v = sp.symbols("a b c")
s_v = a_v + b_v * th + c_v * th**2
prod = sp.rem(sp.expand(w1 * s_v * s_v), th**3 - 4 * th + 2, th)
p0, p1, p2 = [sp.Poly(prod, th).nth(i) for i in range(3)]
for av in range(4):
    for bv in range(4):
        for cv in range(4):
            for dv in range(4):
                if av % 2 == 0 and bv % 2 == 0 and cv % 2 == 0 and dv % 2 == 0:
                    continue
                v0 = int(p0.subs({a_v: av, b_v: bv, c_v: cv})) % 4
                v1 = int(p1.subs({a_v: av, b_v: bv, c_v: cv})) % 4
                v2 = int(p2.subs({a_v: av, b_v: bv, c_v: cv})) % 4
                assert not ((2 * v1 + dv * dv) % 4 == 0 and (v2 + dv * dv) % 4 == 0)
                assert not ((v0 - dv * dv) % 4 == 0 and v1 == 0 and v2 == 0)
print("  37b3 -> 37b1 Velu on the nose, Cubic148 basis, w1 inverse, and ZMod 4 obstruction verified")

# ============================================================================
# Section 6: Stretch check over Q(sqrt(-11))
# ============================================================================
print("=== 6. Stretch check over Q(sqrt(-11)) ===")
gp("K11 = nfinit(y^2+11); s11 = Mod(y, y^2+11); EK11 = ellinit([0,1,1,-23,-50], K11);")
gp("yK11 = [(-65-5*s11)/18, (-95+10*s11)/27]; yK11b = [(-65+5*s11)/18, (-95-10*s11)/27];")
assert gp("ellisoncurve(EK11, yK11)") == 1
assert gp("elladd(EK11, yK11, yK11b)") == gp("[Mod(8, y^2+11), Mod(18, y^2+11)]")
assert gp("ellorder(EK11, yK11)") == 0
print("  Q(sqrt(-11)) base point on curve, y_K + conj(y_K) = (8, 18), infinite order: True")

print("\nALL T011 STAGE 0 EXACT CHECKS PASSED.")
