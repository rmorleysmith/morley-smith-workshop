"""Witness for the named input ModularParametrization11
(tau-track/TauTrack/Szpiro/ModularDegree11.lean).

Claim: the period lattice of the invariant differential dx/(2y + 1) of 11a1,
    y^2 + y = x^3 - x^2 - 10x - 20,
is 2 pi i * Lambda_f, where Lambda_f = Z*5I_0 + Z*w is the period group of f(z) dz,
f = eta(z)^2 eta(11z)^2, over Gamma_0(11) (Manin/Level11Order.lean: periodLattice11_eq).

Method (two independent computations, compared by an integer change of basis):
 1. Periods of f.  For gamma = (a b; c d) in Gamma_0(11) and any z0 in H,
        2 pi i * int_{z0}^{gamma z0} f(z) dz = sum_n a_n/n (q(gamma z0)^n - q(z0)^n),
    q = e^{2 pi i z}.
    5I_0 is the period of (6 1; 11 2) and w that of (4 -1; -11 3), up to sign (Level11Order.lean).
    z0 = (-d + i)/c puts both endpoints at height 1/11; 400 terms leave a tail below 10^-90.
 2. Periods of the curve, by PARI's E.omega (AGM), cross-checked against the real integrals
        Omega = 2 int_{e1}^oo dx/sqrt(F(x)),  Omega'' = int_{-oo}^{e1} dx/sqrt(-F(x)),
    F(x) = 4x^3 + b2 x^2 + 2 b4 x + b6, e1 the real root
    (Delta < 0: lattice Z Omega + Z (Omega/2 + i Omega'')).
Assertions are inequalities only: every entry of the change-of-basis matrix lies within 10^-25 of
an integer, and the integer matrix has determinant +-1 (an exact integer check).
"""
import mpmath as mp
import cypari2

mp.mp.dps = 50
pari = cypari2.Pari()
pari.set_real_precision(60)

N = 400


def coeffs(n_max):
    """q-expansion of eta(z)^2 eta(11z)^2 = q prod (1 - q^n)^2 (1 - q^{11n})^2 (exact integers)."""
    poly = [0] * (n_max + 1)
    poly[1] = 1
    for n in range(1, n_max + 1):
        for e in (n, n, 11 * n, 11 * n):
            if e > n_max:
                continue
            for i in range(n_max, e - 1, -1):
                poly[i] -= poly[i - e]
    return poly


a = coeffs(N)
assert a[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1]


def two_pi_i_F(z):
    """2 pi i F(z), F the primitive of f with F(i oo) = 0."""
    q = mp.exp(2j * mp.pi * z)
    s = mp.mpc(0)
    qn = mp.mpc(1)
    for n in range(1, N + 1):
        qn *= q
        if a[n]:
            s += mp.mpf(a[n]) / n * qn
    return s


def two_pi_i_period(g):
    (A, B), (C, D) = g
    assert A * D - B * C == 1 and C % 11 == 0
    if C < 0:  # -gamma acts as gamma on H; take C > 0 so that z0 lies in H
        A, B, C, D = -A, -B, -C, -D
    z0 = mp.mpc(-D, 1) / C
    gz0 = (A * z0 + B) / (C * z0 + D)
    assert abs(mp.im(z0) - mp.mpf(1) / abs(C)) < mp.mpf(10) ** -40
    assert abs(mp.im(gz0) - mp.mpf(1) / abs(C)) < mp.mpf(10) ** -40
    return two_pi_i_F(gz0) - two_pi_i_F(z0)


v1 = two_pi_i_period(((6, 1), (11, 2)))     # 2 pi i * 5 I_0 (up to sign)
v2 = two_pi_i_period(((4, -1), (-11, 3)))   # 2 pi i * w     (up to sign)
print("2 pi i * 5I_0 =", mp.nstr(v1, 30))
print("2 pi i * w    =", mp.nstr(v2, 30))
# 5I_0 = 5 i kappa is purely imaginary, so 2 pi i * 5I_0 is real
assert abs(mp.im(v1)) < mp.mpf(10) ** -40

# --- periods of the Weierstrass equation -------------------------------------------------
E = pari('ellinit([0,-1,1,-10,-20])')
om = pari('ellinit([0,-1,1,-10,-20]).omega')
w1 = mp.mpc(str(pari.real(om[0])), str(pari.imag(om[0])))
w2 = mp.mpc(str(pari.real(om[1])), str(pari.imag(om[1])))
print("PARI omega_1 =", mp.nstr(w1, 30))
print("PARI omega_2 =", mp.nstr(w2, 30))

# independent cross-check of the real period and of the area by real integrals
b2, b4, b6 = -4, -20, -79
F = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
e1 = mp.findroot(F, 4.3)
Om = 2 * mp.quad(lambda t: 2 * t / mp.sqrt(F(e1 + t * t)), [0, 1, mp.inf])
Om2 = mp.quad(lambda t: 2 * t / mp.sqrt(-F(e1 - t * t)), [0, 1, 3, mp.inf])
area_int = Om * Om2
area_pari = abs(mp.im(mp.conj(w1) * w2))
print("real period (integral) =", mp.nstr(Om, 30))
print("area (integral)        =", mp.nstr(area_int, 30))
print("area (PARI)            =", mp.nstr(area_pari, 30))
assert abs(area_int - area_pari) < mp.mpf(10) ** -25

# --- the change of basis ---------------------------------------------------------------------
M = mp.matrix([[mp.re(w1), mp.re(w2)], [mp.im(w1), mp.im(w2)]])
coords = []
for v in (v1, v2):
    sol = mp.lu_solve(M, mp.matrix([mp.re(v), mp.im(v)]))
    coords.append((sol[0], sol[1]))
ints = []
for (x, y) in coords:
    xi, yi = int(mp.nint(x)), int(mp.nint(y))
    print("coordinates", mp.nstr(x, 30), mp.nstr(y, 30), "->", (xi, yi))
    assert abs(x - xi) < mp.mpf(10) ** -25 and abs(y - yi) < mp.mpf(10) ** -25
    ints.append((xi, yi))
det = ints[0][0] * ints[1][1] - ints[0][1] * ints[1][0]
print("integer change of basis", ints, "determinant", det)
assert det in (1, -1)

# consequences recorded in ModularDegree11.lean (printed, not asserted as equalities)
kappa = abs(v1) / (10 * mp.pi)                 # |2 pi i 5 i kappa| = 10 pi kappa
re_w = abs(mp.im(v2)) / (2 * mp.pi)            # Im(2 pi i w) = 2 pi Re w
pet = 5 * kappa * re_w
print("<f,f> = 5 kappa Re w =", mp.nstr(pet, 25))
print("4 pi^2 <f,f>         =", mp.nstr(4 * mp.pi ** 2 * pet, 25))
print("L(Sym^2 f, 2) = 2 pi Area/11 =", mp.nstr(2 * mp.pi * area_pari / 11, 25))
assert abs(4 * mp.pi ** 2 * pet - area_pari) < mp.mpf(10) ** -25
print("ModularParametrization11: lattice of 11a1 = 2 pi i Lambda_f  [witnessed]")
