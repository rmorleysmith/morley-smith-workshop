"""Witnesses for tau-track/TauTrack/Szpiro/FaltingsHeight.lean.

1. Silverman's formula (faltingsHeightC_eq) on the curves of the corpus: for the Neron lattice
   Lambda of E (PARI's E.omega, periods of dx/(2y + a1 x + a3)) and tau = w1/w2 in H,
       -(1/2) log covol(Lambda) = (1/12) log|Delta_E| - (1/12) log(y^6 |Delta(tau)|) - log 2 pi.
2. The values archimedeanTerm(i), archimedeanTerm(rho) against the Gamma-value closed forms.
3. The named input EpsteinMinimalAtRho: E(tau, s) - E(rho, s) >= 0 on a grid of the fundamental
   domain and of s > 1, with E(tau, s) = sum' (y / |m tau + n|^2)^s evaluated by its Fourier
   expansion (checked against direct lattice sums), and the consequence y^6 |Delta(tau)| <=
   y^6 |Delta(rho)| on the same grid.
4. The stable heights of 27a3 and 11a1, printed (interval bounds only).
Assertions are inequalities only.
"""
import mpmath as mp
import cypari2

mp.mp.dps = 40
pari = cypari2.Pari()
pari.set_real_precision(50)

TWO_PI = 2 * mp.pi


def delta(tau):
    """Delta(tau) = q prod (1 - q^n)^24."""
    q = mp.exp(2j * mp.pi * tau)
    p = mp.mpc(1)
    qn = mp.mpc(1)
    n = 0
    while True:
        n += 1
        qn *= q
        if abs(qn) < mp.mpf(10) ** (-mp.mp.dps - 5):
            break
        p *= (1 - qn) ** 24
    return q * p


def arch(tau):
    """archimedeanTerm tau = -(1/12) log(y^6 |Delta(tau)|)."""
    y = mp.im(tau)
    return -mp.log(y ** 6 * abs(delta(tau))) / 12


# --- 1. Silverman's formula on the corpus curves -----------------------------------------------
CURVES = {
    "11a1": [0, -1, 1, -10, -20],
    "27a3": [0, 0, 1, 0, 0],
    "37a1": [0, 0, 1, -1, 0],
    "389a1": [0, 1, 1, -2, 0],
    "5077a1": [0, 0, 1, -7, 6],
}
heights = {}
for name, ainv in CURVES.items():
    E = pari.ellinit(ainv)
    om = E.omega()
    w1 = mp.mpc(str(pari.real(om[0])), str(pari.imag(om[0])))
    w2 = mp.mpc(str(pari.real(om[1])), str(pari.imag(om[1])))
    area = abs(mp.im(mp.conj(w1) * w2))
    tau = w1 / w2 if mp.im(w1 / w2) > 0 else w2 / w1
    disc = int(E.disc())
    j = pari(E.j())
    jden = int(pari.denominator(j))
    h_area = -mp.log(area) / 2
    h_formula = mp.log(abs(disc)) / 12 + arch(tau) - mp.log(TWO_PI)
    h_st = h_area + (mp.log(jden) - mp.log(abs(disc))) / 12
    heights[name] = (h_area, h_st)
    print(f"{name:7s} Delta = {disc:>8d}  den j = {jden:>8d}  h = {mp.nstr(h_area, 20)}"
          f"  h_st = {mp.nstr(h_st, 20)}")
    assert abs(h_area - h_formula) < mp.mpf(10) ** -30

# --- 2. archimedeanTerm at i and rho ------------------------------------------------------------
rho = mp.mpc(-0.5, mp.sqrt(3) / 2)
a_i = arch(mp.mpc(0, 1))
a_rho = arch(rho)
a_i_closed = -mp.log(mp.gamma(mp.mpf(1) / 4) ** 4 / (16 * mp.pi ** 3)) / 2
a_rho_closed = -mp.log(3 * mp.gamma(mp.mpf(1) / 3) ** 6 / (32 * mp.pi ** 4)) / 2
print("archimedeanTerm(i)   =", mp.nstr(a_i, 25))
print("archimedeanTerm(rho) =", mp.nstr(a_rho, 25))
assert abs(a_i - a_i_closed) < mp.mpf(10) ** -30
assert abs(a_rho - a_rho_closed) < mp.mpf(10) ** -30
assert a_rho < a_i

# --- 3. EpsteinMinimalAtRho ---------------------------------------------------------------------


def sigma(n, a):
    return mp.fsum(mp.mpf(d) ** a for d in range(1, n + 1) if n % d == 0)


def epstein(tau, s, K=60):
    """sum' y^s/|m tau + n|^(2s) by its Fourier expansion in x = Re tau."""
    x, y = mp.re(tau), mp.im(tau)
    s = mp.mpf(s)
    t0 = 2 * mp.zeta(2 * s) * y ** s
    t1 = 2 * mp.sqrt(mp.pi) * mp.gamma(s - mp.mpf(1) / 2) * mp.zeta(2 * s - 1) \
        * y ** (1 - s) / mp.gamma(s)
    tail = mp.fsum(mp.mpf(k) ** (s - mp.mpf(1) / 2) * sigma(k, 1 - 2 * s)
                   * mp.besselk(s - mp.mpf(1) / 2, 2 * mp.pi * k * y) * mp.cos(2 * mp.pi * k * x)
                   for k in range(1, K + 1))
    return t0 + t1 + 8 * mp.pi ** s * mp.sqrt(y) / mp.gamma(s) * tail


def epstein_direct(tau, s, R=150):
    y = mp.im(tau)
    tot = mp.mpf(0)
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            if m or n:
                tot += (y / abs(m * tau + n) ** 2) ** s
    return tot


mp.mp.dps = 20
for tau in (mp.mpc(0.1, 1.3), rho):
    d = epstein_direct(tau, 3)
    f = epstein(tau, 3)
    print("Fourier vs direct at s = 3:", mp.nstr(f, 15), mp.nstr(d, 15))
    assert abs(f - d) < mp.mpf(10) ** -6
mp.mp.dps = 30

S_VALUES = [mp.mpf(v) for v in ("1.001", "1.01", "1.1", "1.5", "2", "3", "5", "8")]
GRID = []
for i in range(0, 11):
    x = mp.mpf(i) / 20                            # 0 <= x <= 1/2 (E and Delta are even in x)
    y0 = mp.sqrt(1 - x ** 2)
    for yy in (0, mp.mpf("0.002"), mp.mpf("0.02"), mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.7"),
               mp.mpf("1.5"), mp.mpf(3)):
        GRID.append(mp.mpc(x, y0 + yy))
rho_plus = mp.mpc(0.5, mp.sqrt(3) / 2)            # = rho + 1, in the closed fundamental domain
worst = mp.inf
for s in S_VALUES:
    e_rho = epstein(rho_plus, s)
    for tau in GRID:
        diff = epstein(tau, s) - e_rho
        if abs(tau - rho_plus) > mp.mpf(10) ** -10:
            worst = min(worst, diff)
        assert diff > -mp.mpf(10) ** -20, (tau, s, diff)
print("min over grid of E(tau,s) - E(rho,s) away from rho:", mp.nstr(worst, 10))
assert worst > 0

f_rho = mp.im(rho) ** 6 * abs(delta(rho))
f_rho_closed = (3 * mp.gamma(mp.mpf(1) / 3) ** 6 / (32 * mp.pi ** 4)) ** 6
assert abs(f_rho - f_rho_closed) < mp.mpf(10) ** -25
for tau in GRID:
    assert mp.im(tau) ** 6 * abs(delta(tau)) <= f_rho + mp.mpf(10) ** -25
print("max y^6|Delta| = y^6|Delta(rho)| =", mp.nstr(f_rho, 20), "on the grid")

# --- 4. Heights ---------------------------------------------------------------------------------
h27, h27st = heights["27a3"]
h_st_closed = a_rho_closed - mp.log(TWO_PI)
assert abs(h27st - h_st_closed) < mp.mpf(10) ** -25
assert abs(h27 - (mp.log(27) / 12 + h_st_closed)) < mp.mpf(10) ** -25
assert mp.mpf("-1.3212") < h_st_closed < mp.mpf("-1.3210")
print("h_st(27a3) = -(1/2) log(3 Gamma(1/3)^6/(32 pi^4)) - log 2 pi =", mp.nstr(h_st_closed, 20))
print("  with (i/2 pi) int w ^ w-bar: h_st + (1/2) log pi =",
      mp.nstr(h_st_closed + mp.log(mp.pi) / 2, 20))
for name, (h, hst) in heights.items():
    assert hst >= h_st_closed - mp.mpf(10) ** -25          # Deligne's minimum on the corpus
h11 = heights["11a1"][0]
print("h(11a1) = -(1/2) log(4 pi^2 <f,f>) =", mp.nstr(h11, 20))
print("L(Sym^2 f, 2) = (2 pi/11) e^{-2h} =", mp.nstr(TWO_PI / 11 * mp.exp(-2 * h11), 20))
print("all checks passed")
