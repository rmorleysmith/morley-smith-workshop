r"""Calibration for lane C, M4 (8 Dec 2026): the Gauss sum of Psi^2 over Q(zeta_12) modulo its
conductor (6), against y0 = (1 - 2 zeta^2)/36.

The residue character at a unit a mod 6 is (u_i u_rho)^2, with u_i, u_rho the units making
N_{K/Q(i)} a and N_{K/Q(rho)} a primary (= 1 mod 2 + 2i, = 1 mod 3), and Tr(a y0) = c_2/6 for
a = c_0 + c_1 zeta + c_2 zeta^2 + c_3 zeta^3.  Floats: calibration only, nothing in Lean is
asserted from them.  Output on 8 Dec 2026: 864 units, tau = 36, so W = tau/36 = +1.
"""
import cmath, itertools
z = cmath.exp(2j * cmath.pi / 12)
rho = z ** 4
def ev(c, t):  # sigma_t(a), a = c0 + c1 z + c2 z^2 + c3 z^3
    return sum(c[k] * z ** (k * t) for k in range(4))
def gauss_coords(w):  # w = x + y i
    return round(w.real), round(w.imag)
def rho_coords(w):  # w = x + y rho, rho = (-1 + i sqrt3)/2
    y = w.imag / rho.imag
    x = w.real - y * rho.real
    return round(x), round(y)
def uI(zc):
    x, y = zc
    for u in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
        a = u[0] * x - u[1] * y; b = u[0] * y + u[1] * x
        # (a + b i - 1) / (2 + 2i) in Z[i] ?
        num = complex(a - 1, b) / complex(2, 2)
        if abs(num.real - round(num.real)) < 1e-9 and abs(num.imag - round(num.imag)) < 1e-9:
            return complex(*u)
    raise Exception("no primary", zc)
def uR(wc):
    x, y = wc
    w = x + y * rho
    for k in range(6):
        u = cmath.exp(2j * cmath.pi * k / 6)
        v = u * w
        a, b = rho_coords(v)
        if (a - 1) % 3 == 0 and b % 3 == 0:
            return u
    raise Exception("no primary", wc)
tau = 0
count = 0
vals = {}
for c in itertools.product(range(6), repeat=4):
    N = 1
    for t in (1, 5, 7, 11):
        N *= ev(c, t)
    N = round(N.real)
    if N % 2 == 0 or N % 3 == 0:
        continue
    count += 1
    nI = gauss_coords(ev(c, 1) * ev(c, 5))
    nR = rho_coords(ev(c, 1) * ev(c, 7))
    chi = (uI(nI) * uR(nR)) ** 2
    tr = sum(ev(c, t) * (1 - 2 * z ** (2 * t)) for t in (1, 5, 7, 11)) / 36
    assert abs(tr.imag) < 1e-9 and abs(tr.real * 6 - c[2]) < 1e-9
    tau += chi * cmath.exp(2j * cmath.pi * tr.real)
print("units:", count)
print("tau =", tau)
