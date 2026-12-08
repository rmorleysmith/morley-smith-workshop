"""CS-4(5): the v-integral of the unfolded D = -4 theta lift (numerical check, no assertion
of float equalities: we print relative errors).

Psi_{m,c}(w) = int_0^oo v^(m-1/2) exp(-pi (w - 2 c v)^2 / v) dv.
Claims checked:
  (a) c > 0: Psi = (1/(2c)) sum_q (m+q)!/(q!(m-q)!) w^(m-q) / ((2c)^m (8 pi c)^q);
  (b) c < 0: Psi_{m,c}(w) = exp(-8 pi |c| w) Psi_{m,|c|}(w);
  (c) recurrence 4 pi c^2 Psi_{m+1} = (m + 1/2) Psi_m + pi w^2 Psi_{m-1};
  (d) V = int_0^oo v^(lam-3/2) d_w^lam exp(-pi (w - 2 c v)^2 / v)|_{w0} dv is 0 for c > 0 and
      2 pi (-2)^lam (pi * 2 w0)^(lam-1) exp(-8 pi |c| w0) for c < 0 (w0 = y n / 2).
"""
import mpmath as mp

mp.mp.dps = 30


def psi(m, c, w):
    f = lambda v: v ** (m - mp.mpf(1) / 2) * mp.exp(-mp.pi * (w - 2 * c * v) ** 2 / v)
    return mp.quad(f, [0, abs(w / (2 * c)), mp.inf])


def psi_closed(m, c, w):
    s = mp.mpf(0)
    for q in range(m + 1):
        s += mp.factorial(m + q) / (mp.factorial(q) * mp.factorial(m - q)) * w ** (m - q) / (
            (2 * c) ** m * (8 * mp.pi * c) ** q)
    return s / (2 * c)


def V(lam, c, w0):
    def f(v):
        g = lambda w: mp.exp(-mp.pi * (w - 2 * c * v) ** 2 / v)
        return v ** (lam - mp.mpf(3) / 2) * mp.diff(g, w0, lam)
    return mp.quad(f, [0, abs(w0 / (2 * c)), mp.inf])


def rel(a, b):
    return abs(a - b) / max(abs(b), mp.mpf(10) ** -25)


for m in range(0, 4):
    for c in [mp.mpf(1), mp.mpf(2)]:
        for w in [mp.mpf('0.35'), mp.mpf('1.3')]:
            print('a', m, c, w, mp.nstr(rel(psi(m, c, w), psi_closed(m, c, w)), 5))
            other = mp.exp(-8 * mp.pi * c * w) * psi(m, c, w)
            print('b', m, c, w, mp.nstr(rel(psi(m, -c, w), other), 5))
            if m >= 1:
                lhs = 4 * mp.pi * c ** 2 * psi(m + 1, c, w)
                rhs = (m + mp.mpf(1) / 2) * psi(m, c, w) + mp.pi * w ** 2 * psi(m - 1, c, w)
                print('c', m, c, w, mp.nstr(rel(lhs, rhs), 5))
mp.mp.dps = 20
for lam in [1, 3]:
    for c in [1, 2]:
        w0 = mp.mpf('0.6')
        vp = V(lam, c, w0)
        vm = V(lam, -c, w0)
        pred = 2 * mp.pi * (-2) ** lam * (mp.pi * 2 * w0) ** (lam - 1) * mp.exp(-8 * mp.pi * c * w0)
        print('d', lam, c, mp.nstr(vp, 5), mp.nstr(rel(vm, pred), 5))
