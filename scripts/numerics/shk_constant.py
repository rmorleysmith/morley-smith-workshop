"""CS-4(6): the constant of the unfolded D = -4 theta lift (numerical check, no assertion of
float equalities: we print relative errors).

After the unfolding, Phi(z) = y int_0^oo int_0^1 G_z(u + iv) du dv / v^2 with
G_z(tau) = sum_{n >= 1} h_0(tau) conj(T_n^(lam)(tau)) v^(lam + 1/2), where
T_n(tau; s) = sum_j 2i chi(n) exp(-pi (y n/2 + i s/(pi y))^2 / v + 2 pi i j 2 (x n/2 + s/(pi y))
                                  + 2 pi i j^2 tau)
and T_n^(lam) is its lam-th s-derivative at s = 0 (Lean: `twTerm_zero_n_tsum`).

Test mode: h_0(tau) = e(J^2 tau), i.e. c(4m) = delta_{m, J^2}. The claim (by hand) is that the
(n, J)-contribution equals C_lam chi(n) n^(lam - 1) e(J n z) with C_lam = -4i (2i)^lam, so that
Phi(z) = C_lam sum_{n, J >= 1} chi(n) n^(lam - 1) c(4 J^2) e(J n z).

The u-integral is a trapezoid sum (exact for these trigonometric polynomials), the s-derivative
is the Hermite expansion of d_s^lam exp(a s^2 + b s + c) at 0, the v-integral is mpmath.quad.
"""
import mpmath as mp

mp.mp.dps = 20


def chi(n):
    return {1: 1, 3: -1}.get(n % 4, 0)


def hermite_deriv(lam, a, b, c):
    s = mp.mpc(0)
    for k in range(lam // 2 + 1):
        s += mp.factorial(lam) / (mp.factorial(k) * mp.factorial(lam - 2 * k)) * a ** k * b ** (
            lam - 2 * k)
    return mp.exp(c) * s


def kernel_deriv(lam, n, x, y, u, v, jmax):
    """T_n^(lam)(u + iv) for z = x + iy."""
    w0 = y * n / mp.mpf(2)
    tot = mp.mpc(0)
    for j in range(-jmax, jmax + 1):
        a = 1 / (mp.pi * y ** 2 * v)
        b = -2j * w0 / (y * v) + 4j * j / y
        c = -mp.pi * w0 ** 2 / v + 2j * mp.pi * j * x * n + 2j * mp.pi * j ** 2 * (u + 1j * v)
        tot += 2j * chi(n) * hermite_deriv(lam, a, b, c)
    return tot


def contribution(lam, n, J, x, y, jmax=6, nu=96):
    def inner(v):
        s = mp.mpc(0)
        for k in range(nu):
            u = mp.mpf(k) / nu
            tau = u + 1j * v
            h0 = mp.exp(2j * mp.pi * J ** 2 * tau)
            s += h0 * mp.conj(kernel_deriv(lam, n, x, y, u, v, jmax))
        return s / nu * v ** (lam + mp.mpf(1) / 2) / v ** 2
    return y * mp.quad(inner, [0, mp.mpf(1) / 8, 1, 4, mp.inf])


def predicted(lam, n, J, x, y):
    C = -4j * (2j) ** lam
    return C * chi(n) * n ** (lam - 1) * mp.exp(2j * mp.pi * J * n * (x + 1j * y))


def rel(a, b):
    return abs(a - b) / max(abs(b), mp.mpf(10) ** -18)


if __name__ == '__main__':
    for lam in (1, 2, 3, 5):
        for (n, J, x, y) in ((1, 1, mp.mpf('0.3'), mp.mpf('0.9')),
                             (3, 1, mp.mpf('-0.2'), mp.mpf('0.5')),
                             (1, 2, mp.mpf('0.1'), mp.mpf('0.4')),
                             (2, 1, mp.mpf('0.7'), mp.mpf('0.6'))):
            got = contribution(lam, n, J, x, y)
            exp_ = predicted(lam, n, J, x, y)
            if exp_ == 0:
                print('lam', lam, 'n', n, 'J', J, 'abs (chi(n) = 0)', mp.nstr(abs(got), 5))
            else:
                print('lam', lam, 'n', n, 'J', J, 'rel', mp.nstr(rel(got, exp_), 5))
