"""Calibration (floats, nothing asserted in Lean): the finite identity behind the S-law of the
chi_D-twisted generating theta, for t = |D|, in the form used by TwistGeneral.lean:

  2 sqrt(t) What_mu(-d, rho, a) = i sum_{nu mod 2t} e(rho nu / 2t) (What_0 + (1-2mu) What_1)(a, nu, d)

with What_mu(a, b, d) = sum_{c mod t} W_mu(a, b, c) e(c d / t) and W_mu the genus character
chi_D on forms with t | Delta and -Delta/t = mu (mod 4)."""
import cmath, math

def kron(D, n):
    """Kronecker symbol (D/n) for fundamental D, n >= 1 or any n via periodicity mod |D|."""
    n = n % abs(D) if D % 4 != 0 else n % abs(D)
    if math.gcd(n, abs(D)) != 1:
        return 0
    # compute via Jacobi/Kronecker
    def jacobi(a, m):
        a %= m; res = 1
        while a:
            while a % 2 == 0:
                a //= 2
                if m % 8 in (3, 5): res = -res
            a, m = m, a
            if a % 4 == 3 and m % 4 == 3: res = -res
            a %= m
        return res if m == 1 else 0
    # (D/n) for n odd positive: Jacobi symbol (D/n); for n even (D odd): (D/2) * (D/(n/2))
    def k(D, n):
        if n == 1: return 1
        if n % 2 == 0:
            if D % 2 == 0: return 0
            s = 1 if D % 8 in (1, 7) else -1
            return s * k(D, n // 2)
        return jacobi(D, n)
    return k(D, n)

def W(D, mu, a, b, c):
    t = abs(D); Delta = b * b - 4 * a * c
    if Delta % t != 0 or (-(Delta // t)) % 4 != mu:
        return 0
    # genus character: chi_D(n) for n represented by Q coprime to D
    for (x, y) in [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2), (3, 1), (1, 3)]:
        n = a * x * x + b * x * y + c * y * y
        if math.gcd(n, t) == 1 and n != 0:
            return kron(D, abs(n)) * (1 if n > 0 or D > 0 else (-1 if D < 0 else 1)) if n < 0 else kron(D, n)
    return 0

def e(x):
    return cmath.exp(2j * math.pi * x)

def What(D, mu, a, b, d):
    t = abs(D)
    return sum(W(D, mu, a, b, c) * e(c * d / t) for c in range(t))

def check(D):
    t = abs(D); worst = 0
    for mu in (0, 1):
        for a in range(t):
            for d in range(t):
                for rho in range(2 * t):
                    lhs = 2 * math.sqrt(t) * What(D, mu, -d, rho, a)
                    rhs = 1j * sum(e(rho * nu / (2 * t)) *
                                   (What(D, 0, a, nu, d) + (1 - 2 * mu) * What(D, 1, a, nu, d))
                                   for nu in range(2 * t))
                    worst = max(worst, abs(lhs - rhs))
    return worst

if __name__ == "__main__":
    for D in (-3, -4, -7, -8, -11, -15, -20, -23, -24):
        print(D, "max |lhs - rhs| =", check(D))
