"""The Mathur-Mukhi-Sen family theta_2 theta_0 y = lambda E4 y at c = 8 and c = 7 (S76 §1aa–§1ab,
calibration; exact rational arithmetic, nothing asserted in floating point).

For lambda = c (c + 4) / 576 the indicial roots of q^x are x_0 = -c/24 and x_1 = (c + 4)/24;
x_0 + x_1 = 1/6 for every c, so the Wronskian is w eta^4 (Abel). Lean
(TauTrack/Braiding/MMSFamily.lean) proves, for c = 8 (lambda = 1/6):

    chi = E4 / eta^8 solves the equation, chi(tau + 1) = e(-1/3) chi, chi(-1/tau) = chi,
    chi^3 = E4^3 / eta^24 (= j), and the e(-1/3) eigenline of solutions is C chi.

This script checks those identities on q-expansions, computes the second Frobenius solution at
c = 8 (exponent 1/2: denominators 11, 187, 4301, ... grow, so it is not a character), and checks
the c = 7 member against the E8 root line E_{4,1} = h_0 theta_{1,0} + h_1 theta_{1,1}:

    h_mu / eta^7 solve the c = 7 equation (lambda = 77/576): the E7 level-one characters
    1 + 133 q + ..., q^(11/24)(56 + 968 q + ...); and E4 = h_0 th_0 + h_1 th_1 at w = 0,

so chi_E8 = chi^A1_0 chi^E7_0 + chi^A1_1 chi^E7_1 (the coset pair A1 + E7 inside E8, c = 1 + 7).
It also checks the duality Phi_c u = (24 E4 D u + c E6 u)/eta^12 (MMSDuality.lean): Phi_1 of the
semion characters is 12 chi^E7_0 and -12 chi^E7_1, and Phi_8 of the second c = 8 solution is 20.

Run: ~/Math/.venv/bin/python scripts/numerics/mms_family_check.py
"""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from e6_heat_operator_cohen import cohen_H  # noqa: E402
from e8_root_line_cohen import sigma  # noqa: E402

K = 24  # powers of q


def e4(i):
    return F(1) if i == 0 else F(240 * sigma(3, i))


def e6(i):
    return F(1) if i == 0 else F(-504 * sigma(5, i))


def cE2(i):
    return F(1) if i == 0 else F(-24 * sigma(1, i))


def mul(x, y):
    return [sum(x[j] * y[k - j] for j in range(k + 1)) for k in range(K)]


def eta_pow(m):
    """prod (1 - q^n)^m as a q-series (m may be negative)."""
    P = [F(0)] * K
    P[0] = F(1)
    for n in range(1, K):
        if m >= 0:
            for _ in range(m):
                for j in range(K - 1, n - 1, -1):
                    P[j] -= P[j - n]
        else:
            for _ in range(-m):
                for j in range(n, K):
                    P[j] += P[j - n]
    return P


def serre(w, a, f):
    """theta_w (q^a sum f_k q^k) = q^a sum (...) q^k."""
    return [(a + k) * f[k] - F(w) / 12 * sum(cE2(i) * f[k - i] for i in range(k + 1))
            for k in range(len(f))]


def solves(lam, a, f):
    lhs = serre(2, a, serre(0, a, f))
    rhs = [lam * sum(e4(i) * f[k - i] for i in range(k + 1)) for k in range(len(f))]
    return lhs == rhs


def frobenius(lam, x, n):
    """Coefficients a_0 = 1, ..., a_{n-1} of the solution q^x sum a_k q^k."""
    a = [F(1)]
    for k in range(1, n):
        rhs = sum((F(1, 6) * cE2(i) * (x + k - i) + lam * e4(i)) * a[k - i]
                  for i in range(1, k + 1))
        lead = (x + k) ** 2 - (x + k) / 6 - lam
        a.append(rhs / lead)
    return a


def main():
    lam = lambda c: F(c) * (F(c) + 4) / 576  # noqa: E731
    for c in (1, 2, F(14, 5), 4, F(26, 5), 6, 7, F(38, 5), 8):
        x0, x1 = -F(c) / 24, (F(c) + 4) / 24
        for x in (x0, x1):
            assert x * x - x / 6 - lam(c) == 0
        assert x0 + x1 == F(1, 6)
    print("indicial roots -c/24, (c+4)/24, sum 1/6, for the nine MMS values of c")

    # c = 8: chi = E4 / eta^8 = q^(-1/3) E4 prod (1 - q^n)^(-8)
    E4 = [e4(i) for i in range(K)]
    chi = mul(E4, eta_pow(-8))
    assert chi[:3] == [1, 248, 4124]
    assert solves(F(1, 6), F(-1, 3), chi)
    print("chi = E4/eta^8 = q^(-1/3)(1 + 248 q + 4124 q^2 + ...) solves "
          "theta_2 theta_0 y = E4 y / 6")
    # chi^3 = E4^3 / eta^24 = j: q^(-1)(1 + 744 q + 196884 q^2 + ...)
    j = mul(mul(chi, chi), chi)
    assert j[:3] == [1, 744, 196884]
    assert j == mul(mul(mul(E4, E4), E4), eta_pow(-24))
    print("chi^3 = E4^3/eta^24 = j = q^(-1) + 744 + 196884 q + ...")
    # the second solution at c = 8, exponent 1/2
    s = frobenius(F(1, 6), F(1, 2), 6)
    assert s[1:5] == [F(228, 11), F(34938, 187), F(5163352, 4301), F(764447229, 124729)]
    assert solves(F(1, 6), F(1, 2), frobenius(F(1, 6), F(1, 2), K))
    print("second solution q^(1/2)(1 + 228/11 q + 34938/187 q^2 + ...): not integral")
    # Phi_8 of it is constant (MMSDuality.dualMap_eight_eq_const): 24 E4 D s + 8 E6 s = 20 eta^12
    s = frobenius(F(1, 6), F(1, 2), K)
    Ds = [(F(1, 2) + k) * s[k] for k in range(K)]
    E6 = [e6(i) for i in range(K)]
    num = [24 * a + 8 * b for a, b in zip(mul(E4, Ds), mul(E6, s))]
    assert num == [20 * x for x in eta_pow(12)]
    print("24 E4 D s + 8 E6 s = 20 eta^12 for the second solution s (Phi_8 s = 20)")
    # T-eigenvalues e(-1/3) and e(1/2) differ, and e(-1/3)^2 = e(-2/3) != e(1/6)

    # c = 7: E_{4,1} components, e(D) = -252 H(3, D), h_0 = sum_{D = 0 (4)}, h_1 = sum_{D = 3 (4)}
    e41 = {D: -252 * cohen_H(3, D) for D in range(0, 4 * K + 4)}
    h0 = [e41[4 * k] for k in range(K)]
    h1 = [e41[4 * k + 3] for k in range(K)]
    assert h0[:3] == [1, 126, 756] and h1[:2] == [56, 576]
    E7_0 = mul(h0, eta_pow(-7))
    E7_1 = mul(h1, eta_pow(-7))
    assert E7_0[:3] == [1, 133, 1673] and E7_1[:2] == [56, 968]
    assert solves(lam(7), F(-7, 24), E7_0)
    assert solves(lam(7), F(11, 24), E7_1)
    print("h_0/eta^7 = q^(-7/24)(1 + 133 q + 1673 q^2 + ...), "
          "h_1/eta^7 = q^(11/24)(56 + 968 q + ...) solve the c = 7 equation")
    # E4 = h_0 theta_{1,0} + h_1 theta_{1,1} (E_{4,1}(tau, 0) = theta_E8 = E4), as series in q^(1/4)
    th0 = [F(0)] * (4 * K)  # in powers of q^(1/4)
    th1 = [F(0)] * (4 * K)
    for n in range(-2 * K, 2 * K + 1):
        if 4 * n * n < 4 * K:
            th0[4 * n * n] += 1
        if 0 <= (2 * n + 1) ** 2 < 4 * K:
            th1[(2 * n + 1) ** 2] += 1
    def up(h, off):
        return [h[(m - off) // 4] if m >= off and (m - off) % 4 == 0 and (m - off) // 4 < K
                else F(0) for m in range(4 * K)]
    H0, H1 = up(h0, 0), up(h1, 3)
    tot = [sum(H0[i] * th0[m - i] + H1[i] * th1[m - i] for i in range(m + 1))
           for m in range(4 * K)]
    for m in range(4 * K):
        assert tot[m] == (e4(m // 4) if m % 4 == 0 else 0), m
    print(f"E4 = h_0 theta_(1,0) + h_1 theta_(1,1) to q^{K - 1}: "
          "chi_E8 = sum_mu chi^A1_mu chi^E7_mu")
    # E7 as the dual of the semion (MMSDuality): Phi_1 u = (24 E4 D u + E6 u)/eta^12
    E6 = [e6(i) for i in range(K)]
    t0 = [F(0)] * K  # theta_{1,0} = sum q^{n^2}
    t1 = [F(0)] * K  # theta_{1,1} / q^{1/4} = sum q^{n^2 + n}
    for n in range(-K, K + 1):
        if n * n < K:
            t0[n * n] += 1
        if 0 <= n * n + n < K:
            t1[n * n + n] += 1
    chi0, chi1 = mul(t0, eta_pow(-1)), mul(t1, eta_pow(-1))  # q^(-1/24), q^(5/24)

    def phi1(a, f):
        Df = [(a + k) * f[k] for k in range(K)]
        return mul([24 * x + y for x, y in zip(mul(E4, Df), mul(E6, f))], eta_pow(-12))
    assert phi1(F(5, 24), chi1) == [12 * x for x in E7_0]  # q^(5/24 - 1/2) = q^(-7/24)
    p0 = phi1(F(-1, 24), chi0)  # q^(-1/24 - 1/2) = q^(-13/24), leading term cancels
    assert p0[0] == 0 and p0[1:] == [-12 * x for x in E7_1[:K - 1]]
    print("Phi_1 chi_1 = 12 chi^E7_0, Phi_1 chi_0 = -12 chi^E7_1: E7 is the dual of the semion")


if __name__ == "__main__":
    main()
