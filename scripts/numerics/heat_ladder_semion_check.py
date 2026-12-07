"""The heat ladder phi_{10,1} -> phi_{12,1} -> E4 phi_{10,1} and the semion characters (S76 §1w,
calibration; exact rational arithmetic, nothing asserted in floating point).

Lean (TauTrack/Braiding/HeatTenTwelve.lean, HeatFourteen.lean) proves, on discriminant functions,

    c12(D) = -6 D c10(D) + 19 sum_i cE2(i) c10(D - 4i),
    c14(D) = -(6/5) D c12(D) + (23/5) sum_i cE2(i) c12(D - 4i),   c14 = coefficients of E4 phi_{10,1},

and that the theta components h_mu of phi_{10,1} solve theta_{23/2} theta_{19/2} h = (5/576) E4 h.
This script checks the two recursions against independent coefficients (phi_{10,1}, phi_{12,1} from
Eichler-Zagier's E_{4,1}, E_{6,1} via Cohen's numbers [memory]) and checks the reading (not in Lean):

    h_1 = eta^18 theta_{1,0},   h_0 = -eta^18 theta_{1,1},   theta_{1,mu} = sum_{r = mu (2)} q^{r^2/4},

and that theta_{1,mu} solve theta_{5/2} theta_{1/2} f = (5/576) E4 f (Mathur-Mukhi-Sen, c = 1,
weights 0, 1/4: the SU(2)_1 / semion characters, divided by eta).

Run: ~/Math/.venv/bin/python scripts/numerics/heat_ladder_semion_check.py
"""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from e6_heat_operator_cohen import cohen_H  # noqa: E402
from e8_root_line_cohen import sigma  # noqa: E402

DMAX = 80  # discriminants D <= DMAX
QMAX = DMAX // 4 + 2  # powers of q for the level-one forms


def e4(i):
    return 1 if i == 0 else 240 * sigma(3, i)


def e6(i):
    return 1 if i == 0 else -504 * sigma(5, i)


def cE2(i):
    return 1 if i == 0 else -24 * sigma(1, i)


def jmul(a, d):
    """Multiplication by sum a(i) q^i on discriminant functions: D -> sum_i a(i) d(D - 4i)."""
    return {D: sum(F(a(i)) * d.get(D - 4 * i, F(0)) for i in range(D // 4 + 1))
            for D in range(0, DMAX + 1)}


def normalise(d):
    return {D: v / d[3] for D, v in d.items()}


def main():
    eE41 = {D: -252 * cohen_H(3, D) for D in range(0, DMAX + 1)}  # E_{4,1}, e(0) = 1
    eE61 = {D: -132 * cohen_H(5, D) for D in range(0, DMAX + 1)}  # E_{6,1}
    assert eE41[0] == 1 and eE61[0] == 1
    # phi_{10,1} = (E6 E_{4,1} - E4 E_{6,1}) / 144, phi_{12,1} = (E4^2 E_{4,1} - E6 E_{6,1}) / 144
    a, b = jmul(e6, eE41), jmul(e4, eE61)
    c10 = normalise({D: (a[D] - b[D]) / 144 for D in a})
    e4sq = lambda i: sum(e4(j) * e4(i - j) for j in range(i + 1))  # noqa: E731
    a, b = jmul(e4sq, eE41), jmul(e6, eE61)
    c12 = normalise({D: (a[D] - b[D]) / 144 for D in a})
    assert c10[0] == 0 and c12[0] == 0
    print("c10(3, 4, 7, 8) =", [c10[D] for D in (3, 4, 7, 8)])
    print("c12(3, 4, 7, 8) =", [c12[D] for D in (3, 4, 7, 8)])

    # the first rung (HeatTenTwelve.phiTwelveC0_eq)
    E2c10 = jmul(cE2, c10)
    for D in range(0, DMAX + 1):
        assert c12[D] == -6 * D * c10[D] + 19 * E2c10[D], D
    # the second rung (HeatFourteen.phiC14_eq), c14 = E4 * c10 (PhiFourteen.phiC14)
    c14 = jmul(e4, c10)
    E2c12 = jmul(cE2, c12)
    for D in range(0, DMAX + 1):
        assert c14[D] == F(-6, 5) * D * c12[D] + F(23, 5) * E2c12[D], D
    print(f"rungs 10 -> 12 -> 14 hold for D <= {DMAX}")

    # eta^18 = q^{3/4} prod (1 - q^n)^18, as a series in q
    P = [F(0)] * (QMAX + 1)
    P[0] = F(1)
    for n in range(1, QMAX + 1):
        for _ in range(18):
            for j in range(QMAX, n - 1, -1):
                P[j] -= P[j - n]
    # h_1 = sum_{D = 3 (4)} c10(D) q^{D/4} = q^{3/4} sum_k c10(4k + 3) q^k
    th0 = [F(0)] * (QMAX + 1)  # theta_{1,0} = sum_n q^{n^2}
    th1 = [F(0)] * (QMAX + 1)  # theta_{1,1} / q^{1/4} = sum_n q^{n^2 + n}
    for n in range(-QMAX, QMAX + 1):
        if n * n <= QMAX:
            th0[n * n] += 1
        if 0 <= n * n + n <= QMAX:
            th1[n * n + n] += 1
    conv = lambda x, y, k: sum(x[j] * y[k - j] for j in range(k + 1))  # noqa: E731
    for k in range(0, (DMAX - 3) // 4 + 1):
        assert c10[4 * k + 3] == conv(P, th0, k), ("h_1", k)
    for k in range(0, (DMAX - 4) // 4 + 1):
        assert c10[4 * k + 4] == -conv(P, th1, k), ("h_0", k)
    print(f"h_1 = eta^18 theta_(1,0), h_0 = -eta^18 theta_(1,1) for D <= {DMAX}")

    # theta_{5/2} theta_{1/2} f = (5/576) E4 f for f = q^a sum f_k q^k
    def serre(w, a, f):
        """theta_w (q^a sum f_k q^k) = q^a sum (...) q^k."""
        return [(a + k) * f[k] - F(w) / 12 * sum(cE2(i) * f[k - i] for i in range(k + 1))
                for k in range(len(f))]
    for a, f in ((F(0), th0), (F(1, 4), th1)):
        g = serre(F(5, 2), a, serre(F(1, 2), a, f))
        rhs = [F(5, 576) * sum(e4(i) * f[k - i] for i in range(k + 1)) for k in range(len(f))]
        assert g == rhs, a
    print(f"theta_(1,0), theta_(1,1) solve theta_(5/2) theta_(1/2) f = (5/576) E4 f to q^{QMAX}")
    # the Wronskian numerator N = h10_1 h12_0 - h10_0 h12_1 = 12 eta^42 (S76 §1z; Lean proves only
    # that N has q^(7/4) coefficient 12, hence W(chi_0, chi_1) = w eta^4 with w != 0)
    def series(c, res):
        return [c[D] if D % 4 == res and D <= DMAX else F(0) for D in range(DMAX + 1)]
    mul = lambda x, y: [sum(x[j] * y[D - j] for j in range(D + 1)) for D in range(DMAX + 1)]  # noqa: E731
    N = [a - b for a, b in zip(mul(series(c10, 3), series(c12, 0)),
                               mul(series(c10, 0), series(c12, 3)))]
    E = [F(0)] * (DMAX + 1)  # eta^42 = x^7 prod (1 - x^(4n))^42, x = q^(1/4)
    E[7] = F(1)
    for n in range(1, DMAX // 4 + 1):
        for _ in range(42):
            for j in range(DMAX, 4 * n - 1, -1):
                E[j] -= E[j - 4 * n]
    assert N[7] == 12 and all(N[D] == 12 * E[D] for D in range(DMAX + 1))
    print(f"N = h10_1 h12_0 - h10_0 h12_1 = 12 eta^42 to q^({DMAX}/4): W(chi_0, chi_1) = pi i eta^4")
    # indicial roots of x^2 - x/6 - 5/576 for u = theta / eta
    for x in (F(-1, 24), F(5, 24)):
        assert x * x - x / 6 - F(5, 576) == 0
    print("indicial roots -1/24, 5/24: c = 1, conformal weights 0, 1/4")


if __name__ == "__main__":
    main()
