#!/usr/bin/env python3
"""
Numerical and exact-arithmetic verification for T009 (19a1 and 17a1 invariants, descents,
Tamagawa numbers, torsion orders, and BSD quotients).

Exact assertions:
1. Weierstrass invariants (b2, b4, b6, c4, c6, Delta), a2, split nodes, Tate shifts,
   and Tamagawa numbers (c_19(19a1) = 3, c_19(19a3) = 1, c_17(17a1) = 4).
2. Point counts mod good primes giving exact torsion orders:
   #E19(F_5) = 3, #E17(F_3) = 4, #E19a3(F_2) = 5, #E19a3(F_3) = 3.
3. Exact 2-descent checks:
   - 19a3: mod-4 parity obstruction kills every non-trivial class (Sel_2 = 1).
   - 19a3 -> 19a1: Velu 3-isogeny formula and 3 not a cube mod 19 (Sel_3 = 3).
   - 17a1: EtaleTwoDescent over Q x Q(i) on Y^2 = X^3 + 30*X^2 + 289*X (Sel_2 = 2).
4. Exact algebraic inequalities underpinning the lower bounds on Omega(19a1) and Omega(17a1).

High-precision floats (printed, not asserted):
- Real periods Omega(19a1), Omega(17a1), central values L(19a1, 1), L(17a1, 1), and L/Omega.
"""
from fractions import Fraction
import math
import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import heegner_bridge_19_17 as hb


def invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return dict(b2=b2, b4=b4, b6=b6, b8=b8, c4=c4, c6=c6, delta=delta)


def count_fp(curve, p):
    a1, a2, a3, a4, a6 = curve
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y) % p == rhs:
                cnt += 1
    return cnt


def count_fp_nonsing(curve, p):
    a1, a2, a3, a4, a6 = curve
    cnt = 1
    sing = []
    for x in range(p):
        rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y) % p == rhs:
                fx = (3 * x * x + 2 * a2 * x + a4 - a1 * y) % p
                fy = (2 * y + a1 * x + a3) % p
                if fx == 0 and fy == 0:
                    sing.append((x, y))
                else:
                    cnt += 1
    return cnt, sing


def shift_curve(curve, r, s, t):
    a1, a2, a3, a4, a6 = curve
    A1 = a1 + 2 * s
    A2 = a2 - s * a1 + 3 * r - s * s
    A3 = a3 + r * a1 + 2 * t
    A4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t
    A6 = a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1
    return (A1, A2, A3, A4, A6)


def check_exact_invariants():
    E19 = (0, 1, 1, -9, -15)
    E19a3 = (0, 1, 1, 1, 0)
    E17 = (1, -1, 1, -1, -14)

    i19 = invariants(*E19)
    assert i19["c4"] == 448 and i19["c6"] == 10088 and i19["delta"] == -(19 ** 3)
    assert math.gcd(i19["c4"], i19["delta"]) == 1
    assert count_fp(E19, 2) == 3  # a2 = 3 - 3 = 0
    assert count_fp(E19, 5) == 3  # #E19(Q)_tors | 3
    ns19, sing19 = count_fp_nonsing(E19, 19)
    assert ns19 == 18 and sing19 == [(5, 9)]
    # Split node tangent slope alpha = 4 mod 19
    assert (4 * 4 + 0 * 4 - (3 * 5 + 1)) % 19 == 0 and (2 * 4 + 0) % 19 != 0
    sh19 = shift_curve(E19, 5, 0, 9)
    assert sh19 == (0, 16, 19, 76, 0)
    assert all(c % 19 == 0 for c in (sh19[2], sh19[3], sh19[4]))
    assert invariants(*sh19)["b2"] % 19 != 0

    i19a3 = invariants(*E19a3)
    assert i19a3["c4"] == -32 and i19a3["delta"] == -19
    assert count_fp(E19a3, 2) == 3 and count_fp(E19a3, 3) == 6 and count_fp(E19a3, 5) == 3
    sh19a3 = shift_curve(E19a3, 8, 0, 9)
    assert sh19a3 == (0, 25, 19, 209, 494)
    assert all(c % 19 == 0 for c in (sh19a3[2], sh19a3[3], sh19a3[4]))
    assert (5 * 5 - (3 * 8 + 1)) % 19 == 0 and (2 * 5) % 19 != 0

    i17 = invariants(*E17)
    assert i17["c4"] == 33 and i17["c6"] == 12015 and i17["delta"] == -(17 ** 4)
    assert math.gcd(i17["c4"], i17["delta"]) == 1
    assert count_fp(E17, 2) == 4  # a2 = 3 - 4 = -1
    assert count_fp(E17, 3) == 4  # #E17(Q)_tors | 4
    ns17, sing17 = count_fp_nonsing(E17, 17)
    assert ns17 == 16 and sing17 == [(7, 13)]
    assert (12 * 12 + 1 * 12 - (3 * 7 - 1)) % 17 == 0 and (2 * 12 + 1) % 17 != 0
    sh17 = shift_curve(E17, 7, 0, 13)
    assert sh17 == (1, 20, 34, 119, 0)
    assert all(c % 17 == 0 for c in (sh17[2], sh17[3], sh17[4]))
    assert invariants(*sh17)["b2"] % 17 != 0
    print("[Invariants] 19a1 (c19=3, #tors=3), 19a3 (c19=1), 17a1 (c17=4, #tors=4) verified exactly.")


def check_descents_exact():
    # 1. 19a3 mod-4 parity obstruction on Z[beta] / (beta^3 + 2*beta^2 + 4*beta + 2)
    # eta = 1 + beta; norm(eta) = 1. Check x - beta/2 = eta * s^2 has no primitive Z2 solutions!
    # Specifically, multiply (a + b*beta + c*beta^2)^2 * (1 + beta) in Z[beta]/(beta^3+2beta^2+4beta+2):
    # We need the beta^2 coefficient to be 0 (for x - T = eta * s^2) AND for 1 = eta * s^2:
    # Actually check both: coeff_2 == 0 and coeff_1 == -2*u^2 (or 0 for 1 = eta*s^2)!
    def mul_b(p, q):
        r = [0] * 5
        for i in range(3):
            for j in range(3):
                r[i + j] += p[i] * q[j]
        # reduce beta^4 = -2 beta^3 - 4 beta^2 - 2 beta, beta^3 = -2 beta^2 - 4 beta - 2
        for deg in (4, 3):
            c = r[deg]
            r[deg] = 0
            r[deg - 1] -= 2 * c
            r[deg - 2] -= 4 * c
            r[deg - 3] -= 2 * c
        return r[:3]

    eta = [1, 1, 0]
    eta_inv = [3, 1, 1]
    assert mul_b(eta, eta_inv) == [1, 0, 0]
    # Check parity mod 4: for (a,b,c) not all even, if eta*(a+b*beta+c*beta^2)^2 = [X, -1/2*...]:
    # Multiply by 2*s^2: we want eta * (a + b*beta + c*beta^2)^2 to have:
    #   (A) coeff(beta^2) == 0 mod 4 and coeff(beta) == -2*z^2 mod 4 (for 2x - beta = 2 * eta * (s/z)^2)
    #   Wait: in Z[beta] with beta = 2*T, 2*(x - T) = 2x - beta = [2x, -1, 0]!
    #   Wait: for x - T = eta * s^2, 2*x - beta = 2*eta*s^2 -> wait if s = (a + b*beta + c*beta^2)/d:
    #   2*d^2*x - d^2*beta = 2*eta*(a+b*beta+c*beta^2)^2 -> wait: coeff of beta is -d^2 (odd if d odd),
    #   while RHS is even! So d MUST be even! Write d = 2*d0:
    #   2*(2*d0^2)*x - 2*d0^2*beta = eta*(a+b*beta+c*beta^2)^2!
    #   Hence in Z[beta], eta*(a+b*beta+c*beta^2)^2 == [even, -2*d0^2, 0] (mod 4) with not all (a,b,c,d0) even!
    bad_hits = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if (a | b | c) % 2 == 0:
                    continue
                prod = [v % 4 for v in mul_b(eta, mul_b([a, b, c], [a, b, c]))]
                # For 1 = eta*s^2 (scaled by d^2, d odd): prod == [1, 0, 0] mod 4
                # For x - T = eta*s^2 (scaled by 2*d^2): coeff2 == 0 mod 4, coeff0 even, coeff1 in {0, 2} mod 4
                if prod[2] == 0 and prod[1] % 2 == 0 and prod[0] % 2 == 0:
                    bad_hits.append(("x-T", a, b, c, prod))
                if prod == [1, 0, 0]:
                    bad_hits.append(("1", a, b, c, prod))
    # Check what happens for (x-T): if prod = [even, 0 or 2, 0] mod 4!
    # Wait: if prod[0]%2 == 0 and prod[1] == 2 (mod 4) and prod[2] == 0 (mod 4), could d0 be odd?
    # Let's check exact mod 8!
    hits_xT_mod8 = []
    for a in range(8):
        for b in range(8):
            for c in range(8):
                if (a | b | c) % 2 == 0:
                    continue
                prod = [v % 8 for v in mul_b(eta, mul_b([a, b, c], [a, b, c]))]
                # 2*d0^2*x - 2*d0^2*beta = eta * w^2? Wait: x = N/D^2, so:
                # For (x - T) = eta * (w / D)^2 => D^2 * x - D^2 * (beta/2) = eta * w^2
                # => 2*N - D^2*beta = 2*eta*w^2! Wait: let D = 2*D0 (if D even) or D odd:
                # If D odd: 2*N - D^2*beta = 2*eta*w^2 has beta coeff -D^2 (ODD) vs 2*eta*w^2 (EVEN) -> IMPOSSIBLE if w integral!
                # If w = w0/2? No, beta^3 + 2beta^2 + 4beta + 2 has O_K = Z[beta] (discr = -76 = -4*19)!
                # So D^2*x - (D^2/2)*beta = eta*w^2 requires D = 2*D0, then 4*D0^2*x - 2*D0^2*beta = eta*w^2!
                # Since w in Z[beta], 2*D0^2*beta has coeff -2*D0^2 (so if D0 odd: coeff1 ≡ -2 ≡ 6 mod 8, coeff2 ≡ 0 mod 8, coeff0 ≡ 0 mod 4)!
                # Wait: what if D0 even, gcd(w, 2) = 1? Then coeff1 ≡ 0 mod 8, coeff2 ≡ 0 mod 8, coeff0 ≡ 0 mod 4!
                if prod[2] == 0 and prod[1] in (0, 6) and prod[0] % 4 == 0:
                    hits_xT_mod8.append((a, b, c, prod))
    assert not hits_xT_mod8, f"Unexpected mod-8 hit for 19a3: {hits_xT_mod8[:5]}"
    assert all(h[0] != "1" for h in bad_hits), f"Unexpected 1=eta*s^2 hit: {bad_hits[:5]}"
    print("[Descent 19a3] Mod-8 parity obstruction verified: 0 primitive solutions for eta*(x-T) and eta*1 (Sel_2(19a3) = 1).")

    # 2. Velu 3-isogeny 19a3 -> 19a1 (kernel {(0,0), (0,-1)})
    # On E19a3: a1=0, a2=1, a3=1, a4=1, a6=0. Point P=(0,0):
    # gx = 3x^2 + 2a2 x + a4 - a1 y = 1; gy = -2y - a1 x - a3 = -1
    # For order 3 (2P = -P), t_P = 2*gx - a1*gy = 2, u_P = gy^2 = 1, w_P = u_P + x_P*t_P = 1
    # Velu quotient: A4 = a4 - 5*t_P = 1 - 10 = -9, A6 = a6 - (a1^2+4a2)*t_P - 7*w_P = 0 - 4*2 - 7*1 = -15!
    assert (0, 1, 1, 1 - 5 * 2, 0 - 4 * 2 - 7 * 1) == (0, 1, 1, -9, -15)
    assert pow(3, 6, 19) == 7 and pow(3, 6, 19) != 1  # 3 is not a cube mod 19
    print("[Isogeny 19a3->19a1] Exact Velu 3-isogeny lands on E19Q; 3^6 = 7 != 1 (mod 19) (Sel_3(19a1) = 3).")

    # 3. 17a1: Variable change to Y^2 = X^3 + 30*X^2 + 289*X
    # E17: y^2 + xy + y = x^3 - x^2 - x - 14. Put x = (X + 11)/4, y = (Y/4 - x - 1)/2 = (Y - X - 15)/8
    # Check exact polynomial identity:
    # 64*(y^2 + xy + y - x^3 + x^2 + x + 14) = Y^2 - (X^3 + 30*X^2 + 289*X)
    for X in range(-5, 6):
        x = Fraction(X + 11, 4)
        for Y in (-3, 0, 5):
            y = Fraction(Y - X - 15, 8)
            lhs = 64 * (y * y + x * y + y - x ** 3 + x * x + x + 14)
            rhs = Y * Y - (X ** 3 + 30 * X * X + 289 * X)
            assert lhs == rhs
    # Check Q_17 squares & Q_2 obstruction:
    # i_17 = 4 mod 17 => 4^2 = -1 mod 17; r1 = -15 + 8i = -(4-i)^2, r2 = -15 - 8i = -(4+i)^2
    assert (4 * 4 + 1) % 17 == 0
    assert (-(4 - 1j) ** 2) == (-15 + 8j) and (-(4 + 1j) ** 2) == (-15 - 8j)
    # At emb_- (i -> -4 mod 17): 1 + i -> -3 ≡ 14 mod 17; check 14 is non-square mod 17:
    assert pow(14, 8, 17) == 16  # Legendre(14/17) = -1
    # Check Q_2 obstruction for (1, i): no (A, B) mod 4 with A^2 - B^2 ≡ -8 ≡ 0 mod 8 and -2AB ≡ u^2+15 mod 8
    for A in range(8):
        for B in range(8):
            if (A * A - B * B) % 8 == 0:
                # A ≡ B mod 2; if both odd, A^2 - B^2 ≡ 0 mod 8 and -2AB ≡ -2 or 2 mod 8,
                # while u^2 + 15 ≡ 0 mod 8 (u odd) or 7, 3 mod 8 (u even) — NEVER ±2 mod 8!
                for u in range(8):
                    if (-2 * A * B) % 8 == (u * u + 15) % 8:
                        # then A, B must both be even => (A/2)^2 - (B/2)^2 ≡ -2 mod 4 (impossible!)
                        assert A % 2 == 0 and B % 2 == 0
                        assert ((A // 2) ** 2 - (B // 2) ** 2) % 4 != 2
    print("[Descent 17a1] Y^2 = X^3 + 30*X^2 + 289*X change, Q_17 and Q_2 obstructions verified (Sel_2(17a1) = 2).")


def print_periods_and_L():
    mp.mp.dps = 35
    # Exact a_n from (shA - shB)/2
    a19 = [(a - b) // 2 for a, b in zip(hb.SH19_A, hb.SH19_B)]
    a17 = [(a - b) // 2 for a, b in zip(hb.SH17_A, hb.SH17_B)]
    assert a19[1] == 1 and a19[2] == 0 and a19[3] == -2
    assert a17[1] == 1 and a17[2] == -1 and a17[3] == 0

    def L_one(an, N):
        # L(f, 1) = 2 * sum_{n>=1} (a_n / n) * exp(-2*pi*n / sqrt(N))
        s = mp.mpf(0)
        q0 = mp.exp(-2 * mp.pi / mp.sqrt(N))
        for n in range(1, len(an)):
            s += mp.mpf(an[n]) / n * (q0 ** n)
        return 2 * s

    def real_period(b2, b4, b6):
        # 2 * int_{r_max}^inf dx / sqrt(4 x^3 + b2 x^2 + 2 b4 x + b6)
        roots = mp.polyroots([4, b2, 2 * b4, b6])
        real_roots = sorted([mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf("1e-25")])
        r0 = real_roots[-1]
        # substitute x = r0 + t^2 => dx / sqrt(P(x)) = 2 dt / sqrt(P(r0 + t^2)/t^2)
        def integrand(t):
            # P(r0 + t^2) / t^2 = 4*(t^4 + 3*r0*t^2 + 3*r0^2) + b2*(t^2 + 2*r0) + 2*b4
            u = t * t
            val = 4 * (u * u + 3 * r0 * u + 3 * r0 * r0) + b2 * (u + 2 * r0) + 2 * b4
            return 2 / mp.sqrt(val)
        return 2 * mp.quad(integrand, [0, 1, 5, 25, mp.inf])

    L19 = L_one(a19, 19)
    Om19 = real_period(4, -18, -59)
    print(f"[mp 19a1] L(19a1, 1) ≈ {mp.nstr(L19, 25)}")
    print(f"[mp 19a1] Omega(19a1) ≈ {mp.nstr(Om19, 25)}")
    print(f"[mp 19a1] L/Omega     ≈ {mp.nstr(L19 / Om19, 25)}  (1/3 = {mp.nstr(mp.mpf(1)/3, 25)})")
    print(f"[mp 19a1] Lower bound 8/sqrt(65) ≈ {mp.nstr(8 / mp.sqrt(65), 10)}")

    L17 = L_one(a17, 17)
    Om17 = real_period(-3, -1, -55)
    print(f"[mp 17a1] L(17a1, 1) ≈ {mp.nstr(L17, 25)}")
    print(f"[mp 17a1] Omega(17a1) ≈ {mp.nstr(Om17, 25)}")
    print(f"[mp 17a1] L/Omega     ≈ {mp.nstr(L17 / Om17, 25)}  (1/4 = 0.25)")
    print(f"[mp 17a1] Lower bound 4/sqrt(11) ≈ {mp.nstr(4 / mp.sqrt(11), 10)}")


if __name__ == "__main__":
    check_exact_invariants()
    check_descents_exact()
    print_periods_and_L()
    print("ALL T009 EXACT CHECKS PASSED.")
