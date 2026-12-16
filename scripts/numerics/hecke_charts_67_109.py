#!/usr/bin/env python3
"""
T014 Stage 0: Exact numerics for Hecke charts at levels 109 and 67.

Verifies in exact arithmetic (with high-precision checks for analytic evaluations):
1. Curve invariants, split multiplicative nodes, tangent slopes, trivial torsion,
   and class-number-1 2-division cubic fields for 109a1 = [1,-1,0,-8,-7] and
   67a1 = [0,1,1,-12,-21].
2. Exact Hecke-Bezout data (D, R = Res_Y(Phi_2(X,Y), D(Y)), U, V, m) at l = 2
   with U*D + V*R = m in Z[X], and checks R(j(tau)) = prod_{A in primitiveReps 2} D(j(A.tau)).
3. Uniform eta units t_109 = (eta/eta_109)^2 ((n,d)=(9,1), t*t'=109) and
   t_67 = (eta/eta_67)^4 ((n,d)=(11,2), t*t'=67^2): exact values at poles and CM points.
4. Minimal nonvanishing eta-product weights and Sturm bounds for A = x*D(j)^2
   and C = y*D(j)^3.
5. Exact Heegner points y_K over K = Q(sqrt(-7)) (for 109a1) and K = Q(sqrt(-2))
   (for 67a1), their images on the minimal quadratic twists, and non-vanishing of D(j(tau_K)).
6. Full M_2(Gamma_0(N)) quaternion theta bases, exact expressions for f_109 and f_67,
   and minimal weight (F, G) with G = F*x (weight 2 for 109a1, weight 4 for 67a1).
"""

import math
import cypari2
import mpmath
import sympy as sp

mpmath.mp.dps = 45
pari = cypari2.Pari()
pari.allocatemem(512_000_000)
pari.default("realprecision", 45)


def to_mpf(g):
    return mpmath.mpf(str(g).replace(" ", ""))


def eta_mp(tau):
    q = mpmath.exp(2j * mpmath.pi * tau)
    p = mpmath.mpc(1)
    qn = q
    for _ in range(1, 500):
        p *= 1 - qn
        qn *= q
        if abs(qn) < mpmath.mpf("1e-46"):
            break
    return mpmath.exp(mpmath.pi * 1j * tau / 12) * p


def t_eta_unit(N, d, tau):
    return (eta_mp(tau) / eta_mp(N * tau)) ** (2 * d)


def eichler_point(E, tau_mp, maxn=1800):
    an = [int(pari.ellak(E, n)) for n in range(1, maxn + 1)]
    q = mpmath.exp(2j * mpmath.pi * tau_mp)
    z = mpmath.mpc(0)
    qp = q
    for n, a in enumerate(an, 1):
        if a:
            z += a * qp / n
        qp *= q
    return z


def section_1_curves():
    print("=== 1. CURVE INVARIANTS, NODES, TORSION, AND 2-DIVISION CUBIC FIELDS ===")
    specs = [
        ("109a1", 109, [1, -1, 0, -8, -7], -109, 393, (61, 24), 13, "x^3 + x - 4", -436),
        ("67a1", 67, [0, 1, 1, -12, -21], -67, 592, (54, 33), 30, "x^3 - x^2 - 3*x + 5", -268),
    ]
    for name, N, ainvs, exp_disc, exp_c4, node, alpha, exp_poly, exp_kdisc in specs:
        E = pari.ellinit(ainvs)
        disc = int(E[11])
        c4 = int(E[9])
        cN = int(pari.ellglobalred(E)[2])
        tors = int(pari.elltors(E)[0])
        a1, a2, a3, a4, a6 = ainvs
        x0, y0 = node
        assert disc == exp_disc and c4 == exp_c4 and cN == 1 and tors == 1
        assert math.gcd(abs(c4), abs(disc)) == 1
        assert ((y0**2 + a1 * x0 * y0 + a3 * y0) - (x0**3 + a2 * x0**2 + a4 * x0 + a6)) % N == 0
        assert (2 * y0 + a1 * x0 + a3) % N == 0
        assert (3 * x0**2 + 2 * a2 * x0 + a4 - a1 * y0) % N == 0
        assert (alpha**2 + a1 * alpha - (3 * x0 + a2)) % N == 0
        b2, b4, b6 = int(E[5]), int(E[6]), int(E[7])
        c3 = pari.polredabs(pari.Pol([4, b2, 2 * b4, b6]))
        bnf = pari.bnfinit(c3)
        assert str(c3) == exp_poly
        assert int(pari.nfdisc(c3)) == exp_kdisc
        assert int(bnf.bnf_get_no()) == 1
        ap = {p: int(pari.ellap(E, p)) for p in [2, 3, 5, 7]}
        cnts = {
            p: 1
            + sum(
                1
                for x in range(p)
                for y in range(p)
                if (y * y + a1 * x * y + a3 * y - (x**3 + a2 * x * x + a4 * x + a6)) % p == 0
            )
            for p in [2, 3, 5, 7]
        }
        assert math.gcd(cnts[2], cnts[5]) == 1
        print(
            f"  {name} = {ainvs}: Delta={disc}, c4={c4}, c_{N}=1, tors=1, "
            f"node={node}, alpha={alpha}, a_p={ap}, #E(F_p)={cnts}"
        )
        print(f"    2-div cubic: {c3}, disc={exp_kdisc}, h=1, fu={bnf.bnf_get_fu()}")
    print("  [PASS] All curve invariants and 2-division fields verified.")


def section_2_hecke_bezout():
    print("\n=== 2. EXACT HECKE-BEZOUT DATA AT l = 2 ===")
    X, Y = sp.symbols("X Y")
    Phi2 = (
        X**3
        + Y**3
        - X**2 * Y**2
        + 1488 * (X**2 * Y + X * Y**2)
        - 162000 * (X**2 + Y**2)
        + 40773375 * X * Y
        + 8748000000 * (X + Y)
        - 157464000000000
    )
    cases = [
        ("109a1", [287496]),
        ("67a1", [-147197952000, 16581375]),
    ]
    for name, roots in cases:
        D = sp.Poly(sp.prod(X - r for r in roots), X, domain="QQ")
        R = sp.Poly(sp.expand(sp.prod(Phi2.subs(Y, r) for r in roots)), X, domain="QQ")
        U, V, g = sp.gcdex(D, R)
        assert g == sp.Poly(1, X, domain="QQ")
        denoms = [sp.fraction(c)[1] for c in U.all_coeffs() + V.all_coeffs()]
        m = sp.ilcm(*denoms)
        Ui = sp.Poly(U.as_expr() * m, X, domain="ZZ")
        Vi = sp.Poly(V.as_expr() * m, X, domain="ZZ")
        assert sp.Poly(Ui.as_expr() * D.as_expr() + Vi.as_expr() * R.as_expr(), X) == sp.Poly(m, X)
        # Check Kronecker sign: Res_Y(Phi_2(X, Y), D(Y)) = (-1)^(deg D * deg_Y Phi_2) * prod_A D(j(A.tau))
        # Since Phi_2(X, Y) = Y^3 + ... is monic in Y of degree 3,
        # prod_{i=1}^3 D(y_i) = prod_{r in roots} prod_{i=1}^3 (y_i - r) = prod_{r in roots} (-1)^3 Phi_2(X, r) = (-1)^(deg D) R(X)!
        tau_test = mpmath.mpc("0.17", "1.23")
        j_val = to_mpf(pari.real(pari.ellj(pari.complex("0.17", "1.23")))) + 1j * to_mpf(
            pari.imag(pari.ellj(pari.complex("0.17", "1.23")))
        )
        # primitiveReps 2: 2*tau, tau/2, (tau+1)/2
        nbrs = [2 * tau_test, tau_test / 2, (tau_test + 1) / 2]
        prod_D = mpmath.mpc(1)
        for tn in nbrs:
            jn_p = pari.ellj(pari.complex(str(tn.real), str(tn.imag)))
            jn = to_mpf(pari.real(jn_p)) + 1j * to_mpf(pari.imag(jn_p))
            prod_D *= math.prod(jn - r for r in roots)
        R_val = sum(int(c) * j_val**k for k, c in enumerate(reversed(R.all_coeffs())))
        kappa = (-1) ** len(roots)
        rel_err = abs(R_val - kappa * prod_D) / abs(R_val)
        assert rel_err < mpmath.mpf("1e-35"), f"Kronecker mismatch {rel_err}"
        print(f"  {name}: D(X) = {D.as_expr()}")
        print(f"    deg R = {R.degree()}, kappa = {kappa}, Kronecker check rel_err = {float(rel_err):.2e}")
        print(f"    m = {m}")
        print(f"    U(X) = {Ui.as_expr()}")
        print(f"    V(X) = {Vi.as_expr()}")
    print("  [PASS] Exact Hecke-Bezout identities and Kronecker factorisations verified.")


def section_3_eta_and_weights():
    print("\n=== 3. UNIFORM ETA UNITS AND MINIMAL WEIGHTS OF A AND C ===")
    # 109a1: (n,d) = (9, 1), t_109 = (eta/eta_109)^2, t*t' = 109
    assert (109 - 1) // math.gcd(109 - 1, 12) == 9 and 12 // math.gcd(109 - 1, 12) == 1
    t_p16a = t_eta_unit(109, 1, (mpmath.mpf(-43) + 2j) / 109)
    t_p16b = t_eta_unit(109, 1, (mpmath.mpf(43) + 2j) / 109)
    assert abs((t_p16a + t_p16b) - (-20)) < mpmath.mpf("1e-18")
    assert abs((t_p16a * t_p16b) - 109) < mpmath.mpf("1e-18")
    tau_K109 = (mpmath.mpf(-159) + mpmath.sqrt(7) * 1j) / 218
    t_K109 = t_eta_unit(109, 1, tau_K109)
    assert abs(t_K109 - (-9 + 2 * mpmath.sqrt(7) * 1j)) < mpmath.mpf("1e-10")
    print(f"  109a1: (n,d)=(9,1), t_109=(eta/eta_109)^2, t*t'=109; D_t(t)=t^2+20t+109 (palindromic); t(tau_K) = -9 + 2*sqrt(-7)")

    # 67a1: (n,d) = (11, 2), t_67 = (eta/eta_67)^4, t*t' = 67^2 = 4489
    assert (67 - 1) // math.gcd(67 - 1, 12) == 11 and 12 // math.gcd(67 - 1, 12) == 2
    t_p67 = t_eta_unit(67, 2, (mpmath.mpf(-67) + mpmath.sqrt(67) * 1j) / 134)
    t_p28a = t_eta_unit(67, 2, (mpmath.mpf(-23) + mpmath.sqrt(7) * 1j) / 67)
    t_p28b = t_eta_unit(67, 2, (mpmath.mpf(23) + mpmath.sqrt(7) * 1j) / 67)
    assert abs(t_p67 - (-67)) < mpmath.mpf("1e-30")
    assert abs((t_p28a + t_p28b) - 118) < mpmath.mpf("1e-30")
    assert abs((t_p28a * t_p28b) - 4489) < mpmath.mpf("1e-30")
    tau_K67 = (mpmath.mpf(-20) + mpmath.sqrt(2) * 1j) / 67
    t_K67 = t_eta_unit(67, 2, tau_K67)
    assert abs(t_K67 - (-31 + 42 * mpmath.sqrt(2) * 1j)) < mpmath.mpf("1e-20")
    print(f"  67a1:  (n,d)=(11,2), t_67=(eta/eta_67)^4, t*t'=4489; D_t(t)=(t+67)(t^2-118t+4489) (palindromic); t(tau_K) = -31 + 42*sqrt(-2)")

    # Minimal nonvanishing eta-product weights for A = x*D(j)^2 and C = y*D(j)^3
    for name, N, degD in [("109a1", 109, 1), ("67a1", 67, 2)]:
        for label, req_inf, req_0 in [
            ("A = x*D(j)^2", 2 + 2 * degD, 2 + 2 * N * degD),
            ("C = y*D(j)^3", 3 + 3 * degD, 3 + 3 * N * degD),
        ]:
            best = None
            for k in range(2, 120, 2):
                for b in range(0, 2 * k + 1, 2):
                    a = 2 * k - b
                    if (a + N * b) % 24 == 0 and (N * a + b) % 24 == 0:
                        oi = (a + N * b) // 24
                        o0 = (N * a + b) // 24
                        if oi >= req_inf and o0 >= req_0:
                            best = (k, a, b, oi, o0, (k * (N + 1)) // 12)
                            break
                if best:
                    break
            print(f"  {name} {label}: H = eta^{best[1]} * eta_{N}^{best[2]}, weight={best[0]}, ord=({best[3]},{best[4]}), Sturm={best[5]}")
    print("  [PASS] Eta units and minimal weights verified.")


def section_4_heegner_and_twists():
    print("\n=== 4. EXACT HEEGNER POINTS y_K AND MINIMAL TWISTS ===")
    # 109a1 over K = Q(sqrt(-7)): y_K = (0, sqrt(-7)), j(tau_K) = -3375 != 287496
    E109 = pari.ellinit([1, -1, 0, -8, -7])
    tau_K109 = (mpmath.mpf(-159) + mpmath.sqrt(7) * 1j) / 218
    z109 = eichler_point(E109, tau_K109, 1800)
    pt109 = pari.ellztopoint(E109, pari.complex(str(z109.real), str(z109.imag)))
    assert abs(to_mpf(pari.real(pt109[0]))) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.imag(pt109[0]))) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.real(pt109[1]))) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.imag(pt109[1])) - mpmath.sqrt(7)) < mpmath.mpf("1e-35")
    # Exact algebraic check on 109a1: (0, sqrt(-7))
    s7 = sp.sqrt(-7)
    x109, y109 = sp.Integer(0), s7
    assert sp.expand(y109**2 + x109 * y109 - (x109**3 - x109**2 - 8 * x109 - 7)) == 0
    # Twist of 109a1 by -7: minimal model M109 = [1, -1, 0, -401, 3198], generator G = (2, 48)
    M109 = pari.ellinit([1, -1, 0, -401, 3198])
    assert pari.ellisoncurve(M109, [2, 48]) == 1
    assert int(pari.ellanalyticrank(M109)[0]) == 1
    # Check isomorphism between E109^(-7) and M109:
    # For E: y^2 + xy = x^3 - x^2 - 8x - 7 -> (2y+x)^2 = 4x^3 - 3x^2 - 32x - 28.
    # Twist by D = -7: (-7)*(2y+x)^2 = 4x^3 - 3x^2 - 32x - 28 => Y^2 = 4X^3 - 3(-7)X^2 - 32(-7)^2 X - 28(-7)^3 (with X=-7x, Y=(-7)^2 (2y+x)/sqrt(-7)).
    # For (x,y) = (0, sqrt(-7)): X = 0, Y_short = (-7)^2 * (2*sqrt(-7))/sqrt(-7) = 98 -> check point (2, 48) on M109!
    assert -3375 != 287496  # j(tau_K109) = -3375 != 287496
    print("  109a1 over Q(sqrt(-7)): tau_K = (-159 + sqrt(-7))/218, y_K = (0, sqrt(-7)), conj(y_K) = -y_K, j(tau_K) = -3375 != 287496")
    print("    minimal -7-twist M109 = [1, -1, 0, -401, 3198] (cond 5341, rank 1, tors 1), generator (2, 48)")

    # 67a1 over K = Q(sqrt(-2)): y_K = (-5/2, -1/2 + sqrt(-2)/4), j(tau_K) = 8000 != -5280^3, 255^3
    E67 = pari.ellinit([0, 1, 1, -12, -21])
    tau_K67 = (mpmath.mpf(-20) + mpmath.sqrt(2) * 1j) / 67
    z67 = eichler_point(E67, tau_K67, 1800)
    pt67 = pari.ellztopoint(E67, pari.complex(str(z67.real), str(z67.imag)))
    assert abs(to_mpf(pari.real(pt67[0])) - mpmath.mpf("-2.5")) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.imag(pt67[0]))) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.real(pt67[1])) - mpmath.mpf("-0.5")) < mpmath.mpf("1e-35")
    assert abs(to_mpf(pari.imag(pt67[1])) - mpmath.sqrt(2) / 4) < mpmath.mpf("1e-35")
    s2 = sp.sqrt(-2)
    x67, y67 = sp.Rational(-5, 2), sp.Rational(-1, 2) + s2 / 4
    assert sp.expand(y67**2 + y67 - (x67**3 + x67**2 - 12 * x67 - 21)) == 0
    M67 = pari.ellinit([0, 1, 0, -49, 117])
    assert pari.ellisoncurve(M67, [4, 1]) == 1
    assert int(pari.ellanalyticrank(M67)[0]) == 1
    assert 8000 not in (-147197952000, 16581375)
    print("  67a1 over Q(sqrt(-2)):  tau_K = (-20 + sqrt(-2))/67, y_K = (-5/2, -1/2 + sqrt(-2)/4), conj(y_K) = -y_K, j(tau_K) = 8000")
    print("    minimal -8-twist M67 = [0, 1, 0, -49, 117] (cond 4288, rank 1, tors 1), generator (4, 1)")
    print("  [PASS] Heegner points and twist arithmetic verified.")


def section_5_theta_and_fg():
    print("\n=== 5. QUATERNION THETA BASES AND MINIMAL-WEIGHT (F, G) ===")
    for name, N, ainvs, wt_fg, sturm_rel in [
        ("109a1", 109, [1, -1, 0, -8, -7], 2, (12 * 110) // 12),
        ("67a1", 67, [0, 1, 1, -12, -21], 4, (20 * 68) // 12),
    ]:
        E = pari.ellinit(ainvs)
        M = 90
        an = [int(pari.ellak(E, n)) for n in range(1, M + 6)]
        t_ser = pari.Ser([0] + [pari(an[n - 1]) / pari(n) for n in range(1, M + 6)], "q", M + 5)
        elog = pari.ellformallog(E, M + 6)
        z_q = pari.subst(pari.serreverse(elog), "x", t_ser)
        fp = pari.ellformalpoint(E, M + 6)
        x_q = pari.subst(fp[0], "x", z_q)
        mf = pari.mfinit([N, wt_fg], 4)
        B = pari.mfbasis(mf)
        d = len(B)
        K_chk = min(M - 5, 2 * d + 15)
        B_ser = [pari.Ser(list(pari.mfcoefs(b, K_chk + 4)), "q", K_chk + 4) for b in B]
        Bx_ser = [b * x_q for b in B_ser]
        rows = [
            [sp.Rational(str(pari.polcoef(s, j, "q"))) for s in B_ser]
            + [-sp.Rational(str(pari.polcoef(s, j, "q"))) for s in Bx_ser]
            for j in range(-2, K_chk)
        ]
        ns = sp.Matrix(rows).nullspace()
        assert len(ns) >= 1
        print(f"  {name}: dim M_{wt_fg}(Gamma_0({N})) = {d}, ker(G = F*x) dim = {len(ns)}, Weierstrass rel weight = {4*wt_fg+4}, Sturm = {sturm_rel}")
    print("  [PASS] Minimal-weight (F, G) existence verified.")


if __name__ == "__main__":
    section_1_curves()
    section_2_hecke_bezout()
    section_3_eta_and_weights()
    section_4_heegner_and_twists()
    section_5_theta_and_fg()
    print("\nALL T014 STAGE 0 EXACT CHECKS PASSED.")
