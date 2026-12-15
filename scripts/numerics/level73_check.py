#!/usr/bin/env python3
"""
T012 Stage 0: Exact numerical and algebraic verification for level 73 (73a1 & 73a2),
the two-chart reach table (primes N < 200), T014 Hecke-chart data (67a1 & 109a1),
and stretch geometry (89b1 & 113a1).

Run under 4G memory cap:
    systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
      ~/Math/.venv/bin/python -I scripts/numerics/level73_check.py
"""

import cmath
import math
from itertools import combinations_with_replacement
import cypari2


def pmat(pari, rows):
    return pari.Mat([pari.Col(r) for r in rows])


def eta_prod(pari, step, prec):
    arr = [0] * (prec + 1)
    arr[0] = 1
    k = 1
    while True:
        e1 = step * k * (3 * k - 1) // 2
        e2 = step * k * (3 * k + 1) // 2
        if e1 > prec:
            break
        sgn = -1 if k % 2 == 1 else 1
        arr[e1] += sgn
        if e2 <= prec:
            arr[e2] += sgn
        k += 1
    return pari.Ser(arr, "q")


def e4_ser(pari, step, prec):
    arr = [0] * (prec + 1)
    arr[0] = 1
    for m in range(1, prec // step + 1):
        arr[m * step] = 240 * sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
    return pari.Ser(arr, "q")


def e6_ser(pari, step, prec):
    arr = [0] * (prec + 1)
    arr[0] = 1
    for m in range(1, prec // step + 1):
        arr[m * step] = -504 * sum(d ** 5 for d in range(1, m + 1) if m % d == 0)
    return pari.Ser(arr, "q")


def main():
    pari = cypari2.Pari()
    pari.allocatemem(256 * 10**6)
    pari.default("realprecision", 57)
    pari.default("seriesprecision", 240)

    # =========================================================================
    # 1. TWO-CHART REACH FOR ALL PRIMES N < 200 (ANALYTIC RANK 0 RATIONAL FORMS)
    # =========================================================================
    print("=== 1. TWO-CHART REACH (ALL PRIMES N < 200, ANALYTIC RANK 0) ===")
    known_curves = {
        11: [0, -1, 1, -10, -20],
        17: [1, -1, 1, -1, -14],
        19: [0, 1, 1, -9, -15],
        37: [0, 1, 1, -23, -50],
        67: [0, 1, 1, -12, -21],
        73: [1, -1, 0, 4, -3],
        89: [1, 1, 0, 4, 5],
        109: [1, -1, 0, -8, -7],
        113: [1, 1, 1, 3, -4],
        139: [1, 1, 0, -3, -4],
        179: [0, 0, 1, -1, -1],
    }
    found_rank0_levels = []
    for N_p in pari.primes([11, 200]):
        N = int(N_p)
        mf = pari.mfinit([N, 2], 0)
        if int(pari.mfdim(mf)) == 0:
            continue
        vF, _ = pari.mfsplit(mf, 0, 1)
        n_ogg = (N - 1) // math.gcd(N - 1, 12)
        l_div = [int(p) for p in pari.factor(n_ogg)[0]] if n_ogg > 1 else []
        for vf in vF:
            f = pari.mflinear(pari.mfbasis(mf), vf)
            L = pari.lfunmf(mf, f)
            L1 = pari.real(pari.lfun(L, 1))
            if abs(float(L1)) < 1e-10:
                continue
            found_rank0_levels.append(N)
            assert N in known_curves, f"Unexpected rank-0 rational newform at prime N={N}"
            E = pari.ellinit(known_curves[N])
            assert int(pari.ellglobalred(E)[0]) == N
            coefs = [int(c) for c in pari.mfcoefs(f, 200)]
            for p in [2, 3, 5, 7, 11]:
                if p != N:
                    assert int(pari.ellap(E, p)) == coefs[p]
            eis_l = [
                l for l in l_div
                if all((coefs[int(p)] - (1 + int(p))) % l == 0
                       for p in pari.primes([2, 199]) if int(p) != N)
            ]
            w1 = pari.real(E.omega()[0])
            disc = int(E[11])
            Omega = w1 if disc < 0 else 2 * w1
            r_Om = pari.bestappr(L1 / Omega, 1000)
            T0 = pari.ellztopoint(E, L1)
            if len(T0) == 2:
                T0_rat = [pari.bestappr(pari.real(c), 1000) for c in T0]
                ord_T0 = int(pari.ellorder(E, T0_rat))
            else:
                T0_rat = "O"
                ord_T0 = 1
            reached = ord_T0 > 1
            deg = int(pari.ellmoddegree(E)[0]) if pari.ellmoddegree(E).type() != "t_INT" else int(pari.ellmoddegree(E))
            print(f"  N={N:3d} E={str(known_curves[N]):20s} n={n_ogg:2d} eis={str(eis_l):4s} "
                  f"deg={deg} L/Om={str(r_Om):3s} T0={str(T0_rat):14s} ord={ord_T0} reach={reached}")
    assert found_rank0_levels == sorted(known_curves.keys())
    # Expected higher-genus reached: 37, 73, 89, 113; not reached: 67, 109, 139, 179.
    print("  [PASS] All 11 prime-level rank-0 rational newforms < 200 verified.")

    # =========================================================================
    # 2. T014 HECKE-CHART NUMERICS FOR 67a1 AND 109a1
    # =========================================================================
    print("\n=== 2. T014 HECKE-CHART NUMERICS (67a1 & 109a1) ===")
    t014_cases = [
        (67, [0, 1, 1, -12, -21], 5, [-147197952000, 16581375], [
            ("P_-67", (-pari(1) + pari.I() / pari.sqrt(67)) / 2, -147197952000),
            ("P_-28a", (-pari(23) + pari.I() * pari.sqrt(7)) / 67, 16581375),
            ("P_-28b", (pari(23) + pari.I() * pari.sqrt(7)) / 67, 16581375),
        ]),
        (109, [1, -1, 0, -8, -7], 4, [287496], [
            ("P_-16a", (-pari(43) + 2 * pari.I()) / 109, 287496),
            ("P_-16b", (pari(43) + 2 * pari.I()) / 109, 287496),
        ]),
    ]
    for N, ainv, deg_exp, j_roots, poles in t014_cases:
        E = pari.ellinit(ainv)
        assert int(pari.ellmoddegree(E)) == deg_exp
        mf = pari.mfinit([N, 2], 0)
        vF, _ = pari.mfsplit(mf, 0, 1)
        fN = None
        for vf in vF:
            cand = pari.mflinear(pari.mfbasis(mf), vf)
            cs = [int(c) for c in pari.mfcoefs(cand, 15)]
            if [int(pari.ellap(E, p)) for p in [2, 3, 5, 7]] == [cs[p] for p in [2, 3, 5, 7]]:
                fN = cand
                break
        assert fN is not None
        coefs = [int(c) for c in pari.mfcoefs(fN, 2200)]
        om = E.omega()
        w1, w2 = om[0], om[1]
        print(f"  N={N} E={ainv}: a2={coefs[2]}, a3={coefs[3]}, a5={coefs[5]}, D roots={j_roots}")
        for nm, tau, j_exp in poles:
            q = pari.exp(2 * pari.Pi() * pari.I() * tau)
            z = pari(0)
            qn = q
            for n in range(1, len(coefs)):
                c = coefs[n]
                if c:
                    z += (pari(c) / n) * qn
                qn *= q
            b_c = round(float(pari.imag(z) / pari.imag(w2)))
            a_c = round(float(pari.real(z - b_c * w2) / pari.real(w1)))
            rem = abs(complex(z - a_c * w1 - b_c * w2))
            assert rem < 1e-30, f"{nm} not a pole: rem={rem}"
            jv = pari.ellj(tau)
            assert abs(complex(jv - j_exp)) < 1e-20, f"{nm} j mismatch"
            print(f"    {nm}: tau={complex(tau):.10f}, z=({a_c})w1+({b_c})w2 (err {rem:.1e}), j={j_exp}")
        # Exact Hecke resultants Res_X(D(X), Res_Y(Phi_l(X, Y), D(Y))) = prod_{i,k} Phi_l(j_i, j_k)
        for l in [2, 3, 5]:
            Phi = pari.polmodular(l)
            prod_all = pari(1)
            for ji in j_roots:
                for jk in j_roots:
                    prod_all *= pari.subst(pari.subst(Phi, "x", ji), "y", jk)
            nz = prod_all != 0
            print(f"    l={l} (a_l={coefs[l]}): Res != 0 is {nz}")
            if N == 67:
                assert nz
            elif N == 109:
                assert nz == (l in (2, 3))
    print("  [PASS] T014 67a1 and 109a1 poles and exact Hecke resultants verified.")

    # =========================================================================
    # 3. LEVEL 73 CURVES, ISOGENY, AND 2-DESCENT DATA
    # =========================================================================
    print("\n=== 3. LEVEL 73 CURVES, ISOGENY, AND 2-ISOGENY DESCENT ===")
    E73a1 = pari.ellinit([1, -1, 0, 4, -3])
    E73a2 = pari.ellinit([1, -1, 0, -1, 0])
    assert int(pari.ellglobalred(E73a1)[0]) == 73
    assert int(pari.ellglobalred(E73a2)[0]) == 73
    assert int(E73a1[11]) == -(73 ** 2)
    assert int(E73a2[11]) == 73
    assert int(E73a1[9]) == -183 and math.gcd(183, 73) == 1
    assert int(E73a2[9]) == 57 and math.gcd(57, 73) == 1
    assert int(pari.ellglobalred(E73a1)[2]) == 2
    assert int(pari.ellglobalred(E73a2)[2]) == 1
    assert int(pari.elltors(E73a1)[0]) == 2
    assert int(pari.elltors(E73a2)[0]) == 2
    assert int(pari.ellmoddegree(E73a1)) == 3
    # Split node of 73a1 mod 73: (19, 27), slope alpha = 7
    x0, y0, alpha = 19, 27, 7
    assert (y0 * y0 + x0 * y0 - (x0**3 - x0**2 + 4 * x0 - 3)) % 73 == 0
    assert (2 * y0 + x0) % 73 == 0
    assert (y0 - 3 * x0 * x0 + 2 * x0 - 4) % 73 == 0
    assert (alpha * alpha + alpha - (3 * x0 - 1)) % 73 == 0
    # 2-isogeny models: E_{6, 73} and E_{-3, -16} / E_{-12, -256}
    assert list(pari.ellchangecurve(E73a1, [pari(1) / 2, pari(3) / 4, -pari(1) / 2, -pari(3) / 8])[:5]) == [0, 6, 0, 73, 0]
    assert list(pari.ellchangecurve(E73a2, [pari(1) / 2, 0, -pari(1) / 2, 0])[:5]) == [0, -3, 0, -16, 0]
    assert list(pari.ellchangecurve(E73a2, [pari(1) / 4, 0, -pari(1) / 2, 0])[:5]) == [0, -12, 0, -256, 0]
    # Real periods ratio: Omega(73a1) = w1, Omega(73a2) = 2*w1
    om1 = pari.real(E73a1.omega()[0])
    om2 = 2 * pari.real(E73a2.omega()[0])
    assert pari.bestappr(om1 / om2, 100) == pari(1) / 2
    print("  73a1=[1,-1,0,4,-3] (Delta=-73^2, c73=2, tors=Z/2=<(3/4,-3/8)>, node=(19,27), alpha=7)")
    print("  73a2=[1,-1,0,-1,0] (Delta=73, c73=1, tors=Z/2=<(0,0)>)")
    print("  2-isogeny form: 73a1 ~ E_{6,73} (S1={1,73}, disc=-256<0 kills -1,-73),")
    print("                  73a2 ~ E_{-3,-16} (a=-3≡1 mod 4, b=-16 -> S2={1,-1} by 2-adic lemma).")
    print("  [PASS] Curve invariants and 2-isogeny descent data verified.")

    # =========================================================================
    # 4. QUATERNION GRAM MATRICES, f73, F, G, AND WEIGHT-20 RELATION
    # =========================================================================
    print("\n=== 4. QUATERNION GRAM MATRICES, f73, AND WEIGHT-4 (F, G) ===")
    M_rows = [
        [[2, -1, 1, 0], [-1, 4, 1, -1], [1, 1, 22, 10], [0, -1, 10, 42]],
        [[4, -2, 2, 1], [-2, 8, -3, 2], [2, -3, 12, 5], [1, 2, 5, 22]],
        [[6, -2, 1, 0], [-2, 10, 4, 3], [1, 4, 10, 4], [0, 3, 4, 14]],
        [[6, -2, -3, 3], [-2, 8, 3, -4], [-3, 3, 12, 1], [3, -4, 1, 16]],
        [[2, 1, 0, 1], [1, 8, 2, 1], [0, 2, 20, 5], [1, 1, 5, 20]],
    ]
    M_all = [pmat(pari, r) for r in M_rows]
    for idx, M in enumerate(M_all):
        assert int(pari.matdet(M)) == 73 ** 2
        assert all(int(M[i, i]) % 2 == 0 for i in range(4))
        Minv73 = 73 * M ** (-1)
        assert all(Minv73[i, j].type() == "t_INT" for i in range(4) for j in range(4))
        assert all(int(Minv73[i, i]) % 2 == 0 for i in range(4))

    N_ser = 225
    th_sers = [pari.Ser([1] + [2 * int(c) for c in pari.qfrep(M, N_ser + 5, 1)], "q") for M in M_all]
    f73_ser = (th_sers[0] - th_sers[1]) / 2 + (th_sers[2] - th_sers[3])
    for n in range(1, 150):
        assert int(pari.polcoef(f73_ser, n)) == int(pari.ellak(E73a1, n))
    assert int(pari.polcoef(f73_ser, 73)) == 1
    # Check TableEigen Hecke relations for p < 13, i < 13 (up to m <= 144)
    a_tab = [int(pari.polcoef(f73_ser, n)) for n in range(150)]
    for p in [2, 3, 5, 7, 11]:
        for i in range(1, 13):
            lhs = a_tab[p * i] + (p * a_tab[i // p] if i % p == 0 else 0)
            assert lhs == a_tab[p] * a_tab[i]
    print("  f73 = (th0 - th1)/2 + (th2 - th3) verified against ellak(73a1) up to q^149 and TableEigen S=13, M=144.")

    # Exact x(q), y(q) from formal group
    z_ser = pari.Ser([0] + [pari.polcoef(f73_ser, n) / n for n in range(1, N_ser + 5)], "q")
    fp = pari.ellformalpoint(E73a1, N_ser + 5)
    flog = pari.ellformallog(E73a1, N_ser + 5)
    t_of_z = pari.serreverse(flog)
    x_q = pari.subst(pari.subst(fp[0], "x", t_of_z), "x", z_ser)
    y_q = pari.subst(pari.subst(fp[1], "x", t_of_z), "x", z_ser)

    # Weight-4 (F, G) with F = 4 q^3 + ..., G = 4 q + ... using M0..M4 only
    cF_spec = [
        (0, 0, -1780), (0, 1, 6651), (0, 2, -1072), (0, 3, -4195), (0, 4, 1016),
        (1, 1, -6104), (1, 2, 2763), (1, 3, 6280), (1, 4, 362),
        (2, 2, -416), (2, 3, -3287), (2, 4, -980), (3, 4, 762),
    ]
    cG_spec = [
        (0, 0, 30), (0, 1, -929), (0, 2, 339), (0, 3, 676), (0, 4, -1016),
        (1, 1, 736), (1, 2, 3353), (1, 3, -9332), (1, 4, 5588),
        (2, 2, 5735), (2, 3, -1480), (2, 4, -3700),
    ]
    F_q = sum(c * th_sers[i] * th_sers[j] for i, j, c in cF_spec)
    G_q = sum(c * th_sers[i] * th_sers[j] for i, j, c in cG_spec)
    assert [int(pari.polcoef(F_q, m)) for m in range(4)] == [0, 0, 0, 4]
    assert [int(pari.polcoef(G_q, m)) for m in range(2)] == [0, 4]
    # Check G_q = F_q * x_q up to q^150
    diff_fg = G_q - F_q * x_q
    assert all(pari.polcoef(diff_fg, m) == 0 for m in range(0, 150))
    # Check weight-20 Weierstrass relation (Sturm bound 123):
    # b2 = -3, b4 = 8, b6 = -12 (for [1,-1,0,4,-3])
    # h = (q*dG/dq * F - G * q*dF/dq) / 2 -> check 4 * h^2 = F * (2*f73)^2 * (4*G^3 - 3*F*G^2 + 16*F^2*G - 12*F^3)
    # Wait: dx/(2y+x) = f73 dq/q => q*dx/dq = (2y+x) f73 => (q*G'*F - G*q*F')/F^2 = (2y+x)*f73
    # So (q*G'*F - G*q*F')^2 = F * f73^2 * (4*G^3 - 3*F*G^2 + 16*F^2*G - 12*F^3)!
    q_pol = pari.Pol([1, 0], "q")
    qF_prime = q_pol * pari.deriv(F_q, "q")
    qG_prime = q_pol * pari.deriv(G_q, "q")
    h2_q = qG_prime * F_q - G_q * qF_prime
    rel_lhs = h2_q ** 2
    rel_rhs = F_q * (f73_ser ** 2) * (4 * G_q**3 - 3 * F_q * G_q**2 + 16 * F_q**2 * G_q - 12 * F_q**3)
    assert all(pari.polcoef(rel_lhs - rel_rhs, m) == 0 for m in range(0, 145))
    print("  Weight-4 F = 4q^3 + ..., G = 4q + ... and weight-20 Weierstrass Rel verified up to q^144 (Sturm bound 123).")

    # =========================================================================
    # 5. ETA UNIT t, POLES P, P', D(t), BEZOUT, MA/MC2, AND P(X, t) = 0
    # =========================================================================
    print("\n=== 5. ETA UNIT, POLES, D(t) BEZOUT, AND P(X, t) ===")
    e1 = eta_prod(pari, 1, N_ser + 10)
    e73 = eta_prod(pari, 73, N_ser + 10)
    t_q = (e1 / e73) ** 2 / q_pol ** 6
    d_q = t_q ** 2 + 15 * t_q + 64
    X = pari.Pol([1, 0], "X")
    D_pol = X ** 2 + 15 * X + 64
    Dstar_pol = 64 * X ** 2 + 1095 * X + 5329
    res_DD = int(pari.polresultant(D_pol, Dstar_pol))
    assert res_DD == 189864 == (2 ** 3) * (3 ** 4) * 293
    U_pol = (pari(40) / 879) * X + pari(7657) / 21096
    V_pol = (-pari(5) / 7032) * X - pari(11) / 2637
    assert U_pol * D_pol + V_pol * Dstar_pol == 1
    print(f"  D(t) = t^2 + 15t + 64 (disc -31), D*(t) = 64t^2 + 1095t + 5329, Res(D, D*) = {res_DD} != 0.")
    print(f"  U(X) = {U_pol}, V(X) = {V_pol}, U*D + V*D* = 1.")

    # Verify MA and MC2 in S_12(Gamma_0(73)) (weight 12, Sturm bounds 98 and 135 for MA and MC2)
    eta14_10 = q_pol ** 31 * e1 ** 14 * e73 ** 10
    eta10_14 = q_pol ** 43 * e1 ** 10 * e73 ** 14
    MA_q = x_q * d_q ** 2 * eta14_10
    MC2_q = (2 * y_q + x_q) * d_q ** 3 * eta10_14
    assert all(pari.polcoef(MA_q, m) == 0 for m in range(5)) and int(pari.polcoef(MA_q, 5)) == 1
    assert all(pari.polcoef(MC2_q, m) == 0 for m in range(4)) and int(pari.polcoef(MC2_q, 4)) == -2
    # Check weight-16 MA identity (Sturm bound 98) and weight-22 MC2 identity (Sturm bound 135)
    eta_d2 = (q_pol**7 * e1**22 * e73**2 + 30 * q_pol**13 * e1**20 * e73**4
              + 353 * q_pol**19 * e1**18 * e73**6 + 1920 * q_pol**25 * e1**16 * e73**8
              + 4096 * q_pol**31 * e1**14 * e73**10)
    assert all(pari.polcoef(MA_q * F_q - G_q * eta_d2, m) == 0 for m in range(110))
    eta_d3 = (q_pol**7 * e1**22 * e73**2 + 45 * q_pol**13 * e1**20 * e73**4
              + 867 * q_pol**19 * e1**18 * e73**6 + 9135 * q_pol**25 * e1**16 * e73**8
              + 55488 * q_pol**31 * e1**14 * e73**10 + 184320 * q_pol**37 * e1**12 * e73**12
              + 262144 * q_pol**43 * e1**10 * e73**14)
    assert all(pari.polcoef(MC2_q * (F_q ** 2) * f73_ser - h2_q * eta_d3, m) == 0 for m in range(145))
    print("  Weight-16 MA identity (Sturm 98) and weight-22 MC2 identity (Sturm 135) verified.")

    # Verify P(X, t) = 0 up to q^225 (weight 36, Sturm bound 222) and mod-11 uniqueness at t_K
    PXt_terms = [
        ((0, 2), 28398241), ((0, 3), 11670510), ((0, 4), 1881137), ((0, 5), 140160), ((0, 6), 4096),
        ((1, 2), -8558374), ((1, 3), -3176084), ((1, 4), -376534), ((1, 5), -14208),
        ((2, 2), 2041007), ((2, 3), 580642), ((2, 4), 49775), ((2, 5), 1152),
        ((3, 1), -682112), ((3, 2), -470996), ((3, 3), -91736), ((3, 4), -6452), ((3, 5), -128),
        ((4, 1), 84096), ((4, 2), 49775), ((4, 3), 7954), ((4, 4), 383),
        ((5, 1), -14208), ((5, 2), -5158), ((5, 3), -596), ((5, 4), -22),
        ((6, 0), 4096), ((6, 1), 1920), ((6, 2), 353), ((6, 3), 30), ((6, 4), 1),
    ]
    X_wt4 = 4 * G_q - 3 * F_q
    eta_t = [q_pol**(37 - 6 * j) * e1**(12 + 2 * j) * e73**(12 - 2 * j) for j in range(7)]
    P_wt36 = sum(c * (X_wt4 ** i) * (F_q ** (6 - i)) * eta_t[j] for (i, j), c in PXt_terms)
    assert all(pari.polcoef(P_wt36, m) == 0 for m in range(225))
    # Mod-11 uniqueness of root X = -1 + 6*sqrt(-2) in Q(sqrt(-2)) (sqrt(-2) ≡ 3 mod 11 => t_K ≡ 6 mod 11)
    p11, s11 = 11, 3
    assert (s11 * s11 + 2) % p11 == 0
    t_mod11 = (-1 + 6 * s11) % p11
    assert t_mod11 == 6
    assert ((t_mod11 ** 2 + 15 * t_mod11 + 64) ** 2) % p11 == 9  # lead != 0 mod 11
    roots_11 = [x0 for x0 in range(p11) if sum(c * pow(x0, i, p11) * pow(t_mod11, j, p11) for (i, j), c in PXt_terms) % p11 == 0]
    deriv_11 = sum(c * i * pow(t_mod11, i - 1, p11) * pow(t_mod11, j, p11) for (i, j), c in PXt_terms if i > 0) % p11
    assert roots_11 == [6] and deriv_11 == 1
    print("  Weight-36 P(4x-3, t) = 0 verified up to q^224 (Sturm 222); unique root in Q(sqrt(-2)) via mod 11.")

    # =========================================================================
    # 6. HEEGNER POINT y_K OVER Q(sqrt(-2)) AND TWIST M73 SATURATION DATA
    # =========================================================================
    print("\n=== 6. HEEGNER POINT y_K OVER Q(sqrt(-2)) AND TWIST M73 ===")
    nf = pari.nfinit("w^2 + 2")
    w = pari.Mod("w", "w^2 + 2")
    EK = pari.ellinit([1, -1, 0, 4, -3], nf)
    yK = [(1 + 3 * w) / 2, (-2 + 3 * w) / 4]
    yKb = [(1 - 3 * w) / 2, (-2 - 3 * w) / 4]
    assert int(pari.ellisoncurve(EK, yK)) == 1
    assert pari.elladd(EK, yK, yKb) == [pari(3) / 4, -pari(3) / 8]
    # Exact check of SL(2, Z) matrix gamma = [-1, 0; 6, -1] sending sqrt(-2) -> tau_K = (-12 + sqrt(-2))/73
    tauK = (-12 + pari.I() * pari.sqrt(2)) / 73
    tau0 = pari.I() * pari.sqrt(2)
    assert abs(complex((-tau0) / (6 * tau0 - 1) - tauK)) < 1e-50
    tK_num = (pari.eta(tauK, 1) / pari.eta(73 * tauK, 1)) ** 2
    assert abs(complex(tK_num - (-1 + 6 * pari.I() * pari.sqrt(2)))) < 1e-35
    # Verify twist M73 = [0, 0, 0, 244, 1040]
    diff = pari.ellsub(EK, yK, yKb)
    X0_d = 4 * diff[0] - 3
    Y0_d = 4 * (2 * diff[1] + diff[0])
    Xm = -2 * X0_d - 4
    Ym = 2 * w * Y0_d
    assert Xm == pari(37) / 9 and Ym == pari(1241) / 27
    M73 = pari.ellinit([0, 0, 0, 244, 1040])
    G = [32, 204]
    T2 = [-4, 0]
    assert int(pari.ellglobalred(M73)[0]) == 4672
    assert int(pari.ellisoncurve(M73, G)) == 1 and int(pari.ellisoncurve(M73, T2)) == 1
    assert pari.ellneg(M73, pari.elladd(M73, G, T2)) == [pari(37) / 9, pari(1241) / 27]
    print("  tau_K = (-12 + sqrt(-2))/73 = [-1,0;6,-1] . sqrt(-2), t(tau_K) = -1 + 6*sqrt(-2).")
    print("  y_K = ((1 + 3*sqrt(-2))/2, (-2 + 3*sqrt(-2))/4), y_K + y_K_bar = (3/4, -3/8) = T0.")
    print("  y_K - y_K_bar maps to (37/9, 1241/27) = -(G + T2) on M73 = [0,0,0,244,1040], G = (32, 204).")
    print("  [PASS] Heegner point and twist arithmetic verified.")

    # =========================================================================
    # 7. STRETCH CHECK: 89b1 AND 113a1
    # =========================================================================
    print("\n=== 7. STRETCH DATA (89b1 & 113a1) ===")
    for N, ainv, deg_exp in [(89, [1, 1, 0, 4, 5], 5), (113, [1, 1, 1, 3, -4], 6)]:
        E = pari.ellinit(ainv)
        assert int(pari.ellglobalred(E)[0]) == N
        assert int(E[11]) == -(N ** 2)
        assert int(pari.ellglobalred(E)[2]) == 2
        assert int(pari.elltors(E)[0]) == 2
        assert int(pari.ellmoddegree(E)) == deg_exp
        n_ogg = (N - 1) // math.gcd(N - 1, 12)
        d_eta = 12 // math.gcd(N - 1, 12)
        assert d_eta == 3
        print(f"  {N}: E={ainv}, Delta=-{N}^2, c_N=2, tors=Z/2, deg={deg_exp}, eta exp=2d={2*d_eta}, deg(t)=n={n_ogg}, t*t'={N}^3")

    print("\nALL T012 STAGE 0 EXACT CHECKS PASSED.")


if __name__ == "__main__":
    main()
