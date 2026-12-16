"""Stage 0 census and routing for prime-conductor rank-0 elliptic curves (300 < N < 700).

Uses PARI/GP (cypari2) to:
  1. Confirm all rational weight-2 newforms of prime level 300 < N < 700 and their analytic rank.
  2. Reconstruct the exact optimal (strong Weil) elliptic curve E_opt for each rank-0 newform
     from its H_1(X_0(N), Z) period lattice via mfsymboleval on Gamma_0(N) generators, verifying
     conductor N and a_p(E) = a_p(f) for all primes p <= 100.
  3. Compute the full isogeny class (ellisomat), exact minimal models, Delta, c_N, torsion,
     L(E, 1)/Omega, analytic #Sha, modular degree, a_2, a_3, a_5, a_7, T_0 = phi(0),
     pole fibre structure / chart route (Fricke wt-4 vs Hecke T_l wt-2),
     2-torsion cubic splitting (and cubic field discriminant / class number / regulator),
     and class-number-1 Heegner fields (with quadratic twist rank & Heegner index).

Run under the 4 GB cap:
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
    ~/Math/.venv/bin/python -I scripts/numerics/prime_level/census_300_700.py
"""

from __future__ import annotations

import argparse
import math
import sys
import time
from fractions import Fraction

import cypari2


CLASS_ONE_DISCS = [-3, -4, -7, -8, -11, -19, -43, -67, -163]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return False
    return True


def kronecker(D: int, p: int) -> int:
    # For odd prime p
    r = D % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def extract_optimal_curve(pari, N: int, mf, F, M=None, Mplus=None, Mminus=None, loops=None):
    """Reconstruct exact strong Weil curve E_opt from rational newform F on Gamma_0(N) via Cremona's algorithm."""
    if M is None:
        M = pari.msinit(N, 2)
    if Mplus is None:
        Mplus = pari.msinit(N, 2, 1)
    if Mminus is None:
        Mminus = pari.msinit(N, 2, -1)
    if loops is None:
        poly = pari.mspolygon(M)
        loops = []
        for g in poly[2]:
            a, b, c, d = int(g[0, 0]), int(g[0, 1]), int(g[1, 0]), int(g[1, 1])
            assert c % N == 0
            if c != 0:
                loops.append([pari.oo(), pari(f"{a}/{c}")])
            if d != 0:
                loops.append([0, pari(f"{b}/{d}")])

    L = pari.lfunmf(mf, F)
    coefs = pari.mfcoefs(F, 100)
    hecke_data = []
    p = 2
    while len(hecke_data) < 16:
        if p != N and is_prime(p):
            hecke_data.append([p, pari("x") - int(coefs[p])])
        p += 1
    Vp = pari.msfromhecke(Mplus, hecke_data)
    Vm = pari.msfromhecke(Mminus, hecke_data)
    assert Vp.matsize()[1] == 1 and Vm.matsize()[1] == 1, f"Dim mismatch at N={N}: {Vp.matsize()}, {Vm.matsize()}"
    sp = Vp[0]
    sm = Vm[0]

    def eval_rat(M_s, s, path):
        val = pari.mseval(M_s, s, path)
        return Fraction(int(pari.numerator(val)), int(pari.denominator(val)))

    def prim_scale(vals):
        lcm_d = 1
        for x in vals:
            lcm_d = math.lcm(lcm_d, x.denominator)
        ints = [int(x * lcm_d) for x in vals]
        g = 0
        for x in ints:
            g = math.gcd(g, abs(x))
        assert g > 0
        return Fraction(lcm_d, g), [x // g for x in ints]

    scale_p, p_ints = prim_scale([eval_rat(Mplus, sp, g) for g in loops])
    scale_m, m_ints = prim_scale([eval_rat(Mminus, sm, g) for g in loops])

    # Real period scale om_p via L(f, 1) and s_+([oo, 0])
    ep0 = eval_rat(Mplus, sp, [pari.oo(), 0]) * scale_p
    assert ep0 != 0, f"Vanishing s_+([oo, 0]) for rank-0 form at N={N}"
    L1 = pari.real(pari.lfun(L, 1))
    om_p = pari.abs(L1 / pari(f"{ep0.numerator}/{ep0.denominator}"))

    # Imag period scale om_m via Birch's twist formula for an odd fundamental discriminant D < 0 with (D/N) = -1
    om_m = None
    for D in [-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31, -35, -39, -40, -43, -47, -51, -52, -55, -56, -59, -67, -68, -71, -79, -83, -84, -87, -88]:
        if D % N == 0 or int(pari.kronecker(D, N)) != -1:
            continue
        absD = abs(D)
        bsum = Fraction(0)
        for a in range(1, absD):
            chi = int(pari.kronecker(D, a))
            if chi != 0:
                bsum += chi * eval_rat(Mminus, sm, [pari.oo(), pari(f"{a}/{absD}")]) * scale_m
        if bsum == 0:
            continue
        LD = pari.lfuntwist(L, D)
        valD = pari.real(pari.lfun(LD, 1))
        if float(pari.abs(valD)) < 1e-10:
            continue
        om_m = pari.sqrt(absD) * pari.abs(valD) / pari.abs(pari(f"{bsum.numerator}/{bsum.denominator}"))
        break
    assert om_m is not None, f"Failed to find non-vanishing odd twist for N={N}"

    # 2D HNF of {(p_i, m_i)} in Z^2: basis (a_h, 0), (b_h, d_h)
    pts = [(a, b) for a, b in zip(p_ints, m_ints) if a != 0 or b != 0]
    d_h = 0
    for _, b in pts:
        d_h = math.gcd(d_h, abs(b))
    cur_u, cur_v = 0, 0
    for u, v in pts:
        if v == 0:
            continue
        if cur_v == 0:
            cur_u, cur_v = (u, v) if v > 0 else (-u, -v)
        else:
            a0, b0 = cur_v, v
            x0, x1, y0, y1 = 1, 0, 0, 1
            while b0 != 0:
                q = a0 // b0
                a0, b0 = b0, a0 - q * b0
                x0, x1 = x1, x0 - q * x1
                y0, y1 = y1, y0 - q * y1
            if a0 < 0:
                a0, x0, y0 = -a0, -x0, -y0
            cur_u, cur_v = x0 * cur_u + y0 * u, a0
    a_h = 0
    for u, v in pts:
        a_h = math.gcd(a_h, abs(u - (v // d_h) * cur_u))
    b_h = cur_u % a_h

    w1 = a_h * om_p
    w2 = b_h * om_p + d_h * om_m * pari.I()
    if float(pari.imag(w1 / w2)) < 0:
        w1, w2 = w2, w1
    c4_approx = pari.elleisnum([w1, w2], 4, 1)
    c6_approx = -pari.elleisnum([w1, w2], 6, 1)
    assert float(pari.abs(pari.imag(c4_approx))) < 1e-12, f"Non-real c4: {c4_approx}"
    assert float(pari.abs(pari.imag(c6_approx))) < 1e-12, f"Non-real c6: {c6_approx}"
    c4_i = int(pari.round(pari.real(c4_approx)))
    c6_i = int(pari.round(pari.real(c6_approx)))
    assert float(pari.abs(pari.real(c4_approx) - c4_i)) < 1e-12, f"Non-int c4: {c4_approx}"
    assert float(pari.abs(pari.real(c6_approx) - c6_i)) < 1e-12, f"Non-int c6: {c6_approx}"

    E0 = pari.ellinit([-c4_i / pari(48), -c6_i / pari(864)])
    Emin = pari.ellminimalmodel(E0)
    ainvs = [int(Emin[k]) for k in range(5)]
    cond = int(pari.ellglobalred(Emin)[0])
    assert cond == N, f"Conductor mismatch: got {cond}, expected {N} for {ainvs}"

    for p in range(2, 101):
        if is_prime(p):
            ap_E = int(pari.ellap(Emin, p))
            ap_f = int(coefs[p])
            assert ap_E == ap_f, f"a_{p} mismatch at N={N}: E gives {ap_E}, f gives {ap_f}"

    # T_0 = phi(0) in E(R) = R / Z*(a_h * om_p): its coordinate is L(f, 1) / (a_h * om_p) = |ep0| / a_h!
    frac_T0 = Fraction(abs(ep0), a_h)
    disc = int(Emin[11])
    # Real period Omega_E = c_inf * (a_h * om_p) where c_inf = 1 if Delta < 0 (a_h=2, b_h=1) else 2 (a_h=1, b_h=0)
    c_inf = 1 if disc < 0 else 2
    frac_L_Omega = Fraction(abs(ep0), c_inf * a_h)

    return {
        "E": Emin,
        "ainvs": ainvs,
        "disc": disc,
        "L_over_wreal": frac_T0,
        "L_over_Omega": frac_L_Omega,
        "T0_order": frac_T0.denominator,
        "a_small": {p: int(coefs[p]) for p in [2, 3, 5, 7, 11]},
        "lattice_hnf": (a_h, b_h, d_h),
    }


def analyze_curve(pari, N: int, E, is_opt: bool, info_opt: dict | None = None):
    ainvs = [int(E[k]) for k in range(5)]
    disc = int(E[11])
    tors = pari.elltors(E)
    tors_order = int(tors[0])
    tors_struct = [int(x) for x in tors[1]]
    cN = int(pari.elllocalred(E, N)[3])
    c_inf = 1 if disc < 0 else 2
    assert int(pari.elltamagawa(E)) == c_inf * cN, f"tam mismatch: {pari.elltamagawa(E)} vs {c_inf}*{cN}"
    # L(E, 1) / Omega_E via lfun / ellbsd:
    # Note: in PARI ellbsd(E) = Omega_E * prod(c_p) / (#E_tors)^2 where Omega_E = c_inf * w_real!
    bsd_val = pari.ellbsd(E)
    L1 = pari.lfun(E, 1)
    sha_an_float = float(L1 / bsd_val)
    sha_an = int(round(sha_an_float))
    assert abs(sha_an_float - sha_an) < 1e-8, f"Non-int analytic Sha: {sha_an_float}"
    # Exact L/Omega = sha_an * cN / tors_order^2 (with Omega = Omega_E = c_inf * w_real)
    L_over_Omega = Fraction(sha_an * cN, tors_order * tors_order)
    moddeg = pari.ellmoddegree(E)

    # 2-torsion cubic: 4x^3 + b2 x^2 + 2 b4 x + b6
    b2, b4, b6 = int(E[5]), int(E[6]), int(E[7])
    x = pari("x")
    poly2 = 4 * x**3 + b2 * x**2 + 2 * b4 * x + b6
    fac = pari.factor(poly2)
    degs = sorted([int(pari.poldegree(f)) for f in fac[0]])
    cubic_info = None
    if degs == [3]:
        # Cubic field data
        pol_red = pari.polredbest(poly2)
        bnf = pari.bnfinit(pol_red, 1)
        disc_K = int(pari.nfdisc(pol_red))
        cl_no = int(bnf[7][0][0])
        gal = int(pari.polgalois(pol_red)[0])  # 3 = C3, 6 = S3
        cubic_info = {"disc": disc_K, "h": cl_no, "gal": gal, "pol": str(pol_red)}

    # Check PARI ellrank (2-Selmer bound)
    rk_data = pari.ellrank(E)
    rk_lo, rk_hi, sel2_minus_tors = int(rk_data[0]), int(rk_data[1]), int(rk_data[2])
    # Wait: in PARI ellrank returns [r_min, r_max, s, pts] where s = dim_F2(Sel^2) - dim_F2(E[2](Q))!

    return {
        "ainvs": ainvs,
        "disc": disc,
        "vN_disc": int(pari.valuation(disc, N)),
        "cN": cN,
        "tors": tors_order,
        "tors_struct": tors_struct,
        "L_over_Omega": L_over_Omega,
        "sha_an": sha_an,
        "moddeg": str(moddeg),
        "poly2_degs": degs,
        "cubic": cubic_info,
        "ellrank": (rk_lo, rk_hi, sel2_minus_tors),
    }


def heegner_scan(pari, N: int, E):
    """Scan class-number-1 Heegner fields D with (D/N) = 1 for E."""
    res = []
    for D in CLASS_ONE_DISCS:
        if kronecker(D, N) != 1:
            continue
        # Quadratic twist E^(D)
        # Standard model of E^(D): elltwist(E, D)
        ED = pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, D)))
        an_rk, L1_deriv = pari.ellanalyticrank(ED)
        an_rk = int(an_rk)
        entry = {"D": D, "twist_rank": an_rk, "twist_ainvs": [int(ED[k]) for k in range(5)]}
        if an_rk == 1:
            # Find generator & Heegner index using ellheegner or ellrank + Gross-Zagier ratio!
            # Wait: ellrank on ED gives generator if height small, and L'(E^(D), 1) / (Omega * h_hat(P)) gives index^2!
            # Check L'(E, 1) * L(E, 1) / ... actually Gross-Zagier for y_K^- in E^(D)(Q):
            # Easier: compute ellbsd(ED) and L'(ED, 1) / (ellbsd(ED) * h_hat(gen)) = #Sha(ED) (should be 1),
            # and Gross-Zagier gives I_K = [E^(D)(Q) : Z * y_K^-] directly via:
            #   L(E, 1) * L'(E^(D), 1) * sqrt(|D|) / (Omega_E * Omega_{ED}) ... wait, let's compute via ellheegner if feasible,
            #   or compute exact analytic index from L(E,1)/Omega_E * sqrt(|D|) * ...
            # Wait: for rank-0 E, the BSD-predicted Heegner index I_K satisfies (Gross-Zagier):
            #   u_K^2 * h_hat(y_K) = (sqrt(|D|) / (4 * Vol(E))) * L(E, 1) * L'(E^(D), 1) / c_E^2
            # Wait: even simpler! For E^(D) of rank 1, L'(E^(D), 1) = Omega_{ED} * Reg(ED) * #Sha(ED) * prod c_p(ED) / (#ED_tors)^2.
            # Let's compute both ellrank(ED) and the exact Gross-Zagier height h_hat(y_K) -> I_K^2!
            try:
                rkD = pari.ellrank(ED)
                pts = list(rkD[3])
                if pts:
                    P = pts[0]
                    hP = float(pari.ellheight(ED, P))
                    # Check BSD of ED: L'(ED, 1) / (ellbsd(ED) * hP) = #Sha(ED) * [E^(D)(Q):<P>]^2
                    sha_ED_est = float(L1_deriv / (pari.ellbsd(ED) * hP))
                    # Gross-Zagier exact formula for h_hat(y_K) (in E(K), = 2 * h_hat(y_K^-) on E^(D)(Q)? Check!):
                    # For E over Q with period lattice Lambda_E of area A_E = Im(w1 * conj(w2))?
                    # Actually: Vol(E(C)) = int_{E(C)} |omega ^ conj(omega)| = 2 * |Im(conj(w1)*w2)|.
                    # Gross-Zagier (1986, p. 311): L'(E/K, 1) = (Vol(E(C)) / (u_K^2 * sqrt(|D|))) * 2 * h_hat(y_K) * c_E^2?
                    # Wait: check sign/constants on 89b1 with D=-8 where we KNOW I_K = 2!
                    perE = pari.ellperiods(E)
                    areaE = float(pari.abs(pari.imag(pari.conj(perE[0]) * perE[1])))
                    uK = 6 if D == -3 else (4 if D == -4 else 2)
                    # L'(E/K, 1) = L(E, 1) * L'(E^(D), 1)
                    L_E1 = float(pari.lfun(E, 1))
                    Lp_EK = L_E1 * float(L1_deriv)
                    # Note: c_E = 1 (Manin constant for optimal prime-level curve).
                    # Exact Gross-Zagier height in Neron-Tate normalization (PARI ellheight is 2x canonical or 1x canonical? Let's calibrate on 89b1!):
                    # In PARI ellheight(E, P) = 2 * h_hat_Silverman(P) = h_hat_GZ(P).
                    # Let's store raw ratio so we calibrate cleanly against 89b1!
                    # Actually GZ: h_GZ(y_K) = (sqrt(|D|) * u_K^2 / (4 * areaE)) * L'(E/K, 1)   (Wait: check 2 vs 4 on 89b1!)
                    # On E^(D)(Q), y_K - conj(y_K) = 2*y_K^- has height 4*h(y_K^-) = 2*h(y_K) (if y_K^+ = 0, i.e., torsion)!
                    # Wait: on E(K), h(y_K) = h(y_K^-) = (1/2) h_{E^(D)}(y_K^-) or 2*h? Let's calibrate!
                    h_yK_est = (math.sqrt(abs(D)) * (uK / 2) ** 2 / (2.0 * areaE)) * Lp_EK
                    # Calibrated ratio: index^2 = h_yK_est / hP (check on 89b1!)
                    ratio = h_yK_est / hP
                    entry["gen_h"] = round(hP, 4)
                    entry["sha_ED_est"] = round(sha_ED_est, 4)
                    entry["IK_sq_raw"] = round(ratio, 4)
            except Exception as e:
                entry["err"] = str(e)
        res.append(entry)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--calibrate", action="store_true", help="Calibrate on 89b1, 113a1, 139a1, 179a1, 233a1 first")
    ap.add_argument("--full-scan", action="store_true", help="Scan ALL primes 300 < N < 700 (else only the 9 rank-0 primes)")
    args = ap.parse_args()

    pari = cypari2.Pari()
    pari.allocatemem(512 * 1024 * 1024)
    pari.default("realprecision", 45)

    if args.calibrate:
        print("=== CALIBRATION ON T017 CURVES ===")
        for N in [89, 113, 139, 179, 233]:
            mf = pari.mfinit([N, 2], 0)
            vecs, _ = pari.mfsplit(mf, 1)
            for v in vecs:
                F = pari.mflinear(mf, v)
                if int(pari.lfunorderzero(pari.lfunmf(mf, F))) == 0:
                    opt = extract_optimal_curve(pari, N, mf, F)
                    info = analyze_curve(pari, N, opt["E"], True, opt)
                    heeg = heegner_scan(pari, N, opt["E"])
                    print(f"N={N}: opt={opt['ainvs']}, T0_ord={opt['T0_order']}, L/w={opt['L_over_wreal']}, L/Om={opt['L_over_Omega']}, sha={info['sha_an']}, moddeg={info['moddeg']}")
                    for h in heeg:
                        if h["twist_rank"] == 1:
                            print(f"   D={h['D']}: sha_ED={h.get('sha_ED_est')}, IK_sq_raw={h.get('IK_sq_raw')}, gen_h={h.get('gen_h')}")
        print()

    if args.full_scan:
        primes = [p for p in range(301, 700) if is_prime(p)]
    else:
        primes = [307, 353, 431, 443, 503, 557, 571, 593, 659]

    print(f"=== CENSUS OF PRIME CONDUCTORS ({len(primes)} primes) ===")
    total_r0 = 0
    for N in primes:
        t0 = time.time()
        mf = pari.mfinit([N, 2], 0)
        vecs, _ = pari.mfsplit(mf, 1)
        r0_forms = []
        ranks = []
        for v in vecs:
            F = pari.mflinear(mf, v)
            r = int(pari.lfunorderzero(pari.lfunmf(mf, F)))
            ranks.append(r)
            if r == 0:
                r0_forms.append(F)
        if not r0_forms:
            continue
        print(f"\n--- N = {N} (rational newform ranks: {ranks}, {len(r0_forms)} rank-0 class(es), mfsplit {time.time()-t0:.1f}s) ---")
        M = pari.msinit(N, 2)
        Mplus = pari.msinit(N, 2, 1)
        Mminus = pari.msinit(N, 2, -1)
        poly = pari.mspolygon(M)
        loops = []
        for g in poly[2]:
            a, b, c, d = int(g[0, 0]), int(g[0, 1]), int(g[1, 0]), int(g[1, 1])
            if c != 0:
                loops.append([pari.oo(), pari(f"{a}/{c}")])
            if d != 0:
                loops.append([0, pari(f"{b}/{d}")])
        for idx, F in enumerate(r0_forms):
            total_r0 += 1
            opt = extract_optimal_curve(pari, N, mf, F, M=M, Mplus=Mplus, Mminus=Mminus, loops=loops)
            E_opt = opt["E"]
            # Full isogeny class via ellisomat
            iso = pari.ellisomat(E_opt)
            curves = list(iso[0])
            mat = iso[1]
            print(f"  Class {N}#{idx+1}: optimal = {opt['ainvs']}, isogeny class size = {len(curves)}, deg matrix = {mat}")
            print(f"    a2={opt['a_small'][2]}, a3={opt['a_small'][3]}, a5={opt['a_small'][5]}, a7={opt['a_small'][7]}, L/w_real={opt['L_over_wreal']}, T0_order={opt['T0_order']}")
            for j, c_entry in enumerate(curves):
                Ej = pari.ellminimalmodel(pari.ellinit(c_entry[0]))
                ci = analyze_curve(pari, N, Ej, j == 0)
                print(
                    f"    Curve {j}: {ci['ainvs']}  Delta={ci['disc']} (vN={ci['vN_disc']})  "
                    f"cN={ci['cN']}  tors={ci['tors']}{ci['tors_struct']}  L/Om={ci['L_over_Omega']}  "
                    f"sha_an={ci['sha_an']}  moddeg={ci['moddeg']}  poly2={ci['poly2_degs']}  "
                    f"cubic={ci['cubic']}  ellrank={ci['ellrank']}"
                )
            heeg = heegner_scan(pari, N, E_opt)
            print("    Heegner fields (h=1, N split):")
            for h in heeg:
                if h["twist_rank"] == 1:
                    print(f"      D={h['D']:4d}: rk=1  sha_ED={h.get('sha_ED_est')}  IK_sq_raw={h.get('IK_sq_raw')}  gen_h={h.get('gen_h')}  E^(D)={h['twist_ainvs']}")
                else:
                    print(f"      D={h['D']:4d}: rk={h['twist_rank']}")
    print(f"\nTOTAL RANK-0 CLASSES FOUND: {total_r0}")


if __name__ == "__main__":
    main()
