"""Rank-two report: PARI data for 389a1, 5077a1 and the eight GrossPrime twists.
Floats are for looking; the exact items (conductor, minimal model, root number, torsion, Tamagawa,
Kodaira, points on the curve, Selmer data from ellrank) are PARI's exact outputs.
Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
     ~/Math/.venv/bin/python -I rank2_data.py
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(38)

def report(name, ainv):
    E = pari.ellinit(ainv)
    Em = pari.ellminimalmodel(E)
    E = pari.ellinit(Em) if Em is not None else E
    g = pari.ellglobalred(E)
    N = g[0]
    print("=" * 100)
    print(name, "a-invariants", list(E[:5]), "conductor", N, "factor", pari.factor(N))
    print("  disc", E.disc(), "factor", pari.factor(E.disc()), " j", E.j())
    print("  root number", pari.ellrootno(E))
    tors = pari.elltors(E)
    print("  torsion", tors)
    # local data
    for pf in pari.factor(N)[0]:
        loc = pari.elllocalred(E, pf)
        print("  p =", pf, " f_p =", loc[0], " Kodaira =", loc[1], " c_p =", loc[3])
    print("  Tamagawa product", g[2])
    ar = pari.ellanalyticrank(E)
    print("  ellanalyticrank [r, L^(r)(1)] (PARI returns the r-th derivative itself)", ar, "; L^(r)(1)/r! =", ar[1] / pari.factorial(ar[0]))
    rk = pari.ellrank(E)
    print("  ellrank [r_lo, r_hi, s, pts]", rk[0], rk[1], rk[2], rk[3], "; #ell2cover (= dim Sel_2 when E[2](Q) = 0) =", len(pari.ell2cover(E)))
    pts = rk[3]
    if len(pts) > 0:
        sat = pari.ellsaturation(E, pts, 100)
        print("  saturated points (index < 100)", sat)
        H = pari.ellheightmatrix(E, sat)
        reg = pari.matdet(H)
        print("  height matrix", H)
        print("  regulator (PARI ellheight normalisation)", reg)
        c = pari.ellbsd(E)
        print("  ellbsd(E) (BSD predicts L^(r)(1)/r! = ellbsd*Reg*#Sha)", c)
        print("  Sha_an = (L^(r)(1)/r!) / (ellbsd*Reg) =", ar[1] / pari.factorial(ar[0]) / (c * reg))
    print("  E.omega", E.omega())
    return E

curves = {
    "389a1": [0, 1, 1, -2, 0],
    "5077a1": [0, 0, 1, -7, 6],
}
for k, v in curves.items():
    report(k, v)

base = {11: [0, -1, 1, -10, -20], 19: [0, 1, 1, -9, -15], 67: [0, 1, 1, -12, -21], 109: [1, -1, 0, -8, -7]}
pairs = [(11, -47), (11, -103), (19, -23), (19, -83), (67, -83), (67, -131), (109, -59), (109, -67)]
for (p, D) in pairs:
    E = pari.ellinit(base[p])
    Et = pari.elltwist(E, D)
    report(f"{p}a1 twisted by {D}", list(Et[:5]))
