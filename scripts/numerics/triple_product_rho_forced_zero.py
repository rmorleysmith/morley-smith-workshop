"""E2: the forced zero L(psi_rho^3 (x) chi_-4, 2) = 0 inside a triple product of weight-2 forms.

Objects
  E_rho = 27a3 : y^2 + y = x^3  (~= y^2 = x^3 + 16), CM by Z[w], w = (-1 + sqrt(-3))/2.
  E'          : y^2 = x^3 - 16, the chi_-4 twist of E_rho (conductor 432).
  E''         : y^2 = x^3 + 432, the chi_12 twist (3-isogenous to E').
  psi         : Hecke character of K = Q(sqrt(-3)) of E_rho: psi((a)) = a for a = 1 mod 3.
  g           : psi^3 (x) chi_-4 = eta(3z)^8 (x) chi_-4, the weight-4 newform of level 144.

Claims checked here (exact unless marked "printed"):
  1. conductors, twist relations, the psi law, conductors of psi, psi^3, psi^3 chi';
  2. g = eta(3z)^8 (x) chi_-4 coefficient-wise; g is the newform of S_4(144) with these a_p;
  3. the factorisation  L(E' x E' x E', s) = L(E_rho x E_rho x E', s) = L(g, s) L(E', s-1)^3,
     prime by prime (8x8 Kronecker charpolys) and on Dirichlet coefficients n <= NMAX;
     also Sym^3 E' = g + E'(-1), Sym^2 E_rho (x) E' = g + 2 E'(-1);
  4. root numbers, global and local (Atkin-Lehner), for g, eta(3z)^8, E', E_rho and both triples;
     Prasad sets Sigma = {v : eps_v = -1};
  5. central vanishing / non-vanishing by modular symbols over Q;
  6. oldform multiplicities on X_0(432) and the S_3 (Koszul) count of where the psi^3 chi' piece
     can sit in the alternating cube of H^1 (Schur functors, exact polynomial identities);
  7. (printed) L'(g, 2), L(E', 1), L'(triple, 2), functional-equation checks, gchar cross-check.
"""
import sys
import time

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
pari.set_real_precision(38)

PMAX = 3000      # primes for the Euler-factor checks
NMAX = 3000      # Dirichlet coefficients for the series identity
T0 = time.time()


def ok(cond, msg):
    assert cond, msg
    print("  [ok]", msg)
    sys.stdout.flush()


def gp(s):
    return pari(s)


print("=" * 78)
print("Part 1. The objects")
print("=" * 78)
gp("Er = ellinit([0,0,1,0,0]); Es = ellinit([0,0,0,0,16]); E1 = ellinit([0,0,0,0,-16]); "
   "E2 = ellinit([0,0,0,0,432])")
NEr, NEs, NE1, NE2 = (int(gp(f"ellglobalred({e})[1]")) for e in ("Er", "Es", "E1", "E2"))
ok((NEr, NEs, NE1, NE2) == (27, 27, 432, 432), "conductors: 27a3 = 27, y^2=x^3+16 = 27, "
   "y^2=x^3-16 = 432, y^2=x^3+432 = 432 (ellglobalred)")
ok(gp("ellisisom(Er, Es)") != 0, "y^2 + y = x^3 is isomorphic over Q to y^2 = x^3 + 16 (ellisisom)")
ok(gp("ellminimalmodel(E1)[1..5] == [0,0,0,0,-16] && ellminimalmodel(E2)[1..5] == [0,0,0,0,432]"),
   "y^2 = x^3 - 16 and y^2 = x^3 + 432 are minimal models")
# isogeny class of E' contains E''
ok(gp("my(L = ellisomat(E1)[1]); #select(c -> ellisisom(ellinit(c[1]), E2) != 0, L) == 1"),
   "y^2 = x^3 + 432 lies in the isogeny class of y^2 = x^3 - 16 (ellisomat)")
gp("PR = select(p -> p > 3, primes([5, %d]))" % PMAX)
ok(gp("my(ok = 1); foreach(PR, p, my(a = ellap(Er, p)); "
      "if(ellap(E1, p) != kronecker(-4, p) * a || ellap(E2, p) != kronecker(12, p) * a, ok = 0)); ok"),
   f"a_p(E') = chi_-4(p) a_p(E_rho), a_p(E'') = chi_12(p) a_p(E_rho), all primes 5 <= p < {PMAX}")
ok(gp("my(ok = 1); foreach(PR, p, if(p % 3 == 2 && ellap(Er, p) != 0, ok = 0)); ok"),
   "a_p(E_rho) = 0 for p = 2 mod 3 (CM by Q(sqrt-3))")
print("  E_rho a_n (n <= 30):", gp("ellan(Er, 30)"))
print("  E'    a_n (n <= 30):", gp("ellan(E1, 30)"))


# --- psi exactly, in Z[w], w^2 = -1 - w --------------------------------------
def mul(x, y):
    a, b = x
    c, d = y
    # (a + b w)(c + d w) = ac + (ad + bc) w + bd w^2 = (ac - bd) + (ad + bc - bd) w
    return (a * c - b * d, a * d + b * c - b * d)


def trace(x):
    a, b = x
    return 2 * a - b          # Tr(w) = -1


def norm(x):
    a, b = x
    return a * a - a * b + b * b


UNITS = []
u = (1, 0)
for _ in range(6):
    UNITS.append(u)
    u = mul(u, (1, 1))        # 1 + w = -w^2 is a primitive 6th root of unity
assert len(set(UNITS)) == 6 and all(norm(v) == 1 for v in UNITS)


def primary(p):
    """The generator pi of a prime above p (p = 1 mod 3) with pi = 1 mod 3."""
    q = gp(f"qfbsolve(Qfb(1, -1, 1), {p})")
    pi = (int(q[0]), int(q[1]))
    assert norm(pi) == p
    cands = [mul(v, pi) for v in UNITS]
    good = [c for c in cands if c[0] % 3 == 1 and c[1] % 3 == 0]
    assert len(good) == 1
    return good[0]


primes = [int(p) for p in gp("PR")]
ap_r = {p: int(gp(f"ellap(Er, {p})")) for p in primes}
ap_1 = {p: int(gp(f"ellap(E1, {p})")) for p in primes}
bad = 0
for p in primes:
    if p % 3 == 1:
        pi = primary(p)
        if trace(pi) != ap_r[p]:
            bad += 1
        pi3 = mul(pi, mul(pi, pi))
        if trace(pi3) != ap_r[p] ** 3 - 3 * p * ap_r[p]:
            bad += 1
ok(bad == 0, f"psi law: a_p(E_rho) = Tr(pi), pi = 1 mod 3, N(pi) = p, all p = 1 mod 3 below {PMAX}; "
   "and Tr(pi^3) = a_p^3 - 3p a_p")

# conductors of psi, psi^3, chi' = chi_-4 o N: unit characters on (O/3)^x = mu_6 etc.
# psi(u) for a unit u must be u^{-1} on (O/f)^x (so that psi((a)) = a is well defined).
# psi is trivial on 1 + f; f = (3) is exact iff u -> u^{-1} is non-trivial on units = 1 mod sqrt-3
# (namely 1, w, w^2): yes since w != 1.  psi^3: u -> u^{-3}, trivial on {1, w, w^2}: conductor P3.
# a + b w = 1 mod (1 - w)  <=>  a + b = 1 mod 3  (since w = 1 mod (1 - w))
units_1_mod_P3 = [v for v in UNITS if (v[0] + v[1]) % 3 == 1]
ok(len(units_1_mod_P3) == 3 and (1, 0) in units_1_mod_P3 and (0, 1) in units_1_mod_P3,
   "units = 1 mod P3 = (sqrt-3): {1, w, w^2}")
cube = {v: mul(v, mul(v, v)) for v in UNITS}
ok(all(cube[v] == (1, 0) for v in units_1_mod_P3) and any(v != (1, 0) for v in units_1_mod_P3),
   "psi has conductor (3) = P3^2 (u^-1 non-trivial on 1 + P3), psi^3 has conductor P3 (u^-3 trivial there)")
# chi' = chi_-4(N x): non-trivial on 1 + 2 O_K (x = 1 + 2w has N = 3), so the conductor at 2 is 4 O_K
ok(norm((1, 2)) % 4 == 3, "chi_-4 o N is non-trivial on 1 + 2O_K (N(1+2w) = 3): conductor 4O_K, norm 16")
print("  => level(psi) = 3 * 9 = 27, level(psi^3) = 3 * 3 = 9, level(psi^3 chi') = 3 * 3 * 16 = 144")

# --- the weight-4 forms --------------------------------------------------------
gp("mf9 = mfinit([9, 4], 0); F9 = mffrometaquo([3, 8])")
ok(int(gp("mfdim(mf9)")) == 1, "S_4^new(Gamma_0(9)) is one-dimensional")
ok(gp("mfcoefs(mfeigenbasis(mf9)[1], 200) == mfcoefs(F9, 200)"),
   "its newform is eta(3z)^8 (coefficients to q^200; Sturm bound for level 9 weight 4 is 4)")
gp("mf = mfinit([144, 4], 0); B = mfeigenbasis(mf)")
nB = int(gp("#B"))
gp(f"cg = vector({nB}, i, mfcoefs(B[i], {NMAX})); c9 = mfcoefs(F9, {NMAX})")
idx = [i for i in range(1, nB + 1)
       if gp(f"my(c = cg[{i}]); vector(#PR, t, c[PR[t] + 1]) == "
             f"vector(#PR, t, my(p = PR[t], a = ellap(Er, p)); kronecker(-4, p) * (a^3 - 3*p*a))")]
ok(len(idx) == 1, f"exactly one of the {nB} newforms of S_4^new(144) has b_p = chi_-4(p)(a_p^3 - 3p a_p), "
   f"p < {PMAX}: B[{idx[0]}]")
IG = idx[0]
gp(f"g = B[{IG}]; cgg = cg[{IG}]")
ok(gp(f"vector({NMAX}, n, cgg[n + 1]) == vector({NMAX}, n, kronecker(-4, n) * c9[n + 1])"),
   f"g = eta(3z)^8 (x) chi_-4 exactly: b_n = chi_-4(n) c_n(eta(3z)^8) for all n <= {NMAX}")
ok(gp("vector(#PR, t, cgg[PR[t] + 1]) == vector(#PR, t, my(p = PR[t]); kronecker(12, p) * c9[p + 1])"),
   "and also g = eta(3z)^8 (x) chi_12 at every p (twist by chi_-3 is invisible on psi-type forms)")
print("  g q-expansion:", gp("cgg[1..41]"))

# LMFDB-style labels (rule recalled: dimension, then trace forms lexicographically, ascending)
def lmfdb_letter(coefs_list, target_index):
    keys = sorted(range(len(coefs_list)), key=lambda i: coefs_list[i])
    return "abcdefghijklmnopqrstuvwxyz"[keys.index(target_index)]


cgs = [[int(x) for x in gp(f"cg[{i}][2..200]")] for i in range(1, nB + 1)]
gp("mf2 = mfinit([432, 2], 0); B2 = mfeigenbasis(mf2)")
n2 = int(gp("#B2"))
c2s = [[int(x) for x in gp(f"mfcoefs(B2[{i}], 200)[2..201]")] for i in range(1, n2 + 1)]
e1an = [int(x) for x in gp("ellan(E1, 200)")]
i1 = [i for i in range(n2) if c2s[i] == e1an]
ok(len(i1) == 1, "E' is a newform of S_2^new(432) (a_n match to n = 200)")
I1 = i1[0] + 1
print(f"  labels (computed with the recalled LMFDB ordering, NOT checked against the LMFDB): "
      f"f_rho = 27.2.a.a, eta(3z)^8 = 9.4.a.a, g = 144.4.a.{lmfdb_letter(cgs, IG - 1)}, "
      f"E' = 432.2.a.{lmfdb_letter(c2s, I1 - 1)}")

print("=" * 78)
print("Part 2. The factorisation of the triple product")
print("=" * 78)
gp("kron(A, C) = my(m = #A, n = #C); matrix(m*n, m*n, i, j, "
   "A[(i-1)\\n + 1, (j-1)\\n + 1] * C[(i-1)%n + 1, (j-1)%n + 1])")
gp("comp(a, p) = [0, -p; 1, a]")       # charpoly x^2 - a x + p
gp("sym2(M) = my(a = M[1,1], b = M[1,2], c = M[2,1], d = M[2,2]); "
   "[a^2, a*b, b^2; 2*a*c, a*d + b*c, 2*b*d; c^2, c*d, d^2]")
gp("sym3(M) = my(a = M[1,1], b = M[1,2], c = M[2,1], d = M[2,2]); "
   "[a^3, a^2*b, a*b^2, b^3; 3*a^2*c, a^2*d + 2*a*b*c, 2*a*b*d + b^2*c, 3*b^2*d; "
   "3*a*c^2, b*c^2 + 2*a*c*d, a*d^2 + 2*b*c*d, 3*b*d^2; c^3, c^2*d, c*d^2, d^3]")
gp("bp(p) = cgg[p + 1]")
gp("Qg(p) = 'x^2 - bp(p) * 'x + p^3")
gp("Qe(p) = 'x^2 - p * ellap(E1, p) * 'x + p^3")      # E'(-1): eigenvalues p alpha, p beta
# sanity: the sym2/sym3 matrices are representations (multiplicative) on random integer matrices
ok(gp("my(A = [2, 3; -1, 5], C = [1, -4; 7, 2]); sym2(A*C) == sym2(A)*sym2(C) && sym3(A*C) == sym3(A)*sym3(C)"),
   "the explicit Sym^2, Sym^3 matrices are multiplicative")
ok(gp("my(ok = 1); foreach(PR, p, my(M1 = comp(ellap(E1, p), p), T = kron(M1, kron(M1, M1))); "
      "if(charpoly(T) != Qg(p) * Qe(p)^3, ok = 0)); ok"),
   f"charpoly(Frob_p | V'^(x)3) = (x^2 - b_p x + p^3)(x^2 - p a'_p x + p^3)^3 for all 5 <= p < {PMAX}")
ok(gp("my(ok = 1); foreach(PR, p, my(Mr = comp(ellap(Er, p), p), M1 = comp(ellap(E1, p), p), "
      "T = kron(Mr, kron(Mr, M1))); if(charpoly(T) != Qg(p) * Qe(p)^3, ok = 0)); ok"),
   "the same for V_rho (x) V_rho (x) V' (the triple (f_rho, f_rho, f_rho (x) chi_-4))")
ok(gp("my(ok = 1); foreach(PR, p, my(M1 = comp(ellap(E1, p), p)); "
      "if(charpoly(sym3(M1)) != Qg(p) * Qe(p), ok = 0)); ok"),
   "Sym^3 V' = Ind(psi^3 chi') + Ind(psi chi')(-1): charpoly identity, all p")
ok(gp("my(ok = 1); foreach(PR, p, my(Mr = comp(ellap(Er, p), p), M1 = comp(ellap(E1, p), p)); "
      "if(charpoly(kron(sym2(Mr), M1)) != Qg(p) * Qe(p)^2, ok = 0)); ok"),
   "Sym^2 V_rho (x) V' = Ind(psi^3 chi') + 2 Ind(psi chi')(-1): charpoly identity, all p")
ok(gp("my(ok = 1); foreach(PR, p, my(Mr = comp(ellap(Er, p), p), M1 = comp(ellap(E1, p), p)); "
      "if(charpoly(kron(matdet(Mr)*matid(1), M1)) != Qe(p), ok = 0)); ok"),
   "Lambda^2 V_rho (x) V' = Ind(psi chi')(-1): no psi^3 piece in the alternating square")
# untwisted row: (E_rho)^3 = eta(3z)^8 + 3 E_rho(-1)
ok(gp("my(ok = 1); foreach(PR, p, my(a = ellap(Er, p), Mr = comp(a, p), T = kron(Mr, kron(Mr, Mr))); "
      "if(charpoly(T) != ('x^2 - c9[p+1]*'x + p^3) * ('x^2 - p*a*'x + p^3)^3, ok = 0)); ok"),
   "row 1 for comparison: V_rho^(x)3 = Ind(psi^3) + 3 Ind(psi)(-1) (eta(3z)^8 and E_rho(-1)^3)")

# Dirichlet coefficients: Euler product of the degree-8 factors (trivial at 2, 3) against the
# convolution b * (n a_n(E'))^{*3}.
gp("eul8(p) = if(p <= 3, 1, my(M1 = comp(ellap(E1, p), p)); 1 / polrecip(charpoly(kron(M1, kron(M1, M1)), 'X)))")
gp(f"A8 = direuler(p = 2, {NMAX}, eul8(p))")
gp(f"bvec = vector({NMAX}, n, cgg[n + 1]); evec = ellan(E1, {NMAX}); "
   f"sh = vector({NMAX}, n, n * evec[n]); R8 = dirmul(bvec, dirmul(sh, dirmul(sh, sh)))")
ok(gp(f"A8[1..{NMAX}] == R8[1..{NMAX}]"),
   f"Dirichlet series: sum A(n) n^-s (Euler product of V'^(x)3, trivial at 2, 3) = "
   f"L(g, s) L(E', s-1)^3 coefficient-wise, n <= {NMAX} (exact integers)")
ok(gp("my(L = lfunsympow(E1, 3), a = lfunan(L, %d)); a == dirmul(bvec, sh)[1..%d]" % (NMAX, NMAX)),
   "PARI's lfunsympow(E', 3) has coefficients of L(g, s) L(E', s-1) (n <= NMAX)")
print("  lfunsympow(E',3) data [Vga, k, N, eps]:", gp("lfunsympow(E1, 3)[3..6]"))
print("  triple product A(n), n <= 40:", gp("A8[1..40]"))
print("  inertia: Ind(psi^3 chi') and Ind(psi chi') have no inertia invariants at 2 or 3 (chi' ramified at 2,")
print("  psi^3 chi' and psi chi' ramified at P3), so all bad Euler factors of the triple are 1,")
print("  consistent with a_2 = a_3 = 0 for g and E'.")
ok(int(gp("mfcoefs(g, 3)[3]")) == 0 and int(gp("mfcoefs(g, 3)[4]")) == 0 and
   int(gp("ellap(E1, 2)")) == 0 and int(gp("ellap(E1, 3)")) == 0, "b_2 = b_3 = a_2(E') = a_3(E') = 0")
ok(144 * 432 ** 3 == 2 ** 16 * 3 ** 11, "conductor of the triple: 144 * 432^3 = 2^16 3^11 "
   "(exponents 4 + 3*4 = 16 at 2, 2 + 3*3 = 11 at 3)")

print("=" * 78)
print("Part 3. Root numbers, local signs, Prasad sets")
print("=" * 78)
gp("mf27 = mfinit([27, 2], 0)")
alg = int(gp(f"mfatkineigenvalues(mf, 144)[{IG}][1]"))
a16 = int(gp(f"mfatkineigenvalues(mf, 16)[{IG}][1]"))
a9 = int(gp(f"mfatkineigenvalues(mf, 9)[{IG}][1]"))
ok(alg == a16 * a9, "W_144 = W_16 W_9 on g")
eps_g = (-1) ** 2 * alg
ok(eps_g == -1, f"eps(g) = i^4 * eta_144 = {eps_g}; local: eps_2(g) = eta_16 = {a16}, eps_3(g) = eta_9 = {a9}")
e9 = int(gp("mfatkineigenvalues(mf9, 9)[1][1]"))
ok(e9 == 1, "eps(eta(3z)^8) = eta_9 = +1 = eps_3; eps_2 = +1 (unramified)")
w1_16 = int(gp(f"mfatkineigenvalues(mf2, 16)[{I1}][1]"))
w1_27 = int(gp(f"mfatkineigenvalues(mf2, 27)[{I1}][1]"))
wr_27 = int(gp("mfatkineigenvalues(mf27, 27)[1][1]"))
ok((w1_16, w1_27) == (int(gp("ellrootno(E1, 2)")), int(gp("ellrootno(E1, 3)"))),
   f"E': Atkin-Lehner (eta_16, eta_27) = ({w1_16}, {w1_27}) = (ellrootno(E',2), ellrootno(E',3)): "
   "the convention eps_p = AL eigenvalue")
ok(wr_27 == int(gp("ellrootno(Er, 3)")) == -1, "E_rho: eta_27 = ellrootno(E_rho, 3) = -1")
ok(int(gp("ellrootno(E1)")) == -w1_16 * w1_27 == 1 and int(gp("ellrootno(Er)")) == -wr_27 == 1,
   "eps(E') = eps(E_rho) = +1 (eps_inf = -1 for weight 2)")
# triple products: eps_v(V^(x)3) = eps_v(g) * eps_v(E')^3 at finite v; eps_inf = i^4 * (i^2)^3 = -1
tri_tw = {"inf": 1 * (-1) ** 3, 2: a16 * w1_16 ** 3, 3: a9 * w1_27 ** 3}
tri_1 = {"inf": 1 * (-1) ** 3, 2: 1, 3: e9 * wr_27 ** 3}
for name, t in (("row chi_-4: (E',E',E') ~ (E_rho,E_rho,E')", tri_tw), ("row 1: (E_rho,E_rho,E_rho)", tri_1)):
    tot = t["inf"] * t[2] * t[3]
    sig = [v for v in ("inf", 2, 3) if t[v] == -1]
    print(f"  {name}: eps_inf = {t['inf']:+d}, eps_2 = {t[2]:+d}, eps_3 = {t[3]:+d}; global {tot:+d}; "
          f"Sigma = {sig}")
ok(tri_tw["inf"] * tri_tw[2] * tri_tw[3] == eps_g * int(gp("ellrootno(E1)")) ** 3 == -1,
   "twisted triple: product of local signs = eps(g) eps(E')^3 = -1")
ok(tri_1["inf"] * tri_1[2] * tri_1[3] == e9 * int(gp("ellrootno(Er)")) ** 3 == 1,
   "untwisted triple: product of local signs = eps(eta(3z)^8) eps(E_rho)^3 = +1")
ok(tri_tw[2] == 1 and tri_tw[3] == 1,
   "twisted triple: eps_2 = eps_3 = +1, Sigma = {inf}: odd, incoherent; neighbour B = M_2(Q) "
   "(modular curves) -- Gross-Kudla's derivative case")
ok(tri_1[3] == -1 and tri_1[2] == 1,
   "untwisted triple: Sigma = {3, inf}: coherent, definite B_{3,inf} -- Harris-Kudla central value case")
ok((2 + 3 * 3) % 2 == 1 and tri_tw[3] == -tri_1[3],
   "the twist flips eps_3: chi_-4 is unramified at 3 with chi_-4(3) = -1 and a_3(triple) = 11 is odd")
print("  eps_2 = +1 is forced by Prasad: pi_2(E') is a (ramified) principal series, so the division")
print("  algebra at 2 carries no invariant trilinear form.")

print("=" * 78)
print("Part 4. Orders of vanishing at the centre (exact zero / non-zero by modular symbols)")
print("=" * 78)
gp("central(N, k, tg) = my(sg = (-1)^((k-2)/2), M = msinit(N, k, sg), S = mssplit(M, msnew(M)), cv = \"none\"); "
   "for(u = 1, #S, my(V = S[u]); if(matsize(V[1])[2] != 1, next); "
   "if(vector(#tg, t, mshecke(M, PR[t], V)[1, 1]) == tg, "
   "cv = polcoef(mseval(M, V[1][, 1], [0, oo]), (k-2)/2, 'x); break)); cv")
cv_g = gp("central(144, 4, vector(8, t, bp(PR[t])))")
cv_9 = gp("central(9, 4, vector(4, t, c9[PR[t] + 1]))")
ok(str(cv_g) == "0", f"L(g, 2) = 0: the x^1 coefficient of the {{0, oo}} modular symbol of g is {cv_g}")
ok(str(cv_9) != "none" and cv_9 != 0, f"L(eta(3z)^8, 2) != 0: central symbol coefficient {cv_9}")
s1 = gp("[M1, x1] = msfromell(E1, 1); mseval(M1, x1, [0, oo])")
sr = gp("[Mr, xr] = msfromell(Er, 1); mseval(Mr, xr, [0, oo])")
ok(s1 != 0 and sr != 0, f"L(E', 1) != 0 and L(E_rho, 1) != 0: {{0, oo}} symbols {s1}, {sr} (non-zero rationals)")
print("  => ord_{s=2} L(E'^(x)3, s) = ord L(g, 2) + 3 ord L(E', 1) = (odd, = 1 numerically) + 0")
print("     ord_{s=2} L(E_rho^(x)3, s) = 0 + 0 = 0")

print("=" * 78)
print("Part 5. Where the psi^3 chi' piece can sit in the alternating cube (exact)")
print("=" * 78)
# Oldform multiplicities on X_0(432)
gp("mfS = mfinit([432, 2], 1); HP = select(p -> p > 3, primes(40)); "
   "H = vector(#HP, i, mfheckemat(mfS, HP[i]))")
dimS = int(gp("mfdim(mfS)"))
m_r = int(gp("#matker(matconcat(vector(#HP, i, H[i] - ellap(Er, HP[i]) * matid(#H[1]))~))"))
m_1 = int(gp("#matker(matconcat(vector(#HP, i, H[i] - ellap(E1, HP[i]) * matid(#H[1]))~))"))
ok((dimS, m_r, m_1) == (55, 5, 1),
   f"S_2(Gamma_0(432)) has dim {dimS} (= genus of X_0(432)); the E_rho system occurs {m_r} times "
   f"(= d(16), oldforms f(dz), d | 16), the E' system {m_1} time")
# Schur functors: e_3({x z_j, y z_j}) = s_3(x,y) e_3(z) + s_21(x,y) s_21(z) (no Lambda^3 V since dim V = 2)
gp("esym(L, k) = polcoef(prod(i = 1, #L, 1 + L[i] * 'tt), k, 'tt)")
good = True
for m in range(1, 6):
    zs = ",".join(f"z{j}" for j in range(1, m + 1))
    gp(f"Z = [{zs}]; VM = concat(vector({m}, j, x * Z[j]), vector({m}, j, y * Z[j]))")
    lhs3 = gp("esym(VM, 3)")
    rhs3 = gp("(x^3 + x^2*y + x*y^2 + y^3) * esym(Z, 3) + x*y*(x + y) * (esym(Z, 1)*esym(Z, 2) - esym(Z, 3))")
    lhs2 = gp("esym(VM, 2)")
    rhs2 = gp("(x^2 + x*y + y^2) * esym(Z, 2) + x*y * (esym(Z, 1)^2 - esym(Z, 2))")
    good = good and (lhs3 == rhs3) and (lhs2 == rhs2)
ok(good, "Lambda^3(V (x) M) = Sym^3 V (x) Lambda^3 M + (V (x) det) (x) S_21 M and "
   "Lambda^2(V (x) M) = Sym^2 V (x) Lambda^2 M + det (x) Sym^2 M, dim V = 2, dim M = 1..5 (characters)")
from math import comb
print("  S_3 acts on H^1(X)^(x)3 inside H^3(X^3) with the Koszul sign, so the S_3-invariant part is the")
print("  alternating cube.  The symmetric GKS cycle's (f,f,f) part lies in Lambda^3(V_f (x) M_f) and its")
print("  (f,f,h) part in Lambda^2(V_f (x) M_f) (x) V_h (x) M_h.  The forced-zero piece Ind(psi^3 chi') sits in")
print("  Sym^3 V' (needs dim Lambda^3 M' > 0, m' >= 3) or in Sym^2 V_rho (x) V' (needs m_rho >= 2).")
print(f"  On X_0(432): (E',E',E') orbit: C({m_1},3) = {comb(m_1, 3)} copies; "
      f"(E_rho,E_rho,E') orbit: C({m_r},2)*{m_1} = {comb(m_r, 2) * m_1} copies.")
print("  On E'^3 itself (m' = 1): 0 copies -- consistent with Gross-Schoen (modified diagonal of (E,O) torsion).")
ok(comb(m_1, 3) == 0 and comb(m_r, 2) * m_1 == 10, "multiplicity count on X_0(432): 0 and 10")

print("=" * 78)
print("Part 6. Printed numerics (floats, not asserted)")
print("=" * 78)
gp("Lg = lfunmf(mf, g)")
print("  FE of g: Lambda(s) = 144^(s/2) Gamma_C(s) L(g, s) = eps Lambda(4 - s), Ldata [Vga, k, N, eps] =",
      gp("Lg[3..6]"))
print("  lfuncheckfeq(g) (bits, eps = -1):", gp("lfuncheckfeq(Lg)"))
print("  lfuncheckfeq(g with eps forced to +1) (bits):",
      gp("my(L = lfuncreate(Lg)); L[6] = 1; lfuncheckfeq(L)"))
print("  lfunrootres(g) root number:", gp("lfunrootres(Lg)[3]"))
v = gp("[lfun(Lg, 2), lfun(Lg, 2, 1), lfun(Lg, 2, 2)]")
print(f"  L(g, 2) = {v[0]}\n  L'(g, 2) = {v[1]}\n  L''(g, 2) = {v[2]}   (38 digits requested)")
print("  lfunorderzero(g) =", gp("lfunorderzero(Lg)"))
gp("vLE1 = lfun(lfuncreate(E1), 1); vLEr = lfun(lfuncreate(Er), 1); vL9 = lfun(lfunmf(mf9, mfeigenbasis(mf9)[1]), 2)")
print(f"  L(E', 1) = {gp('vLE1')}\n  L(E_rho, 1) = {gp('vLEr')}\n  L(eta(3z)^8, 2) = {gp('vL9')}")
print(f"  L'(E'^(x)3, 2) = L'(g,2) L(E',1)^3 = {gp('lfun(Lg, 2, 1) * vLE1^3')}")
print(f"  L(E_rho^(x)3, 2) = L(eta(3z)^8, 2) L(E_rho, 1)^3 = {gp('vL9 * vLEr^3')}")
print("  triple product Ldata via lfunmul (conductor, eps):",
      gp("my(Ls = lfunshift(lfuncreate(E1), 1), Lt = lfunmul(Lg, lfunmul(Ls, lfunmul(Ls, Ls)))); [Lt[3], Lt[5], Lt[6]]"))
# gchar cross-check
gp("bnf = bnfinit(y^2 + y + 1, 1); gc3 = gcharinit(bnf, 3); chi = gcharalgebraic(gc3, [[1, 0]])[1]; "
   "gc48 = gcharinit(bnf, idealmul(bnf, idealprimedec(bnf, 3)[1], 4)); ch = [1, 1, -3, -3/2]~")
print("  gchar psi (mod 3, type (1,0)):", gp("chi"), " conductor norm:",
      gp("idealnorm(bnf, gcharconductor(gc3, chi)[1])"),
      " max |lfunan - ellan| (n <= 2000):",
      gp("my(a = lfunan(lfuncreate([gc3, chi]), 2000), e = ellan(Er, 2000)); vecmax(vector(2000, n, abs(a[n] - e[n])))"))
print("  gchar psi^3 chi' (mod 4 P3, type (3,0)):", gp("ch"), " conductor norm:",
      gp("idealnorm(bnf, gcharconductor(gc48, ch)[1])"),
      " max |lfunan - b_n| (n <= 2000):",
      gp("my(a = lfunan(lfuncreate([gc48, ch]), 2000)); vecmax(vector(2000, n, abs(a[n] - cgg[n + 1])))"))
print(f"  [elapsed {time.time() - T0:.1f} s]")
print("ALL E2 CHECKS PASSED")
