"""Triangles, Platonic solids, and the two corners of the modular triangle (VOLUMES-PACKAGE §12).

1. Klein: the regular map {3, N} with rotation group PSL_2(Z/N) (order mu_N) is the modular curve X(N). It has
   F = mu/3 triangles, E = mu/2 edges and V = mu/N vertices, so V - E + F = 2 - 2 genus(X(N)). For N = 3, 4, 5 these
   are the tetrahedron, octahedron and icosahedron, and 2 mu_N = 8pq/(4 - (p - 2)(q - 2)) with {p, q} = {3, N}.
   N = 6 is the flat torus {3, 6} (X(6) has genus 1), and N >= 7 is hyperbolic (X(7) is Klein's quartic).
2. X_0(p) is tiled by mu = p + 1 copies of the fundamental domain of SL_2(Z) (area pi/3), i.e. 2(p + 1) copies of
   the modular triangle (angles pi/2, pi/3, 0, area pi/6); its hyperbolic area is (pi/3)(p + 1). Euler / Gauss-Bonnet gives genus = (p + 1)/12 - e2/4 - e3/3 (e2, e3 = elliptic points). The number
   of supersingular classes is h = (p - 1)/12 + (1 - (-4/p))/4 + (1 - (-3/p))/3 = genus + 1.
3. The corners. The modular triangle has two corners with extra symmetry: rho (hexagonal lattice, Z[rho], D = -3)
   and i (square lattice, Z[i], D = -4).
   - If p is inert in Q(sqrt D), the corner is a supersingular class with w = 3 (D = -3) or w = 2 (D = -4). For a
     curve E of conductor p with Brandt eigenvector psi_E, Gross's formula at D reads
     L(E, 1) L(E (x) chi_D, 1) = const * psi_E(corner)^2.
   - If p splits, the corner is an elliptic point tau of X_0(p) (a vertex of the triangulation), a Heegner point of
     discriminant D. Gross-Zagier (and Gross-Kohnen-Zagier when E has sign -1) ties phi_E(tau) to the twist.
   Checked: psi_E(corner) = 0 exactly when L(E, 1) L(E^D, 1) = 0, and phi_E(tau) is torsion exactly when the twist
   has the predicted higher order.
4. j: j(rho) = 0, j(i) = 1728, j = theta_E8^3/Delta; Ogg's genus-zero primes for X_0(p)/w_p are the primes dividing
   the order of the Monster; the singular modulus at -163 factors over primes inert in both CM fields.
5. The four curves E x 0, 0 x E, Delta, Gamma on E x E at the corners: NS determinant -4 (E_i) and -3 (E_rho), so the
   transcendental lattice is the even binary lattice of determinant 4 or 3: <2>^2 = Z[i] or A_2 = Z[rho] (form 2|z|^2).
Exact where it says so; floats (torsion to 1e-25, analytic ranks) are looked at, as in rank_three/.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/volumes/polyhedral_corners.py tau-track/TauTrack/TernarySplit
"""
import re, glob, sys
from fractions import Fraction
import cypari2

pari = cypari2.Pari()
pari.allocatemem(3 * 10**9)
pari.set_real_precision(60)
TS = sys.argv[1]
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
pari('read("scripts/numerics/rank_three/heegner_rank_three.gp")')


def primes(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def kron(a, b):
    return int(pari.kronecker(a, b))


# ---------------------------------------------------------------- 1. Klein's regular maps {3, N} = X(N)
print("1. The regular maps {3, N} as X(N):")
for N in range(2, 13):
    mu = 6 if N == 2 else Fraction(N ** 3, 2)
    for q in primes(N):
        if N % q == 0 and N > 2:
            mu *= Fraction(q * q - 1, q * q)
    mu = int(mu)
    F, E, V = Fraction(mu, 3), Fraction(mu, 2), Fraction(mu, N)
    chi = V - E + F
    genus = 1 - chi / 2
    assert genus == (0 if N == 2 else 1 + Fraction(mu * (N - 6), 12 * N))
    shape = {2: "dihedron {3,2}", 3: "tetrahedron", 4: "octahedron", 5: "icosahedron", 6: "flat torus {3,6}", 7: "Klein's quartic"}.get(N, "")
    if N in (3, 4, 5):
        assert 2 * mu == Fraction(8 * 3 * N, 4 - (3 - 2) * (N - 2))
    print(f"   N = {N:2d}: |PSL2(Z/N)| = {mu:5d}; F, E, V = {F}, {E}, {V}; V - E + F = {chi}; genus X(N) = {genus} {shape}")

# ---------------------------------------------------------------- 2. X_0(p): triangles, area, class number
for p in primes(400)[2:]:
    e2, e3 = 1 + kron(-4, p), 1 + kron(-3, p)
    g = Fraction(p + 1, 12) - Fraction(e2, 4) - Fraction(e3, 3)
    assert g == int(pari.mfdim([p, 2], 1)), p
    h = Fraction(p - 1, 12) + Fraction(1 - kron(-4, p), 4) + Fraction(1 - kron(-3, p), 3)
    assert h == g + 1, p
print("2. For every prime 5 <= p <= 400: genus X_0(p) = (p+1)/12 - e2/4 - e3/3 (Euler on p+1 triangles) = dim S_2, "
      "and the supersingular class number h = genus + 1")

# ---------------------------------------------------------------- curves of prime conductor by a small search
curves = {}
for a1 in (0, 1):
    for a2 in (-1, 0, 1):
        for a3 in (0, 1):
            for a4 in range(-30, 31):
                for a6 in range(-30, 31):
                    ai = [a1, a2, a3, a4, a6]
                    E = pari.ellinit(ai)
                    if len(E) == 0:
                        continue
                    N = int(pari.ellglobalred(E)[0])
                    if N > 1000 or not pari.isprime(N):
                        continue
                    key = (N, tuple(int(pari.ellap(E, q)) for q in primes(60)))
                    if key not in curves:
                        curves[key] = ai
curves[(5077, None)] = [0, 0, 1, -7, 6]
byN = {}
for (N, _), ai in curves.items():
    byN.setdefault(N, []).append(ai)
print(f"   (search: {len(curves)} isogeny classes of prime conductor <= 1000 from small coefficients, plus 5077a1)")


def twist_order(ai, D):
    Et = pari.ellinit(pari.elltwist(pari.ellinit(ai), D))
    return int(pari.ellanalyticrank(Et)[0])


# ---------------------------------------------------------------- 3a. inert corners: the Brandt eigenvector
VARS = "abcd"
print("3a. Inert corners (p inert in Q(sqrt D)): psi_E at the class with w = 3 (D = -3) or w = 2 (D = -4)")
n_inert = 0
for p in LEVELS:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    forms = {}
    for i, j, body in re.findall(rf"def q{p}_(\d+)_(\d+) \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src):
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
            a, b = VARS.index(x), VARS.index(y)
            if a == b:
                S[a][a] += int(coef)
            else:
                S[a][b] += Fraction(int(coef), 2)
                S[b][a] += Fraction(int(coef), 2)
        G = pari.matrix(4, 4, [int(2 * S[a][b]) for a in range(4) for b in range(4)])
        reps = [int(x) for x in pari.qfrep(G, 2 * 13, 1)]
        forms[(int(i), int(j))] = {mm: 2 * reps[2 * mm - 1] for mm in range(1, 14)}
    R = lambda i, j, mm: forms[(min(i, j), max(i, j))][mm]
    Bm = {l: [[Fraction(R(i, j, l), 2 * w[j]) for j in range(h)] for i in range(h)]
          for l in (2, 3, 5, 7, 11, 13) if l != p}
    corners = {-3: [j for j in range(h) if w[j] == 3], -4: [j for j in range(h) if w[j] == 2]}
    assert (len(corners[-3]) == 1) == (kron(-3, p) == -1) and (len(corners[-4]) == 1) == (kron(-4, p) == -1), p
    for ai in byN.get(p, []):
        E = pari.ellinit(ai)
        rows = []
        for l in Bm:
            al = int(pari.ellap(E, l))
            rows += [[Bm[l][i][j] - (al if i == j else 0) for j in range(h)] for i in range(h)]
        M = pari.matrix(len(rows), h, [pari(str(x)) for r in rows for x in r])
        K = pari.matker(M)
        assert int(pari.matsize(K)[1]) == 1, (p, ai)
        psi = [Fraction(str(x)) for x in K[0]]
        sgn = int(pari.ellrootno(E))
        for D in (-3, -4):
            if not corners[D]:
                continue
            c = corners[D][0]
            ordt = twist_order(ai, D)
            # Gross: L(E,1) L(E^D,1) = 0  <=>  psi(corner) = 0.  With sign +1, L(E,1) != 0 here.
            predicted_zero = (sgn == -1) or (ordt >= 2)
            assert (psi[c] == 0) == predicted_zero, (p, ai, D, psi[c], sgn, ordt)
            n_inert += 1
            print(f"   p = {p:3d} {str(ai):22s} sign {sgn:+d}, D = {D}: psi(corner) = {str(psi[c]):>4s}, "
                  f"ord L(E^D, 1) = {ordt}")
print(f"   {n_inert} cases: psi_E(corner) = 0 exactly when L(E, 1) L(E^D, 1) = 0")

# ---------------------------------------------------------------- 3b. split corners: elliptic points of X_0(p)
print("3b. Split corners (p split in Q(sqrt D)): phi_E at the elliptic point of X_0(p) of order 3 (D = -3) or 2 (D = -4)")
n_split, events = 0, []
for N in sorted(byN):
    for ai in byN[N]:
        E = pari.ellinit(ai)
        sgn = int(pari.ellrootno(E))
        for D in (-3, -4):
            if kron(D, N) != 1:
                continue
            H = pari(f"heegnerz(ellinit({ai}), {N}, {D})")
            tors = int(H[3]) > 0
            ordt = twist_order(ai, D)
            # L(E/K, s) = L(E, s) L(E^D, s) has odd order (Heegner case).  Gross-Zagier: y torsion exactly when
            # L'(E/K, 1) = 0, i.e. ord L(E) + ord L(E^D) >= 3.
            ordE = int(pari.ellanalyticrank(E)[0])
            pred = ordE + ordt >= 3
            assert tors == pred, (N, ai, D, tors, sgn, ordt, ordE)
            n_split += 1
            if tors:
                events.append((N, ai, D, sgn, ordE, ordt))
print(f"   {n_split} cases: phi_E(corner) torsion exactly when ord L(E) + ord L(E^D) >= 3. Corners where phi_E is torsion (N, curve, D, sign, ord L(E), ord L(E^D)):")
for e in events:
    print("     ", e)

# ---------------------------------------------------------------- 4. j: the corners, E8, Ogg's Monster primes
# j maps the modular triangle onto the sphere with j(rho) = 0, j(i) = 1728, j(cusp) = infinity; j = theta_E8^3 / Delta.
assert int(pari("round(real(ellj(I)))")) == 1728 and int(pari("round(abs(ellj((-1+sqrt(-3))/2)))")) == 0
jq = pari("my(th = 1 + 240*sum(n=1,12,sigma(n,3)*'q^n) + O('q^13), de = 'q*prod(n=1,12,(1-'q^n)^24) + O('q^14)); "
          "Vec('q*th^3/de)")
assert [int(jq[k]) for k in range(4)] == [1, 744, 196884, 21493760]
monster = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
ogg = []
for p in primes(200):
    g = int(pari.mfdim([p, 2], 1))
    nu = 2 if p in (2, 3) else int(pari.qfbclassno(-4 * p)) + (int(pari.qfbclassno(-p)) if p % 4 == 3 else 0)
    gplus = Fraction(g + 1, 2) - Fraction(nu, 4)  # Riemann-Hurwitz for X_0(p) -> X_0(p)/w_p
    assert gplus.denominator == 1 and gplus >= 0, p
    if gplus == 0:
        ogg.append(p)
assert ogg == monster, ogg
J = -640320 ** 3
assert abs(complex(pari("ellj((1+sqrt(-163))/2)")) - J) < 1e-3
for q in [int(x) for x in pari.factor(J)[0] if int(x) > 3]:
    assert kron(-3, q) == -1 and kron(-163, q) == -1, q
print("4. j(i) = 1728, j(rho) = 0; theta_E8^3/Delta = 1/q + 744 + 196884 q + 21493760 q^2 + ...; "
      f"genus X_0(p)/w_p = 0 for p < 200 exactly at {ogg} (the primes dividing |M|, Ogg 1974); "
      "j((1+sqrt-163)/2) = -640320^3 = -(2^6.3.5.23.29)^3, every prime > 3 inert in Q(sqrt-3) and Q(sqrt-163)")

# ---------------------------------------------------------------- 5. the four curves at the corners
for name, d, Tform in (("E_i x E_i", 2, [2, 0, 0, 2]), ("E_rho x E_rho", 3, [2, 1, 1, 2])):
    NS = pari.matrix(4, 4, [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, d, 1, 1, d, 0])  # Delta.Gamma = deg(1 - automorphism)
    det = int(pari.matdet(NS))
    assert det == {2: -4, 3: -3}[d] and list(pari.qfsign(NS)) == [1, 3], (name, det)
    # even positive definite binary forms [2a, b; b, 2c] of determinant |det|, up to equivalence: exactly one
    reduced = {(a, b, c) for a in range(1, 4) for c in range(a, 4) for b in range(0, a + 1)
               if 4 * a * c - b * b == -det}
    assert len(reduced) == 1, reduced
    a, b, c = reduced.pop()
    assert [2 * a, b, b, 2 * c] == Tform, (name, a, b, c)
    print(f"5. {name}: NS determinant {det}; T = [[{2*a}, {b}], [{b}, {2*c}]]")
print("ALL POLYHEDRAL CORNER CHECKS PASSED")
