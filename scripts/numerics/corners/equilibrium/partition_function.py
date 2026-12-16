"""All configurations at once: equilibrium, fluctuations, shapes and torsion (docs/CORNERS-PROGRAMME.md).

The configurations at prime level p are the h classes of maximal orders O_1, ..., O_h of the quaternion algebra
ramified at p and infinity: four-dimensional lattices, each with its symmetry group O_i^x of order 2 w_i. Their
"partition functions" are the theta series theta_ij(q) = sum_{x in I_i^-1 I_j} q^{nrd x}. Checked, exactly:

1. Equilibrium (Eichler; Siegel-Weil). Averaging over all configurations with weights 1/w_i gives the Eisenstein
   series: sum_{i,j} theta_ij / (w_i w_j) = M^2 + 2M sum_m sigma_p(m) q^m = M^2 (1 + 24/(p-1) sum_m sigma_p(m) q^m),
   with M = sum 1/w_i = (p - 1)/12, the weight-two Eisenstein series of Gamma_0(p).
   Equivalently the all-ones vector is an eigenvector of every Brandt matrix B(m), eigenvalue sigma_p(m).
2. Fluctuations. Every cusp eigenvector psi_E (one per curve E of conductor p) has zero mean for the mass measure:
   sum_i psi_E(i) / w_i = 0. The curves are the modes orthogonal to equilibrium.
3. Shapes (Eichler's trace formula). Counting all two-dimensional CM shapes (binary forms, i.e. orders in imaginary
   quadratic fields) weighted by 1/|Aut|, with the weights 1/2 and 1/3 at the corners D = -4, -3:
     tr B(m) = (p - 1)/12 [m square] + (1/2) sum_{s^2 < 4m} H_p(4m - s^2),
     H_p(N) = sum_{f^2 | N, d = -N/f^2 a discriminant of conductor prime to p} h(d)/u(d) (1 - (d | p)),
   for m prime to p. Hence sum over the newforms of level p of a_m = (p - 1)/12 [m square] + (1/2) sum H_p - sigma(m):
   the sum of the curves' a_m is a weighted count of shapes minus the equilibrium.
   Checked from the Brandt data at 13 levels (m <= 120), and independently from PARI's Hecke traces for every prime
   p < 400 (m <= 40).
4. Torsion is the numerator of the volume (Mazur 1977). For every prime p < 600 and every prime q dividing the
   numerator n of (p - 1)/12, some cusp eigenvalue satisfies a_l = 1 + l mod q (l = 2, 3, 5, l != p): the Eisenstein
   congruence. For the elliptic curves of prime conductor found by a small search, #E(Q)_tors divides n, and the
   Brandt eigenvector of E is congruent to the equilibrium (constant) vector modulo exactly #E(Q)_tors.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/corners/equilibrium/partition_function.py tau-track/TauTrack/TernarySplit
"""
import re, glob, sys
from fractions import Fraction
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
TS = sys.argv[1]
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
MMAX = 120
VARS = "abcd"


def primes(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def kron(a, b):
    return int(pari.kronecker(a, b))


def sigma_p(p, n):
    return sum(d for d in range(1, n + 1) if n % d == 0 and d % p)


def hu(d):  # h(d)/u(d), u = |O_d^x|/2
    return Fraction(int(pari.qfbclassno(d)), {-3: 3, -4: 2}.get(d, 1))


def H_p(p, N):
    tot = Fraction(0)
    f = 1
    while f * f <= N:
        if N % (f * f) == 0:
            d = -(N // (f * f))
            # an order of discriminant d embeds in a maximal order of the algebra ramified at p only if it is
            # maximal at p (its conductor is prime to p); then the local factor is 1 - (d/p)
            if d % 4 in (0, 1) and int(pari.coredisc(d, 1)[1]) % p:
                tot += hu(d) * (1 - kron(d, p))
        f += 1
    return tot


def shape_trace(p, m):
    r = int(m ** 0.5)
    sq = Fraction(p - 1, 12) if r * r == m else Fraction(0)
    return sq + Fraction(1, 2) * sum(H_p(p, 4 * m - s * s) for s in range(-2 * r - 1, 2 * r + 2) if s * s < 4 * m)


def brandt(p, mmax):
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
        reps = [int(x) for x in pari.qfrep(G, 2 * mmax, 1)]
        forms[(int(i), int(j))] = [1] + [2 * reps[2 * mm - 1] for mm in range(1, mmax + 1)]
    R = lambda i, j: forms[(min(i, j), max(i, j))]
    B = [[[Fraction(R(i, j)[mm], 2 * w[j]) for j in range(h)] for i in range(h)] for mm in range(mmax + 1)]
    return h, w, R, B


# ---------------------------------------------------------------- 1-3 at the 13 Brandt levels
n_tr = 0
for p in LEVELS:
    h, w, R, B = brandt(p, MMAX)
    M = sum(Fraction(1, x) for x in w)
    assert M == Fraction(p - 1, 12), p
    # 1. equilibrium: the genus average of the theta series is Eisenstein
    for mm in range(1, MMAX + 1):
        avg = sum(Fraction(R(i, j)[mm], w[i] * w[j]) for i in range(h) for j in range(h))
        assert avg == 2 * M * sigma_p(p, mm), (p, mm)
    assert sum(Fraction(R(i, j)[0], w[i] * w[j]) for i in range(h) for j in range(h)) == M * M
    # 2. fluctuations: cusp eigenvectors have zero mass-weighted mean
    for l in [x for x in primes(13) if x != p]:
        Mx = pari.matrix(h, h, [B[l][i][j] for i in range(h) for j in range(h)])
        cpT = pari.charpoly(pari.mfheckemat(pari.mfinit([p, 2], 1), l))
        K = pari.matker(pari.subst(cpT, "x", Mx))  # the cusp part of B(l): kernel of charpoly_T(B(l))
        for c in range(int(pari.matsize(K)[1])):
            v = [Fraction(str(K[c][r])) for r in range(h)]
            assert sum(v[r] / w[r] for r in range(h)) == 0, (p, l)
        break
    # 3. shapes: Eichler's trace formula
    for mm in range(1, MMAX + 1):
        if mm % p == 0:
            continue
        trB = sum(B[mm][i][i] for i in range(h))
        assert trB == shape_trace(p, mm), (p, mm, trB, shape_trace(p, mm))
        n_tr += 1
    print(f"p = {p:3d}: h = {h:2d}, mass (p-1)/12 = {M}; equilibrium = Eisenstein to q^{MMAX}; cusp modes have mean 0; "
          f"tr B(m) = shape count for m <= {MMAX}")
print(f"1-3. {len(LEVELS)} levels: genus average = Eisenstein; fluctuations orthogonal to equilibrium; "
      f"{n_tr} traces = weighted shape counts")

# ---------------------------------------------------------------- 3'. the same, from PARI's traces, p < 400
n3 = 0
for p in primes(400)[2:]:
    mf = pari.mfinit([p, 2], 1)
    for mm in range(1, 41):
        if mm % p:
            tr = Fraction(str(pari.trace(pari.mfheckemat(mf, mm)))) if int(pari.mfdim(mf)) else Fraction(0)
            assert tr == shape_trace(p, mm) - sum(d for d in range(1, mm + 1) if mm % d == 0), (p, mm)
            n3 += 1
print(f"3'. every prime 5 <= p < 400, m <= 40: sum of a_m over the newforms of level p = weighted shape count - sigma(m) "
      f"({n3} identities)")

# ---------------------------------------------------------------- 4. torsion = numerator of the volume
n_eis = 0
for p in primes(600)[2:]:
    n = Fraction(p - 1, 12).numerator
    mf = pari.mfinit([p, 2], 1)
    for q in [int(x) for x in pari.factor(n)[0]] if n > 1 else []:
        for l in [x for x in (2, 3, 5) if x != p]:
            cp = pari.charpoly(pari.mfheckemat(mf, l))
            assert int(pari.subst(cp, "x", 1 + l)) % q == 0, (p, q, l)
            n_eis += 1
print(f"4. every prime 5 <= p < 600: for each prime q | num((p-1)/12), charpoly T_l (1 + l) = 0 mod q at l = 2, 3, 5 "
      f"({n_eis} congruences)")
seen, n_cu = {}, 0
for a1 in (0, 1):
    for a2 in (-1, 0, 1):
        for a3 in (0, 1):
            for a4 in range(-20, 21):
                for a6 in range(-20, 21):
                    E = pari.ellinit([a1, a2, a3, a4, a6])
                    if len(E) == 0:
                        continue
                    N = int(pari.ellglobalred(E)[0])
                    if N > 2000 or not pari.isprime(N):
                        continue
                    key = (N, tuple(int(pari.ellap(E, l)) for l in primes(40)))
                    if key in seen:
                        continue
                    t = int(pari.elltors(E)[0])
                    seen[key] = t
                    assert Fraction(N - 1, 12).numerator % t == 0, (N, t)
                    n_cu += 1
print(f"   {n_cu} isogeny-class representatives of prime conductor < 2000: #E(Q)_tors divides num((N-1)/12)")
for p in LEVELS:
    h, w, R, B = brandt(p, 13)
    n = Fraction(p - 1, 12).numerator
    for key in [k for k in seen if k[0] == p]:
        al = dict(zip(primes(40), key[1]))
        rows = []
        for l in [x for x in (2, 3, 5, 7, 11, 13) if x != p]:
            rows += [[B[l][i][j] - (al[l] if i == j else 0) for j in range(h)] for i in range(h)]
        K = pari.matker(pari.matrix(len(rows), h, [pari(str(x)) for r in rows for x in r]))
        psi = [Fraction(str(x)) for x in K[0]]
        den = 1
        for x in psi:
            den = den * x.denominator // __import__("math").gcd(den, x.denominator)
        psi = [int(x * den) for x in psi]
        g = 0
        for x in psi:
            g = __import__("math").gcd(g, x)
        psi = [x // g for x in psi]
        # the largest t with psi congruent to a constant vector mod t
        t = 0
        for x in psi:
            t = __import__("math").gcd(t, x - psi[0])
        tors = seen[key]
        assert t == tors and n % tors == 0, (p, t, tors)  # exactly the torsion order
        print(f"   p = {p:3d}, a_2 = {al.get(2):2d}, #E(Q)_tors = {tors}: psi_E = {psi}, congruent to a constant vector "
              f"modulo {t}; num((p-1)/12) = {n}")
print("ALL PARTITION-FUNCTION CHECKS PASSED")
