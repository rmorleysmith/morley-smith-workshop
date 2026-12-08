# Left ideal classes of a maximal order O of the quaternion algebra ramified at 389 and infinity,
# their norm forms, the Brandt matrices B(p) for p <= 61 by isotropic planes, and the rational
# eigenform with a_2 = -2.  Exact integers and fractions only (PARI for HNF, LLL, isometries and
# representation numbers).  Certificate search: Lean checks the output
# (TauTrack/BSDLadder/Newform389*.lean).
#
# Conventions.  A lattice is a Gram matrix G (even, positive definite, det 389^2) of Q(x) = x^T G x,
# here Q = 2 nrd / N(I) on a left O-ideal I.  For a prime p, hyperbolic coordinates are an integer
# matrix A, invertible mod p with inverse A', such that Q(x)/2 = u0 u1 + u2 u3 (mod p), u = A x.
# The planes of one ruling are
#   P_s = {u : s u0 + u2 = 0, u1 - s u3 = 0}  (s in F_p),   P_inf = {u : u0 = 0, u3 = 0},
# and J_s = {x : A x mod p in P_s}.  A is chosen so that the J_s are the left O-submodules of I of
# index p^2 containing pI, so that J_s / p is again a left O-ideal.  A certificate for (G_i, p, s)
# is (k, M) with M a basis of J_s and M^T G_i M = p G_k.  Then T_p theta_i = sum_s theta_{k(s)}
# (Eichler's commutation relation), i.e. theta-coefficients obey the Brandt matrix B(p).
#
# Usage: genus389.py [NT [out.json]]   (NT = number of q-expansion coefficients checked)
import json, math, random, sys
from fractions import Fraction as Fr
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
N = 389
R4 = range(4)
random.seed(389)

def mat(G): return pari.matrix(4, 4, [G[i][j] for i in R4 for j in R4])
def tolist(M): return [[int(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())]
def T(M): return [list(r) for r in zip(*M)]
def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
                      for i in range(len(A))]
def Q(G, x): return sum(G[i][j]*x[i]*x[j] for i in R4 for j in R4)
def bil(G, x, y): return sum(G[i][j]*x[i]*y[j] for i in R4 for j in R4)

# --- the quaternion algebra (-2, -389) and Pizer's maximal order (389 = 5 mod 8)
D = [1, 2, N, 2*N]                     # nrd(x0 + x1 i + x2 j + x3 k) = sum D_t x_t^2
def qmul(x, y):
    a, b = -2, -N
    x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
    return [x0*y0 + a*x1*y1 + b*x2*y2 - a*b*x3*y3,
            x0*y1 + x1*y0 - b*x2*y3 + b*x3*y2,
            x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
            x0*y3 + x3*y0 + x1*y2 - x2*y1]
def nrd(x): return sum(D[t]*x[t]*x[t] for t in R4)
def qadd(x, y): return [x[t] + y[t] for t in R4]
def qscale(c, x): return [c*x[t] for t in R4]
assert nrd(qmul([1, 2, 3, 4], [5, 6, 7, 8])) == nrd([1, 2, 3, 4]) * nrd([5, 6, 7, 8])
Ob = [[Fr(1), Fr(0), Fr(0), Fr(0)], [Fr(1, 2), Fr(0), Fr(1, 2), Fr(1, 2)],
      [Fr(0), Fr(1, 4), Fr(1, 2), Fr(1, 4)], [Fr(0), Fr(0), Fr(0), Fr(1)]]

def coords(Bq, x):
    """Coordinates of the quaternion x in the basis Bq (exact)."""
    M = pari.matrix(4, 4, [Bq[j][i] for i in R4 for j in R4])
    c = M ** -1 * pari.matrix(4, 1, [x[i] for i in R4])
    return [Fr(int(pari.numerator(c[i, 0])), int(pari.denominator(c[i, 0]))) for i in R4]

def gram(Bq, n):
    G = [[Fr(2, 1) * sum(D[t]*Bq[a][t]*Bq[b][t] for t in R4) / n for b in R4] for a in R4]
    assert all(c.denominator == 1 for r in G for c in r)
    return [[int(c) for c in r] for r in G]

def is_left_ideal(Bq):
    return all(all(c.denominator == 1 for c in coords(Bq, qmul(o, b))) for o in Ob for b in Bq)

assert is_left_ideal(Ob)
for u in Ob:
    for w in Ob:
        assert all(c.denominator == 1 for c in coords(Ob, qmul(u, w)))

def make(Bq, n):
    G = gram(Bq, n)
    U = tolist(pari.qflllgram(mat(G)))
    Bq = [[sum(U[j][c]*Bq[j][t] for j in R4) for t in R4] for c in R4]
    G = gram(Bq, n)
    assert pari.matdet(mat(G)) == N*N and all(G[i][i] % 2 == 0 for i in R4)
    return {"Bq": Bq, "n": n, "G": G}

# --- hyperbolic coordinates mod p
def kernel_mod(rows, p):
    M = pari.matrix(len(rows), 4, [r[j] % p for r in rows for j in R4]) * pari.Mod(1, p)
    K = pari.matker(M)
    return [[int(pari.lift(K[i, c])) for i in R4] for c in range(K.ncols())]

def hyperbolic(G, p):
    q = lambda x: (Q(G, x) // 2) % p
    b = lambda x, y: bil(G, x, y) % p
    vecs = []
    for _ in range(2):
        orth = kernel_mod([[sum(G[i][j]*v[j] for j in R4) for i in R4] for v in vecs], p) \
            if vecs else [[int(i == j) for j in R4] for i in R4]
        while True:
            c = [random.randrange(p) for _ in orth]
            e = [sum(c[t]*orth[t][i] for t in range(len(orth))) % p for i in R4]
            if any(e) and q(e) == 0: break
        w = next(w for w in orth if b(e, w) != 0)
        f = [x * pow(b(e, w), -1, p) % p for x in w]
        f = [(f[i] - q(f)*e[i]) % p for i in R4]
        assert q(e) == 0 and q(f) == 0 and b(e, f) == 1
        vecs += [e, f]
    Ap = T(vecs)                                   # x = A' u
    Pm = pari.matrix(4, 4, [Ap[i][j] for i in R4 for j in R4]) * pari.Mod(1, p)
    Pi = Pm ** -1
    A = [[int(pari.lift(Pi[i, j])) for j in R4] for i in R4]
    return A, Ap

def check_hyperbolic(G, p, A, Ap):
    H = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    AHA = mul(mul(T(A), H), A)
    assert all((G[i][j] - AHA[i][j]) % (2*p if i == j else p) == 0 for i in R4 for j in R4)
    for X in (mul(A, Ap), mul(Ap, A)):
        assert all((X[i][j] - (i == j)) % p == 0 for i in R4 for j in R4)

def plane_rows(s, p):
    if s is None: return [[1, 0, 0, 0], [0, 0, 0, 1]]
    return [[s, 0, 1, 0], [0, 1, 0, (-s) % p]]

def plane_basis(s, p):
    if s is None: return [[0, 1, 0, 0], [0, 0, 1, 0]]
    return [[1, 0, (-s) % p, 0], [0, s, 0, 1]]

def plane_lattice(Ap, s, p):
    gens = [[sum(Ap[i][t]*l[t] for t in R4) for i in R4] for l in plane_basis(s, p)]
    gens += [[p*int(i == j) for i in R4] for j in R4]
    Mg = pari.matrix(4, len(gens), [gens[c][i] for i in R4 for c in range(len(gens))])
    B = tolist(pari.mathnf(Mg))
    assert abs(int(pari.matdet(mat(B)))) == p*p
    return B

def invariant(I, B):
    """Is the sublattice with basis B (in I-coordinates) a left O-module?"""
    Bq = [[sum(B[j][c]*I["Bq"][j][t] for j in R4) for t in R4] for c in R4]
    return is_left_ideal(Bq)

def planes(I, p):
    G = I["G"]
    A, Ap = hyperbolic(G, p)
    if not invariant(I, plane_lattice(Ap, 0, p)):
        A = [A[0], A[1], A[3], A[2]]
        Ap = [[r[0], r[1], r[3], r[2]] for r in Ap]
    check_hyperbolic(G, p, A, Ap)
    out = []
    for s in list(range(p)) + [None]:
        B = plane_lattice(Ap, s, p)
        assert invariant(I, B)
        EA = mul(plane_rows(s, p), A)
        assert all(x % p == 0 for x in sum(mul(EA, B), []))
        out.append((s, B))
    return A, Ap, out

def child(I, B, p):
    Bq = [[sum(B[j][c]*I["Bq"][j][t] for j in R4) for t in R4] for c in R4]
    return make(Bq, I["n"] * p)

def thetaInv(G, B=40): return tuple(int(c) for c in pari.qfrep(mat(G), B, 1))

def right_order(I):
    """O_r(I) = {x : I x in I}: the dual of the span of the rows of all the maps x -> coords(b x)."""
    rows = []
    for b in I["Bq"]:
        for t in R4:
            e = [Fr(int(u == t)) for u in R4]
            rows.append(coords(I["Bq"], qmul(b, e)))      # column t of the map x -> coords(b x)
    # rows[4*b + t][i] = coordinate i of b * e_t; the condition is sum_t rows[.][i] x_t in Z
    R = [[rows[4*bi + t][i] for t in R4] for bi in range(4) for i in R4]
    d = math.lcm(*[c.denominator for r in R for c in r])
    H = pari.mathnf(pari.matrix(4, 16, [int(R[r][t]*d) for t in R4 for r in range(16)]))
    Lb = [[Fr(int(H[i, j]), d) for j in R4] for i in R4]   # columns span the row lattice
    Li = pari.matrix(4, 4, [Lb[i][j] for i in R4 for j in R4]) ** -1
    O = [[Fr(int(pari.numerator(Li[c, t])), int(pari.denominator(Li[c, t]))) for t in R4]
         for c in R4]                                       # rows of L^{-1} = dual basis
    return O

def build(Obase, PRlist, NT):
    global Ob
    Ob = Obase
    assert is_left_ideal(Ob)
    for u in Ob:
        for w in Ob:
            assert all(c.denominator == 1 for c in coords(Ob, qmul(u, w)))
    reps = [make(Ob, 1)]
    invs = [thetaInv(reps[0]["G"])]
    def find(G):
        t = thetaInv(G)
        for k, H in enumerate(reps):
            if invs[k] == t:
                S = pari.qfisom(mat(H["G"]), mat(G))      # S^T G S = G_k
                if S != 0: return k, tolist(S)
        return None, None
    queue = [0]
    while queue:
        i = queue.pop(0)
        for p in (2, 3):
            _, _, pl = planes(reps[i], p)
            for s, B in pl:
                C = child(reps[i], B, p)
                k, _ = find(C["G"])
                if k is None:
                    reps.append(C); invs.append(thetaInv(C["G"])); queue.append(len(reps) - 1)
    h = len(reps)
    for I in reps:
        Gi = mat(I["G"]) ** -1
        A = [[N * Gi[i, j] for j in R4] for i in R4]
        assert all(pari.denominator(c) == 1 for r in A for c in r)
        assert all(int(A[i][i]) % 2 == 0 for i in R4)
    th = [[1] + [2*int(c) for c in pari.qfrep(mat(I["G"]), NT, 1)] for I in reps]
    cert, Bm = {}, {}
    for p in PRlist:
        Bp = [[0]*h for _ in range(h)]
        for i, I in enumerate(reps):
            G = I["G"]
            A, Ap, pl = planes(I, p)
            rows = []
            for s, B in pl:
                GJ = mul(mul(T(B), G), B)
                Hs = [[x // p for x in r] for r in GJ]
                k, S = find(Hs)
                assert k is not None, "not closed"
                M = mul(B, S)
                assert mul(mul(T(M), G), M) == [[p*x for x in r] for r in reps[k]["G"]]
                assert all(x % p == 0 for x in sum(mul(mul(plane_rows(s, p), A), M), []))
                assert abs(int(pari.matdet(mat(M)))) == p*p
                Bp[i][k] += 1
                rows.append((s, k, M))
            cert[(i, p)] = (A, Ap, rows)
        Bm[p] = Bp
        # Eichler's relation on theta coefficients: r_i(2pn) + p r_i(2n/p) = sum_k B_ik r_k(2n)
        for i in range(h):
            for n in range(NT // p + 1):
                lhs = th[i][p*n] + (p*th[i][n//p] if n % p == 0 else 0)
                assert lhs == sum(Bp[i][k]*th[k][n] for k in range(h))
    Mall = None
    for p in PRlist:
        Mp = pari.matrix(h, h, [Bm[p][j][i] - (an[p] if i == j else 0) for i in range(h)
                                for j in range(h)])
        Mall = Mp if Mall is None else pari.matconcat(pari.Col([Mall, Mp]))
    K = pari.matker(Mall)
    v = [K[i, 0] for i in range(h)]
    den = pari.denominator(pari.Vec(v))
    v = [int(x * den) for x in v]
    g = math.gcd(*v); v = [x // g for x in v]
    f = [sum(v[i]*th[i][n] for i in range(h)) for n in range(NT + 1)]
    return reps, th, cert, Bm, v, f, K.ncols()

NT = int(sys.argv[1]) if len(sys.argv) > 1 else 300
E = pari.ellinit([0, 1, 1, -2, 0])                 # 389a1: y^2 + y = x^3 + x^2 - 2x
an = [0] + [int(c) for c in pari.ellan(E, NT)]
PR = [p for p in range(2, 62) if pari.isprime(p)]
O0 = Ob
reps, th, cert, Bm, v, f, dim = build(O0, [2, 3, 5, 7], NT)
print(len(reps), "lattices from Pizer's order; eigenvector", v, "a_1 =", f[1])
best = None
for k in range(len(reps)):
    if v[k] == 0: continue
    O1 = right_order(reps[k])
    r1, _, _, _, v1, f1, _ = build(O1, [2, 3, 5, 7], 50)
    supp = sum(1 for x in v1 if x != 0)
    print("right order of lattice", k, ":", len(r1), "lattices, support", supp, "a_1 =", f1[1])
    if f1[1] != 0 and (best is None or supp < best[1]):
        best = (O1, supp)
reps, th, cert, Bm, v, f, dim = build(best[0], PR, NT)
h = len(reps)
print(h, "left ideal classes of O' up to isometry of norm forms; O' =", best[0])
auts = [int(pari.qfauto(mat(I["G"]))[0]) for I in reps]
print("|Aut| =", auts, " sum 1/|Aut| =", sum(Fr(1, a) for a in auts))
print("rank of the theta series to q^%d:" % NT,
      int(pari.matrank(pari.matrix(h, NT + 1, sum(th, [])))))
print("Brandt matrices for p <= 61 checked on theta coefficients")
print("joint left eigenspace with a_p(389a1), p <= 61: dimension", dim)
c = f[1]
assert c != 0 and all(x % c == 0 for x in f)
f = [x // c for x in f]
assert f == an[:NT + 1], "theta combination differs from 389a1"
print("v =", v, " scale", c)
print("sum_i v_i theta_i / (%d) = q-expansion of 389a1 to q^%d" % (c, NT))
print("max |M entry| =", max(abs(x) for val in cert.values() for _, _, M in val[2]
                             for x in sum(M, [])))
if len(sys.argv) > 2:
    json.dump({"grams": [I["G"] for I in reps], "v": v, "scale": c, "primes": PR,
               "theta": [t[:41] for t in th],
               "cert": {"%d,%d" % key: [val[0], val[1], [[(-1 if s is None else s), k, M]
                                                        for s, k, M in val[2]]]
                        for key, val in cert.items()}},
              open(sys.argv[2], "w"))
