import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
"""Ternary gluings of the corpus lattices I_i^-1 I_j at a prime p (PrimeLevelDuality/Level<p>.lean).

Recomputes the corpus Gram matrices with quaternion_dual.py (asserting equality with the Lean
file), keeps the basis, computes the gluing x^y -> ((x ybar - y xbar)/n, (xbar y - ybar x)/n) in
bases of Gross's lattices S(R_i), S(R_j) (one fixed Gram matrix per w-orbit, via an explicit
isometry), and emits TernaryGlue instances.  Usage: gen_glue_p.py p "i,j i,j ..."
"""
import sys, re, json, itertools, math
from fractions import Fraction as Fr
sys.path.insert(0, REPO + '/scripts/numerics')
import quaternion_dual as qd

p = int(sys.argv[1])
pairs = [tuple(int(t) for t in s.split(',')) for s in sys.argv[2].split()]
ROOT = REPO + '/tau-track/TauTrack/GrossZagier/PrimeLevelDuality'
src = open(f'{ROOT}/Level{p}.lean').read()

B, O = qd.maximal_order(p)
reps, ws = qd.classes(B, O, p)
h = len(reps)
P = qd.radical_fast(B, O, p)
w = [qd.class_index(B, reps, qd.lat_mul(B, P, I)) for I in reps]
conj = qd.conj

def parse_corpus(i, j):
    m = re.search(rf"def g_{i}_{j} : EvenQuatGram {p} where\s*G := !!\[([^\]]*)\]", src)
    rows = m.group(1).split(';')
    return [[int(x) for x in r.split(',')] for r in rows]

def matmul(A, Bm):
    return [[sum(A[i][k]*Bm[k][j] for k in range(len(Bm))) for j in range(len(Bm[0]))] for i in range(len(A))]

def lattice_basis(i, j):
    M = qd.lat_mul(B, qd.lat_inv(B, reps[i]), reps[j])
    n = qd.lat_nrd(B, M)
    G = [[int(v) for v in r] for r in qd.gram(B, M, 1/n)]
    G2, U = qd.lll_gram(G)
    basis = [tuple(sum(Fr(U[k][l])*M[l][c] for l in range(4)) for c in range(4)) for k in range(4)]
    G3 = [[int(B.tr_pair(x, y)/n) for y in basis] for x in basis]
    assert G3 == G2
    return basis, n, G2

def gross_basis(Oq):
    gens = [tuple(2*z[k] - (2*z[0] if k == 0 else 0) for k in range(4)) for z in Oq]
    # S = {2z - tr z}: trd(z) = 2 z[0]; 2z - 2z0 = (0, 2z1, 2z2, 2z3)
    gens = [g for g in gens if any(g)]
    L = qd.hnf_int  # not used directly
    # lattice spanned by gens in the 3-space (coordinates 1..3)
    den = 1
    for g in gens:
        for c in g:
            den = den * Fr(c).denominator // math.gcd(den, Fr(c).denominator)
    rows = [[int(Fr(c)*den) for c in g[1:]] for g in gens]
    H = hnf3(rows)
    return [tuple([Fr(0)] + [Fr(c, den) for c in r]) for r in H]

def hnf3(rows):
    import cypari2
    pari = cypari2.Pari()
    M = pari.matrix(len(rows), 3, [x for r in rows for x in r])
    H = pari.mathnf(pari.mattranspose(M))  # columns basis
    n = int(pari.matsize(H)[1])
    assert n == 3
    return [[int(H[r, c]) for r in range(3)] for c in range(3)]

def tern_gram(Sb):
    return [[B.tr_pair(x, y) / 2 for y in Sb] for x in Sb]

def coords(Sb, u):
    import cypari2
    pari = cypari2.Pari()
    assert u[0] == 0, u
    M = pari.matrix(3, 3, [str(Sb[c][r+1]) for r in range(3) for c in range(3)])
    sol = pari.matsolve(M, pari.matrix(3, 1, [str(u[r+1]) for r in range(3)]))
    out = [sol[r, 0] for r in range(3)]
    assert all(int(pari.denominator(x)) == 1 for x in out), (u, out)
    return [int(x) for x in out]

def lll3(S):
    G = [[int(2*x) for x in r] for r in S]
    G2, U = qd.lll_gram(G)
    return U

# Gross lattices of the right orders R_i = O_r(I_i), one Gram per w-orbit
right = [qd.right_order(B, I) for I in reps]
Sbasis = {}
Sgram = {}
for i in range(h):
    Sb = gross_basis(right[i])
    U = lll3(tern_gram(Sb))
    Sb = [tuple(sum(Fr(U[k][l])*Sb[l][c] for l in range(3)) for c in range(4)) for k in range(3)]
    Sbasis[i] = Sb
    Sgram[i] = [[int(x) for x in r] for r in tern_gram(Sb)]
for i in range(h):
    j = w[i]
    if j < i:
        # transport: find V with V^T S_j V = S_i ... we want basis of S(R_i) with Gram exactly Sgram[j]
        import cypari2
        pari = cypari2.Pari()
        Gi = pari.matrix(3, 3, [2*x for r in Sgram[i] for x in r])
        Gj = pari.matrix(3, 3, [2*x for r in Sgram[j] for x in r])
        Sm = pari.qfisom(Gj, Gi)  # Gj = S^T Gi S
        V = [[int(Sm[r, c]) for c in range(3)] for r in range(3)]
        chk = [[sum(V[a][r]*2*Sgram[i][a][b]*V[b][c] for a in range(3) for b in range(3)) for c in range(3)] for r in range(3)]
        assert chk == [[2*x for x in r] for r in Sgram[j]], chk
        # new basis e'_k = sum_l V[l][k] e_l has Gram V^T S_i V = S_j
        Sb = [tuple(sum(Fr(V[l][k])*Sbasis[i][l][c] for l in range(3)) for c in range(4)) for k in range(3)]
        Sbasis[i] = Sb
        Sgram[i] = [[int(x) for x in r] for r in tern_gram(Sb)]
        assert Sgram[i] == Sgram[j]
types = []
for i in range(h):
    if Sgram[i] not in types:
        types.append(Sgram[i])
tidx = {i: types.index(Sgram[i]) for i in range(h)}
print("p", p, "h", h, "w", w, "types", tidx, file=sys.stderr)

PI = [0, 0, 0, 1, 1, 2]; PJ = [1, 2, 3, 2, 3, 3]
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def sc(c, a): return tuple(c*x for x in a)

def inv(A):
    n = len(A)
    M_ = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M_[r][col] != 0)
        M_[col], M_[piv] = M_[piv], M_[col]
        pv = M_[col][col]
        M_[col] = [x/pv for x in M_[col]]
        for r in range(n):
            if r != col and M_[r][col] != 0:
                f = M_[r][col]
                M_[r] = [x - f*y for x, y in zip(M_[r], M_[col])]
    return [row[n:] for row in M_]

def wedge2(g):
    return [[g[PI[a]][PI[b]]*g[PJ[a]][PJ[b]] - g[PI[a]][PJ[b]]*g[PJ[a]][PI[b]] for b in range(6)] for a in range(6)]

def tf(Sm, y):
    return sum(Sm[i][j]*y[i]*y[j] for i in range(3) for j in range(3))

def rank1(Sm):
    """mu, c with S = c mu mu^T mod p, mu[first nonzero] = 1."""
    for k in range(3):
        if Sm[k][k] % p:
            c = Sm[k][k] % p
            mu = [(Sm[k][l] * pow(c, -1, p)) % p for l in range(3)]
            assert all((Sm[a][b] - c*mu[a]*mu[b]) % p == 0 for a in range(3) for b in range(3))
            return mu, c
    raise ValueError

out = {}
for (i, j) in pairs:
    basis, n, G = lattice_basis(i, j)
    assert G == parse_corpus(i, j), (i, j)
    Sl, Sr = Sbasis[i], Sbasis[j]
    cols = []
    for k in range(6):
        x, y = basis[PI[k]], basis[PJ[k]]
        u = sc(1/Fr(n), sub(B.mul(x, conj(y)), B.mul(y, conj(x))))
        v = sc(1/Fr(n), sub(B.mul(conj(x), y), B.mul(conj(y), x)))
        cols.append(coords(Sl, u) + coords(Sr, v))
    iota = [[cols[k][r] for k in range(6)] for r in range(6)]
    S1, S2 = Sgram[i], Sgram[j]
    W = wedge2(G)
    kap = None
    import random
    for _ in range(100):
        pv = [random.randint(-9, 9) for _ in range(6)]
        vv = [sum(iota[r][c]*pv[c] for c in range(6)) for r in range(6)]
        N1, N2 = tf(S1, vv[:3]), tf(S2, vv[3:])
        Wp = sum(pv[a]*W[a][b]*pv[b] for a in range(6) for b in range(6))
        pf = pv[0]*pv[5] - pv[1]*pv[4] + pv[2]*pv[3]
        assert N1 + N2 == 2*Wp
        if pf:
            kk = Fr(N1 - N2, pf)
            assert kap is None or kk == kap
            kap = kk
    assert abs(kap) == 4*p
    kap = int(kap)
    Ki = inv(iota)
    K = [[2*p*x for x in r] for r in Ki]
    assert all(x.denominator == 1 for r in K for x in r)
    K = [[int(x) for x in r] for r in K]
    lam = [S1[0][0], S1[1][1], S1[2][2], S2[0][0], S2[1][1], S2[2][2]]
    mu1, c1 = rank1(S1); mu2, c2 = rank1(S2)
    # rescale mu2 so that c2' = c1: c2 mu2^2 = c1 (t mu2)^2, t^2 = c2/c1
    t = next(t for t in range(1, p) if (t*t*c1 - c2) % p == 0)
    mu2 = [(t*x) % p for x in mu2]
    c = c1
    li = [sum(lam[r]*iota[r][col] for r in range(6)) for col in range(6)]
    assert all(x % 2 == 0 for x in li)
    sgn = None
    for s in (1, -1):
        mu = mu1 + [s*x for x in mu2]
        mi = [sum(mu[r]*iota[r][col] for r in range(6)) for col in range(6)]
        if all(x % p == 0 for x in mi):
            sgn = s; break
    assert sgn is not None
    mu = mu1 + [sgn*x for x in mu2]
    mi = [sum(mu[r]*iota[r][col] for r in range(6)) for col in range(6)]
    l2 = [x // 2 for x in li]; lp = [x // p for x in mi]
    av, bv, Cm = [], [], []
    for r in range(6):
        Krow = K[r]
        found = None
        for a_ in range(2):
            for b_ in range(p):
                rr = [Krow[col] - p*a_*lam[col] - 2*b_*mu[col] for col in range(6)]
                if all(x % (2*p) == 0 for x in rr):
                    found = (a_, b_, [x // (2*p) for x in rr]); break
            if found: break
        assert found
        av.append(found[0]); bv.append(found[1]); Cm.append(found[2])
    def quot(Sm, m_):
        Qm = [[Sm[a][b] - c*m_[a]*m_[b] for b in range(3)] for a in range(3)]
        assert all(x % p == 0 for r in Qm for x in r)
        return [[x // p for x in r] for r in Qm]
    Q1 = quot(S1, mu[:3]); Q2 = quot(S2, mu[3:])
    # surjectivity witnesses
    E = Fv = None
    for co in itertools.product(range(-2, 3), repeat=6):
        vv = list(co)
        l = sum(x*y for x, y in zip(lam, vv)); m = sum(x*y for x, y in zip(mu, vv))
        if E is None and l % 2 == 1 and m % p == 0: E = vv
        if Fv is None and l % 2 == 0 and m % p == 1: Fv = vv
        if E and Fv: break
    out[f"{i}_{j}"] = dict(i=i, j=j, iota=iota, K=K, lam=lam, mu=mu, c=c, kap=kap, a=av, b=bv,
                           C=Cm, l2=l2, lp=lp, Q1=Q1, Q2=Q2, t1=tidx[i], t2=tidx[j], E=E, F=Fv)
    print(i, j, "kappa", kap, "types", tidx[i], tidx[j], file=sys.stderr)

# LDL bounds per type
def ldl_hints(Sm):
    for d in range(1, 50):
        A = [[Fr(d*Sm[a][b]) - (1 if a == b else 0) for b in range(3)] for a in range(3)]
        L = [[Fr(0)]*3 for _ in range(3)]; D = [Fr(0)]*3
        ok = True
        for jj in range(3):
            D[jj] = A[jj][jj] - sum(L[jj][k]**2*D[k] for k in range(jj))
            if D[jj] <= 0: ok = False; break
            L[jj][jj] = 1
            for ii in range(jj+1, 3):
                L[ii][jj] = (A[ii][jj] - sum(L[ii][k]*L[jj][k]*D[k] for k in range(jj)))/D[jj]
        if ok:
            hints = []
            for jj in range(3):
                coeffs = [L[ii][jj] for ii in range(3)]
                den = 1
                for x in coeffs: den = den*x.denominator//math.gcd(den, x.denominator)
                hints.append([int(x*den) for x in coeffs])
            return d, hints
    raise ValueError
tinfo = []
for t, Sm in enumerate(types):
    d, hints = ldl_hints(Sm)
    mod4 = None
    tinfo.append(dict(S=Sm, d=d, hints=hints))
json.dump(dict(p=p, glue=out, types=tinfo), open(f'{OUT}/glue{p}.json', 'w'))
print("ok", file=sys.stderr)
