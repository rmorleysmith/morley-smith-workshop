"""Experiment E1: does the vanishing of the genus-2 orbital Böcherer sums at 389a1 have a lattice
explanation like the Klein isometry at 37a1?

Run (from anywhere):
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
      timeout 3600 ~/Math/.venv/bin/python -I e1_main.py [DMAX389] [DCAL]

Every asserted number is exact (integers, Fractions, PARI integers / polmods); nothing here is
floating point (numerical L-values are in explore_lvalues.py, exploration only).  The last line
printed is "ALL E1 CHECKS PASSED" when every assertion holds.
"""
import os
import sys
import time
from fractions import Fraction as Fr
from math import gcd, isqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import corpus
import orbital
import qalg
from orbital import Rep2, discriminants, reduced_even_forms, aut_sl2, wedge2, PF
from qalg import pari, pmat

DMAX389 = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
DCAL = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
T0 = time.time()
NCHECK = 0


def check(cond, msg):
    global NCHECK
    assert cond, "FAILED: " + msg
    NCHECK += 1


def say(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)


# ============================================================================ helpers

def is_fundamental(D):
    if D % 4 == 1:
        return all(D % (q*q) for q in range(2, isqrt(-D) + 1))
    if D % 4 == 0:
        m = D // 4
        return m % 4 in (2, 3) and all(m % (q*q) for q in range(2, isqrt(-m) + 1))
    return False


def sigma1(n):
    return sum(k for k in range(1, n + 1) if n % k == 0)


def kron(D, p):
    return int(pari.kronecker(D, p))


def verify_isometry(U, A_list, B_list):
    """True if U^T B U = A for every pair (A, B) (PARI qfisom convention), exact."""
    Ut = pari.mattranspose(U)
    return all(Ut * B * U == A for A, B in zip(A_list, B_list))


def qfisom_checked(A_list, B_list):
    """An explicit isometry U with U^T B_k U = A_k for all k, or None; the result is verified."""
    U = pari.qfisom(pari(A_list), pari(B_list))
    if U == 0:
        return None
    if verify_isometry(U, A_list, B_list):
        return U
    U2 = pari.matinverseimage(U, pari.matid(int(pari.matsize(U)[0])))  # other convention
    assert verify_isometry(U2, A_list, B_list), "qfisom output does not verify"
    return U2


def theta_W(W, nmax):
    """Representation numbers of the 6-dim form p^T W p up to nmax (an isometry invariant of W)."""
    r = [0]*(nmax + 1)
    for _, q in qalg.short_vectors(W, nmax):
        r[q] += 1
    return tuple(r)


class Level:
    """Quaternionic data at a prime p plus genus-2 orbital sums of all I_i^{-1} I_j."""

    def __init__(self, p, Dmax):
        self.p, self.Dmax = p, Dmax
        Q = self.Q = qalg.Level(p)
        self.h, self.w, self.units, self.wp = Q.h, Q.w, Q.units, Q.wperm
        self.rep = {}
        for i in range(self.h):
            for j in range(i, self.h):
                self.rep[(i, j)] = Rep2(Q.gram(i, j), Dmax)
        # S_ij = S_ji: I_j^-1 I_i is isometric to I_i^-1 I_j (conjugation), checked here
        for i in range(self.h):
            for j in range(i + 1, self.h):
                assert qfisom_checked([pmat(Q.gram(i, j))], [pmat(Q.gram(j, i))]) is not None
        self.B = {}
        self.Ds = discriminants(Dmax)
        gl = Q.gross_lattices()
        self.grossG = [g for _, g in gl]
        self.R, self.Rp = [], []
        for G in self.grossG:
            r = [0]*(Dmax + 1)
            rp = [0]*(Dmax + 1)
            r[0] = 1
            for x, q in qalg.short_vectors(G, 2*Dmax):
                r[q//2] += 1
                g = 0
                for c in x:
                    g = gcd(g, abs(c))
                if g == 1:
                    rp[q//2] += 1
            self.R.append(r)
            self.Rp.append(rp)

    def brandt(self, m):
        if m not in self.B:
            self.B[m] = self.Q.brandt(m)
        return self.B[m]

    def S(self, i, j, D):
        return self.rep[(min(i, j), max(i, j))].S[D]

    def r(self, i, j, T):
        return self.rep[(min(i, j), max(i, j))].r[T]

    def Smat(self, D):
        return [[self.S(i, j, D) for j in range(self.h)] for i in range(self.h)]

    def newform_spaces(self):
        """Irreducible factors P != x - 3 of charpoly B(2) with the rational kernel of P(B(2)),
        the sign of the w-action on it, and a PARI eigenvector over Q[x]/P."""
        B2 = pmat(self.brandt(2))
        fa = pari.factor(pari.charpoly(B2))
        out = []
        for k in range(int(pari.matsize(fa)[0])):
            P, e = fa[k, 0], int(fa[k, 1])
            assert e == 1
            if P == pari('x - 3'):
                continue
            K = pari.matker(pari.subst(P, 'x', B2))
            d = int(pari.matsize(K)[1])
            assert d == int(pari.poldegree(P))
            basis = [[Fr(int(pari.numerator(K[i, c])), int(pari.denominator(K[i, c])))
                      for i in range(self.h)] for c in range(d)]
            sgn = None
            for s in (1, -1):
                if all(v[self.wp[i]] == s*v[i] for v in basis for i in range(self.h)):
                    sgn = s
            assert sgn is not None
            if d == 1:
                ev = pari.matker(B2 - pari.polcoef(-P, 0)*pari.matid(self.h))
            else:
                ev = pari.matker(B2 - pari.Mod(pari('x'), P)*pari.matid(self.h))
            assert int(pari.matsize(ev)[1]) == 1
            phi = [ev[i, 0] for i in range(self.h)]
            out.append(dict(P=P, dim=d, basis=basis, sign_w=sgn, phi=phi))
        return out


def row_sums_zero(L, v):
    """sum_j v_j / w_j * S_{ij}(D) = 0 for every row i and every D (v rational)."""
    a = [Fr(v[j]) / L.w[j] for j in range(L.h)]
    for D in L.Ds:
        for i in range(L.h):
            if sum(a[j]*L.S(i, j, D) for j in range(L.h) if a[j]) != 0:
                return False
    return True


def bilinear_K(L, phi, D):
    """sum_{i,j} (phi_i/w_i)(phi_j/w_j) S_ij(D) for phi over a number field (PARI polmods)."""
    a = pari.matrix(L.h, 1, [phi[i] / int(L.units[i]) * 2 for i in range(L.h)])
    return (pari.mattranspose(a) * pmat(L.Smat(D)) * a)[0, 0]


def gross_coeff_K(L, phi, n):
    """Coefficient of q^n in Gross's ternary form sum_i (phi_i/w_i) theta_{S_i}."""
    return sum(phi[i] / int(L.units[i]) * 2 * L.R[i][n] for i in range(L.h) if L.R[i][n])


def is_zero(x):
    x = pari(x)
    return pari.lift(x) == 0 if pari.type(x) == 't_POLMOD' else x == 0


def ternary_formula(L, i, j, D):
    """eps(D) sum_{g^2 | D} sigma(g) Q_ij(|D|/g^2), Q = #pairs with coprime contents."""
    n = -D
    def sq(m):
        return [k for k in range(1, isqrt(m) + 1) if m % (k*k) == 0]
    tot = 0
    for g in sq(n):
        m = n // (g*g)
        q = 0
        for k1 in sq(m):
            a = L.Rp[i][m // (k1*k1)]
            if not a:
                continue
            for k2 in sq(m):
                if gcd(k1, k2) == 1:
                    q += a * L.Rp[j][m // (k2*k2)]
        tot += sigma1(g) * q
    eps = Fr(1) if D % L.p == 0 else Fr(1, 2)
    return eps * tot


def glue_map(L, i, j):
    """The linear map Lambda^2(I_i^{-1} I_j) -> S_i (+) S_j,
         x ^ y |-> ((x y* - y x*)/n, (x* y - y* x)/n),  n = nrd(I_i^{-1} I_j),
    on the Plücker basis e_01, ..., e_23 of the reduced (HNF) basis of I_i^{-1} I_j.
    Returns (images, S_i basis, S_j basis, Gram of 2 nrd / n on the lattice basis)."""
    B = L.Q.B
    Lt = L.Q.lattice(i, j)
    nL = qalg.lat_nrd(B, Lt)
    imgs = []
    for k, l in zip(orbital.PI, orbital.PJ):
        x, y = Lt[k], Lt[l]
        u = tuple((s - t) / nL for s, t in zip(B.mul(x, qalg.conj(y)), B.mul(y, qalg.conj(x))))
        v = tuple((s - t) / nL for s, t in zip(B.mul(qalg.conj(x), y), B.mul(qalg.conj(y), x)))
        imgs.append((u, v))
    Si = qalg.gross_lattice(B, L.Q.right_orders[i])[0]
    Sj = qalg.gross_lattice(B, L.Q.right_orders[j])[0]
    return imgs, Si, Sj, qalg.int_gram(B, Lt, 1 / nL)


def glue_check(L, i, j):
    """Exact: image in S_i (+) S_j of index 2p with cyclic quotient, W = (N + N')/2 and
    N - N' = 4p pf as quadratic forms (checked on the polar forms of the Plücker basis)."""
    B, p = L.Q.B, L.p
    imgs, Si, Sj, G = glue_map(L, i, j)
    assert qalg.left_order(B, L.Q.lattice(i, j)) == L.Q.right_orders[i]
    assert qalg.right_order(B, L.Q.lattice(i, j)) == L.Q.right_orders[j]

    def coords(S, u):
        assert u[0] == 0
        M = pari.matrix(3, 3, [S[m][c] for c in range(1, 4) for m in range(3)])
        sol = pari.matsolve(M, pari.matrix(3, 1, [u[c] for c in range(1, 4)]))
        return [sol[r, 0] for r in range(3)]
    C = [coords(Si, u) + coords(Sj, v) for u, v in imgs]
    if not all(pari.denominator(x) == 1 for row in C for x in row):
        return False
    Cm = pari.matrix(6, 6, [x for row in C for x in row])
    snf = [int(x) for x in pari.matsnf(Cm)]
    if sorted(snf) != [1, 1, 1, 1, 1, 2*p]:
        return False
    W = wedge2(G)
    bN = lambda x, y: B.tr_pair(x, y) / 2            # polar form of nrd
    for k in range(6):
        for l in range(6):
            Nk = bN(imgs[k][0], imgs[l][0])
            Nk2 = bN(imgs[k][1], imgs[l][1])
            if W[k][l] != (Nk + Nk2) / 2 or 4*p*Fr(PF[k][l], 2) != Nk - Nk2:
                return False
    return True


def half_selection_check(L, i, j, nmax):
    """For n <= nmax: if p does not divide n, then for every u in S_i, u' in S_j with
    nrd u = nrd u' = n exactly one of (u, u'), (u, -u') is in the image of Lambda^2; if p | n,
    both are."""
    B, p = L.Q.B, L.p
    imgs, Si, Sj, _ = glue_map(L, i, j)
    Cm = pari.matrix(6, 6, [0]*36)
    for k, (u, v) in enumerate(imgs):
        for c in range(3):
            Cm[c, k] = u[c+1]
            Cm[c+3, k] = v[c+1]
    Cinv = pari.matsolve(Cm, pari.matid(6))

    def in_image(u, v):
        col = pari.matrix(6, 1, [u[1], u[2], u[3], v[1], v[2], v[3]])
        sol = Cinv * col
        return all(pari.denominator(sol[r, 0]) == 1 for r in range(6))

    def vecs(S, G):
        out = {}
        for x, q in qalg.short_vectors(G, 2*nmax):
            u = tuple(sum(x[m]*S[m][c] for m in range(3)) for c in range(4))
            out.setdefault(q // 2, []).append(u)
        return out
    Vi = vecs(Si, qalg.int_gram(B, Si))
    Vj = vecs(Sj, qalg.int_gram(B, Sj))
    tested, tested_p = 0, 0
    for n in set(Vi) & set(Vj):
        for u in Vi[n]:
            for v in Vj[n]:
                a = in_image(u, v)
                b = in_image(u, tuple(-c for c in v))
                if n % p:
                    if a == b:
                        return False, (tested, tested_p)
                    tested += 1
                else:
                    if not (a and b):
                        return False, (tested, tested_p)
                    tested_p += 1
    return True, (tested, tested_p)


def type_partition(L, pairs, signed=True):
    """Partition the lattices I_i^{-1} I_j, (i, j) in pairs, by isometry of (wedge2 G, pf).
    Non-isometry is certified by distinct orbital-count functions; isometry by a verified matrix."""
    W = {k: pmat(wedge2(L.Q.gram(*k))) for k in pairs}
    P, mP = pmat(PF), -pmat(PF)
    sig = {k: tuple(L.S(k[0], k[1], D) for D in L.Ds) for k in pairs}
    groups = {}
    for k in pairs:
        groups.setdefault(sig[k], []).append(k)
    types = []
    for ks in groups.values():
        reps = []
        for k in ks:
            for t in reps:
                U = qfisom_checked([W[t[0]], P], [W[k], P])
                if U is None and signed:
                    U = qfisom_checked([W[t[0]], P], [W[k], mP])
                if U is not None:
                    t.append(k)
                    break
            else:
                reps.append([k])
        if len(reps) > 1:
            # certify the non-isometries by cone counts (sigma(gcd)-weighted) at a larger bound
            big = 4 * L.Dmax
            inv = [tuple(sorted(orbital.plucker_orbit_counts(L.Q.gram(*t[0]), big).items()))
                   for t in reps]
            assert len(set(inv)) == len(reps), "a non-isometry relied on qfisom alone"
        types.extend(reps)
    return types


# ============================================================================ Step 1: level 37

def step1_level37():
    say("STEP 1a: level 37, corpus lattices gramA..gramD (S52/Theta37.lean)")
    th = corpus.theta37()
    R = {k: Rep2(G, DCAL) for k, G in th.items()}
    # reducedEvenForms and autSL2Card at -15, -23 (OrbitalBocherer37.lean)
    check(reduced_even_forms(-15) == [(1, 1, 4), (2, 1, 2)], "reducedEvenForms(-15)")
    check(reduced_even_forms(-23) == [(1, 1, 6), (2, -1, 3), (2, 1, 3)], "reducedEvenForms(-23)")
    check([aut_sl2(T) for T in reduced_even_forms(-15) + reduced_even_forms(-23)] == [2]*5,
          "autSL2Card at -15, -23")
    check(reduced_even_forms(-3) == [(1, 1, 1)] and aut_sl2((1, 1, 1)) == 6, "autSL2Card -3")
    check(reduced_even_forms(-4) == [(1, 0, 1)] and aut_sl2((1, 0, 1)) == 4, "autSL2Card -4")
    heeg = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
    check(all(len(reduced_even_forms(D)) == 1 for D in heeg), "class number one")

    def y37a(T):
        return Fr(R['gramC'].r[T] - R['gramD'].r[T], 2)

    def y37b(T):
        return Fr(R['gramA'].r[T] + R['gramB'].r[T] - R['gramC'].r[T] - R['gramD'].r[T], 2)
    # orbitalBochererSum37a_eq_zero for |D| <= DCAL
    check(all(sum(y37a(T) / aut_sl2(T) for T in reduced_even_forms(D)) == 0
              for D in discriminants(DCAL)), "37a orbital vanishing")
    check(all(R['gramC'].S[D] == R['gramD'].S[D] for D in discriminants(DCAL)),
          "orbitalRepSum_gramC_eq_gramD")
    # dichotomy witnesses
    T1, T2 = (1, 1, 4), (2, 1, 2)
    check(y37a(T1)/2 - y37a(T2)/2 == 2, "genus-character sum at -15 equals 2")
    U1, U2, U3 = (1, 1, 6), (2, 1, 3), (2, -1, 3)
    check(y37a(U2) == y37a(U3) and y37a(U1)/2 - y37a(U2)/2 == Fr(3, 2),
          "cubic-character sum at -23 equals 3/2")
    say("   A_37a at -15:", [str(y37a(T)) for T in (T1, T2)], " at -23:",
        [str(y37a(T)) for T in (U1, U2, U3)])
    # 37b: Gross's coefficients via the ternary lattices of R1 (= gramA) and R2 (= gramC)
    L37 = Level(37, DCAL)
    Gc = corpus.level_family(37)
    for nm, (i, j) in [('gramA', (0, 0)), ('gramB', (0, 1)), ('gramC', (1, 1)), ('gramD', (1, 2))]:
        check(qfisom_checked([pmat(th[nm])], [pmat(L37.Q.gram(i, j))]) is not None,
              f"{nm} isometric to my I_{i}^-1 I_{j}")
        check(qfisom_checked([pmat(Gc[i][j])], [pmat(L37.Q.gram(i, j))]) is not None,
              f"corpus Level37 g_{i}_{j} isometric to mine")
    embA = lambda D: L37.R[0][-D]
    embC = lambda D: L37.R[1][-D]
    # yoshidaCoeff37b(principalMatRed D) = grossM D, yoshidaCoeff37a(principal) = embC D
    for D in discriminants(DCAL):
        b = D % 2
        T = (1, b, (b*b - D)//4)
        if T in R['gramA'].r:
            check(y37b(T) == embA(D) - embC(D), f"yoshidaCoeff37b principal = grossM at {D}")
            check(y37a(T) == embC(D), f"yoshidaCoeff37a principal = embC at {D}")
    gM = {D: embA(D) - embC(D) for D in heeg}
    check(all(embC(D) == 0 for D in heeg), "embC = 0 at the nine Heegner D")
    check([gM[D] for D in (-8, -19, -43, -163)] == [2, 2, 2, 2] and gM[-67] == 0,
          "grossM = 2 at inert Heegner D, 0 at -67")
    check(embA(-163) == 2, "embA(-163) = 2")
    check(all(kron(D, 37) == -1 for D in (-8, -19, -43, -163)) and
          all(kron(D, 37) == 1 for D in (-3, -4, -7, -11, -67)), "inert/split partition at 37")
    b37 = {D: sum(y37b(T) / aut_sl2(T) for T in reduced_even_forms(D)) for D in discriminants(DCAL)}
    nz = [D for D in b37 if b37[D] != 0]
    check(len(nz) > 0 and b37[-8] == 1 and b37[-163] == 1, "37b orbital sums are not all zero")
    say(f"   corpus 37b orbital sums nonzero at {len(nz)} of {len(b37)} D; first:",
        {D: str(b37[D]) for D in nz[:8]})
    say("   grossM at -8,-19,-43,-163,-67:", [gM[D] for D in (-8, -19, -43, -163, -67)])
    # the corpus combinations in terms of rows of I_i^-1 I_j and the eigenvectors
    e37a, e37b = (0, 1, -1), (2, -1, -1)
    B2 = L37.brandt(2)
    check(B2 == [[1, 1, 1], [1, 0, 2], [1, 2, 0]], "B(2) at 37 equals the corpus's")
    for e, lam in [(e37a, -2), (e37b, 0)]:
        check([sum(B2[i][j]*e[j] for j in range(3)) for i in range(3)] == [lam*x for x in e],
              f"Brandt eigenvector {e}")
    for T in R['gramA'].r:
        check(y37a(T) == Fr(sum(e37a[j]*L37.r(1, j, T) for j in range(3)), 2), "37a = row 1")
        rowsum = lambda i: sum(e37b[j]*L37.r(i, j, T) for j in range(3))
        check(y37b(T) == Fr(1, 2)*(Fr(1, 2)*rowsum(0) + rowsum(1)), "37b = rows 0, 1")
    # Pluecker / sigma(gcd) form of the orbital count (corpus theorem), as a numerical check
    for nm, G in th.items():
        pc = orbital.plucker_orbit_counts(G, 400)
        check(all(pc[D] == R[nm].S[D] for D in pc), f"Pluecker count {nm}")
    say("   Pluecker sigma(gcd) counts = orbital sums for |D| <= 400; total orbits",
        sum(orbital.plucker_orbit_counts(th['gramC'], 400).values()))
    # kleinIso37 (signed permutation) preserves pf and carries wedge2 gramD to wedge2 gramC
    K = pari.matrix(6, 6, [0]*36)
    for row, (col, s) in enumerate([(0, 1), (2, 1), (4, -1), (1, 1), (3, -1), (5, 1)]):
        K[row, col] = s
    WC, WD = pmat(wedge2(th['gramC'])), pmat(wedge2(th['gramD']))
    check(verify_isometry(K, [WC, pmat(PF)], [WD, pmat(PF)]), "kleinIso37 is a (W, pf) isometry")
    say("   kleinIso37: K^T wedge2(gramD) K = wedge2(gramC), K^T PF K = PF  (verified)")
    return L37


def step1_level(p, avec_index):
    """Calibration at p in {37, 43, 53, 61}: my classes vs the corpus's DualFamily."""
    L = Level(p, DCAL)
    Gc = corpus.level_family(p)
    h = L.h
    check(len(Gc) == h, f"h at {p}")
    for i in range(h):
        for j in range(h):
            check(qfisom_checked([pmat(Gc[i][j])], [pmat(L.Q.gram(i, j))]) is not None,
                  f"corpus g_{i}_{j} at {p} isometric to mine")
            S_c = Rep2(Gc[i][j], 300).S
            check(all(S_c[D] == L.S(i, j, D) for D in S_c), "orbital sums of corpus matrix")
    e = [0]*h
    e[avec_index[0]], e[avec_index[1]] = 1, -1
    check(row_sums_zero(L, e), f"orbital sums of the 'a' form vanish at {p}")
    check(all(L.w[j] == 1 for j in avec_index), "the corpus vector lives on w = 1 classes")
    spaces = L.newform_spaces()
    info = []
    for sp in spaces:
        gross_nz = any(not is_zero(gross_coeff_K(L, sp['phi'], n)) for n in range(1, L.Dmax + 1))
        boch_nz = [D for D in L.Ds if not is_zero(bilinear_K(L, sp['phi'], D))]
        if sp['sign_w'] == -1:
            check(not gross_nz and not boch_nz and all(row_sums_zero(L, v) for v in sp['basis']),
                  f"sign -1 space at {p} has vanishing sums")
        info.append((str(sp['P']), sp['dim'], 'a_p=' + str(sp['sign_w']),
                     'Gross!=0' if gross_nz else 'Gross=0', f'#D Boch!=0: {len(boch_nz)}'))
    say(f"   p={p}: h={h}, w_i={[str(x) for x in L.w]}, w={L.wp}, B(2)={L.brandt(2)}")
    for x in info:
        say("     newform space", *x)
    # ternary identity at this level
    bad = [(D, i, j) for D in L.Ds for i in range(h) for j in range(i, h)
           if ternary_formula(L, i, j, D) != L.S(i, j, D)]
    check(not bad, f"ternary identity at {p}")
    # lattice test on every row: types are w-orbits, e sums to zero on each type
    allpairs = [(i, j) for i in range(h) for j in range(h)]
    types = type_partition(L, allpairs)
    for i0 in range(h):
        parts = [[k[1] for k in t if k[0] == i0] for t in types]
        parts = [x for x in parts if x]
        check(all(sum(Fr(e[j]) for j in part) == 0 for part in parts), f"type sums zero at {p}")
    say(f"   p={p}: corpus 'a' vector {e} sums to zero on every (wedge2, pf) type (lattice explanation)")
    return L


# ============================================================================ Steps 2-5: level 389

def main():
    say(f"E1 run: DMAX389 = {DMAX389}, DCAL = {DCAL}")
    step1_level37()
    say("STEP 1b: levels 37, 43, 53, 61 against PrimeLevelDuality/Level*.lean")
    step1_level(37, (1, 2))
    step1_level(43, (2, 3))
    step1_level(53, (1, 2))
    step1_level(61, (1, 2))

    say("STEP 2: level 389")
    p = 389
    L = Level(p, DMAX389)
    h = L.h
    check(h == 33, "33 left ideal classes")
    check(L.Q.mass == Fr(p - 1, 12), "Eichler mass sum 1/w_i = (p-1)/12")
    check(sorted(L.w) == [1]*32 + [3], "w_i = 1 (32 classes), 3 (1 class)")
    fixed = [j for j in range(h) if L.wp[j] == j]
    check(len(fixed) == 11 and all(L.wp[L.wp[j]] == j for j in range(h)), "w: 11 fixed, 11 pairs")
    say(f"   h = {h}, mass = {L.Q.mass}, w_i = 3 at class {L.w.index(3)}, w = {L.wp}")
    # Gross lattices: R_i depends only on the w-orbit; 22 types
    check(all(L.R[i] == L.R[L.wp[i]] for i in range(h)), "S_i depends only on the w-orbit")
    nty = len({tuple(L.R[i]) for i in range(h)})
    check(nty == 22, "22 distinct ternary theta series (= type number)")
    B2 = pmat(L.brandt(2))
    cp = pari.factor(pari.charpoly(B2))
    say("   charpoly B(2) =", " * ".join(f"({cp[k, 0]})" for k in range(int(pari.matsize(cp)[0]))))
    E = pari.ellinit([0, 1, 1, -2, 0])
    check(int(pari.ellglobalred(E)[0]) == 389 and int(pari.ellrootno(E)) == 1, "389a1 data")
    ap = {l: int(pari.ellap(E, l)) for l in (2, 3, 5, 7, 11, 13)}
    K = pari.matker(B2 - ap[2]*pari.matid(h))
    check(int(pari.matsize(K)[1]) == 1, "ker(B(2) - a_2(389a1)) is one-dimensional")
    phi = [Fr(int(pari.numerator(K[i, 0])), int(pari.denominator(K[i, 0]))) for i in range(h)]
    den = 1
    for x in phi:
        den = den * x.denominator // gcd(den, x.denominator)
    phi = [int(x*den) for x in phi]
    g = 0
    for x in phi:
        g = gcd(g, abs(x))
    phi = [x // g for x in phi]
    if next(x for x in phi if x) < 0:
        phi = [-x for x in phi]
    say("   389a1 eigenvector phi =", phi)
    for l in (3, 5, 7, 11, 13):
        Bl = L.brandt(l)
        check([sum(Bl[i][j]*phi[j] for j in range(h)) for i in range(h)] == [ap[l]*x for x in phi],
              f"B({l}) phi = a_{l}(389a1) phi")
    say("   B(l) phi = a_l phi for l = 2,3,5,7,11,13 with a_l from ellap:", ap)
    check(all(phi[L.wp[j]] == phi[j] for j in range(h)), "phi o w = phi (sign +1)")
    check(phi[L.w.index(3)] == 0, "phi vanishes on the w = 3 class")
    check(sum(Fr(phi[i]) / L.w[i] for i in range(h)) == 0, "phi is cuspidal")
    # theta identity: sum_j phi_j theta(I_i^-1 I_j)/(2 w_j) = phi_i f_389a
    an = [int(x) for x in pari.ellan(E, 150)]
    i0 = next(i for i in range(h) if phi[i])
    th = [L.Q.theta_counts(i0, j, 150) for j in range(h)]
    check(all(sum(Fr(phi[j]*th[j][n], 2) / L.w[j] for j in range(h)) == phi[i0]*an[n-1]
              for n in range(1, 151)), "theta identity for 389a1 (n <= 150)")
    say(f"   sum_j phi_j theta(I_{i0}^-1 I_j)/(2 w_j) = phi_{i0} f_389a1 up to q^150")
    # the other newform orbits, signs, and L(f, 1) from modular symbols
    spaces = L.newform_spaces()
    pari('M389 = msinit(389, 2, 1); S389 = mssplit(M389, msnew(M389));')
    ms = []
    for k in range(5):
        cpk = pari(f'charpoly(mshecke(M389, 2, S389[{k+1}]))')
        ap389 = pari(f'charpoly(mshecke(M389, 389, S389[{k+1}]))')
        wind = pari(f'vector(matsize(S389[{k+1}][1])[2], c, mseval(M389, S389[{k+1}][1][,c], [0, oo]))')
        ms.append((cpk, ap389, any(x != 0 for x in wind)))
    rows = []
    for sp in spaces:
        match = [m for m in ms if pari.subst(m[0], 'x', 'x') == sp['P']]
        check(len(match) == 1, "Brandt factor matches a modular-symbol factor")
        cpk, ap389, wind_nz = match[0]
        check(ap389 == (pari('x') - sp['sign_w'])**sp['dim'], "T_389 = w-sign")
        if sp['sign_w'] == -1:
            check(not wind_nz, "sign -1 => winding element vanishes")
        sp['L1_nonzero'] = wind_nz
        rows.append(sp)
    dims = sorted((sp['dim'], sp['sign_w'], sp['L1_nonzero']) for sp in rows)
    check(dims == [(1, 1, False), (2, -1, False), (3, -1, False), (6, -1, False), (20, 1, True)],
          "newform orbits at 389: dims 1,2,3,6,20 with signs and L(f,1) != 0 only for dim 20")
    for sp in rows:
        say(f"   orbit dim {sp['dim']:2d}: a_389 = {sp['sign_w']:+d}, L(f,1) "
            + ("!= 0" if sp['L1_nonzero'] else "= 0") + "  (modular symbols, exact)", f"P = {sp['P']}")
    say("STEP 3: Böcherer sums at 389 for |D| <=", DMAX389)
    check(row_sums_zero(L, phi), "389a1: every row sum vanishes")
    a = [Fr(phi[i]) / L.w[i] for i in range(h)]
    check(all(sum(a[i]*a[j]*L.S(i, j, D) for i in range(h) for j in range(h) if a[i] and a[j]) == 0
              for D in L.Ds), "389a1: bilinear (f x f) sum vanishes")
    nzD = [D for D in L.Ds if any(L.S(i, j, D) for i in range(h) for j in range(i, h))]
    say(f"   389a1 orbital sums vanish for all 33 rows and all {len(L.Ds)} D "
        f"({len(nzD)} of these D have nonzero orbital counts)")
    sp20 = next(sp for sp in rows if sp['dim'] == 20)
    for sp in rows:
        if sp['sign_w'] == -1:
            check(all(row_sums_zero(L, v) for v in sp['basis']), "sign -1 orbit sums vanish")
    b20 = {D: bilinear_K(L, sp20['phi'], D) for D in L.Ds}
    nz20 = [D for D in L.Ds if not is_zero(b20[D])]
    check(len(nz20) > 0, "dim-20 control: bilinear Böcherer sum is nonzero for some D")
    rows20 = [D for D in L.Ds if any(
        not is_zero(sum(sp20['phi'][j] / int(L.units[j]) * 2 * L.S(i, j, D) for j in range(h)))
        for i in range(h))]
    say(f"   dim-20 control (L(f,1) != 0): bilinear sum nonzero at {len(nz20)} D, first {nz20[:10]};"
        f" some row sum nonzero at {len(rows20)} D")
    say("   sign -1 orbits (dims 2, 3, 6): all row sums vanish (whole rational subspaces)")
    # Gross's ternary weight-3/2 combination
    g389 = [sum(a[i]*L.R[i][n] for i in range(h)) for n in range(L.Dmax + 1)]
    check(all(x == 0 for x in g389), "Gross: sum_i (phi_i/w_i) theta_{S_i} = 0 for 389a1")
    gross20 = {n: gross_coeff_K(L, sp20['phi'], n) for n in range(1, L.Dmax + 1)}
    nzg = [n for n in gross20 if not is_zero(gross20[n])]
    check(len(nzg) > 0, "Gross form of the dim-20 orbit is nonzero")
    # weight-3/2 Hecke relations for the dim-20 Gross form (exact over Q(a_2))
    phiK = sp20['phi']
    k0 = next(k for k in range(h) if not is_zero(phiK[k]))
    for l in (3, 5, 7):
        Bl = pmat(L.brandt(l))
        col = pari.matrix(h, 1, phiK)
        al = (Bl * col)[k0, 0] / phiK[k0]
        check(all(is_zero((Bl*col)[i, 0] - al*phiK[i]) for i in range(h)), f"dim-20 B({l}) eigen")
        for n in range(1, L.Dmax // (l*l) + 1):
            lhs = gross20[l*l*n] + kron(-n, l)*gross20[n] + (l*gross20[n // (l*l)] if n % (l*l) == 0 else 0)
            check(is_zero(lhs - al*gross20[n]), f"T({l}^2) relation at n = {n}")
    for sp in rows:
        if sp['sign_w'] == -1:
            check(all(is_zero(gross_coeff_K(L, sp['phi'], n)) for n in range(1, L.Dmax + 1)),
                  "Gross form vanishes on sign -1 orbits")
    say(f"   Gross ternary form: 389a1 = 0 up to q^{L.Dmax}; dim-20 nonzero at {len(nzg)} n "
        f"(first {nzg[:8]}), T(l^2)-eigen for l = 3, 5, 7; sign -1 orbits = 0")
    # Böcherer = (1/2) Gross^2 at fundamental D prime to 389
    fund = [D for D in L.Ds if is_fundamental(D) and D % p]
    check(all(is_zero(b20[D] - gross20[-D]**2 / 2) for D in fund),
          "dim-20: bilinear Böcherer sum = (1/2) (Gross coefficient)^2 at fundamental D")

    say("STEP 4: the lattice test at 389")
    allpairs = [(i, j) for i in range(h) for j in range(h)]
    types = type_partition(L, allpairs)
    check(len(types) == 253, "253 (wedge2, +-pf) types among the 1089 lattices I_i^-1 I_j")
    orb = lambda i, j: {(x, y) for (x, y) in [(i, j), (L.wp[i], j), (i, L.wp[j]), (L.wp[i], L.wp[j])]} \
        | {(y, x) for (x, y) in [(i, j), (L.wp[i], j), (i, L.wp[j]), (L.wp[i], L.wp[j])]}
    check(all(set(t) == orb(*t[0]) for t in types), "types = orbits of <transpose, w x 1, 1 x w>")
    types_pf = type_partition(L, [(0, j) for j in range(h)], signed=False)
    check(len(types_pf) == 22, "row 0, pf preserved exactly: 22 types")
    tsum_bil = [sum(a[i]*a[j] for (i, j) in t) for t in types]
    nz_bil = sum(1 for s in tsum_bil if s)
    check(nz_bil > 0, "389a1 bilinear type sums are not all zero")
    row_report = []
    for i0 in range(h):
        parts = [[k[1] for k in t if k[0] == i0] for t in types]
        parts = [x for x in parts if x]
        check(sorted(map(sorted, parts)) == sorted(sorted({j, L.wp[j]}) for j in range(h)
                                                    if j <= L.wp[j]), "row types = w-orbits")
        sums = [sum(a[j] for j in part) for part in parts]
        row_report.append(sum(1 for s in sums if s))
        check(any(sums), f"row {i0}: some type sum of 389a1 is nonzero")
        if i0 == 0:
            say("   row 0 types and 389a1 sums:",
                [(part, str(s)) for part, s in zip(parts, sums)])
    check(set(row_report) == {14}, "every row: 14 of 22 types have nonzero 389a1 sum")
    # sign-changing isometries: phi_j / w_j is constant on every type of every row
    for i0 in range(h):
        for t in types:
            js = {k[1] for k in t if k[0] == i0}
            check(len({a[j] for j in js}) <= 1, "no isometry within a row changes phi")
    # weaker data: wedge2 alone (pf forgotten) and the quaternary forms themselves, row 0
    W0 = [pmat(wedge2(L.Q.gram(0, j))) for j in range(h)]
    thW = [theta_W(W0[j], 600) for j in range(h)]
    groupsW = {}
    for j in range(h):
        groupsW.setdefault(thW[j], []).append(j)
    check(sorted(map(sorted, groupsW.values())) == sorted(sorted({j, L.wp[j]}) for j in range(h)
                                                         if j <= L.wp[j]),
          "row 0: wedge2 theta series (to 600) separate the w-orbits")
    for part in groupsW.values():
        for j in part[1:]:
            check(qfisom_checked([W0[part[0]]], [W0[j]]) is not None, "W-isometry within w-orbit")
    G0 = [pmat(L.Q.gram(0, j)) for j in range(h)]
    for j in range(h):
        check(qfisom_checked([G0[j]], [G0[L.wp[j]]]) is not None, "row 0: I_j isometric to I_w(j)")
    say("   row 0: wedge2 alone and the quaternary forms give the same 22 classes (w-orbits)")
    # orbital-count functions themselves: distinct across types
    sigs = {tuple(L.S(0, j, D) for D in L.Ds) for j in range(h)}
    check(len(sigs) == 22, "row 0: 22 distinct orbital-count functions")
    say(f"   ANSWER: no. In every row the 389a1 vector has nonzero sum on 14 of 22 types; "
        f"bilinear: {nz_bil} of 253 types nonzero.")
    # positive control: sign -1 orbits have zero type sums
    for sp in rows:
        if sp['sign_w'] == -1:
            for v in sp['basis']:
                for i0 in (0, 7):
                    parts = [[k[1] for k in t if k[0] == i0] for t in types]
                    check(all(sum(Fr(v[j]) / L.w[j] for j in part) == 0 for part in parts if part),
                          "sign -1 vectors sum to zero on every type")
    say("   control: every vector of the sign -1 orbits (dims 2, 3, 6) sums to zero on every type")

    say("STEP 5: structure behind the 389 vanishing")
    bad = [(D, i, j) for D in L.Ds for i in range(h) for j in range(i, h)
           if ternary_formula(L, i, j, D) != L.S(i, j, D)]
    check(not bad, "ternary identity for every (i, j) and D")
    check(all(L.S(i, j, D) == Fr(L.R[i][-D]*L.R[j][-D], 2)
              for D in L.Ds if is_fundamental(D) and D % p for i in range(h) for j in range(h)),
          "S_ij(D) = R_i(|D|) R_j(|D|)/2 at fundamental D prime to 389")
    ram = [D for D in L.Ds if D % p == 0]
    say(f"   S_ij(D) = eps(D) sum_(g^2|D) sigma(g) Q_ij(|D|/g^2) for all {len(L.Ds)} D and all (i, j);"
        f" eps = 1/2, or 1 when 389 | D (D = {ram})")
    # hence the 389a1 vanishing follows from Gross's relation, also for primitive counts
    check(all(sum(a[i]*L.Rp[i][n] for i in range(h)) == 0 for n in range(L.Dmax + 1)),
          "389a1: sum_i (phi_i/w_i) Rp_i(n) = 0 (primitive ternary counts)")
    # the explicit gluing Lambda^2(I_i^-1 I_j) -> S_i (+) S_j, for every pair at 389
    check(all(glue_check(L, i, j) for i in range(h) for j in range(i, h)),
          "Lambda^2 embeds in S_i (+) S_j with index 2p, W = (N+N')/2, N-N' = 4p pf")
    tot = [0, 0]
    for (i, j) in [(0, 5), (3, 17), (8, 32), (32, 32), (7, 7), (13, 28)]:
        ok, (t1, t2) = half_selection_check(L, i, j, 1600)
        check(ok and t1 > 0, f"half selection at ({i}, {j})")
        tot[0] += t1
        tot[1] += t2
    check(tot[1] > 0, "the p | N case was tested")
    say("   explicit map x^y -> ((xy*-yx*)/n, (x*y-y*x)/n): Lambda^2(I_i^-1 I_j) = index-2p "
        "sublattice of S_i (+) S_j for all 561 pairs; W = (N+N')/2, N-N' = 4p pf;\n"
        "             exactly one of (u, +-u') lies in the image when p does not divide N "
        f"(6 pairs, N <= 1600: {tot[0]} pairs (u, u') with p not dividing N, {tot[1]} with p | N)")
    for (i, j) in [(0, 0), (3, 17), (8, 32)]:
        pc = orbital.plucker_orbit_counts(L.Q.gram(i, j), L.Dmax)
        check(all(pc[D] == L.S(i, j, D) for D in pc), "Pluecker count at 389")
    say("   corpus Plücker form S(D) = sum_(cone) sigma(gcd) checked at 389 for 3 lattices")
    # 389a1 genus-2 form is not zero: individual coefficients and a genus-character sum
    i8 = 8
    T39 = reduced_even_forms(-39)
    A = {T: sum(a[j]*L.r(i8, j, T) for j in range(h)) for T in T39}
    check(sum(A[T] / aut_sl2(T) for T in T39) == 0, "untwisted sum at -39 vanishes")
    genus = {T: kron(-3, T[0]) if T[0] % 3 else kron(13, T[0]) for T in T39}   # genus character
    tw = sum(genus[T]*A[T] / aut_sl2(T) for T in T39)
    check(any(A.values()) and tw != 0, "389a1 row-8 coefficients and genus-twisted sum at -39")
    say(f"   389a1 row {i8} at D = -39: A(T) = {{{', '.join(f'{T}: {A[T]}' for T in T39)}}}, "
        f"untwisted sum 0, genus-character (-3, 13) sum {tw}")
    print(f"{NCHECK} checks; {time.time() - T0:.0f} s")
    print("ALL E1 CHECKS PASSED")


if __name__ == "__main__":
    main()
