"""CM points on the supersingular configurations: the Galois orbit of Gross's point, and Kolyvagin's derived
amplitudes (docs/RANK-BEYOND-THREE.md, sections 3 and 5).

Setting: p prime (the level), R_1, ..., R_T the types of maximal orders of B_{p,oo} (gross_data.Level), F the Brandt
eigenfunction on types of the optimal curve of sign +1. D < 0 fundamental with chi_D(p) = -1, K = Q(sqrt D),
omega = (delta + sqrt D)/2, delta = D mod 2.

1. Base point. y in Gross's ternary lattice S_tau with nrd y = |D| (exact enumeration), x = (y + delta)/2 in R_tau:
   phi(omega) = x is an (optimal) embedding O_D -> R_tau.
2. The Galois orbit over K. For each class [a, b, c] of Pic(O_D), the ideal a Z + ((-b + sqrt D)/2) Z goes to the
   left R_tau-ideal I = R_tau a + R_tau ((-b - delta)/2 + x); its right order R_sigma contains phi(O_D), and its type
   is the configuration of the CM point x^sigma. Asserted (`check_orbit`): sum_sigma [type = tau] * 2 =
   m_tau r_tau(|D|) / w_tau (the h(D) points of one orientation and their mirror images give every optimal
   embedding orbit), hence 2 sum_sigma F(x^sigma) = t_D (the corpus amplitude).
3. Conductor m = c_1 ... c_k, c_i distinct primes inert in K. The CM points of conductor m over x^sigma are the left
   R_sigma-ideals J of norm m with R_sigma/J cyclic (one line mod each c_i); Gal(K_m/K_1) = (O_K/m)^x/(Z/m)^x acts by
   J -> J phi(beta) + m R_sigma (Shimura reciprocity on the level structure; the inverse action would only change
   signs below). For each c_i a generator beta_i of (O_K/c_i)^x/(Z/c_i)^x, = 1 mod the other c_j, gives
   g_i; Kolyvagin's derivative D_m = prod_i sum_{e=0}^{c_i} e g_i^e, and the derived amplitude
       lambda(m) = sum_{sigma in Pic(O_D)} sum_{e_1..e_k} e_1 ... e_k F(type of g_1^{e_1} ... g_k^{e_k} J_sigma)
   (Sweeting's lambda(m): the trace to K of D_m applied to the CM points of conductor m). For Kolyvagin primes of
   the prime ell (ell | c_i + 1 and ell | a_{c_i}), lambda(m) mod ell does not depend on the base ideals J_sigma,
   since every fibre sum is a multiple of some a_{c_i} (the Hecke relation, asserted in `fibre`).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

import numpy as np

import quat

pari = quat.pari

# The walk over the CM points of conductor m runs inside PARI (one call per fibre): creating and freeing many
# small cypari2 objects in that loop led to a double free in cypari2 2.2.9, so the loop holds no Python-side PARI
# objects. The GP code mirrors the Python description in the module docstring.
pari("""rk_mul(Cm, u, v) = sum(i = 1, 4, u[i] * (Cm[i] * v));""")
pari("""rk_gram(Cm, cM, G, J, m) = my(P = matrix(4, 16), k = 0, H, Gr);
  for (a = 1, 4, my(ca = cM * J[, a]); for (b = 1, 4, k++; P[, k] = rk_mul(Cm, ca, J[, b])));
  H = mathnf(P); if (matsize(H)[2] != 4, error("rk_gram: rank"));
  Gr = H~ * G * H; if (denominator(Gr / m^2) != 1, error("rk_gram: not divisible by m^2")); Gr / m^2;""")
pari("""rk_ident(Gr, invs, reps) = my(U = qflllgram(Gr), H = U~ * Gr * U, v = Vec(qfrep(H, #invs[1], 1)), c = List());
  for (t = 1, #invs, if (invs[t] == v, listput(c, t)));
  if (#c == 1, return(c[1]));
  for (i = 1, #c, if (qfisom(reps[c[i]], H), return(c[i])));
  error("rk_ident: no type");""")
pari("""rk_key(J) = vector(16, i, J[(i - 1) % 4 + 1, (i - 1) \\ 4 + 1]);""")
pari("""rk_walk(J, k, D) = my(cs = D[1], mats = D[2], m = D[3], out = List(), keys = List(), Jc = J, r);
  if (k > #cs, return([[D[7][rk_ident(rk_gram(D[4], D[5], D[6], J, m), D[8], D[9])]], [rk_key(J)]]));
  for (e = 0, cs[k], r = rk_walk(Jc, k + 1, D);
    for (i = 1, #r[1], listput(out, r[1][i]); listput(keys, r[2][i]));
    Jc = mathnfmodid(mats[k] * Jc, m));
  if (Jc != J, error("rk_walk: generator order is not c + 1"));
  [Vec(out), Vec(keys)];""")
pari("""rk_fibre(J0, D) = my(r = rk_walk(mathnfmodid(J0, D[3]), 1, D));
  if (#Set(r[2]) != #r[2], error("rk_fibre: orbit not free")); r[1];""")


def _pmat(M):
    M = np.array(M, dtype=object)
    R, C = M.shape
    return pari.matrix(R, C, [int(M[r, c]) for r in range(R) for c in range(C)])


class OrderZ:
    """An order with integral structure constants on its basis."""

    def __init__(self, A, basis):
        self.A, self.basis = A, basis
        M = pari.matrix(4, 4, [pari(str(basis[c][r])) for r in range(4) for c in range(4)])
        self.Minv = M ** -1
        self.C = np.zeros((4, 4, 4), dtype=object)
        for i in range(4):
            for j in range(4):
                v = self.coords(A.mul(basis[i], basis[j]))
                self.C[i, j, :] = v
        self.G = np.array([[int(A.bil(x, y)) for y in basis] for x in basis], dtype=object)
        self.conjM = np.array([self.coords(A.conj(b)) for b in basis], dtype=object).T  # column i = conj(e_i)

    def coords(self, x):
        v = self.Minv * pari.matrix(4, 1, [pari(str(t)) for t in x])
        out = [Fr(str(v[r, 0])) for r in range(4)]
        assert all(t.denominator == 1 for t in out), "not in the order"
        return [int(t) for t in out]

    def mul(self, u, v):
        """product of coordinate vectors."""
        u = np.array(u, dtype=object)
        v = np.array(v, dtype=object)
        return (np.multiply.outer(u, v)[:, :, None] * self.C).sum(axis=(0, 1))

    def right_mult_matrix(self, v):
        """matrix of y -> y v (columns = images of basis vectors)."""
        return np.array([self.mul(np.eye(4, dtype=int)[i].astype(object), v) for i in range(4)], dtype=object).T

    def nrd(self, u):
        u = np.array(u, dtype=object)
        return int(u @ self.G @ u) // 2


def hnf(cols):
    """A basis (4 x 4 integer numpy array, columns) of the full-rank lattice spanned by the given integer columns:
    Hermite normal form computed in Python integers (row echelon form of the generators, made unique by reducing
    above the pivots)."""
    rows = [[int(x) for x in col] for col in np.array(cols, dtype=object).T]
    piv = []
    for j in range(4):
        # bring the gcd of column j (over the rows not yet used) into one row by Euclid
        while True:
            nz = [r for r in rows[len(piv):] if r[j] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda r: abs(r[j]))
            a = nz[0]
            for r in nz[1:]:
                q = r[j] // a[j]
                for k in range(4):
                    r[k] -= q * a[k]
            rows = rows[:len(piv)] + [r for r in rows[len(piv):] if any(r)]
        nz = [r for r in rows[len(piv):] if r[j] != 0]
        assert len(nz) == 1, "lattice not of full rank"
        a = nz[0]
        if a[j] < 0:
            a = [-x for x in a]
        rest = [r for r in rows[len(piv):] if r is not nz[0] and any(r)]
        piv.append(a)
        rows = piv + rest
    for j in range(4):
        for i in range(j):
            q = piv[i][j] // piv[j][j]
            piv[i] = [x - q * y for x, y in zip(piv[i], piv[j])]
    return np.array(piv, dtype=object).T


def right_order_gram(Rz, J, m):
    """Gram matrix (trd(x y-bar)) of O_R(J) = J-bar J / m for a left ideal J of norm m (columns of J, R-coords)."""
    prods = []
    for a in range(4):
        ca = Rz.conjM @ J[:, a]
        for b in range(4):
            prods.append(Rz.mul(ca, J[:, b]))
    H = hnf(np.array(prods, dtype=object).T)
    G = H.T @ Rz.G @ H
    assert all(int(g) % (m * m) == 0 for g in G.flat)
    G = G // (m * m)
    return pari.matrix(4, 4, [int(G[r, c]) for r in range(4) for c in range(4)])


def ternary_rep(G3, n):
    """One y in Z^3 with y^T G3 y = 2 n (G3 positive definite, even), by exact enumeration; None if none."""
    G = [[Fr(int(G3[r, c])) for c in range(3)] for r in range(3)]
    Gi = pari.matrix(3, 3, [int(G3[r, c]) for r in range(3) for c in range(3)]) ** -1
    # y^T G y = 2n forces y_i^2 <= 2n (G^{-1})_{ii}
    b1 = isqrt(int(2 * n * Fr(str(Gi[1, 1])))) + 1
    b2 = isqrt(int(2 * n * Fr(str(Gi[2, 2])))) + 1
    for y2 in range(-b2, b2 + 1):
        for y1 in range(-b1, b1 + 1):
            # y^T G y = G00 y0^2 + 2 y0 (G01 y1 + G02 y2) + rest
            a = G[0][0]
            bb = 2 * (G[0][1] * y1 + G[0][2] * y2)
            cc = G[1][1] * y1 * y1 + 2 * G[1][2] * y1 * y2 + G[2][2] * y2 * y2 - 2 * n
            disc = bb * bb - 4 * a * cc
            if disc < 0:
                continue
            s = isqrt(int(disc))
            if s * s != disc:
                continue
            for sg in (1, -1):
                y0 = (-bb + sg * s) / (2 * a)
                if y0.denominator == 1:
                    return [int(y0), y1, y2]
    return None


class CMOrbit:
    def __init__(self, L, D, verbose=False):
        """L: gross_data.Level; D fundamental < -4 with chi_D(p) = -1."""
        assert int(pari.isfundamental(D)) and D < -4 and int(pari.kronecker(D, L.p)) == -1
        self.L, self.D = L, D
        A = L.A
        delta = D % 2
        n = (delta * delta - D) // 4
        self.delta, self.n = delta, n
        # 1. base point
        for tau in range(L.T):
            G3 = L.ternary[tau]
            y = ternary_rep(G3, -D)
            if y is not None:
                break
        assert y is not None
        self.tau0 = tau
        Sb = L.ternary_basis[tau]
        yq = tuple(sum(y[c] * Sb[c][r] for c in range(3)) for r in range(4))
        x = tuple((yq[r] + (delta if r == 0 else 0)) / 2 for r in range(4))
        assert A.trd(x) == delta and A.nrd(x) == n
        R = L.orders[tau][0]
        self.x = x
        Rz = OrderZ(A, R)
        Rz.coords(x)  # x in R
        # 2. the Galois orbit over K: Pic(O_D)
        cu = pari.quadclassunit(D)
        self.h = int(cu[0])
        self.cyc = [int(c) for c in cu[1]]
        # rebuild the generators from integers (no references into the PARI object cu are kept)
        gcoef = [[int(t) for t in pari.Vec(cu[2][i])][:3] for i in range(len(self.cyc))]
        del cu
        gens = [pari.Qfb(*abc) for abc in gcoef]
        elems = [((), pari.qfbred(pari.Qfb(1, delta, (delta - D) // 4)))]
        for gi, ci in zip(gens, self.cyc):
            new = []
            for e, f in elems:
                g = f
                for k in range(ci):
                    new.append((e + (k,), g))
                    g = pari.qfbred(pari.qfbcomp(g, gi))
            elems = new
        assert len(elems) == self.h
        self.points = []
        for e, f in elems:
            a, b = int(f[0]), int(f[1])
            g = tuple(Fr((-b - delta), 2) * (1 if r == 0 else 0) + x[r] for r in range(4))
            I = quat.span([A.mul(e_, (Fr(a), Fr(0), Fr(0), Fr(0))) for e_ in R] + [A.mul(e_, g) for e_ in R])
            assert quat.nrd_ideal(A, R, I) == a
            Rs = quat.right_order(A, R, I)
            t = L.type_of(Rs)
            self.points.append(dict(expo=e, form=(a, b), order=Rs, type=t))
        self.F = [L.F[pt["type"]] for pt in self.points]

    def check_orbit(self, counts):
        """counts = L.theta_counts output (covering |D|)."""
        L = self.L
        for tau in range(L.T):
            k = sum(1 for pt in self.points if pt["type"] == tau)
            r = counts[tau][-self.D]
            assert r % L.w[tau] == 0
            assert 2 * k == L.mult[tau] * r // L.w[tau], (self.D, tau, k, r)
        tD = L.amplitude_from_counts(counts, -self.D)
        assert 2 * sum(self.F) == tD, (self.D, sum(self.F), tD)
        return tD

    # ---- conductor m ----
    def generators(self, cs):
        """beta_i in O_K = Z[omega] (as (u, v): u + v omega) generating (O_K/c_i)^x/(Z/c_i)^x, = 1 mod c_j (j != i)."""
        D, delta = self.D, self.delta
        # omega^2 = delta omega + (D - delta^2)/4 ... omega satisfies w^2 - delta w - (D - delta)/4... use x directly
        out = []
        m = 1
        for c in cs:
            m *= c
        for i, c in enumerate(cs):
            assert int(pari.kronecker(D, c)) == -1
            # find u + v omega generating F_{c^2}^x / F_c^x (order c + 1)
            found = None
            for u in range(c):
                for v in range(1, c):
                    if self._is_gen(u, v, c):
                        found = (u, v)
                        break
                if found:
                    break
            # CRT: = found mod c, = (1, 0) mod others
            other = m // c
            uu = int(pari.chinese(pari.Mod(found[0], c), pari.Mod(1, other)).lift())
            vv = int(pari.chinese(pari.Mod(found[1], c), pari.Mod(0, other)).lift())
            out.append((uu, vv))
        return out

    def _is_gen(self, u, v, c):
        # arithmetic in F_c[w]/(w^2 - delta w - (D - delta^2)/4 ... ) : omega^2 = delta omega + (D - delta)/4
        d0 = (self.D - self.delta) // 4  # omega^2 = delta*omega + d0  (check: omega = (delta + sqrt D)/2)
        def mul(p, q):
            a, b = p
            cc, dd = q
            # (a + b w)(cc + dd w) = a cc + (a dd + b cc) w + b dd w^2
            return ((a * cc + b * dd * d0) % c, (a * dd + b * cc + b * dd * self.delta) % c)
        def pw(p, e):
            r = (1, 0)
            while e:
                if e & 1:
                    r = mul(r, p)
                p = mul(p, p)
                e >>= 1
            return r
        order = c + 1
        for q in [int(t) for t in pari.factor(order)[0]]:
            if pw((u % c, v % c), order // q)[1] == 0:
                return False
        return True

    def fibre(self, pt, cs, gens):
        """The F-values on the CM points of conductor m = prod cs over the point pt, as a numpy array indexed by
        (e_1, ..., e_k), e_i mod c_i + 1, from an arbitrary base ideal."""
        L, A = self.L, self.L.A
        m = 1
        for c in cs:
            m *= c
        Rz = pt.get("Rz")
        if Rz is None:
            Rz = OrderZ(A, pt["order"])
            pt["Rz"] = Rz
        xc = Rz.coords(self.x)
        one = Rz.coords((Fr(1), Fr(0), Fr(0), Fr(0)))
        # phi(beta) = u + v x
        mats = []
        for (u, v) in gens:
            bv = [u * one[r] + v * xc[r] for r in range(4)]
            mats.append(Rz.right_mult_matrix(bv))
        # base ideal: J0 = R z + m R with z = 0 mod c_i-line for each i: find z with m | nrd(z), z not in c_i R
        rng = np.random.default_rng(abs(self.D) * 7919 + m)
        parts = []
        for c in cs:
            while True:
                z = [int(t) for t in rng.integers(0, c, 4)]
                if any(z) and Rz.nrd(z) % c == 0:
                    parts.append(z)
                    break
        z = [int(pari.chinese([pari.Mod(parts[i][r], cs[i]) for i in range(len(cs))]).lift()) if len(cs) > 1
             else parts[0][r] for r in range(4)]
        # J0 = span{e_i z} + m R
        cols = [Rz.mul(np.eye(4, dtype=int)[i].astype(object), z) for i in range(4)] + \
               [m * np.eye(4, dtype=int)[:, i].astype(object) for i in range(4)]
        J0 = hnf(np.array(cols, dtype=object).T)
        det = abs(int(pari.matdet(pari.matrix(4, 4, [int(J0[r, c]) for r in range(4) for c in range(4)]))))
        assert det == m * m, (det, m)
        shape = tuple(c + 1 for c in cs)
        book = L.book
        if "gpdata" not in pt:
            Cm = [_pmat(self_C_slice) for self_C_slice in
                  [np.array([[Rz.C[i, j, r] for j in range(4)] for r in range(4)], dtype=object) for i in range(4)]]
            pt["gpdata"] = (Cm, _pmat(Rz.conjM), _pmat(Rz.G))
        Cm, cM, Gm = pt["gpdata"]
        Dgp = [list(cs), [_pmat(M) for M in mats], m, Cm, cM, Gm, list(L.F),
               [list(iv) for iv in book.inv], book.reps]
        out = pari("rk_fibre")(_pmat(J0), Dgp)
        vals = np.array([int(t) for t in out], dtype=np.int64).reshape(shape)
        return vals


def derived_amplitude(orbit, cs, ell, return_fibres=False):
    """lambda(m) mod ell for m = prod cs (Kolyvagin primes for ell), and the Hecke check on each fibre."""
    gens = orbit.generators(cs)
    total = 0
    fibres = []
    for pt, Fv in zip(orbit.points, orbit.F):
        vals = orbit.fibre(pt, cs, gens)
        # Hecke: summing over the last axis gives a_c * (values one level down); at the bottom, a_c * F(pt)
        prod_a = 1
        for c in cs:
            prod_a *= orbit.L.a(c)
        assert int(vals.sum()) == prod_a * Fv, (orbit.D, cs, vals.sum(), Fv)
        idx = [np.arange(c + 1, dtype=np.int64) for c in cs]
        lam = vals.astype(object)
        for ax, c in enumerate(cs):
            lam = np.tensordot(idx[ax].astype(object), lam, axes=([0], [0]))
        total += int(lam)
        fibres.append(vals)
    if return_fibres:
        return total % ell, total, fibres
    return total % ell, total


def genus_components(orbit):
    """For each factorisation D = D1 D2 into fundamental discriminants (D1 < 0 < D2 up to order, D1 a product of
    some of the prime discriminants of D), the genus amplitude theta(chi) = sum_sigma chi_{D1}(sigma) F(x^sigma),
    where chi_{D1}([a, b, c]) = (D1 / n) for any n prime to D1 represented by the form."""
    D = orbit.D
    pd = [int(q) for q in pari.factor(abs(D))[0]]
    prime_discs = []
    for q in pd:
        if q == 2:
            continue
        prime_discs.append(q if q % 4 == 1 else -q)
    rest = D
    for q in prime_discs:
        rest //= q
    if rest != 1:
        prime_discs.append(rest)  # -4, 8 or -8
    assert all(int(pari.isfundamental(x)) for x in prime_discs) and D == __import__("math").prod(prime_discs)
    out = []
    t = len(prime_discs)
    for mask in range(1, 2 ** t - 1):
        D1 = 1
        for i in range(t):
            if mask >> i & 1:
                D1 *= prime_discs[i]
        D2 = D // D1
        if D1 > 0:
            continue
        val = 0
        for pt, Fv in zip(orbit.points, orbit.F):
            a, b = pt["form"]
            c = (b * b - D) // (4 * a)
            n = next(v for v in (a, c, a + b + c, a - b + c, 4 * a + 2 * b + c, a + 2 * b + 4 * c)
                     if gcd(v, D1) == 1)
            val += int(pari.kronecker(D1, n)) * Fv
        out.append((D1, D2, val))
    return out


def augmentation_order(orbit, ell, kmax=6):
    """The largest k <= kmax with theta = sum_sigma F(x^sigma) sigma in I^k (x) Z_(ell), I the augmentation ideal of
    Z[Pic(O_D)]; only the ell-part of Pic(O_D) matters. Returns (k, |G_ell|)."""
    vs = [int(pari.valuation(n, ell)) for n in orbit.cyc]
    mods = [ell ** v for v in vs]
    idx = [i for i in range(len(mods)) if mods[i] > 1]
    if not idx:
        return None, 1
    import itertools
    elems = list(itertools.product(*[range(mods[i]) for i in idx]))
    pos = {e: k for k, e in enumerate(elems)}
    n = len(elems)
    theta = [0] * n
    for pt, Fv in zip(orbit.points, orbit.F):
        e = tuple(pt["expo"][i] % mods[i] for i in idx)
        theta[pos[e]] += Fv

    def shift(vec, g):  # multiply by group element g
        out = [0] * n
        for e, k in pos.items():
            e2 = tuple((a + b) % mods[i] for a, b, i in zip(e, g, idx))
            out[pos[e2]] += vec[k]
        return out

    def times_T(vec, i):  # multiply by (g_i - 1)
        g = tuple(1 if j == i else 0 for j in range(len(idx)))
        s = shift(vec, g)
        return [a - b for a, b in zip(s, vec)]

    if sum(theta) != 0:
        return 0, n
    best = 0
    for k in range(1, kmax + 1):
        # I^k is spanned over Z by the g * prod (g_i - 1)^{a_i}, sum a_i = k
        gens = []
        for a in itertools.combinations_with_replacement(range(len(idx)), k):
            base = [0] * n
            base[pos[tuple(0 for _ in idx)]] = 1
            for i in a:
                base = times_T(base, i)
            for g in elems:
                gens.append(shift(base, g))
        M = pari.matrix(n, len(gens), [gens[c][r] for r in range(n) for c in range(len(gens))])
        H = pari.mathnf(M)
        sol = pari.matinverseimage(H, pari.matrix(n, 1, theta))
        if int(pari.matsize(sol)[1]) == 0:
            break
        dens = [int(pari.denominator(sol[r, 0])) for r in range(int(pari.matsize(sol)[0]))]
        if any(d % ell == 0 for d in dens):
            break
        best = k
    return best, n
