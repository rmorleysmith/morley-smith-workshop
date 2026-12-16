"""Heegner points of 37a1 on one line, with coordinates the coefficients of a weight-3/2 form (docs/CONVEX-HULLS.md §4).

E = 37a1: y^2 + y = x^3 - x, E(Q) = Z P with P = (0, 0), trivial torsion, root number -1, Manin constant 1.
For a fundamental D < 0 with 37 split in K = Q(sqrt D), fix beta with beta^2 = D mod 148. The Heegner forms
[A, B, C] (37 | A, B = beta mod 74, B^2 - 4AC = D, primitive) modulo Gamma_0(37) are in bijection with Pic(O_D)
(Gross-Kohnen-Zagier 1987, I.1), and y_D = sum over one form per class of phi(tau_Q), tau_Q = (-B + sqrt D)/(2A),
where phi(tau) = sum_n a_n/n q^n is the modular parametrisation in C/Lambda_E. Since the root number is -1,
y_D lies in E(Q) (up to torsion, which is trivial here).

Computed: z_D = sum phi(tau_Q) at 256 bits (about 77 digits), truncated where |q|^M < e^-190, and the point ellztopoint(z_D). Checked, exactly:
1. The point is n_D P: its coordinates, recognised as rationals, are on E and equal ellmul(E, P, n_D) exactly (for
   n_D = 0, z_D is a lattice point to 60 digits). So every y_D lies on the line R P of E(Q) (x) R: in rank one the
   collinearity of Gross-Kohnen-Zagier is automatic, and the content is in the coordinates n_D.
2. The coordinates are the coefficients of the weight-3/2 form. The Kohnen plus space S^+_{3/2}(148) (PARI
   mfinit/mfkohnenbasis) has dimension 2 = dim S_2(37); the eigenvector g of T^+(9) with eigenvalue a_3(37a1) = -3,
   T^+(p^2): c(n) -> c(p^2 n) + (-n/p) c(n) + p c(n/p^2), scaled to coprime integers, satisfies
   n_D = lambda u_D c_g(|D|) for every D computed, with one constant lambda = -1 (u_D = |O_D^x|/2: 3 and 2 at
   D = -3 and -4, else 1; GKZ sum over the forms with weight 1/u_D). The other eigenvector (37b1) vanishes at every
   split D.
3. Gross-Zagier through the heights: h(y_D) = n_D^2 h(P), with h(P) = 0.0511... (PARI's normalisation).
Observed (floats): sqrt|D| L(37a1 x chi_D, 1)/c(|D|)^2 takes one value (Waldspurger; Kohnen-Zagier 1981), so
n_D^2 is proportional to sqrt|D| L(37a1 x chi_D, 1), as Gross-Zagier requires since L'(37a1, 1) != 0.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/convex_hulls/heegner_37a.py [Dmax]
"""
import math
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
pari.set_real_precision_bits(256)
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
N = 37
E = pari.ellinit([0, 0, 1, -1, 0])
P = pari("[0, 0]")
assert int(pari.ellglobalred(E)[0]) == N and int(pari.ellrootno(E)) == -1
assert pari.ellrank(E)[:2] == pari("[1, 1]") and int(pari.elltors(E)[0]) == 1
PHI = pari("(an, tau, M) -> my(q = exp(2*Pi*I*tau), s = 0., qn = 1.); for(n = 1, M, qn *= q; "
           "s += an[n] / n * qn); s")


def heegner_forms(D):
    beta = next(b for b in range(2 * N) if (b * b - D) % (4 * N) == 0)
    h = int(pari.qfbclassno(D))
    reps = {}
    a = 0
    while len(reps) < h:
        a += 1
        A = N * a
        for B in range(-A + ((beta + A) % (2 * N)), A + 1, 2 * N):
            if (B - beta) % (2 * N) or (B * B - D) % (4 * A):
                continue
            C = (B * B - D) // (4 * A)
            if math.gcd(math.gcd(A, B), C) != 1:
                continue
            red = tuple(int(x) for x in pari.qfbred(pari.Qfb(A, B, C))[:3])
            if red not in reps:
                reps[red] = (A, B, C)
        assert a < 10 ** 4
    return beta, list(reps.values())


def kohnen_37a(top):
    mf = pari.mfinit([4 * N, pari("3/2")], 1)
    K = pari.mfkohnenbasis(mf)
    co = pari.mfcoefs(mf, top)  # (top + 1) x dim matrix of coefficients of the basis
    gs = []
    for j in range(int(pari.matsize(K)[1])):
        v = co * K[j]
        gs.append([pari(v[n]) for n in range(top + 1)])
    assert len(gs) == 2 == int(pari.mfdim([N, 2], 1))
    # T+(9) on the plus space, weight 3/2 (k = 1): c(n) -> c(9n) + (-n/3) c(n) + 3 c(n/9)
    lim = top // 9

    def T9(c):
        return [c[9 * n] + int(pari.kronecker(-n, 3)) * c[n] + (3 * c[n // 9] if n % 9 == 0 else 0)
                for n in range(lim + 1)]
    # the matrix of T+(9) on the basis: solve T9(g_j) = sum_k T[k, j] g_k exactly on the first lim coefficients
    t = [T9(g) for g in gs]
    A = pari.matrix(lim + 1, 2, [gs[k][n] for n in range(lim + 1) for k in range(2)])
    cols = []
    for j in range(2):
        b = pari.matrix(lim + 1, 1, [t[j][n] for n in range(lim + 1)])
        sol = pari.matinverseimage(A, b)
        assert pari.matsize(sol)[1] == 1
        assert A * sol == b
        cols.append([sol[0, 0], sol[1, 0]])
    T = pari.matrix(2, 2, [cols[j][k] for k in range(2) for j in range(2)])
    a3 = {int(pari.ellap(E, 3)): "37a1", int(pari.ellap(pari.ellinit([0, 1, 1, -23, -50]), 3)): "37b1"}
    assert int(pari.ellap(E, 3)) == -3
    out = {}
    for ev, name in a3.items():
        ker = pari.matker(T - ev * pari.matid(2))
        assert pari.matsize(ker)[1] == 1
        v = [ker[0][0], ker[0][1]]
        c = [v[0] * gs[0][n] + v[1] * gs[1][n] for n in range(top + 1)]
        den = pari.denominator(pari(c))
        c = [int(x * den) for x in c]
        g = math.gcd(*c)
        out[name] = [x // g for x in c]
    return out


Ds = [D for D in range(-3, -DMAX - 1, -1) if pari.isfundamental(D) and int(pari.kronecker(D, N)) == 1]
an = pari.ellan(E, 20000)
zP = pari.ellpointtoz(E, P)
hP = pari.ellheight(E, P)
om = pari("(e) -> e.omega")(E)
rows = []
for D in Ds:
    beta, forms = heegner_forms(D)
    z = pari(0)
    for A, B, C in forms:
        tau = pari(f"({-B} + sqrt({D})) / {2 * A}")  # evaluated by GP at 256 bits
        M = int(190 / (2 * math.pi * float(pari.imag(tau)))) + 10
        assert M <= 20000
        z += PHI(an, tau, M)
    # coordinates of z in the basis omega_1, omega_2
    co = pari.matsolve(pari.matrix(2, 2, [pari.real(om[0]), pari.real(om[1]), pari.imag(om[0]), pari.imag(om[1])]),
                       pari.matrix(2, 1, [pari.real(z), pari.imag(z)]))
    if all(abs(float(co[i, 0] - pari.round(co[i, 0]))) < 1e-60 for i in range(2)):
        n = 0
    else:
        Q = pari.ellztopoint(E, z)
        xr, yr = pari.bestappr(Q[0], 10 ** 25), pari.bestappr(Q[1], 10 ** 35)
        R = pari([xr, yr])
        assert pari.ellisoncurve(E, R)
        assert abs(float(pari.abs(Q[0] - xr))) < 1e-50 and abs(float(pari.abs(Q[1] - yr))) < 1e-50
        n = next(k for k in range(-200, 201) if k and pari.ellmul(E, P, k) == R)
        assert abs(float(pari.ellheight(E, R) - n * n * hP)) < 1e-50
    rows.append((D, int(pari.qfbclassno(D)), n, len(forms)))

top = max(-D for D in Ds)
g = kohnen_37a(9 * top + 9)
u = {-3: 3, -4: 2}
ratios = set()
for D, hD, n, _ in rows:
    c = g["37a1"][-D]
    assert g["37b1"][-D] == 0, D  # the 37b1 form vanishes at split D
    assert (n == 0) == (c == 0), (D, n, c)
    if c:
        ratios.add(pari(n) / (u.get(D, 1) * c))
assert len(ratios) == 1, ratios
lam = ratios.pop()
print(f"37a1: {len(rows)} Heegner discriminants -{DMAX} <= D < 0 (fundamental, 37 split); y_D = n_D P exactly")
print(f"lambda = n_D / (u_D c(|D|)) = {lam} for every D, where c is the 37a1 eigenvector of T+(9) in S+_3/2(148)")
print("D, h(D), n_D, c(|D|):")
print("   " + "; ".join(f"{D}: h={hD}, n={n}, c={g['37a1'][-D]}" for D, hD, n, _ in rows))
# observed (floats): Waldspurger / Kohnen-Zagier, sqrt|D| L(37a1 x chi_D, 1) / c(|D|)^2 is one constant
kz = []
for D, hD, n, _ in rows[:40]:
    c = g["37a1"][-D]
    if c:
        Ed = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, D))))
        kz.append(float(pari.lfun(Ed, 1) * pari.sqrt(-D)) / c ** 2)
print(f"observed: sqrt|D| L(E^D, 1)/c(|D|)^2 at the first {len(kz)} D with c != 0: min {min(kz):.12f}, "
      f"max {max(kz):.12f}")
zeros = [D for D, hD, n, _ in rows if n == 0]
print(f"y_D torsion (n_D = 0) at {zeros}: there L(37a1 x chi_D, 1) = 0 (Gross-Zagier), the twist has sign +1, "
      f"so analytic rank >= 2")
print("ALL HEEGNER CHECKS PASSED")
