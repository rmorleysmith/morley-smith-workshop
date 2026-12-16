"""Every congruence p_r(l n + beta) = 0 (mod l) for colored partitions, against the lattice mechanism (VOLUMES §10).

p_r(n) counts r-colored partitions: sum p_r(n) q^n = prod (1 - q^n)^(-r). For a prime l and s = -r mod l (0 < s < l),
    prod(1 - q^n)^(-r) = prod(1 - q^n)^s / prod(1 - q^(l n))^((r + s)/l)   (mod l),
and dividing by a series in q^l keeps a residue class, so p_r(l n + beta) = 0 for all n  <=>  c_s(l n + beta) = 0 for all
n, where c_s are the coefficients of prod(1 - q^n)^s. The search runs over all l <= LMAX, 0 < s < l and beta mod l, with
n <= NMAX (exact, mod l).

Lattice mechanism (one representative s' = s + k l > 0 of the class suffices, since eta^(s') = eta^s eta(l z)^k mod l):
  s' = 1  (Euler, unary, degree 0):  24 beta + 1 a non-zero non-residue mod l
  s' = 3  (Jacobi, unary, degree 1): 8 beta + 1 a non-residue mod l, or = 0 mod l
  s' in {4, 8, 14} (Z[rho]) and s' in {6, 10} (Z[i]) (binary, degree >= 1): 24 beta + s' = 0 mod l and l inert;
  s' = 26: 24 beta + 26 = 0 mod l and l = 11 mod 12 (inert in both; eta^26 has CM components from both fields).
For the binary classes the coefficients of eta^(s') are checked to be exactly 0 at exponents n with l || n (T_l kills
eta^(s') exactly: the CM forms are supersingular at inert primes). The congruences left over are printed with an
exact coefficient showing that the vanishing is only mod l there (non-ordinary, no CM; nonordinary_check.gp).
The script prints every congruence found, whether the mechanism predicts it, and every prediction not found.

Run: ~/Math/.venv/bin/python -I colored_partition_search.py
"""
import numpy as np

LMAX, NMAX = 61, 4000
PRIMES = [l for l in range(5, LMAX + 1) if all(l % d for d in range(2, l))]

# Euler's pentagonal series prod(1 - q^n) to NMAX
E = [0] * (NMAX + 1)
E[0] = 1
k = 1
while True:
    g1, g2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
    if g1 > NMAX:
        break
    sg = -1 if k % 2 else 1
    E[g1] += sg
    if g2 <= NMAX:
        E[g2] += sg
    k += 1
PENT = [(i, c) for i, c in enumerate(E) if c]


def qr(a, l):
    a %= l
    return a != 0 and pow(a, (l - 1) // 2, l) == 1


BINARY = {4: "rho", 8: "rho", 14: "rho", 26: "rho,i", 6: "i", 10: "i"}


def inert(l, K):
    return all((l % 3 == 2) if k == "rho" else (l % 4 == 3) for k in K.split(","))


def predicted(l, s, beta):
    why = []
    for sp in range(s, 27, l):
        if sp == 1 and (24 * beta + 1) % l and not qr(24 * beta + 1, l):
            why.append("s'=1 Euler")
        if sp == 3 and ((8 * beta + 1) % l == 0 or not qr(8 * beta + 1, l)):
            why.append("s'=3 Jacobi")
        if sp in BINARY and (24 * beta + sp) % l == 0 and inert(l, BINARY[sp]):
            why.append(f"s'={sp} Z[{BINARY[sp]}]")
    return why


found_total = explained = 0
unexplained, missed = [], []
for l in PRIMES:
    c = np.zeros(NMAX + 1, dtype=np.int64)
    c[0] = 1
    for s in range(1, l):
        new = np.zeros_like(c)
        for i, e in PENT:
            new[i:] += e * c[: NMAX + 1 - i]
        c = new % l
        for beta in range(l):
            hit = not c[beta::l].any()
            why = predicted(l, s, beta)
            if hit:
                found_total += 1
                if why:
                    explained += 1
                else:
                    unexplained.append((l, s, beta))
            elif why:
                missed.append((l, s, beta, why))
    print(f"l = {l:2d}: congruences on a class (s, beta): " + ", ".join(
        f"({s},{b})" for s in range(1, l) for b in range(l) if (l, s, b) not in [u[:3] for u in missed]
        and predicted(l, s, b)) + "".join(f"  UNEXPLAINED ({s},{b})" for (ll, s, b) in unexplained if ll == l))
print(f"\n{found_total} congruences found (l <= {LMAX}, n <= {NMAX}); {explained} predicted by the lattice mechanism; "
      f"{len(unexplained)} unexplained; {len(missed)} predictions that fail")
# exact coefficients of prod(1 - q^n)^s (big integers) for the binary checks
NX = 1500


def exact(sp):
    c = [1] + [0] * NX
    for _ in range(sp):
        new = [0] * (NX + 1)
        for i, e in PENT:
            if i > NX:
                break
            for k in range(NX + 1 - i):
                new[k + i] += e * c[k]
        c = new
    return c


EX = {sp: exact(sp) for sp in sorted(set(BINARY) | {12, 18, 22})}
n_exact = 0
for l in PRIMES:
    for sp in BINARY:
        if inert(l, BINARY[sp]):
            for beta in range(l):
                if (24 * beta + sp) % l == 0:
                    # exponent 24m + sp of eta(24z)^sp; l || (24m + sp)  =>  coefficient exactly 0
                    assert all(EX[sp][m] == 0 for m in range(beta, NX + 1, l) if (24 * m + sp) % (l * l)), (l, sp)
                    n_exact += 1
print(f"binary classes: coefficients exactly 0 at l || exponent in all {n_exact} (l, s') pairs (n <= {NX})")
for u in unexplained:
    l, s, beta = u
    sp = s
    m = next(m for m in range(beta, NX + 1, l) if EX.get(sp, [0] * (NX + 1))[m] != 0) if sp in EX else None
    msg = f"; exact coefficient c_{sp}({m}) = {EX[sp][m]} = {EX[sp][m] // l} * {l}" if m is not None else ""
    print("  not CM, non-ordinary at l:", u, msg)
for m in missed:
    print("  predicted but false:", m)
