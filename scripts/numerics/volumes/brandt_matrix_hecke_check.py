"""The Hecke algebra as matrix multiplication of Brandt matrices (VOLUMES-PACKAGE §10). Exact integers and rationals.

For each generated prime level p, the quaternary forms q_{p,i,j} of `TernarySplit/Q{p}Theta*.lean` (the lattices
I_i^{-1} I_j, reduced norm = q/2) give the Brandt matrices B(m)_{ij} = #{x : q_{ij}(x) = 2m} / (2 w_j), here to
m = MMAX by PARI's qfrep. Checked:
1. B(m) B(n) = sum_{d | (m, n), p does not divide d} d B(mn/d^2) for all m, n with mn <= MMAX (the Hecke relations);
2. row sums: sum_j B(m)_{ij} = sigma(m with its p-part removed) (the Eisenstein eigenvalue);
3. charpoly B(l) = (x - l - 1) * charpoly(T_l on S_2(Gamma_0(p))) for the primes l < 30, l != p (PARI's mf);
4. B(m) is self-adjoint for the pairing diag(w): w_j B(m)_{ij} = w_i B(m)_{ji}.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/volumes/brandt_matrix_hecke_check.py tau-track/TauTrack/TernarySplit
"""
import re, glob, sys
from fractions import Fraction
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
D = sys.argv[1]
MMAX = 120
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
VARS = "abcd"
checks = 0


def sigma_prime_to(p, n):
    return sum(d for d in range(1, n + 1) if n % d == 0 and d % p)


for p in LEVELS:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{D}/Q{p}[A-Z]*.lean")))
    h, w = None, None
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
        reps = [int(x) for x in pari.qfrep(G, 2 * MMAX, 1)]  # reps[k-1] = #{+-x : x^T G x = 2k} / 2
        r = [None] * (MMAX + 1)
        r[0] = 1
        for mm in range(1, MMAX + 1):
            r[mm] = 2 * reps[2 * mm - 1]  # x^T G x = 4m  <=>  q = 2m  <=>  reduced norm m
        forms[(int(i), int(j))] = r
    assert len(forms) == h * (h + 1) // 2, (p, len(forms))
    R = lambda i, j: forms[(min(i, j), max(i, j))]
    B = [[[Fraction(R(i, j)[mm], 2 * w[j]) for j in range(h)] for i in range(h)] for mm in range(MMAX + 1)]
    assert all(B[1][i][j] == (1 if i == j else 0) for i in range(h) for j in range(h))
    # 2 and 4
    for mm in range(1, MMAX + 1):
        assert all(sum(B[mm][i]) == sigma_prime_to(p, mm) for i in range(h)), (p, mm)
        assert all(w[j] * B[mm][i][j] == w[i] * B[mm][j][i] for i in range(h) for j in range(h))
    # 1
    n_rel = 0
    for a in range(2, MMAX + 1):
        for b in range(2, MMAX // a + 1):
            lhs = [[sum(B[a][i][k] * B[b][k][j] for k in range(h)) for j in range(h)] for i in range(h)]
            rhs = [[Fraction(0)] * h for _ in range(h)]
            for d in range(1, min(a, b) + 1):
                if a % d == 0 and b % d == 0 and d % p:
                    for i in range(h):
                        for j in range(h):
                            rhs[i][j] += d * B[a * b // (d * d)][i][j]
            assert lhs == rhs, (p, a, b)
            n_rel += 1
    # 3
    mf = pari.mfinit([p, 2], 1)
    n_cp = 0
    for l in [x for x in range(2, 30) if all(x % e for e in range(2, x)) and x != p]:
        M = pari.matrix(h, h, [B[l][i][j] for i in range(h) for j in range(h)])
        cpB = pari.charpoly(M)
        cpT = pari.charpoly(pari.mfheckemat(mf, l))
        assert cpB == pari("x - %d" % (l + 1)) * cpT, (p, l)
        n_cp += 1
    checks += 1
    print(f"p = {p:3d}: h = {h:2d}; {n_rel} Hecke relations B(m)B(n) (mn <= {MMAX}); row sums sigma_p(m) and "
          f"w-symmetry for m <= {MMAX}; charpoly B(l) = (x - l - 1) charpoly T_l for {n_cp} primes l")
print(f"ALL {checks} LEVELS PASSED")
