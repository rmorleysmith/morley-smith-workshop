"""The Schottky form in genus 2 as an identity of joint weight enumerators (exact arithmetic).

The theta series of degree g of a binary Construction A lattice A(C) = {z / sqrt 2 : z in Z^n, z mod 2 in C} is the
joint weight enumerator of C in genus g,

    Theta^(g)_{A(C)}(Z) = sum_{(c_1, ..., c_g) in C^g} prod_i X_{(c_1(i), ..., c_g(i))},

at the 2^g second order theta constants X_a = sum_{p in Z^g, p = a mod 2} exp(pi i p^T Z p / 2), a in F_2^g
(`Hub/CodeTheta.lean`, `tsum_code_factor`). The lattice D_{2k}^+ (4 | k) is A(d_{2k}^+) for the code

    d_{2k}^+ = {(a_1, a_1 + e, ..., a_k, a_k + e) : a in F_2^k, sum a = 0, e in F_2}

through the isometry x_{2i} = (z_{2i} + z_{2i+1}) / 2, x_{2i+1} = (z_{2i} - z_{2i+1}) / 2. E_8 = D_8^+, and the E_8
lattice is also A(H_8) for the extended Hamming code (the code of `Hub/CodeTheta.lean`).

Asserts (integers and exact rationals only; standard library):

A. Codes. d_8^+ and d_16^+ are self-dual and doubly even of dimensions 4 and 8; the weight enumerators of d_8^+ and
   H_8 agree (1 + 14 x^4 + x^8), those of d_16^+ and H_8 + H_8 agree (1 + 28 x^4 + 198 x^8 + 28 x^12 + x^16).
B. The lattice map. z -> x carries {z in Z^{2k} : z mod 2 in d_{2k}^+} into D_{2k}^+ = D_{2k} u (s + D_{2k}) with
   x.x' = z.z' / 2, and the inverse z_{2i} = x_{2i} + x_{2i+1}, z_{2i+1} = x_{2i} - x_{2i+1} carries a generating
   set of D_{2k}^+ back (k = 4, 8).
C. Genus 2, brute force over the pairs of codewords: the biweight enumerators of H_8 + H_8, of d_8^+ + d_8^+ and of
   d_16^+ are equal (2 x 65 536 pairs for the first and third); likewise those of H_8 and d_8^+ (256 pairs each).
D. The structural count: for every k and g,
       2^g * W_g(d_{2k}^+) = sum_{e, s in F_2^g} Q_{e,s}^k,   Q_{e,s} = sum_{a in F_2^g} (-1)^{s.a} X_a X_{a+e},
   checked against brute force for (g, k) = (1, 4), (1, 8), (2, 4), (2, 8) as polynomials. Q_{e,s} = 0 identically
   when e.s is odd (6 of the 16 in genus 2); the other Q_{e,s} are the squares of the even thetanulls.
E. The identity used in Lean (`Hub/SchottkyGenusTwo.lean`): in genus 2, as polynomials in X_00, X_01, X_10, X_11,
       (sum_{e,s} Q_{e,s}^4)^2 = 4 * sum_{e,s} Q_{e,s}^8,
   that is W_2(d_8^+)^2 = W_2(d_16^+): J^(2) = 0.
F. Genus 1: (sum Q^4)^2 = 2 * sum Q^8 (J^(1) = 0). Genus 3: (sum Q^4)^2 - 8 * sum Q^8 is NOT the zero polynomial
   in the eight X_a (so J^(3) = 0 does not follow this way; it needs the relation among the second order theta
   constants of genus 3); the number of its monomials is printed.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


# ---------- polynomials as dicts {exponent tuple: integer} ----------

def padd(p, q, c=1):
    r = dict(p)
    for m, v in q.items():
        w = r.get(m, 0) + c * v
        if w:
            r[m] = w
        else:
            r.pop(m, None)
    return r


def pmul(p, q):
    r = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            w = r.get(m, 0) + v1 * v2
            if w:
                r[m] = w
            else:
                r.pop(m, None)
    return r


def ppow(p, n):
    nvars = len(next(iter(p))) if p else 0
    r = {tuple([0] * nvars): 1}
    for _ in range(n):
        r = pmul(r, p)
    return r


def pscale(p, c):
    return {m: c * v for m, v in p.items() if c * v}


# ---------- codes ----------

def span(gens, n):
    words = {tuple([0] * n)}
    for g in gens:
        words |= {tuple((a + b) % 2 for a, b in zip(w, g)) for w in words}
    return sorted(words)


def d_plus(k):
    """d_{2k}^+ = {(a_1, a_1 + e, ..., a_k, a_k + e) : sum a = 0}."""
    words = []
    for e in (0, 1):
        for a in product((0, 1), repeat=k):
            if sum(a) % 2 == 0:
                w = []
                for ai in a:
                    w += [ai, (ai + e) % 2]
                words.append(tuple(w))
    return sorted(words)


HAM_ROWS = [(1, 1, 1, 1, 1, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 1, 1, 0, 0, 1, 1), (0, 1, 0, 1, 0, 1, 0, 1)]
H8 = span(HAM_ROWS, 8)


def direct_sum(C, D):
    return sorted(c + d for c in C for d in D)


def is_self_dual_doubly_even(C, n):
    Cs = set(C)
    if len(C) != 2 ** (n // 2):
        return False
    if any(sum(c) % 4 for c in C):
        return False
    if any(sum(a * b for a, b in zip(c, d)) % 2 for c in C for d in C):
        return False
    return all(tuple((a + b) % 2 for a, b in zip(c, d)) in Cs for c in C for d in C)


def weight_enumerator(C):
    return dict(sorted(Counter(sum(c) for c in C).items()))


def joint_enumerator(C, g):
    """Counter of compositions: for each g-tuple of words, how many coordinates show each a in F_2^g."""
    n = len(C[0])
    idx = {a: j for j, a in enumerate(product((0, 1), repeat=g))}
    enum = Counter()
    for words in product(C, repeat=g):
        comp = [0] * (2 ** g)
        for i in range(n):
            comp[idx[tuple(w[i] for w in words)]] += 1
        enum[tuple(comp)] += 1
    return {m: v for m, v in enum.items()}


# ---------- the structural count ----------

def Q(g, e, s):
    """Q_{e,s} = sum_a (-1)^{s.a} X_a X_{a+e} as a polynomial in the 2^g variables X_a."""
    vecs = list(product((0, 1), repeat=g))
    idx = {a: j for j, a in enumerate(vecs)}
    p = {}
    for a in vecs:
        b = tuple((x + y) % 2 for x, y in zip(a, e))
        m = [0] * (2 ** g)
        m[idx[a]] += 1
        m[idx[b]] += 1
        sign = -1 if sum(x * y for x, y in zip(s, a)) % 2 else 1
        p = padd(p, {tuple(m): sign})
    return p


def power_sum(g, k):
    vecs = list(product((0, 1), repeat=g))
    total = {}
    for e in vecs:
        for s in vecs:
            q = Q(g, e, s)
            if q:
                total = padd(total, ppow(q, k))
    return total


def main():
    # A. codes
    d8, d16 = d_plus(4), d_plus(8)
    assert is_self_dual_doubly_even(d8, 8) and is_self_dual_doubly_even(d16, 16)
    assert is_self_dual_doubly_even(H8, 8)
    assert weight_enumerator(d8) == weight_enumerator(H8) == {0: 1, 4: 14, 8: 1}
    H8H8 = direct_sum(H8, H8)
    d8d8 = direct_sum(d8, d8)
    assert weight_enumerator(d16) == weight_enumerator(H8H8) == {0: 1, 4: 28, 8: 198, 12: 28, 16: 1}
    print("A. codes: d8+, d16+, H8 self-dual doubly even; weight enumerators agree")

    # B. the lattice map
    def to_x(z):
        x = []
        for i in range(len(z) // 2):
            x += [Fraction(z[2 * i] + z[2 * i + 1], 2), Fraction(z[2 * i] - z[2 * i + 1], 2)]
        return x

    def in_d_plus_lattice(x):
        n = len(x)
        ints = all(v.denominator == 1 for v in x)
        halves = all((v - Fraction(1, 2)).denominator == 1 for v in x)
        if ints:
            return sum(x) % 2 == 0
        if halves:
            return sum(v - Fraction(1, 2) for v in x) % 2 == 0
        return False

    for k, code in ((4, d8), (8, d16)):
        n = 2 * k
        codeset = set(code)
        # representatives: each codeword lifted with entries in {0, 1}, plus shifts by 2 e_i, and some negative lifts
        lifts = []
        for c in code:
            lifts.append(list(c))
            lifts.append([-v for v in c])
        for i in range(n):
            v = [0] * n
            v[i] = 2
            lifts.append(v)
        for z in lifts:
            assert tuple(v % 2 for v in z) in codeset
            assert in_d_plus_lattice(to_x(z))
        for z in lifts[:40]:
            for w in lifts[:40]:
                assert sum(a * b for a, b in zip(to_x(z), to_x(w))) == Fraction(sum(a * b for a, b in zip(z, w)), 2)
        # generators of D_n^+ pulled back: e_i + e_j, e_i - e_j, 2 e_i, s
        gens = []
        for i in range(n):
            for j in range(n):
                if i != j:
                    for sj in (1, -1):
                        x = [Fraction(0)] * n
                        x[i] += 1
                        x[j] += sj
                        gens.append(x)
        gens.append([Fraction(1, 2)] * n)
        for x in gens:
            assert in_d_plus_lattice(x)
            z = []
            for i in range(k):
                z += [x[2 * i] + x[2 * i + 1], x[2 * i] - x[2 * i + 1]]
            assert all(v.denominator == 1 for v in z)
            assert tuple(int(v) % 2 for v in z) in codeset
            assert to_x([int(v) for v in z]) == x
    print("B. lattice map: {z : z mod 2 in d_2k+} <-> D_2k+ with x.x' = z.z'/2 (k = 4, 8)")

    # C. genus 2 by brute force
    W2_d8 = joint_enumerator(d8, 2)
    W2_H8 = joint_enumerator(H8, 2)
    assert W2_d8 == W2_H8
    W2_d16 = joint_enumerator(d16, 2)
    W2_H8H8 = joint_enumerator(H8H8, 2)
    W2_d8d8 = joint_enumerator(d8d8, 2)
    assert sum(W2_d16.values()) == sum(W2_H8H8.values()) == 65536
    assert W2_d16 == W2_H8H8 == W2_d8d8
    assert pmul(W2_d8, W2_d8) == W2_d16
    print(f"C. genus 2 brute force: W_2(H8 + H8) = W_2(d8+ + d8+) = W_2(d16+), {len(W2_d16)} monomials, 65536 pairs each")

    # D. the structural count
    W1_d8, W1_d16 = joint_enumerator(d8, 1), joint_enumerator(d16, 1)
    assert pscale(W1_d8, 2) == power_sum(1, 4) and pscale(W1_d16, 2) == power_sum(1, 8)
    S24, S28 = power_sum(2, 4), power_sum(2, 8)
    assert pscale(W2_d8, 4) == S24 and pscale(W2_d16, 4) == S28
    vecs2 = list(product((0, 1), repeat=2))
    zero = [(e, s) for e in vecs2 for s in vecs2 if not Q(2, e, s)]
    odd = [(e, s) for e in vecs2 for s in vecs2 if sum(a * b for a, b in zip(e, s)) % 2]
    assert zero == odd and len(odd) == 6
    print("D. structural count: 2^g W_g(d_2k+) = sum_{e,s} Q_{e,s}^k for (g, k) in {1, 2} x {4, 8}; 6 odd Q vanish")

    # E. the identity of the Lean file
    assert pmul(S24, S24) == pscale(S28, 4)
    print("E. genus 2: (sum Q^4)^2 = 4 sum Q^8 as polynomials in X00, X01, X10, X11  [J^(2) = 0]")

    # F. genus 1 and genus 3
    S14, S18 = power_sum(1, 4), power_sum(1, 8)
    assert pmul(S14, S14) == pscale(S18, 2)
    S34, S38 = power_sum(3, 4), power_sum(3, 8)
    diff = padd(pmul(S34, S34), S38, -8)
    assert diff, "genus 3 difference vanished: unexpected"
    # in terms of enumerators: W_3(e8 + e8) - W_3(d16+) = diff / 64
    assert all(v % 64 == 0 for v in diff.values())
    print(f"F. genus 1: (sum Q^4)^2 = 2 sum Q^8. Genus 3: (sum Q^4)^2 - 8 sum Q^8 != 0, "
          f"{len(diff)} monomials (the joint enumerators of genus 3 differ)")
    print("all assertions passed")


if __name__ == "__main__":
    main()
