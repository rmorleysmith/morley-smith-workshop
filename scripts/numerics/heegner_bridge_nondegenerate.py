"""Non-degenerate Heegner fields for the level-free bridge (docs/HEEGNER-BRIDGE.md, section 6).

For a prime level N and a fundamental discriminant D < -4 in which N splits, N O_K = n n'.
The bridge TauTrack/HeegnerBridge needs, at conductor f, that the classes of n and n' in
Pic(O_f) differ.  Since [n][n'] = 1 this says [n]^2 != 1, and at f = 1:

    [n]^2 = 1 in Cl(K)   <=>   the principal form of discriminant D represents N^2
                               by (x, y) with y != 0,

because the ideals of norm N^2 are n^2, n'^2 and (N), and the only generators of (N) are +-N.
The condition at f = 1 implies the condition at every conductor f prime to N (the class of n in
Pic(O_f) maps to the class of n in Cl(K)).

Exact integer arithmetic throughout; every claim made in the document is an assertion below.
"""

from math import isqrt


def is_fundamental(D):
    if D % 4 == 1:
        m = abs(D)
    elif D % 16 in (8, 12):
        m = abs(D) // 4
    else:
        return False
    return all(m % (p * p) for p in range(2, isqrt(m) + 1))


def splits(N, D):
    """N an odd prime not dividing D: N splits in Q(sqrt D) iff D is a square mod N."""
    return D % N != 0 and pow(D % N, (N - 1) // 2, N) == 1


def class_number(D):
    """Number of reduced primitive forms (a, b, c), b^2 - 4ac = D < 0."""
    h = 0
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and not (a == c and b < 0):
                    h += 1
        a += 1
    return h


def square_of_prime_is_principal(N, D):
    """Does x^2 + e x y + c y^2 (principal form of discriminant D) represent N^2 with y != 0?"""
    e = D % 2
    c = (e - D) // 4
    # 4 N^2 = (2x + e y)^2 - D y^2, so y^2 <= 4 N^2 / |D|
    y = 1
    while -D * y * y <= 4 * N * N:
        r = 4 * N * N + D * y * y
        s = isqrt(r)
        if s * s == r and (s - e * y) % 2 == 0:
            return True
        y += 1
    return False


def prime_form(N, D):
    """A form (N, b, c) of discriminant D: the ideal of norm N."""
    for b in range(0, 2 * N):
        if (b * b - D) % (4 * N) == 0:
            return (N, b, (b * b - D) // (4 * N))
    raise ValueError("N does not split")


def reduce_form(a, b, c):
    while True:
        if c < a:
            a, b, c = c, -b, a
        elif not (-a < b <= a):
            k = (a - b) // (2 * a)
            b, c = b + 2 * k * a, a * k * k + b * k + c
        elif a == c and b < 0:
            b = -b
        else:
            return (a, b, c)


def is_ambiguous(N, D):
    """Second, independent test: a class has order <= 2 iff its reduced form is ambiguous."""
    a, b, c = reduce_form(*prime_form(N, D))
    return b == 0 or a == b or a == c


def nondegenerate(N, D):
    assert is_fundamental(D) and D < -4 and splits(N, D)
    answer = not square_of_prime_is_principal(N, D)
    assert answer == (not is_ambiguous(N, D)), (N, D)
    return answer


def first_nondegenerate(N, bound=400):
    return [D for D in range(-5, -bound, -1)
            if is_fundamental(D) and splits(N, D) and nondegenerate(N, D)]


if __name__ == "__main__":
    # sanity: class numbers
    assert [class_number(D) for D in (-7, -8, -11, -19, -43, -67, -163)] == [1] * 7
    assert class_number(-23) == 3 and class_number(-47) == 5 and class_number(-71) == 7
    assert class_number(-15) == 2 and class_number(-39) == 4

    # class number one or two: always degenerate at f = 1
    for N, D in [(11, -7), (11, -8), (11, -19), (11, -43), (17, -8), (17, -19), (17, -43),
                 (17, -67), (17, -15), (19, -8), (19, -15), (19, -67), (37, -7), (37, -11)]:
        assert splits(N, D) and not nondegenerate(N, D), (N, D)

    # the first non-degenerate fields, level by level
    table = {N: first_nondegenerate(N)[:4] for N in (11, 17, 19, 37)}
    for N, Ds in table.items():
        print(N, [(D, class_number(D)) for D in Ds])
    # the values quoted in docs/HEEGNER-BRIDGE.md (two independent tests agree on each)
    assert table[11] == [-39, -68, -79, -83]
    assert table[17] == [-47, -55, -83, -87]
    assert table[19] == [-31, -56, -59, -71]
    assert table[37] == [-47, -71, -83, -95]
    assert class_number(-31) == 3 and class_number(-83) == 3 and class_number(-39) == 4
    print("all assertions passed")
