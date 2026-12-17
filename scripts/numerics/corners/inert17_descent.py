"""Finite residue exclusions for D = -30199, 17a1 and its 2-isogenous curve.

Calibration for CongruentDescent/RankBound.lean, not a proof of local solubility.
Run the workshop Python with -I. All computations use integers.
"""

from cypari2 import Pari


def candidates(b):
    """Both signs of every squarefree divisor."""
    primes = [int(p) for p in Pari().factor(abs(b))[0]]
    result = {1, -1}
    for p in primes:
        result |= {d * p for d in result}
    return result


def survives(d, a, b, p, exponent):
    """Test the two primitive charts of the homogeneous quartic modulo p^exponent.

    A p-adic point may be scaled so M and e are integral with at least one a unit.
    The right side is then integral, hence so is N. Scale the unit to 1. When M
    is the unit and e is also a unit the chart e=1 suffices.
    """
    assert b % d == 0
    modulus = p**exponent
    squares = {x * x % modulus for x in range(modulus)}
    for x in range(modulus):
        if (d*x**4 + a*x*x + b//d) % modulus in squares:
            return True
    for x in range(0, modulus, p):
        if (d + a*x*x + (b//d)*x**4) % modulus in squares:
            return True
    return False


def main():
    D = -30199
    assert -D == 13 * 23 * 101
    a, b = -15 * D, -16 * D**2
    aa, bb = -2 * a, a*a - 4*b
    assert (aa, bb) == (30 * D, 289 * D**2)
    first = {d for d in candidates(b) if survives(d, a, b, 2, 4)}
    # For d < 0 the dual binary quadratic in M²,e² is negative definite.
    assert aa*aa - 4*bb < 0
    second = {d for d in candidates(bb) if d > 0}
    for p in (17, 23):
        second = {d for d in second if survives(d, aa, bb, p, 2)}
    assert first == candidates(D)
    assert second == {1, 13, 101, 1313}
    assert len(first) * len(second) == 4 * 2**4
    print("First candidates", sorted(first))
    print("Dual candidates", sorted(second))
    print("Product", len(first) * len(second))


if __name__ == "__main__":
    main()
