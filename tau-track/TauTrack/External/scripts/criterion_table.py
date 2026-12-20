"""The criterion of README.md, checked on every family member with q < 3000.

For each base curve E of level N and each prime q = 3 (mod 4) with N a non-residue modulo q,
the script reads the half-amplitude B = t_D / 2 at D = -q from the workshop's amplitude table,
counts the points of E over F_q to obtain a_q(E), and records whether

    q >= 5,   q does not divide a_q(E)   (E is ordinary at q),   N does not divide B.

Run from the repository root:

    python3 -I tau-track/TauTrack/External/scripts/criterion_table.py

For each prime p dividing B it also records where a lower bound at p would come from:
`ord` (E ordinary at p), `ss` (E supersingular at p), `q` (p is the twisting prime) or `N` (p is
the level).

Integers only. Requires sympy. Writes docs/criterion_table.tsv next to this folder's README.
"""
import csv
import pathlib

import sympy

ROOT = pathlib.Path(__file__).resolve().parents[4]
AMPLITUDES = ROOT / "scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv"
OUT = pathlib.Path(__file__).resolve().parents[1] / "docs/criterion_table.tsv"

# (level, [a1, a2, a3, a4, a6]): the models behind E17Q, E73Q, E89Q and E113Q in the Lean, that is
# curve17a1 of TauTrack/BSDLadder/Curve17a1.lean and nsCurve1 k = [1, k, 0, 4, 4k + 1] of
# TauTrack/NeumannSetzer/Descent.lean with k = -1, 1, -2. The script uses a_q only, which is an
# isogeny invariant. DISCRIMINANTS is checked below.
CURVES = {
    "17a1": (17, (1, -1, 1, -1, -14)),
    "73a1": (73, (1, -1, 0, 4, -3)),
    "89b1": (89, (1, 1, 0, 4, 5)),
    "113a1": (113, (1, -2, 0, 4, -7)),
}
DISCRIMINANTS = {"17a1": -17**4, "73a1": -73**2, "89b1": -89**2, "113a1": -113**2}
BOUND = 3000


def discriminant(coefficients):
    a1, a2, a3, a4, a6 = coefficients
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def frobenius_trace(coefficients, p):
    """a_p = p + 1 - #E(F_p) for an odd prime p, by completing the square in y."""
    a1, a2, a3, a4, a6 = coefficients
    count = 1
    for x in range(p):
        cubic = (x * x * x + a2 * x * x + a4 * x + a6) % p
        disc = ((a1 * x + a3) ** 2 + 4 * cubic) % p
        count += 1 + sympy.legendre_symbol(disc, p) if disc else 1
    return p + 1 - count


def main():
    half = {}
    with open(AMPLITUDES) as handle:
        for row in csv.reader(handle, delimiter="\t"):
            if row and not row[0].startswith("#"):
                assert int(row[3]) % 2 == 0, row
                half[(row[0], int(row[1]))] = int(row[3]) // 2
    lines = [("curve", "q", "a_q", "B", "ordinary_at_q", "level_divides_B", "meets_criterion",
              "primes_of_B")]
    totals = [0, 0, 0]
    sources = {"ordinary only": 0, "some supersingular": 0, "twisting prime divides B": 0}
    for name, (level, coefficients) in CURVES.items():
        assert discriminant(coefficients) == DISCRIMINANTS[name], name
        traces = {}
        eligible = meets = nontrivial = 0
        for q in sympy.primerange(3, BOUND):
            if q % 4 != 3 or sympy.jacobi_symbol(level % q, q) != -1:
                continue
            b = half[(name, -q)]
            a_q = frobenius_trace(coefficients, q)
            ordinary = a_q % q != 0
            divides = b % level == 0
            ok = q >= 5 and ordinary and not divides
            eligible += 1
            meets += ok
            nontrivial += ok and abs(b) > 1
            kinds = []
            for p in sympy.primefactors(abs(b)):
                if p == level:
                    kinds.append(f"{p}:N")
                elif p == q:
                    kinds.append(f"{p}:q")
                else:
                    if p not in traces:
                        traces[p] = frobenius_trace(coefficients, p)
                    kinds.append(f"{p}:{'ss' if traces[p] % p == 0 else 'ord'}")
            if ok and abs(b) > 1:
                if any(kind.endswith(":q") for kind in kinds):
                    sources["twisting prime divides B"] += 1
                elif any(kind.endswith(":ss") for kind in kinds):
                    sources["some supersingular"] += 1
                else:
                    sources["ordinary only"] += 1
            lines.append((name, q, a_q, b, int(ordinary), int(divides), int(ok),
                          " ".join(kinds) if kinds else "-"))
        print(f"{name}: eligible {eligible}, meeting the criterion {meets}, of which |B| > 1: {nontrivial}")
        totals = [totals[0] + eligible, totals[1] + meets, totals[2] + nontrivial]
    print(f"total: eligible {totals[0]}, meeting the criterion {totals[1]}, of which |B| > 1: {totals[2]}")
    print("members meeting the criterion with |B| > 1, by the primes dividing B:", sources)
    with open(OUT, "w") as handle:
        for line in lines:
            handle.write("\t".join(str(entry) for entry in line) + "\n")


if __name__ == "__main__":
    main()
