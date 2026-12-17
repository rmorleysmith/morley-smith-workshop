"""Witness for tau-track/TauTrack/RankLadder/Rung3/Line139.lean and Trace139.lean.

1. (numerical, printed only) the three Heegner points of discriminant -139 on X0(37), mapped to
   37b1 : y^2 + y = x^3 + x^2 - 23x - 50 by the modular parametrisation, lie on the line
   (5 + w) y = 2 (2 - w)(x + 3), w = sqrt(-139), and sum to 0.
2. (exact, asserted) D^3 F((A + B w)/D) = P(A, B, D) + w Q(A, B, D) for the cubic F of Trace139.lean,
   and P = Q = 0 has no nonzero solution modulo 5 (the descent of `no_solution`).
"""
import itertools
import sympy as sp

A, B, D, w = sp.symbols('A B D w')
Y = A + B * w
G = sp.expand((5 + w) ** 2 * (Y ** 3 + Y ** 2 * D - 23 * Y * D ** 2 - 50 * D ** 3)
              - 4 * (2 - w) ** 2 * (Y + 3 * D) ** 2 * D - 2 * (5 + w) * (2 - w) * (Y + 3 * D) * D ** 2)
quo, r = sp.div(sp.Poly(G, w), sp.Poly(w ** 2 + 139, w))
r = r.as_expr()
P = sp.expand(r.coeff(w, 0))
Q = sp.expand(r.coeff(w, 1))
assert sp.expand(G - (quo.as_expr() * (w ** 2 + 139) + P + w * Q)) == 0
P_lean = (-114 * A ** 3 - 4170 * A ** 2 * B + 426 * A ** 2 * D + 47538 * A * B ** 2 - 7228 * A * B * D
          + 5564 * A * D ** 2 + 193210 * B ** 3 - 59214 * B ** 2 * D + 17792 * B * D ** 2 + 9666 * D ** 3)
Q_lean = (10 * A ** 3 - 342 * A ** 2 * B + 26 * A ** 2 * D - 4170 * A * B ** 2 + 852 * A * B * D
          - 128 * A * D ** 2 + 15846 * B ** 3 - 3614 * B ** 2 * D + 5564 * B * D ** 2 - 338 * D ** 3)
assert sp.expand(P - P_lean) == 0 and sp.expand(Q - Q_lean) == 0
Pf = sp.lambdify((A, B, D), P_lean)
Qf = sp.lambdify((A, B, D), Q_lean)
zeros = [(a, b, d) for a, b, d in itertools.product(range(5), repeat=3)
         if Pf(a, b, d) % 5 == 0 and Qf(a, b, d) % 5 == 0]
assert zeros == [(0, 0, 0)], zeros
print("exact checks passed: P, Q as in Trace139.lean; only the zero solution mod 5")

try:
    import cypari2
except ImportError:
    raise SystemExit("cypari2 not available: numerical part skipped")
pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
pari.set_real_precision(60)
pari("Eb = ellinit([0,1,1,-23,-50]); an = ellan(Eb, 4000);")
pari("ph(t) = my(qq = exp(2*Pi*I*t)); ellztopoint(Eb, sum(n=1, 4000, an[n]/n*qq^n));")
pari("P0 = ph((-3 + sqrt(-139))/74); P1 = ph((71 + sqrt(-139))/370); P2 = ph((-151 + sqrt(-139))/370);")
pari("m = 2*(2 - sqrt(-139))/(5 + sqrt(-139));")
for k in range(3):
    print("point", k, pari(f"P{k}"), " line residual", pari(f"abs(P{k}[2] - m*(P{k}[1] + 3))"))
print("sum of the three points (expect [0] or huge coordinates):",
      pari("elladd(Eb, elladd(Eb, P0, P1), P2)"))
