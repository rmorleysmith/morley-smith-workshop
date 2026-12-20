"""Level 17, additional exact CM tables and an inversion-orbit baseline."""

import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from statistics import mean

from class_theta import P, gross_data, row
from theta_support import fourth, percentile, zeros

DATA = Path(__file__).resolve().parents[3] / "docs/class-field-data"


@cache
def null_probability(h):
    """Weight all 2^((h+1)/2) symmetric sets. Complementation halves the work."""
    if h == 1:
        return Fraction()
    n = h // 2
    den = 4 ** (n + 1)
    if P.isprime(h):
        return Fraction(1 + 3 ** (n + 1), den)
    num = 0
    for k in range(n + 1):
        for J in combinations(range(1, n + 1), k):
            v = [0] * h
            for j in J:
                v[j] = v[-j] = 1
            if not k or zeros(v):
                num += 3 ** (n + 1 - k) + 3**k
    return Fraction(num, den)


def extension():
    L = gross_data.Level(17)
    counts = L.theta_counts(5500)
    for q in map(int, P.primes([1100, 5499])):
        if q % 4 != 3 or P.kronecker(-q, 17) != -1:
            continue
        r = row(L, q, counts)
        assert len(r["cyc"]) == 1
        v = r["theta"]
        h = len(v)
        x = v.count(-3)
        r["X_orders"] = zeros(v)
        r["moment"] = {"mass": 16 * x * (h - x), "x": x, **fourth(v)}
        if h >= 15:
            r["moment"].update(percentile(v))
        yield r


def report():
    all_rows = [json.loads(s) for s in (DATA / "theta.jsonl").read_text().splitlines()]
    base = [r for r in all_rows if r["N"] == 17]
    extra = list(extension())
    for r in extra:
        print(json.dumps(r), flush=True)
    assert len(extra) == 130
    print("additional exact level-17 rows", len(extra))
    for group in [base, all_rows]:
        m = [r["moment"] for r in group if r["moment"]["mass"]]
        exact = sum(x["rounded"] == x["support"] for x in m)
        raw = sum(Fraction(x["R2"]) == x["support"] for x in m)
        print("exact before/after rounding", len(m), raw, exact)
    m = [r["moment"] for r in base if r["moment"]["mass"]]
    assert sum(Fraction(x["R2"]) > Fraction(x["support_bound"]) for x in m) == 25
    assert sum(x["forced"] for x in (r["moment"] for r in base)) == 11
    assert [r["q"] for r in base if r["X"] and not r["moment"]["forced"]] == [503]
    print("expected zeros", float(sum(null_probability(r["h"]) for r in base)))
    print("unconditional P(vanishing) for h=21", null_probability(21))
    conditional = Counter(
        tuple(zeros([int(min(i, 21 - i) in J) for i in range(21)]))
        for J in combinations(range(1, 11), 3)
    )
    assert conditional == {(): 57, (3,): 60, (3, 21): 3}
    print("h=21 x=6", conditional)
    for group in [base, extra, base + extra]:
        big = [r["moment"] for r in group if r["h"] >= 15]
        ranks = [Fraction(t["midrank"]) for t in big]
        print(
            "independent mean midrank",
            float(mean(Fraction(t["independent_midrank"]) for t in big)),
        )
        print(
            "rows, enumerated, mean midrank",
            len(big),
            sum(t["population"] == t["trials"] for t in big),
            float(mean(ranks)),
        )
    assert sum(r["h"] >= 15 for r in base + extra) >= 100


if __name__ == "__main__":
    report()
