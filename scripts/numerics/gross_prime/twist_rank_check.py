"""PARI cross-check (to look, not asserted in Lean): the twists E ⊗ χ_{-q} at the generated
levels have analytic rank > 0 exactly where the Lean files prove L(f ⊗ χ_{-q}, 1) = 0
(Σ ψ_i e_i(-q) = 0). Run: ~/Math/.venv/bin/python -I twist_rank_check.py"""
import cypari2
pari = cypari2.Pari()
pari.allocatemem(10**9)
cases = {11: [0, -1, 1, -10, -20], 17: [1, -1, 1, -1, -14], 19: [0, 1, 1, -9, -15], 67: [0, 1, 1, -12, -21], 73: [1, -1, 0, 4, -3], 89: [1, 1, 0, 4, 5], 109: [1, -1, 0, -8, -7], 113: [1, 1, 1, 3, -4]}
zeros = {(11, -47), (11, -103), (19, -23), (19, -83), (67, -83), (67, -131), (109, -59), (109, -67)}
import re
for p, lab in cases.items():
    E = pari.ellinit(lab)
    out = []
    for q in range(7, 132):
        if all(q % k for k in range(2, q)) and q % 4 == 3 and q != p and pari.kronecker(-q, p) == -1:
            Et = pari.ellinit(pari.elltwist(E, -q))
            r = int(pari.ellanalyticrank(Et)[0])
            out.append((q, r))
            assert (r > 0) == ((p, -q) in zeros), (p, q, r)
    print(p, "rank(E) =", int(pari.ellanalyticrank(E)[0]), out)
