import cypari2
pari = cypari2.Pari()
# Cremona a-invariants (elldata is not installed); conductor and a_2 printed as a check
curves = {"11a1": [0, -1, 1, -10, -20], "19a1": [0, 1, 1, -9, -15], "67a1": [0, 1, 1, -12, -21], "109a1": [1, -1, 0, -8, -7]}
for lab, a in curves.items():
    E = pari.ellinit(a)
    b2, b4, b6 = E[5], E[6], E[7]
    f = pari("4*x^3") + b2 * pari("x^2") + 2 * b4 * pari("x") + b6
    g = pari.polredabs(f)
    print(lab, a, "conductor", pari.ellglobalred(E)[0], "a2", pari.ellap(E, 2),
          "| 2-division cubic", f, "| polredabs", g, "| field disc", pari.nfdisc(g))
