"""Modular degrees (to look): sizes a Honda-route modularity proof would face. Run under systemd-run."""
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
for lab, a in [("389a1", [0, 1, 1, -2, 0]), ("5077a1", [0, 0, 1, -7, 6]), ("19a1 x chi_-23", [0, 1, 1, -4937, 140415])]:
    E = pari.ellinit(a)
    print(lab, "modular degree", pari.ellmoddegree(E))
print("dim S_2(Gamma_0(5077)) =", pari.mfdim([5077, 2], 1), "; dim S_2(Gamma_0(389)) =", pari.mfdim([389, 2], 1))
