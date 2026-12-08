import cypari2
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
for name, pol in [("L", 'x^4 - x^3 + 3*x^2 + x - 1'),
                  ("K", 'x^8 - 4*x^7 + 7*x^6 - 7*x^5 + 7*x^4 - 7*x^3 + 2*x^2 + x - 1'),
                  ("K'", 'x^8 - x^7 + x^6 - 2*x^5 - x^4 - 2*x^3 + x^2 - x + 1')]:
    nf = pari.nfinit(pari(pol))
    for p in [2, 3, 5, 11]:
        dec = pari.idealprimedec(nf, p)
        print(name, p, [(int(P[2]), int(P[3])) for P in dec])  # (e, f)
    print(name, "roots of unity", pari.nfrootsof1(nf)[0])
# E over L: torsion, and an L-function order at s=1 (may be slow)
nfL = pari.nfinit(pari('x^4 - x^3 + 3*x^2 + x - 1'))
EL = pari.ellinit([0, -1, 1, -10, -20], nfL)
print("E(L) torsion", pari.elltors(EL)[0] if hasattr(pari,'elltors') else None)
print("conductor norm", pari.idealnorm(nfL, pari.ellglobalred(EL)[0]))
import signal
def handler(s, f): raise TimeoutError
signal.signal(signal.SIGALRM, handler); signal.alarm(400)
try:
    Lf = pari.lfuncreate(EL)
    print("analytic order at 1", pari.lfunorderzero(Lf, -1, 64))
except TimeoutError:
    print("lfun timed out")
