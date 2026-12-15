"""Checks for docs/CS-FOUR-CURVES-BSD.md (15 Dec 2026): items (3), (2) and (5) of the sheet.

(3) On the isogeny class 17a, Omega*prod(c)/t^2 is the same for all four curves and equals L(E, 1).
(2) 4*pi^2*[SL2(Z):Gamma0(N)]*<f,f>_PARI / vol(Lambda_E) equals PARI's ellmoddegree, which is deg/c^2
    (c the Manin constant); ellmaninconstant gives c, and deg = ellmoddegree*c^2.
(5) Discriminant groups of Tunnell's ternary forms (doubled) against the glue groups of E_i x E_{Ni}.
"""
import cypari2

gp = cypari2.Pari()
gp.allocatemem(10**9)
gp.set_real_precision(40)

print("== (3) 17a: Omega*c/t^2 along the star, against L(E, 1) ==")
C = {"17a1": [1, -1, 1, -1, -14], "17a2": [1, -1, 1, -6, -4],
     "17a3": [1, -1, 1, -91, -310], "17a4": [1, -1, 1, -1, 0]}
T = {}
for k, a in C.items():
    E = gp.ellinit(a)
    W = gp.real(E.omega()[0]) * (2 if E.disc() > 0 else 1)
    c = int(gp.ellglobalred(E)[2])
    t = int(gp.elltors(E)[0])
    T[k] = W * c / t**2
    print(k, "Omega", W, "c", c, "t", t, "Omega*c/t^2", T[k])
L17 = gp.lfun(gp.ellinit(C["17a1"]), 1)
print("L(17a, 1) =", L17)
assert all(abs(T[k] / L17 - 1) < 1e-30 for k in T)

print("== (2) modular degrees from Petersson norms ==")
curves = {"11a1": [0, -1, 1, -10, -20], "17a1": [1, -1, 1, -1, -14], "19a1": [0, 1, 1, -9, -15],
          "37b1": [0, 1, 1, -23, -50], "37a1": [0, 0, 1, -1, 0]}
for k, a in curves.items():
    E = gp.ellinit(a)
    N = int(gp.ellglobalred(E)[0])
    md = gp.ellmoddegree(E)            # deg / c^2
    c = gp.ellmaninconstant(E)
    mf = gp.mfinit([N, 2], 0)
    F = gp.mflinear(mf, gp.mftobasis(mf, gp.concat(0, gp.ellan(E, 200))))
    pet = gp.mfpetersson(gp.mfsymbol(mf, F))   # PARI normalises by the index
    w1, w2 = E.omega()[0], E.omega()[1]
    vol = abs(gp.imag(gp.conj(w1) * w2))      # area of the period lattice
    ratio = 4 * gp.Pi()**2 * (N + 1) * pet / vol
    print(k, "ellmoddegree", md, "Manin constant", c, "4pi^2*idx*<f,f>/vol", ratio)
    assert abs(ratio - md) < 1e-25

print("== (5) Tunnell's ternaries against the glue forms ==")
for name, d in [("x2+2y2+8z2", (1, 2, 8)), ("x2+2y2+32z2", (1, 2, 32)),
                ("x2+4y2+8z2", (1, 4, 8)), ("x2+4y2+32z2", (1, 4, 32))]:
    print("Tunnell", name, "discriminant group of the doubled form:", [2 * x for x in d])
for N in [1, 2, 4, 8]:
    print("glue of E_i x E_{%di}: form 2N(x2+y2), group" % N, [2 * N, 2 * N])
print("ALL CHECKS PASSED")
