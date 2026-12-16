"""Independent check of the 37b1 Heegner point over Q(sqrt(-7)) and of j(P) (15 Dec 2026, STRUCTURES 1.292)."""
import cypari2
gp = cypari2.Pari(); gp.allocatemem(10**9); gp.set_real_precision(50)
gp("E = ellinit([0,1,1,-23,-50]); K = nfinit(y^2+7); EK = ellinit([0,1,1,-23,-50], K);")
gp("s = Mod(y, y^2+7); P = [(-27 - s)/8, (-31 + 3*s)/16]; Pb = [(-27 + s)/8, (-31 - 3*s)/16];")
print("on curve:", gp("ellisoncurve(EK, P)"))
print("P + conj(P):", gp("elladd(EK, P, Pb)"))
print("order (0 = infinite):", gp("ellorder(EK, P)"))
print("height:", gp("ellheight(EK, P)"))
# twist by -7: rank 1 expected; the minus part P - Pb lies on E^(-7)
print("rank E^(-7) (ellrank):", gp("ellrank(ellinit(elltwist(E, -7)))")[:2])
print("D=-11 point on curve:", gp("K2=nfinit(y^2+11); s2=Mod(y,y^2+11); ellisoncurve(ellinit([0,1,1,-23,-50],K2), [(-65-5*s2)/18, (-95+10*s2)/27])"))
# j-invariants of the rational non-cuspidal points of X0(37): the curves of conductor 1225 with a 37-isogeny
CM_J = "[0,1728,-3375,8000,-32768,54000,287496,-884736,-12288000,16581375,-884736000,-147197952000,-262537412640768000]"
for j in ["-7*11^3", "-7*137^3*2083^3"]:
    print(j, "factor:", gp(f"factor({j})"), "a rational CM value:", gp(f"vecsearch(vecsort({CM_J}), {j})") != 0)
    assert gp(f"vecsearch(vecsort({CM_J}), {j})") == 0
assert gp("ellisoncurve(EK, P)") == 1 and gp("elladd(EK, P, Pb)") == gp("[Mod(8, y^2+7), Mod(18, y^2+7)]")
assert gp("ellorder(EK, P)") == 0
print("ALL CHECKS PASSED")
