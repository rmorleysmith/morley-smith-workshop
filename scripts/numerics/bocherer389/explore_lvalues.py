"""Exploration only (floating point, nothing asserted): numerical L(f, 1) and L'(f, 1) for the
newforms of level 389, and L(389a1 x chi_D, 1) for a few D.  Run:
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
      timeout 1800 ~/Math/.venv/bin/python -I explore_lvalues.py
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari('default(realprecision, 19)')
pari('mf = mfinit([389, 2], 0); B = mfeigenbasis(mf);')
n = int(pari('#B'))
for k in range(1, n + 1):
    d = int(pari(f'poldegree(mffields(mf)[{k}])'))
    Ls = pari(f'lfunmf(mf, B[{k}])')
    Ls = [Ls] if d == 1 else list(Ls)
    v0 = [abs(complex(pari.lfun(L, 1))) for L in Ls]
    v1 = [abs(complex(pari.lfun(L, 1, 1))) for L in Ls]
    print(f"orbit {k}: dim {d}: |L(f,1)| in [{min(v0):.3e}, {max(v0):.3e}], "
          f"|L'(f,1)| in [{min(v1):.3e}, {max(v1):.3e}]")
E = pari.ellinit([0, 1, 1, -2, 0])
for D in (-3, -4, -7, -8, -15, -20, -23, -24, -39, -40):
    if int(pari.kronecker(D, 389)) == -1:
        Et = pari.elltwist(E, D)
        print(f"389a1 x chi_{D}: L(1) = {float(pari.lfun(Et, 1)):.6f}, rank sign {int(pari.ellrootno(Et))}")
