import sympy as sp
from itertools import combinations
# quaternion algebra H[c1,0,c3]: i^2=c1, j^2=c3, k=ij, k^2=-c1 c3, ij=-ji
class Q:
    def __init__(s, c1, c3, v): s.c1, s.c3, s.v = c1, c3, [sp.nsimplify(x) if not isinstance(x, sp.Basic) else x for x in v]
    def __add__(s, o): return Q(s.c1, s.c3, [a+b for a, b in zip(s.v, o.v)])
    def __sub__(s, o): return Q(s.c1, s.c3, [a-b for a, b in zip(s.v, o.v)])
    def __rmul__(s, r): return Q(s.c1, s.c3, [r*a for a in s.v])
    def __mul__(s, o):
        if not isinstance(o, Q): return Q(s.c1, s.c3, [a*o for a in s.v])
        c1, c3 = s.c1, s.c3
        a1,b1,cc1,d1 = s.v; a2,b2,cc2,d2 = o.v
        # Mathlib QuaternionAlgebra mul with c2=0
        return Q(c1, c3, [sp.expand(a1*a2 + c1*b1*b2 + c3*cc1*cc2 - c1*c3*d1*d2),
                          sp.expand(a1*b2 + b1*a2 - c3*cc1*d2 + c3*d1*cc2),
                          sp.expand(a1*cc2 + cc1*a2 + c1*b1*d2 - c1*d1*b2),
                          sp.expand(a1*d2 + d1*a2 + b1*cc2 - cc1*b2)])
    def star(s): return Q(s.c1, s.c3, [s.v[0], -s.v[1], -s.v[2], -s.v[3]])
    def nrd(s): return sp.expand((s*s.star()).v[0])
    def __repr__(s): return str(s.v)
def tr(x): return 2*x.v[0]
def uL(x, y): return x*y.star() - y*x.star()
def uR(x, y): return x.star()*y - y.star()*x
PI = [0,0,0,1,1,2]; PJ = [1,2,3,2,3,3]
def coords_in(basis3, u, simp=sp.simplify):
    # solve sum y_m basis3[m] = u in imaginary coords
    M = sp.Matrix([[basis3[m].v[r] for m in range(3)] for r in (1,2,3)])
    assert sp.simplify(u.v[0]) == 0
    sol = M.LUsolve(sp.Matrix([u.v[r] for r in (1,2,3)]))
    return [simp(x) for x in sol]
def coords4(basis4, u):
    M = sp.Matrix([[basis4[m].v[r] for m in range(4)] for r in range(4)])
    sol = M.LUsolve(sp.Matrix(u.v))
    return [sp.simplify(x) for x in sol]
