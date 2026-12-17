"""Exact certificate data for the lattice index at levels 67, 73, 89, 109, 113.
Every inequality is asserted in exact rational arithmetic, with the same definitions as Certify.lean."""
import math, sys
from fractions import Fraction as F
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9); pari.set_real_precision(40)

PI_LO, PI_HI = F(3141592, 10**6), F(3141593, 10**6)
def expTaylor(y): return 1 + y + y**2/2 + y**3/6 + y**4/24 + y**5/120 + y**6/720 + y**7/5040
def expErr(y): return abs(y)**8 * F(9, 322560)
def expHi(y): return expTaylor(y) + expErr(y)
def expLo(y): return expTaylor(y) - expErr(y)
def up(q, d): return F(math.ceil(q*d), d)
def dn(q, d): return F(math.floor(q*d), d)
def cubicEval(b,g,d,x): return 4*x**3 + b*x**2 + g*x + d
def cubicHi(b,g,d,a,bb):
    c=(a+bb)/2; w=(bb-a)/2
    return cubicEval(b,g,d,c) + abs(12*c**2+2*b*c+g)*w + max(12*c+b,0)*w**2 + 4*w**3
def cubicLo(b,g,d,a,bb):
    c=(a+bb)/2; w=(bb-a)/2
    return cubicEval(b,g,d,c) - abs(12*c**2+2*b*c+g)*w + min(12*c+b,0)*w**2 - 4*w**3
def piecesOK(b,g,d,a,L):
    for (bb,s) in L:
        if not (a < bb and 0 < s and 0 < cubicLo(b,g,d,a,bb) and cubicHi(b,g,d,a,bb) <= s**2): return False
        a = bb
    return True
def piecesSum(a,L):
    t=F(0)
    for (bb,s) in L: t += (bb-a)/s; a = bb
    return t
def piecesEnd(a,L): return L[-1][0] if L else a
def tailOK(b,g,d,bb,s,C,t):
    return (s < bb and 4 <= C and 0 <= 12*bb+b and 0 <= 12*bb**2+2*b*bb+g and 0 < cubicEval(b,g,d,bb)
            and 12*bb+b <= 3*C*(bb-s) and 12*bb**2+2*b*bb+g <= 3*C*(bb-s)**2
            and cubicEval(b,g,d,bb) <= C*(bb-s)**3 and 0 < t and C*(bb-s) <= t**2)
def sqrt_up(q, den):
    s = F(math.ceil(math.sqrt(q)*den), den)
    while s*s < q: s += F(1, den)
    return s
def upperSum(a, M, ql, qh):
    return sum(((a(m)*qh**m) if a(m) >= 0 else (a(m)*ql**m))/m for m in range(1, M+1))

def kron(D, m): return int(pari.kronecker(D, m))

def pieces_cert(b,g,d, rho=4, Bend=6):
    import numpy as np
    roots = np.roots([4,float(b),float(g),float(d)]); e = max(r.real for r in roots if abs(r.imag)<1e-9)
    a0 = F(math.ceil((e + 1e-6)*10**6), 10**6)
    bend = F(Bend)
    out=[]
    def rec(a, bb, depth):
        Lo, U = cubicLo(b,g,d,a,bb), cubicHi(b,g,d,a,bb)
        if (Lo > 0 and U <= rho*Lo) or depth > 40:
            assert Lo > 0
            out.append((a,bb,U)); return
        m = F(round(float((a+bb)/2)*10**7), 10**7)
        if not (a < m < bb): m = (a+bb)/2
        rec(a,m,depth+1); rec(m,bb,depth+1)
    rec(a0, bend, 0)
    L = [(bb, sqrt_up(U, 10**4)) for (a,bb,U) in out]
    assert piecesOK(b,g,d,a0,L)
    C = F(4); q2 = 12*bend+b; q1 = 12*bend**2+2*b*bend+g; q0 = cubicEval(b,g,d,bend)
    dd = F(math.ceil(max(float(q2)/12, math.sqrt(float(q1)/12), (float(q0)/4)**(1/3))*10**4)+1, 10**4)
    while not (3*C*dd >= q2 and 3*C*dd**2 >= q1 and C*dd**3 >= q0): dd += F(1,10**4)
    s = bend - dd; t = sqrt_up(C*dd, 10**4)
    assert tailOK(b,g,d,bend,s,C,t)
    return a0, L, s, C, t

def level_cert(N, ainv, D0, M, beta, gamma, delta, Bend):
    E = pari.ellinit(ainv)
    an = [0] + [int(x) for x in pari.ellan(E, M)]
    a = lambda m: kron(D0, m) * an[m]
    Np = N * D0 * D0
    xl = dn(2*PI_LO/F(math.sqrt(Np)), 10**9)
    while not xl**2*Np <= 4*PI_LO**2: xl -= F(1,10**9)
    xh = up(2*PI_HI/F(math.sqrt(Np)), 10**9)
    while not 4*PI_HI**2 <= xh**2*Np: xh += F(1,10**9)
    assert 0 < xl <= xh <= 1
    qh = up(expHi(-xl), 10**9); ql = dn(expLo(-xh), 10**9); rh = up(expHi(-(xl/2)), 10**9)
    u = up(1/xl, 10**4)
    assert expHi(-xl) <= qh and ql <= expLo(-xh) and 0 <= ql and expHi(-(xl/2)) <= rh < 1 and 1 <= u*xl
    US = upperSum(a, M, ql, qh)
    T = 4*u*rh**(M+1)/(1-rh)
    Bq = 2*US + T
    sq = sqrt_up(F(abs(D0)), 10**4)
    a0, L, s, C, t = pieces_cert(F(beta),F(gamma),F(delta), Bend=Bend)
    Om = 2*piecesSum(a0, L) + 4/t
    assert Om > 0 and sq*Bq < 2*Om, (float(sq*Bq), float(2*Om))
    print(f"N={N} D0={D0} M={M} bound sqrt|D|L <= {float(sq*Bq):.5f}, 2*Om_lo = {float(2*Om):.5f}, pieces {len(L)}", file=sys.stderr)
    return dict(xl=xl, xh=xh, ql=ql, qh=qh, rh=rh, u=u, sq=sq, a0=a0, L=L, s=s, C=C, t=t, M=M)

LEVELS = {
  89: ([1,1,0,4,5], -3, 100, -5, 16, -20, 3),
  113: ([1,-2,0,4,-7], -3, 110, 7, 16, 28, 5),
  67: ([0,1,1,-12,-21], -4, 120, -4, -48, 83, 6),
  73: ([1,-1,0,4,-3], -7, 222, 3, 16, 12, 4),
  109: ([1,-1,0,-8,-7], -11, 348, 3, -32, 28, 8),
}
def q(x):
    x = F(x)
    return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"
def qraw(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else f"{x.numerator}"

if __name__ == '__main__':
    # Recompute and assert every certificate (exact rational arithmetic).
    for N, (ainv, D0, M, b, g, d, Bend) in LEVELS.items():
        level_cert(N, ainv, D0, M, b, g, d, Bend)
    print("all certificates verified")
