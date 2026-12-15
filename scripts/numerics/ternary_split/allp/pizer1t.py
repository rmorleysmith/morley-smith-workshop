import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quat import *
p,s,c,t = sp.symbols('p s c t')
l = 4*s+3
rel = sp.expand(c**2*p + 1 - l*t)
Gb = sp.groebner([rel], p, c, s, t, order='lex')
def red(e):
    e = sp.together(sp.expand(e))
    N, D = sp.fraction(e)
    N = sp.expand(N); D = sp.expand(D)
    # D should be const * l^m
    m = 0; DD = D
    while True:
        qq, rr = sp.div(DD, l, s)
        if rr == 0 and sp.degree(DD, s) > 0: DD = qq; m += 1
        else: break
    assert DD.free_symbols == set(), (D, DD)
    _, r = sp.reduced(N, list(Gb), p, c, s, t, order='lex')
    r = sp.expand(r)
    for _ in range(m):
        # need r = l * something modulo rel: try reduce r - l*X ... use substitution t*l -> c^2 p + 1 backwards
        qq, rr = sp.div(r, l, s)
        if rr != 0:
            # try adding multiple of rel to make divisible: rr is poly in p,c,t (s-free); rr = a*(c^2 p + 1) + ... ?
            a, rem = sp.div(rr, c**2*p+1, p)
            if rem != 0: return ('FAIL', e)
            # rr = a*(c^2p+1) = a*l*t
            qq = sp.expand(qq + a*t)
        r = qq
    return sp.expand(r / DD)
c1, c3 = -p, -l
h = sp.Rational(1,2)
mk = lambda *v: Q(c1, c3, list(v))
g = [mk(h,0,h,0), mk(0,h,0,h), mk(0,0,1/l,c/l), mk(0,0,0,1)]
G = sp.Matrix(4,4, lambda i,j: red(tr(g[i]*g[j].star())))
print('G =', G)
Gd = sp.expand(G.det()); print('detG red', red(Gd))
A = sp.Matrix(4,4, lambda i,j: red(G.adjugate()[i,j] / p))
print('A =', A)
print('GA check', [red(x) for x in (G*A)])
tau = [mk(0,1,0,1), mk(0,0,1,0), mk(0,0,-2*c*p/l, 2/l)]
S = sp.Matrix(3,3, lambda i,j: red(tr(tau[i]*tau[j].star())/2))
print('S =', S, 'det', red(S.det()))
iota = sp.zeros(6,6)
for kk in range(6):
    x, y = g[PI[kk]], g[PJ[kk]]
    L_ = coords_in(tau, uL(x,y), simp=red); R_ = coords_in(tau, uR(x,y), simp=red)
    for m in range(3): iota[m,kk] = L_[m]; iota[m+3,kk] = R_[m]
print('iota =', iota)
print('mult table')
for i in range(4):
    print([[red(z) for z in coords4(g, g[i]*g[j])] for j in range(4)])
