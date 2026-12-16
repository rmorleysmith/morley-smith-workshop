import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
from fractions import Fraction as F
import itertools, sys

SA = [[8,-2,-4],[-2,19,1],[-4,1,39]]
SC = [[15,2,7],[2,20,-4],[7,-4,23]]
muA = [1,9,18]; muC = [5,13,27]; c = 8; q = 37

M = {
 'A': [[-1,0,0,1,0,5],[0,-1,0,0,-2,1],[0,0,-1,1,0,0],[1,0,0,0,-1,5],[0,1,0,0,-2,0],[0,0,1,1,0,1]],
 'B': [[1,1,1,0,-2,3],[1,-1,0,0,1,1],[0,0,-1,-1,-1,1],[0,-1,-2,1,-1,0],[0,1,0,1,2,-1],[1,0,1,0,1,-2]],
 'C': [[-1,0,0,1,0,-3],[0,-1,0,-1,2,1],[0,0,-1,-2,0,1],[1,0,0,1,-1,-3],[0,1,0,0,2,0],[0,0,1,-2,1,1]],
 'D': [[1,0,1,0,-1,-3],[0,0,-2,1,0,0],[0,1,-1,0,2,1],[1,0,0,0,1,3],[0,0,2,1,-1,-1],[0,1,0,0,-2,-1]],
}
S = {'A': (SA,SA), 'B': (SA,SC), 'C': (SC,SC), 'D': (SC,SC)}
mus = {'A': muA+muA, 'B': muA+muC, 'C': muC+muC, 'D': muC+[-x for x in muC]}
kap = {'A': -148, 'B': 148, 'C': 148, 'D': -148}
G = {
 'A': [[2,0,1,1],[0,4,-1,-2],[1,-1,10,1],[1,-2,1,20]],
 'B': [[4,1,-1,-1],[1,6,-3,2],[-1,-3,8,4],[-1,2,4,14]],
 'C': [[2,1,0,1],[1,8,1,4],[0,1,10,-2],[1,4,-2,12]],
 'D': [[4,-1,-1,0],[-1,4,2,1],[-1,2,6,-2],[0,1,-2,20]],
}
pI = [0,0,0,1,1,2]; pJ = [1,2,3,2,3,3]

def wedge2(g):
    return [[g[pI[a]][pI[b]]*g[pJ[a]][pJ[b]] - g[pI[a]][pJ[b]]*g[pJ[a]][pI[b]] for b in range(6)] for a in range(6)]

def inv(A):
    n = len(A)
    M_ = [[F(x) for x in row] + [F(int(i==j)) for j in range(n)] for i,row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col,n) if M_[r][col] != 0)
        M_[col], M_[piv] = M_[piv], M_[col]
        pv = M_[col][col]
        M_[col] = [x/pv for x in M_[col]]
        for r in range(n):
            if r != col and M_[r][col] != 0:
                f = M_[r][col]
                M_[r] = [x - f*y for x,y in zip(M_[r], M_[col])]
    return [row[n:] for row in M_]

def matmul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def vecmul(v, A):
    return [sum(v[i]*A[i][j] for i in range(len(v))) for j in range(len(A[0]))]

def tf(Sm, y):
    return sum(Sm[i][j]*y[i]*y[j] for i in range(3) for j in range(3))

def lean_mat(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"

def lean_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

out = {}
for X in 'ABCD':
    iota = M[X]
    S1, S2 = S[X]
    lam = [S1[0][0], S1[1][1], S1[2][2], S2[0][0], S2[1][1], S2[2][2]]
    mu = mus[X]
    Ki = inv(iota)
    K = [[74*x for x in row] for row in Ki]
    assert all(x.denominator == 1 for row in K for x in row)
    K = [[int(x) for x in row] for row in K]
    assert matmul(K, iota) == [[74*int(i==j) for j in range(6)] for i in range(6)]
    assert matmul(iota, K) == [[74*int(i==j) for j in range(6)] for i in range(6)]
    # lam iota = 2 * l2, mu iota = 37 * l37
    li = vecmul(lam, iota); mi = vecmul(mu, iota)
    assert all(x % 2 == 0 for x in li), (X, li)
    assert all(x % 37 == 0 for x in mi), (X, mi)
    l2 = [x//2 for x in li]; l37 = [x//37 for x in mi]
    # decomposition K_i = 37 a_i lam + 2 b_i mu + 74 C_i
    avec = []; bvec = []; Cm = []
    for i in range(6):
        Krow = K[i]
        found = None
        for a in range(2):
            for b in range(37):
                r = [Krow[j] - 37*a*lam[j] - 2*b*mu[j] for j in range(6)]
                if all(x % 74 == 0 for x in r):
                    found = (a, b, [x//74 for x in r]); break
            if found: break
        assert found, (X, i)
        avec.append(found[0]); bvec.append(found[1]); Cm.append(found[2])
    # sq quotients
    def quot(Sm, m_):
        Qm = [[Sm[i][j] - c*m_[i]*m_[j] for j in range(3)] for i in range(3)]
        assert all(x % 37 == 0 for row in Qm for x in row), (X, Qm)
        return [[x//37 for x in row] for row in Qm]
    Q1 = quot(S1, mu[:3]); Q2 = quot(S2, mu[3:])
    # check forms on random p
    W = wedge2(G[X])
    import random
    for _ in range(200):
        p = [random.randint(-9,9) for _ in range(6)]
        v = [sum(iota[i][j]*p[j] for j in range(6)) for i in range(6)]
        N1 = tf(S1, v[:3]); N2 = tf(S2, v[3:])
        Wp = sum(p[i]*W[i][j]*p[j] for i in range(6) for j in range(6))
        pf = p[0]*p[5] - p[1]*p[4] + p[2]*p[3]
        assert N1 + N2 == 2*Wp, X
        assert N1 - N2 == kap[X]*pf, X
    out[X] = dict(iota=iota, K=K, lam=lam, mu=mu, l2=l2, l37=l37, a=avec, b=bvec, C=Cm, Q1=Q1, Q2=Q2)
    print(X, 'K', lean_mat(K))
    print(X, 'a', avec, 'b', bvec)
    print(X, 'C', lean_mat(Cm))
    print(X, 'l2', l2, 'l37', l37, 'Q1', Q1, 'Q2', Q2)

# LDL for S - I
def ldl(Sm):
    A = [[F(Sm[i][j]) - (1 if i==j else 0) for j in range(3)] for i in range(3)]
    L = [[F(0)]*3 for _ in range(3)]; D = [F(0)]*3
    for j in range(3):
        D[j] = A[j][j] - sum(L[j][k]**2*D[k] for k in range(j))
        L[j][j] = 1
        for i in range(j+1,3):
            L[i][j] = (A[i][j] - sum(L[i][k]*L[j][k]*D[k] for k in range(j)))/D[j]
    return L, D
for nm, Sm in (('SA',SA),('SC',SC)):
    L, D = ldl(Sm)
    print(nm, 'D', D)
    for j in range(3):
        coeffs = [L[i][j] for i in range(3)]
        import math
        den = 1
        for x in coeffs: den = den*x.denominator//math.gcd(den, x.denominator)
        print(nm, j, [int(x*den) for x in coeffs])

import json
json.dump(out, open(OUT + '/glue37_data.json','w'))
