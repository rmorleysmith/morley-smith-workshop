import sympy as sp
iota = sp.Matrix([[-1, 0, 0, 1, 1, -1], [0, -1, 0, 1, 1, 0], [0, 0, -1, -2, -1, 1], [1, 0, 0, 1, 0, -1], [0, 1, 0, 1, 1, -1], [0, 0, 1, -2, -1, 1]])
K = 4*iota.inv()
print('K', K.tolist())
nu = sp.Matrix([2,2,1,2,2,1])
print('nu^T iota', (nu.T*iota).tolist())
# find a with K = a nu^T mod 4: nu_2 = 1 so a = column 2 of K mod 4
a = K[:,2].applyfunc(lambda x: x % 4)
R = K - a*nu.T
assert all(x % 4 == 0 for x in R)
C = R/4
print('a', a.T.tolist(), 'C', C.tolist())
# check
assert K == a*nu.T + 4*C
# pf and wedge Gram check of form identities using symbols
w = sp.symbols('w0:6')
W = sp.Matrix(w)
v = iota*W
S = sp.Matrix([[4,0,2],[0,4,2],[2,2,3]])
tf = lambda y: sp.expand((y.T*S*y)[0])
N1 = tf(v[0:3,0]); N2 = tf(v[3:6,0])
pf = sp.expand(w[0]*w[5]-w[1]*w[4]+w[2]*w[3])
print('N1-N2', sp.factor(N1-N2), ' /pf =', sp.simplify((N1-N2)/pf))
G = sp.Matrix([[2,0,0,1],[0,2,0,1],[0,0,2,1],[1,1,1,2]])
PI=[0,0,0,1,1,2]; PJ=[1,2,3,2,3,3]
W2 = sp.Matrix(6,6, lambda k,l: G[PI[k],PI[l]]*G[PJ[k],PJ[l]] - G[PI[k],PJ[l]]*G[PJ[k],PI[l]])
print('W2', W2.tolist())
print('N1+N2 - 2 wTW2w', sp.expand(N1+N2 - 2*(W.T*W2*W)[0]))
