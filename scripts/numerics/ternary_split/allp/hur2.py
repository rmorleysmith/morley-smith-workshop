import itertools, collections
import numpy as np
iota = np.array([[-1, 0, 0, 1, 1, -1], [0, -1, 0, 1, 1, 0], [0, 0, -1, -2, -1, 1], [1, 0, 0, 1, 0, -1], [0, 1, 0, 1, 1, -1], [0, 0, 1, -2, -1, 1]])
S = np.array([[4,0,2],[0,4,2],[2,2,3]])
# find nu mod 4 with nu^T iota = 0 mod 4, nu of order 4
nus=[]
for nu in itertools.product(range(4), repeat=6):
    nu=np.array(nu)
    if np.all((nu@iota)%4==0) and np.any(nu%2==1): nus.append(nu)
print(nus[:4], len(nus))
nu = nus[0]
B=8
vecs=collections.defaultdict(list)
for y in itertools.product(range(-B,B+1), repeat=3):
    y=np.array(y); n=int(y@S@y)
    if n<=40: vecs[n].append(y)
for m in range(1,41):
    V=vecs[m]
    R=len(V)
    glued=sum(1 for u in V for w in V if (nu[:3]@u+nu[3:]@w)%4==0)
    # residues of nu_L.u mod 4
    res=collections.Counter(int(nu[:3]@u)%4 for u in V)
    print(m, R, glued, (glued/R**2 if R else None), dict(res))
