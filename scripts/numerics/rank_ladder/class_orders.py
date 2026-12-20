"""Numerical orders via Artin factorisation and the Rankin series. No float assertions."""

import math
import sys

import numpy as np
from capitulation import CURVES, DEFAULT, P, additional

P.set_real_precision(19)
P("default(nbthreads,2)")
P("""diagjet(v,C)=my(L=lfuninit(lfuncreate([v,0,[0,0,1,1],2,C^2,1]),[0],2));
    [lfun(L,1),lfun(L,1,2)]""")
P("""dircoef(N,q,M,u,k,h,a)=my(b=vector(M),c=vector(M));
    for(i=1,#u,my(w=if(i==1,1,2*cos(2*Pi*(i-1)*k/h)));
       for(j=1,#u[i],b[u[i][j]]+=w));
    for(d=1,sqrtint(M), if(d%N, my(t=d*kronecker(-q,d));
       if(t,for(j=1,M\\d^2,c[j*d^2]+=t*b[j]*a[j])))); c""")


def norms(form, m):
    a, b, c = map(int, P.Vec(form)[:3])
    d = 4 * a * c - b * b
    u = np.arange(-math.isqrt(4 * c * m // d), math.isqrt(4 * c * m // d) + 1)
    res = []
    for v in range(math.isqrt(4 * a * m // d) + 1):
        x = u if v else u[u > 0]
        z = a * x * x + b * x * v + c * v * v
        res.extend(z[z <= m].tolist())
    return res


def diagnose(N, q, degree=None):
    h, cyc, gen, _ = P.quadclassunit(-q)
    h = int(h)
    if list(cyc) != [h]:
        raise ValueError("cyclic only")
    if degree is None:
        degree = h
    assert h % degree == 0
    m = 18 * N * q
    a = P.ellinit(CURVES[N]).ellan(m)
    u = [norms(P.qfbpow(gen[0], i), m) for i in range(h // 2 + 1)]
    order = 0
    for k in range(h // degree, h // 2 + 1, h // degree):
        v = P("dircoef")(N, q, m, u, k, h, a)
        y, z = map(float, P("diagjet")(v, N * q))
        flag = 0 if abs(y) > 1e-10 else 2 if abs(z) > 1e-10 else None
        print(
            N, q, k, "L, second derivative", y, z, "estimated order", flag, flush=True
        )
        if flag is None:
            return
        order += flag
    print("Numerical total", N, q, degree, order, flush=True)


if __name__ == "__main__":
    if "--additional" in sys.argv:
        for N, q, n in additional(sys.stdin):
            diagnose(N, q, n)
        sys.exit()
    for q in DEFAULT:
        diagnose(17, q)
    for n, q in [(73, 31), (89, 23), (113, 59)]:
        diagnose(n, q)
