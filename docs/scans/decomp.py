from sympy import Matrix, Rational, divisor_sigma, symbols, linsolve
from fractions import Fraction
N=60
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b):
            if i+j<N: c[i+j]+=x*y
    return c
def V(a,d):
    c=[0]*N
    for i,x in enumerate(a):
        if i*d<N: c[i*d]=x
    return c
# theta
th=[0]*N
import math
for n in range(-10,11):
    if n*n<N: th[n*n]+=1
th2=mul(th,th)
ThK=[Fraction(x,4) for x in th2]
h=[32*x for x in mul(ThK,V(ThK,8))]   # 32*ThetaK(z)ThetaK(8z)
print("h",h[:12])
# eta(4z)^2 eta(8z)^2
def etaprod(exps):
    # prod over (d,e): prod_n (1-q^{dn})^e, times q^{sum d e/24}
    p=[0]*N; p[0]=1
    for d,e in exps:
        for n in range(1,N):
            if d*n>=N: break
            for _ in range(abs(e)):
                if e>0:
                    q=p[:]
                    for i in range(N-d*n): q[i+d*n]-=p[i]
                    p=q
    return p
p=etaprod([(4,2),(8,2)])
f=[0]+p[:N-1]
print("f",f[:30])
def sig(n): return int(divisor_sigma(n,1)) if n>0 else 0
def Ed(d):
    return [1-d if k==0 else -24*(sig(k)-(d*sig(k//d) if k%d==0 else 0)) for k in range(N)]
chi=lambda n: [0,1,0,-1][n%4]
e4=[chi(n)*sig(n) if n>0 else 0 for n in range(N)]
basis={'f':f,'E2':Ed(2),'E4':Ed(4),'E8':Ed(8),'E16':Ed(16),'E32':Ed(32),'e4':e4,'e4V2':V(e4,2)}
names=list(basis)
A=Matrix([[Rational(basis[k][i]) for k in names] for i in range(40)])
b=Matrix([Rational(h[i].numerator,h[i].denominator) for i in range(40)])
sol=A.solve_least_squares(b)
print(dict(zip(names,sol)), (A*sol-b).norm())
# T3 check
print("c via T3:", -(h[9]-13*h[1])/16)
# support of f mod 4
print(all(f[n]==0 for n in range(N) if n%4!=1))
