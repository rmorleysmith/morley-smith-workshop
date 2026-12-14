from mpmath import mp, mpf, mpc, pi, exp, gamma, sqrt, quad, nsum, inf, beta, richardson
mp.dps=30
varpi = beta(mpf(1)/4, mpf(1)/2)/2
print("varpi", varpi)
target = varpi**2/(8*pi**2)
print("target <f,f> =", target, " (pi^2/2)<f,f> =", pi**2/2*target, " varpi^2/16 =", varpi**2/16)
# Theta_K(z) = 1/4 + sum r(n) q^n = theta(z)^2/4
def theta(z):
    q=exp(1j*pi*z)  # theta(z)=sum q^{n^2}, q=e^{2 pi i z} => e^{i pi z n^2 *2}
    s=mpc(1)
    n=1
    while True:
        t=exp(2j*pi*z*n*n)
        if abs(t)<mpf(10)**(-35): break
        s+=2*t; n+=1
    return s
def ThK(z): return theta(z)**2/4
def slash1(F,g,z):
    a,b,c,d=g
    return F((a*z+b)/(c*z+d))/(c*z+d)
w=mpc('0.3','0.9')
lhs=sum(slash1(ThK,(1,0,j,1),w) for j in range(4))
print("sum_j ThK|[1,0;j,1](w) - ThK(w/4):", abs(lhs-ThK(w/4)))
# full trace check weight 2: g(z)=ThK(z)ThK(32z)
z=mpc('0.013','0.05')
g=lambda z: ThK(z)*ThK(32*z)
tr=sum(g(z/(32*j*z+1))/(32*j*z+1)**2 for j in range(4))
print("trace - ThK(z)ThK(8z):", abs(tr-ThK(z)*ThK(8*z)))
# L(psi^2,2) via smoothed sum over primary alpha = a+bi, alpha ≡ 1 mod (2+2i)
def primary(a,b):
    # a+bi ≡ 1 mod (2+2i): a odd, b even, a+b ≡ 1 mod 4
    return a%2==1 and b%2==0 and (a+b)%4==1
def smooth(X):
    R=int((45*X)**0.5)+2
    s=mpf(0)
    for a in range(-R,R+1):
        for b in range(-R,R+1):
            if primary(a,b):
                n=a*a+b*b
                if n<=45*X:
                    s+= mpf(a*a-b*b)/mpf(n)**2*exp(-mpf(n)/X)
    return s
vals=[smooth(X) for X in (200,400,800,1600)]
# Richardson for expansion in 1/X
import itertools
def rich(v):
    v=list(v); k=1
    while len(v)>1:
        v=[(2**k*v[i+1]-v[i])/(2**k-1) for i in range(len(v)-1)]; k+=1
    return v[0]
L2=rich(vals)
print("L(psi^2,2) ~", L2, " varpi^2/8 =", varpi**2/8, " => <f,f> = L/pi^2 ~", L2/pi**2)
