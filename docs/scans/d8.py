N=60
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j<N: c[i+j]+=x*y
    return c
def V(a,d):
    c=[0]*N
    for i,x in enumerate(a):
        if i*d<N: c[i*d]=x
    return c
t=[0]*N
for a in range(-9,10):
    for b in range(-9,10):
        n=a*a+2*b*b
        if n<N: t[n]+=1
# Theta_{-8} = t/2 ; h = 32*Theta(z)Theta(4z) = 8 t(z) t(4z)
h=[8*x for x in mul(t,V(t,4))]
print(h[:12], "c8 =", -(h[9]-13*h[1])/16)
from mpmath import mp, beta, mpf, sqrt, pi
mp.dps=20
varpi=beta(mpf(1)/4,mpf(1)/2)/2
c8=-(h[9]-13*h[1])/16
# (32/(8 pi^2)) sqrt8 L(f,1) L(f x chi_-8,1) = c8 <f,f>
print("L(E_2,1) predicted:", c8*varpi**2/(8*pi**2)*(8*pi**2)/(32*sqrt(8)*varpi/4), " varpi/(2 sqrt2) =", varpi/(2*sqrt(2)))
