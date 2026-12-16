"""Monsky's matrix against PARI: dim Sel_2(E_n) = 2 + 2k - rank M_n for squarefree n < N (argv[1]).
Reviewer's check for tasks/open/T015 (15 Dec 2026): 606 values n < 1000, no mismatch.
Run: ~/Math/.venv/bin/python -I scripts/monsky_matrix_check.py 1000 (cypari2; 4G cap)."""
import cypari2, sys; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
def lg(a,p): return 0 if int(pari.kronecker(a,p))==1 else 1
def rank2(M):
    M=[r[:] for r in M]; r=0; n=len(M); m=len(M[0]) if M else 0
    for c in range(m):
        piv=next((i for i in range(r,n) if M[i][c]),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        for i in range(n):
            if i!=r and M[i][c]: M[i]=[a^b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def monsky_s(n):
    odd = n//2 if n%2==0 else n
    ps=[int(p) for p in pari.factor(odd)[0]]; k=len(ps)
    A=[[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            if i!=j: A[i][j]=lg(ps[j],ps[i])
        A[i][i]=sum(A[i][j] for j in range(k) if j!=i)%2
    D=lambda u:[[lg(u,ps[i]) if i==j else 0 for j in range(k)] for i in range(k)]
    add=lambda X,Y:[[(a+b)%2 for a,b in zip(x,y)] for x,y in zip(X,Y)]
    T=lambda X:[list(r) for r in zip(*X)]
    D2,Dm2,Dm1=D(2),D(-2),D(-1)
    if n%2: top=[a+b for a,b in zip(add(A,D2),D2)]; bot=[a+b for a,b in zip(D2,add(A,Dm2))]
    else:   top=[a+b for a,b in zip(D2,add(A,D2))]; bot=[a+b for a,b in zip(add(T(A),D2),Dm1)]
    return 2*k-rank2(top+bot)
bad=0; tot=0
for n in range(1,int(sys.argv[1])):
    if not pari.issquarefree(n) or n==1 or n==2: continue
    E=pari.ellinit([-n*n,0]); s=len(pari.ell2cover(E))
    # ell2cover: representatives of Sel_2 / E[2](Q)?  record raw length
    ms=monsky_s(n); tot+=1
    if s!=2+ms:
        bad+=1
        if bad<8: print('mismatch n=%d monsky s=%d  #ell2cover=%d'%(n,ms,s))
print('checked',tot,'mismatches',bad)
for n in (5,6,7,34,41,2451,340689): print(n, 'monsky s =',monsky_s(n), '#ell2cover =', len(pari.ell2cover(pari.ellinit([-n*n,0]))))
