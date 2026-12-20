# The missing bound at the level prime

Write $p=N$, $m=v_p(B)>0$, $W=E^{(-q)}$ and $N_W$ for its conductor.
The [family results](../README.md) give
$L(W,1)/\Omega_W=B^2$, finite Ш, surjective residual image at every odd prime, $p$ included
(`ArithmeticFactors.image`), and Tamagawa product 4.
The missing inequality is $v_p(\#\text{Ш})\ge 2m$. This review adds no Lean input.

The note is by ChatGPT (20 December 2026). The summaries of the three sources and the deduction
in the second section are the note's reading of them and were not checked against the sources a
second time. The integer computations of the last section were repeated independently on the
same day in exact integer arithmetic, with the same values.

## Candidate results

* **Skinner, Theorem C, p. 173** ([Pacific J. Math. 283 (2016), 171–200](https://msp.org/pjm/2016/283-1/pjm-v283-n1-p10-p.pdf#page=5),
  published, read first-hand). For an elliptic curve over $\mathbb Q$, $p\ge3$ good ordinary
  or multiplicative, irreducible $W[p]$, and another multiplicative prime where
  $W[p]$ ramifies, nonzero central value gives the formula. Here the only
  multiplicative prime is $p$ (non-split). The prime $q$ is additive.
* **Banwait–Huang, Proposition 2.9(3)** ([ANTS XVII paper](https://www.antsxvii.org/papers/antsxvii-banwait_huang-paper.pdf#page=5),
  read first-hand, [listed as forthcoming](https://barindersbanwait.com/math/)).
  The case assumes semistable $E/\mathbb Q$, $(d,N_E)=1$, a quadratic twist
  $W=E^d$, $L(W,1)\ne0$, odd $p\nmid d$ multiplicative for $W$,
  irreducible $W[p]$, and a prime $\ell\ne p$ exactly dividing $N_W$ where $W[p]$ ramifies.
  The required second prime is absent.
* **Chan-Ho Kim, Theorem 1.8(1)–(3),(6)** ([Amer. J. Math. 148 (2026), 79–129](https://doi.org/10.1353/ajm.2026.a980769),
  published, [accepted text read first-hand](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-kim.pdf#page=7)).
  Kim assumes an elliptic curve $W/\mathbb Q$, $p\ge5$, surjective mod-$p$ image,
  Manin constant prime to $p$ (automatic for semistable reduction at $p$, §1.4.1),
  and finite vanishing order of the Kurihara collection.
  Part (6) also requires finite $\text{Ш}[p^\infty]$.

## A test with exactly 2m auxiliary primes

Kim’s §§1.2.2, 1.4 give $\tilde\delta_1=L(W,1)/\Omega_W=B^2\ne0$, so the collection has order zero.
Let $d_i$ be the minimum valuation at support size $i$, and $d_* = \min_i d_i$.
The following deduction is this note's and is not stated in Kim's paper.
By (6), $v_p(\#\text{Ш})=2m-d_*$. By (1) and (3) the dual of the $p$-primary
Selmer group is finite of length at most $2m$,
so at most $2m$ generators suffice. Its $2m$-th Fitting ideal is the unit ideal.
Part (2) identifies that ideal with $p^{d_{2m}-d_*}\mathbb Z_p$, hence $d_{2m}=d_*$.
On this reading the bound is **equivalent to the existence of a unit**
$\tilde\delta_n\bmod p$ with $n$ a product of exactly $2m$ distinct primes
$\ell\nmid pN_W$, $\ell\equiv1\pmod p$, $a_\ell(W)\equiv2\pmod p$.
Kim’s Conjecture 1.9 would give $d_*=v_p(4)=0$. It remains a conjecture.

## Test at level 17

Trial division gives prime $q=34487\equiv7\pmod8$, $n_{\rm twist}=8622$.
Euler’s criterion gives $(17/q)=-1$. Summing the negative Legendre symbol of
$4x^3-3x^2-2x-55$ gives $a_q(E)=-252$. Direct integer enumeration of
$v^tS_iv=q$ for [the two forms](../../TernarySplit/Q17Orders.lean) in the
cofactor boxes of radii $(110,45,45)$, $(78,63,45)$ gives $(318,284)$.
Thus $A=34$, $B=17$, $B^2=289$, $m=1$. Counting reduced primitive positive binary
forms gives $h(-34487)=195$, consistent with $318/6+284/2$. The same trace sum times
$(-q/\ell)$ gives $36,-32$ at the primes $1123,2687$, respectively.
Both qualify. Kim’s sum of plus modular symbols weighted by two discrete logs at
$n=1123\cdot2687$ is uncomputed. A zero there leaves other pairs open.
These integer checks are outside Lean.
