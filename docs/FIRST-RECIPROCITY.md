# What the first reciprocity law must measure

[Two passes](TWO-PASSES.md) · [Sources at three](DEFINITE-SOURCES.md) · [The ring class coefficient](RING-CLASS-COEFFICIENTS.md) · [Ledger](STRUCTURES.md) §§1.349, 1.467–1.468, 1.470–1.471

The target is the conditional [`Model.signed_lower` and `Pair.signed_lower`](../tau-track/TauTrack/Corners/InertTwists/DefiniteFirstLaw.lean).
For a root divisible by $p$, two unit pairs with the stated local laws
force $p^2\mid\#\operatorname{Sel}_p(W/\mathbb Q)$. In the second
statement the scalars are the computed Brandt moments, the field has
discriminant $-q$ and the four conductor places lie over the indicated
rational primes. Constructing the classes is still an arithmetic problem.

## 1. What survives forgetting the maps?

At a place $v$ let $H_v$ denote the global classes satisfying the local
Kummer condition. If both maps and the target of `Comparison` may be chosen,
the sole condition on $a,b$ is $a=0\Rightarrow b\in H_v$. For $a\ne0$,
choose a linear functional taking $a$ to 1 and multiply it by $b$ before
projecting to the quotient by $H_v$.

[DefiniteForget](../tau-track/TauTrack/Corners/InertTwists/DefiniteForget.lean) proves this equivalence.
The old `Seed` at a unit value is equivalent to a nonzero class relaxed
at its raising place. Repeat that class at all four corners and choose
a functional detecting it. Changing one unit to another in `Square`
or `Responds` merely changes a unit witness. These abstractions remain
useful for the implications in [the two passes](TWO-PASSES.md). A full
converse to `Square.kernel` would also need the top class, exactness and
pairing conditions. Copying the same class into all four slots fails
when the three lower boundary values vanish and the top is a unit.

## 2. Fix the two axes

At a good depth-one Kolyvagin place $v$ put
$V_v=H^1(K_v,E[p])$ and $U_v=H^1_{\rm unr}(K_v,E[p])$.
[DefiniteComparison](../tau-track/TauTrack/Corners/InertTwists/DefiniteComparison.lean) proves that restriction
to inertia gives an injection from $V_v/U_v$. For global classes
membership of the localization in $U_v$ is precisely the local Kummer test.

Choose a continuous tame character $\chi_v$ normalized to 1 on a chosen
inertia element. Both parallel edges use this **same** choice.
For an edge $a\to b$ require $\operatorname{loc}_v a\in U_v$ and

$$
\left.\operatorname{loc}_v b\right|_{I_v}(i)
 = \chi_v(i)\,\Phi_\ell^{-1}
       (\operatorname{loc}_v a)(\mathrm{Fr}_{K_v})
 \quad(i\in I_v).
$$

Here $\Phi_\ell$ acts by rational Frobenius, transported to the local
torsion module. Evaluating at the chosen inertia element and using
injectivity of finite Frobenius evaluation proves `Axis.closed_iff`.
The outgoing class satisfies Kummer **if and only if the incoming
localization vanishes**. No global vanishing is needed.

## 3. Fix the signed coordinate at the raising place

At $t$, a [`Frame`](../tau-track/TauTrack/Corners/InertTwists/DefiniteBoundary.lean) fixes a representative
$e$ of sign $\delta$ with $[e]\ne0$ in $V_t/U_t$. It identifies the
chosen line by $z\mapsto z[e]$. The law `Reads` means exactly

$$[\operatorname{loc}_t c]=z[e].$$

The local Tate pairing supplies $u\in U_t$ pairing to 1 with $e$.
Pairing with $u$ reads back $z$. The identity in the quotient also
requires that the image lie on the specified line. A bare scalar
pairing would lose this requirement.

[`Law`](../tau-track/TauTrack/Corners/InertTwists/DefiniteReciprocity.lean) imposes this equation on all four
classes in a sheet, using the same $e$. The four right sides are the
root, the two singleton moments and the mixed moment. For `Pair.signed_lower`
the first three vanish by root normalization and the singleton symmetry.
The seed must satisfy these same equations and all four conductor edges.

For the first pair `Family.Realizes` requires sheets for both signs
outside a fixed finite exceptional set. In addition to the laws it
checks the away conditions, the vanishing of the top Frobenius reading
at the distinguished conductor place, and the opposite sign of the
three lower localizations at $t$. These are separate hypotheses.
The subsequent pairing argument uses actual local and global reciprocity.
`Model.realizes_unique` proves joint uniqueness of the four scalars
for fixed data. Rescaling the classes or changing the frames can still
change the answer. Their geometric origin and compatible orientations
must be established independently.

## 4. What is available at nonordinary three?

Use the 94-page author version of Naomi Sweeting's
[Kolyvagin's conjecture, bipartite Euler systems, and higher congruences of modular forms](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=7).
The finite construction in [§5.1.1 and Construction 5.1.2(1–2)](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=45)
allows odd $p\nmid N$, including $p=3$ when $a_3=0$. It assumes the
weight-two setting of §1.6, residual absolute irreducibility, (TW),
the split/inert factorization with squarefree $N^-$, conductor prime
to $N$ and odd inert signed raising primes away from the conductor
satisfying the $(j+2C)$ raising conditions. At three [the Taylor–Wiles condition in §4.3.3](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=36)
requires absolute irreducibility of the residual representation upon
restriction to $G_{\mathbb Q(\sqrt{-3})}$. The ordinary line at the
**raising prime** is distinct from ordinarity of the form at $p$.
See [the level-raising constant and residual checks](DEFINITE-SOURCES.md#3-arithmetic-inputs-behind-the-finite-argument).
The maps carry unit choices. The isomorphism on the inertia of the
positive filtration gives the first law for the undifferentiated CM points.

[§5.3.1 and Proposition 5.3.3(3)](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=50) exclude discriminants
$-3,-4$, use squarefree inert conductor prime to $Np$ and, for the
comparison, a non-Eisenstein maximal ideal in the indicated Hecke module.
They give the inverse-Frobenius formula on the chosen generator.
[Definition 5.3.4](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=51) passes to the finite derivatives.
[Proposition 5.3.13(2) and its proof](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=54) give the derivative
reciprocity in the patched setting. The proof uses finite identities
on an ultrafilter-large set of representatives. That quantifier alone
does not give our cofinite supply in both signs.

In particular, for 17 and 73 at three the finite construction is the
source for the local formulas. There is still a gap from it to a
normalized family on the chosen elliptic modules. It includes comparing
the modular representations and CM orbits, matching the generators
and units across conductors, and proving the extra local tests above.
[Theorem D](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=4) has additional hypotheses and is not the
justification for this nonordinary case.

## 5. First calculation at level 17

Here $p=3$, $h=11$, $x_{\rm hex}=2$ and $B=4x_{\rm hex}-h=-3$.
Use $(53,41)$ as the first pair and $(41,59)$ as the seed at 53.
In the [enumerator](../scripts/check-derived-pairs.py) the traces at
$41,53,59$ are $-6,6,-12$. All three primes are inert, each is $-1$
modulo three, and both signs satisfy the residual congruence.

1. At raising prime 53, fix a sign, a signed local frame and the two
   tame characters at 41 and 59. Compare the four CM classes of
   conductors $1,41,59,41\cdot59$ with the same specialization.
   In the enumerator's orientations the required tuple is $(0,0,0,1)$.
2. Check both parallel edges in each direction and the away conditions.
   These give a class relaxed at 53. This step uses just one raising prime.
3. For $(53,41)$ the tuple is $(0,0,0,2)$. For the two passes one needs
   both signs at the detecting primes and the additional local tests in §3.
   A single seed calculation would leave this requirement open.

This is the control with $3\nmid h$. At $-139$ the corresponding seed
is $(179,227)$ at 197, with $3\mid h$. Neither calculation uses the
class number of an auxiliary [split Heegner field](TRACE-STAGES.md).
