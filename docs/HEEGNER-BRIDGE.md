# The Heegner bridge: Heegner points on X₀(N) without the level

Lean folder: `tau-track/TauTrack/HeegnerBridge/` (seven files, 2102 lines, branch
`deep/heegner-bridge`). Date of all searches recorded below: 14 December 2026.

The target is `TauTrack.Kolyvagin.RingClassHeegnerPoints` (`Kolyvagin/Main.lean`), the system of
Heegner points over the ring class tower with conditions (S1)–(S5), which
`Heegner/Level11HeegnerSystem.lean` constructs for 11a1 and class-number-one fields. This document
records a construction of the same objects in which the level N is a parameter. The level enters
through one structure, `ModularBridge N W`; everything else is a theorem about the pair of
functions (j(τ), j(Nτ)) and the modular polynomials at singular moduli.

## 0. Construction sheet

### Objects

| Object | Lean name | Meaning |
|---|---|---|
| Fricke involution | `fricke N τ` | τ ↦ −1/(Nτ) on ℍ |
| Fibre of X₀(N) → X(1) | `orbitVal N F τ : Fin (N+1) → ℂ` | F(τ), F(w_N(τ+b)/N)), b < N: the values of F at the N + 1 points above j(τ) |
| Trace | `trace N F τ` | sum of `orbitVal` |
| Function class 𝓕_N(R) | `IsGamma0Fn N R F` | F holomorphic on ℍ, Γ₀(N)-invariant, F and F∘w_N meromorphic at i∞ with Laurent q-coefficients in R |
| Second coordinate | `jN N τ = j(Nτ)` | member of 𝓕_N(ℤ) with `j` |
| Rational expression | `RatExpr N F` | D, G₀…G_N ∈ ℚ[X] with D(j) = disc of the fibre of j_N and F·D(j) = Σ G_a(j) j_N^a |
| CM value | `RatExpr.cmValue E c c'` | (Σ G_a(x) y^a)/D(x) ∈ K[f] at x = j(c), y = j(c') |
| Heegner hypothesis | `HeegnerPrime K N` | two ideals 𝔫, 𝔫' of 𝓞_K of norm N |
| Classes | `H.cls hK f hNf`, `H.cls'` | classes of 𝔫, 𝔫' in Pic(O_f), N ∤ f |
| Heegner point | `IsHeegnerPoint hK ψ H f hNf c τ` | j(τ) = j(c) and j(Nτ) = j([𝔫]c) |
| Value at a Heegner point | `heegnerValue hK ψ H f E hNf c` | element of K[f] |
| Bridge | `ModularBridge N W` | x, y ∈ 𝓕_N(ℚ) with the Weierstrass equation of W |
| Points | `B.point … c ∈ W(K[f])`, `B.pointC τ ∈ W(ℂ)` | Heegner points on the curve |

### Maps and which lemma gives what

| Step | Statement | Source |
|---|---|---|
| Γ₀(N)\SL₂(ℤ) has N + 1 cosets, represented by 1 and w_N-twisted shifts | `index_Gamma0_prime`, `cosetOf_bijective` | TauCeti `Gamma0_index_eq_prod_factorization` |
| trace of F ∈ 𝓕_N(R) is a polynomial in j over R | `exists_aeval_j_eq_trace` | TauCeti `exists_aeval_j_eq` (weakly holomorphic level-one functions with coefficients in R are R[j]); Laurent expansions of τ ↦ F((τ+b)/N) from TauCeti `laurentQExpansion_comp_toGLReal_smul` |
| F·D(j) = Σ G_a(j) s^a for a second function s of the class | `exists_rational_expression` | Vandermonde matrix of the fibre of s times its adjugate; no division, no Newton identities |
| j, j_N ∈ 𝓕_N(ℤ) | `isGamma0Fn_j`, `isGamma0Fn_jN` | TauCeti `exists_laurentQExpansion_j_coeff_eq_intCast`, `laurentQExpansion_pnat_mul` |
| values at CM points lie in K[f]; Artin action | `RatExpr.psi_value`, `RatExpr.artin_value` | corpus `MainTheoremCM`: `psi_jRCF`, `ringClassArtinEquiv_jRCF`, `cmSign` |
| \|ker(Pic O_{fp} → Pic O_f)\| = p − χ_K(p) | `natCard_ker_mapPic` | TauCeti `card_pic_intAddMulOrder_mul_index_eq`; argument of corpus `finrank_ringClassFieldOf_mul_unitIndex` with general χ |
| roots of Φ_p(j(c), Y) | `nodup_roots_modularPolyAt_jPic` | corpus `evalModularPoly_jPic_conductor_lower`, `evalModularPoly_jPic_picClass`, `jPic_injective`; TauCeti `eq_of_isRoot_hilbertClassPolynomial` |
| j_N separates the fibre at CM points | `injective_orbitVal_jN_of_jPic`, `injective_orbitVal_heegner` | previous row and `roots_cyclicIsogenyPolynomial` |
| Heegner points exist | `exists_heegnerTau` | Φ_N(j(c), j([𝔫]c)) = 0 and `exists_tau_of_evalModularPoly_eq_zero` |
| Hecke orbit = Galois orbit | `hecke_orbit_isHeegnerPoint`, `sum_hecke_eq_sum_fibre`, `sum_hecke_eq_sum_heegnerTau` | three applications of the root count |
| (S1) and the Galois action | `ModularBridge.equation_heegner`, `ModularBridge.artin_smul_point` | the above |
| (S2) in W(ℂ) | `ModularBridge.sum_pointC_fibre` | the above and the Hecke relation of the parametrisation |
| w_N on Heegner points | `isHeegnerPoint_fricke` | `j_comp_fricke`, `jN_comp_fricke`, [𝔫][𝔫'] = 1 |

### What is missing (details in §7)

1. An instance of `ModularBridge` at a concrete level (fields `hx`, `hy`: the q-expansions of x, y
   at both cusps).
2. The passage from `ModularBridge.sum_pointC_fibre` (a statement in W(ℂ)) to the field `trace`
   of `RingClassHeegnerPoints` (a statement in W(K[s]) with `groupRingAct` and `liftedNorm`).
3. (S5), (S4), (S3).
4. The degenerate conductors: f with [𝔫] = [𝔫'] in Pic(O_f).

## 1. The idea

At level 11 the corpus identifies Heegner points by lattices: a point of X₀(11) is a pair
(Λ, Λ' ⊂ Λ of index 11), a Heegner point is (𝔞, 𝔫⁻¹𝔞), and the Hecke orbit is computed by
classifying sublattices of index q (`Level11HeegnerSystem.lean` §3.2, about 760 lines), the fibre
of X₀(11) → X(1) is separated by explicit rational functions J₁, J₂ of (X, Y) (§3.3, about 700
lines), and the Hecke orbit is matched with the Picard fibre in §4.1 (about 700 lines).

The route taken here uses neither lattices nor explicit equations. A point of X₀(N) above a given
j-value is determined by the value of j_N = j(N·) whenever j_N takes N + 1 distinct values on the
fibre. At a singular modulus j(c), c ∈ Pic(O_f), these N + 1 values are the roots of
Φ_N(j(c), Y), and the corpus already knows enough roots:

* j(c̃) for every class c̃ of Pic(O_{fN}) above c (`evalModularPoly_jPic_conductor_lower`),
  N − χ_K(N) of them;
* j([𝔭]c) for every prime ideal 𝔭 of norm N prime to f (`evalModularPoly_jPic_picClass`).

Under the Heegner hypothesis χ_K(N) = 1, so the first family has N − 1 members and the second has
two, j([𝔫]c) and j([𝔫']c). If [𝔫] ≠ [𝔫'] in Pic(O_f) these are N + 1 distinct numbers (singular
moduli of different discriminants are different, `jPic_ne_jPic_mul`; `jPic` is injective), a monic
polynomial of degree N + 1 has at most N + 1 roots, and therefore all roots are simple. The same
count identifies the Hecke orbit at an inert prime q: Φ_q(j(c), Y) has q + 1 roots and the fibre of
Pic(O_{fq}) → Pic(O_f) has q + 1 elements.

The whole theory is therefore carried by one lemma (`nodup_roots_modularPolyAt_jPic`): if
`p + 1 ≤ |S| + |ker(Pic O_{fp} → Pic O_f)|` for a set S of classes c' with Φ_p(j(c), j(c')) = 0,
then Φ_p(j(c), Y) has simple roots and they are exactly j(c'), c' ∈ S, and j(c̃), c̃ ↦ c.

## 2. The class of functions (`Trace.lean`, `Rationality.lean`)

```lean
structure IsGamma0Fn (R : Type*) [CommRing R] [Algebra R ℂ] (F : ℍ → ℂ) : Prop where
  mdiff : MDiff F
  inv : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ
  mer : MeromorphicAt (cuspFunction 1 F) 0
  coeff : laurentQExpansion 1 F ∈ coeffSeries R
  mer_fricke : MeromorphicAt (cuspFunction 1 (F ∘ fricke N)) 0
  coeff_fricke : laurentQExpansion 1 (F ∘ fricke N) ∈ coeffSeries R

theorem exists_aeval_j_eq_trace (hN : N.Prime) (hF : IsGamma0Fn N R F) :
    ∃ P : R[X], ∀ τ, aeval (j τ) P = trace N F τ

theorem exists_rational_expression {F s : ℍ → ℂ}
    (hN : N.Prime) (hF : IsGamma0Fn N R F) (hs : IsGamma0Fn N R s) :
    ∃ (D : R[X]) (G : Fin (N + 1) → R[X]), ∀ τ : ℍ,
      aeval (j τ) D = (Matrix.vandermonde (orbitVal N s τ)).det ^ 2 ∧
      ∀ i, orbitVal N F τ i * aeval (j τ) D =
        ∑ a : Fin (N + 1), aeval (j τ) (G a) * orbitVal N s τ i ^ (a : ℕ)
```

The class is closed under sums, products and constants (`IsGamma0Fn.add`, `.mul`, `.const`,
`.pow`), is stable under w_N (`IsGamma0Fn.fricke`) and under extension of the coefficient ring
(`IsGamma0Fn.baseChange`), and contains j and j_N over ℤ. The trace of F over the fibre is
invariant under SL₂(ℤ) (`trace_smul`), holomorphic, and its expansion at i∞ is the sum of the
expansion of F and of the N translates of the expansion of F∘w_N in q^{1/N}; the fractional powers
cancel and what remains has coefficients in R. The coefficients of the expansions of F∘w_N at the
other cusp are therefore part of the definition: they are what makes the trace rational, and no
cyclotomic descent is needed.

For `exists_rational_expression`: let V = (s_i^a) be the Vandermonde matrix of the fibre of s and
c the vector with F_i = Σ_a c_a s_i^a. Then (VᵀV) c = VᵀF, the entries of VᵀV are the traces of
s^{a+b} and those of VᵀF are the traces of F·s^a, all polynomials in j over R by the trace
theorem. Multiplying by the adjugate of VᵀV gives D·c = adj(VᵀV)·VᵀF with D = det(VᵀV) =
det(V)², and no division has been performed.

## 3. Values at CM points (`CMValues.lean`)

For F ∈ 𝓕_N(ℚ), `IsGamma0Fn.ratExpr` chooses a `RatExpr N F` with s = j_N. For classes c, c' of
Pic(O_f), `E.cmValue hK ψ f c c'` is the element (Σ_a G_a(x) y^a)/D(x) of the ring class field
`ringClassFieldOf K f`, x = `jRCF c`, y = `jRCF c'`.

```lean
theorem RatExpr.psi_value {c c'} {τ : ℍ} (hj : j τ = jPic K hK ψ f c)
    (hjN : jN N τ = jPic K hK ψ f c') (hD : aeval (jPic K hK ψ f c) E.D ≠ 0) :
    psiRCF ψ f (E.cmValue hK ψ f c c') = F τ

theorem RatExpr.artin_value (g c c') :
    ringClassArtinEquiv (intAddMulOrder K f) g (E.cmValue hK ψ f c c') =
      E.cmValue hK ψ f (star hK ψ f g c) (star hK ψ f g c')
```

Here `star g c` is `g * c` or `g⁻¹ * c` according to `cmSign`, the sign convention of the corpus
form of the main theorem of complex multiplication. Shimura reciprocity for every function of the
class is thus the statement that the coefficients D, G_a are rational.

## 4. Roots of modular polynomials at singular moduli (`Roots.lean`)

```lean
theorem natCard_ker_mapPic {p : ℕ} [Fact p.Prime] (hpf : ¬ p ∣ f)
    (hunit : f ≠ 1 ∨ (discr K ≠ -4 ∧ discr K ≠ -3)) :
    (Nat.card (conductorOrderHom hK f p).mapPic.ker : ℤ) =
      p - fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) p

theorem nodup_roots_modularPolyAt_jPic {p : ℕ} [Fact p.Prime] (c : Pic (intAddMulOrder K f))
    (S : Finset (Pic (intAddMulOrder K f)))
    (hS : ∀ c' ∈ S, evalModularPoly p (jPic K hK ψ f c) (jPic K hK ψ f c') = 0)
    (hcard : p + 1 ≤ S.card + Nat.card (conductorOrderHom hK f p).mapPic.ker) :
    (modularPolyAt p (jPic K hK ψ f c)).roots.Nodup ∧
      ∀ y : ℂ, evalModularPoly p (jPic K hK ψ f c) y = 0 →
        (∃ c' ∈ S, y = jPic K hK ψ f c') ∨
          ∃ c' : Pic (intAddMulOrder K (f * p)),
            (conductorOrderHom hK f p).mapPic c' = c ∧ y = jPic K hK ψ (f * p) c'
```

Corollaries: `sub_one_le_natCard_ker_mapPic` (the kernel has at least p − 1 elements),
`natCard_ker_mapPic_of_inert` (p + 1 elements at an inert prime),
`injective_orbitVal_jN_of_jPic`.

## 5. Heegner points and the Hecke orbit (`Heegner.lean`)

```lean
theorem exists_heegnerTau (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) :
    ∃ τ : ℍ, IsHeegnerPoint hK ψ H f hNf c τ

theorem injective_orbitVal_heegner (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (discr K ≠ -4 ∧ discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c) {τ : ℍ}
    (hj : j τ = jPic K hK ψ f c) : Function.Injective (orbitVal N (jN N) τ)

theorem psi_heegnerValue (hNf) (hunit) (hnd) (c) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (heegnerValue hK ψ H f E hNf c) = F τ

theorem artin_heegnerValue (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (heegnerValue hK ψ H f E hNf c) =
      heegnerValue hK ψ H f E hNf (RatExpr.star hK ψ f g c)

theorem hecke_orbit_isHeegnerPoint (hqf : ¬ q ∣ f) (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q) (hunit) (hnd) (c) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (A : FixedDetMatrix (Fin 2) ℤ (q : ℤ))
    (hA : A.val 1 0 = 0) :
    ∃ c' : Pic (intAddMulOrder K (f * q)), (conductorOrderHom hK f q).mapPic c' = c ∧
      IsHeegnerPoint hK ψ H (f * q) hNfq c' (toGLReal _ A • τ)

theorem sum_hecke_eq_sum_fibre … (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (E : RatExpr N F) :
    ∑ A ∈ primitiveReps (q : ℤ), F (toGLReal _ A • τ) =
      ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        RatExpr.psiRCF ψ (f * q) (heegnerValue hK ψ H (f * q) E hNfq c')
```

Proof of `hecke_orbit_isHeegnerPoint`, for A = (a b; 0 d) of determinant q and τ a Heegner point
for c:

1. Φ_q(j(τ), j(Aτ)) = 0, and the roots of Φ_q(j(c), Y) are the j(c̃), c̃ ↦ c (root count with
   S = ∅, kernel of order q + 1). So j(Aτ) = j(c') with c' ↦ c.
2. N·(Aτ) = A'·(Nτ) with A' = (a Nb; 0 d) (`exists_scaleGL_smul_toGLReal_smul`), so
   Φ_q(j(Nτ), j(N·Aτ)) = 0 and j(N·Aτ) = j(c'') with c'' ↦ [𝔫]c.
3. Φ_N(j(Aτ), j(N·Aτ)) = 0, and the roots of Φ_N(j(c'), Y) are j([𝔫]c'), j([𝔫']c') and singular
   moduli of conductor fqN (root count with S = {[𝔫]c', [𝔫']c'}). The last kind is excluded by the
   discriminant, and c'' = [𝔫']c' is excluded by pushing down to Pic(O_f), where it gives
   [𝔫]c = [𝔫']c. Hence c'' = [𝔫]c'.

The map A ↦ c' is injective because the roots of Φ_q(j(c), Y) are simple, and surjective by
counting (`card_primitiveReps`, `card_fibre_mapPic`).

## 6. The bridge (`Bridge.lean`, `Points.lean`)

```lean
structure ModularBridge (N : ℕ) [NeZero N] (W : WeierstrassCurve ℚ) where
  x : ℍ → ℂ
  y : ℍ → ℂ
  hx : IsGamma0Fn N ℚ x
  hy : IsGamma0Fn N ℚ y
  equation : ∀ τ : ℍ, (W⁄ℂ).toAffine.Equation (x τ) (y τ)

theorem ModularBridge.equation_heegner (hNf) (hunit) (hnd) (c : Pic (intAddMulOrder K f)) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Equation (B.X hK ψ H f hNf c) (B.Y hK ψ H f hNf c)

theorem ModularBridge.artin_smul_point (hNf) (hunit) (hnd) (g c : Pic (intAddMulOrder K f)) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        B.point hK ψ H f hNf hunit hnd c =
      B.point hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c)

theorem ModularBridge.sum_pointC_fibre (hqf) (hinert) (hNf) (hNfq) (hunit) (hnd) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ), B.pointC (toGLReal _ A • τ) = a • B.pointC τ)
    (c : Pic (intAddMulOrder K f)) :
    ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        B.pointC (heegnerTau hK ψ H (f * q) hNfq c') =
      a • B.pointC (heegnerTau hK ψ H f hNf c)

theorem isHeegnerPoint_fricke (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hNf) (c) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    IsHeegnerPoint hK ψ H.swap f hNf (H.cls hK f hNf * c) (fricke N τ)
```

**Scope of the structure.** The fields `hx`, `hy` ask that x and y be holomorphic on ℍ, that is,
that the fibre of the parametrisation φ : X₀(N) → W above the origin be supported on the cusps.
This holds when φ has degree one (N = 11, 17, 19, where X₀(N) is the curve) and for 37a1 (degree
two, trivial rational torsion, so both cusps map to the origin). For a general curve the class
`IsGamma0Fn` is to be enlarged to functions with poles on ℍ; the trace argument is unchanged away
from the poles.

**Which fields are proved at which level.** No instance of `ModularBridge` is constructed in this
folder. At level 11 the functions `X0Eleven.X`, `X0Eleven.Y` satisfy `mdiff`, `inv`, `mer`, `coeff`
by private lemmas of `Heegner/Level11Kronecker.lean` (`mdiff_X`, `X_smul`,
`meromorphicAt_cuspFunction_X`, `map_XSeries` and the same for Y, over ℤ[1/30]); the fields
`mer_fricke`, `coeff_fricke` (the expansions at the cusp 0) are not in the corpus in this form
(grep `fricke` in `Heegner/Level11*.lean`: boundedness at the second cusp only, see §9).

**Hypotheses of the theorems, each a true statement not containing the conclusion.**

* `H : HeegnerPrime K N`: two ideals of norm N.
* `hunit : f ≠ 1 ∨ (discr K ≠ -4 ∧ discr K ≠ -3)`: the units of O_f are ±1.
* `hnd : H.cls hK f hNf ≠ H.cls' hK f hNf`: the non-degeneracy of the conductor f.
* `hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime`.
* `hHecke` in `sum_pointC_fibre`: the parametrisation intertwines T_q with multiplication by a;
  for the modular parametrisation a = a_q (Eichler–Shimura; the cusp i∞ is fixed by T_q with
  multiplicity q + 1).
* `hmul` in `isHeegnerPoint_fricke`: 𝔫𝔫' = (N).

**Non-degeneracy.** Since [𝔫][𝔫'] = 1 (`HeegnerPrime.cls_mul_cls'`), `hnd` says [𝔫]² ≠ 1 in
Pic(O_f). It passes from f to fq (`cls_ne_cls'_mul`), so it holds at every conductor as soon as
[𝔫]² ≠ 1 in the class group of K. The script `scripts/numerics/heegner_bridge_nondegenerate.py`
(exact arithmetic, two independent tests) lists the first fundamental discriminants with this
property:

| N | first non-degenerate D (class number) |
|---|---|
| 11 | −39 (4), −68 (4), −79 (5), −83 (3) |
| 17 | −47 (5), −55 (4), −83 (3), −87 (6) |
| 19 | −31 (3), −56 (4), −59 (3), −71 (7) |
| 37 | −47 (5), −71 (7), −83 (3), −95 (8) |

For a field of class number one or two the conductor one is degenerate, and so are small
conductors; for large conductors non-degeneracy is automatic: a generator of 𝔫² ∩ O_f other than
±N is an element of O_f ∖ ℤ of norm N², which forces f²|D| ≤ 4N². (At level 11 the corpus uses
f ≥ 13 and treats the conductor one by explicit data, `HeegnerBase11.τ₁`, `HeegnerBase11.yK`.)
This bound is not yet a Lean lemma.

## 7. What remains for `RingClassHeegnerPoints`

**(S1)** `y s hs` is `B.point` of the trivial class at the conductor `kolyvaginConductor s`; requires `hnd` at each of
these conductors, hence [𝔫]² ≠ 1 in Cl(K) with the present lemmas, and the identification of
`kolyvaginConductor s` with the products f·q.

**(S2)** `ModularBridge.sum_pointC_fibre` is the relation in W(ℂ). To reach the field `trace`:
(i) the map W(K[fq]) → W(ℂ) induced by `psiRCF` is injective and sends `B.point c'` to
`B.pointC (heegnerTau c')` (from `psi_X`, `psi_Y`; at level 11 this is the private
`mapPointToC` with its cast lemmas); (ii) the fibre of Pic(O_{fq}) → Pic(O_f) is the orbit of one
class under the kernel, and the Artin map turns the sum over the kernel into
`groupRingAct (liftedNorm ℤ (ringClassGen …) (q + 1))` (at level 11: private, §4.2 of
`Level11HeegnerSystem.lean`); (iii) the hypothesis `hHecke` with a = `frobeniusTraceAt W q`, the
Eichler–Shimura relation of the parametrisation, which is the level-specific analytic input.

**(S5)** y_K := Σ_{γ ∈ Gal(K[1]/K)} γ • y_∅ is Galois-invariant by `artin_smul_point` and descends
to W(K).

**(S4)** `isHeegnerPoint_fricke` gives the action of w_N on Heegner points. Still needed: complex
conjugation, F(−τ̄) = conj F(τ) for F ∈ 𝓕_N(ℚ) and conj j(c) = j(c⁻¹); and the bridge relation
P∘w_N = ε·P + T₀ with T₀ torsion.

**(S3)** The Kronecker congruence Φ_q(X, Y) ≡ (X^q − Y)(X − Y^q) mod q applied to the pair
(j, j_N) and transported to x, y through `RatExpr`; at level 11 this is `Level11Kronecker.lean` and
§5 of the system file (about 870 lines), written for X₀(11).

**Degenerate conductors.** When [𝔫] = [𝔫'] in Pic(O_f) the pair (j, j_N) takes the same values
at the Heegner points for 𝔫 and for 𝔫'. A second function separates them: h = Δ(N·)/Δ, with
h∘w_N = N⁻¹²·h⁻¹, a member of 𝓕_N(ℤ[1/N]). `exists_rational_expression` accepts any s of the
class, so F is expressed through (j, h) in the same way; what is then needed is the simple-root
statement for the fibre of h at a Heegner point, which the root count of Φ_N does not give.

**Instances.** For N = 17, 19 the corpus (`BSDLadder/X0Seventeen.lean`, `X0Nineteen.lean`,
`Curve17a1.lean`, `Curve19a1.lean`, STRUCTURES 1.260) has the curves and the weight-two forms.
A bridge needs x, y as quotients of forms of level N with rational expansions at both cusps and
the Weierstrass equation as a q-series identity (Sturm bound), then `hHecke`. With the present
lemmas the first field for 17a1 is K = ℚ(√−47), for 19a1 K = ℚ(√−31), for 37a1 K = ℚ(√−47); the
class-number-one fields (17: D = −8, −19, −43, −67; 19: D = −8, −67; 37: D = −7, −11) need the
degenerate case at conductor one.

**For a Kolyvagin conclusion** at a new level, beyond the system: surjectivity of ρ̄_p
(`LargeImage/`), the local condition (`Unramified/`), and y_K ∉ pE(K), which at level 11 came from
`Index11/`.

## 8. Restated corpus declarations

The following private declarations were restated and re-proved in general form (no existing file
was edited):

| Here | Private original |
|---|---|
| `shiftMat`, `shiftMat_mem_reps`, `infMat`, `infMat_mem_reps` | `matShift`, `matInfty` of `Heegner/ModularPolynomialKronecker.lean`; `matFin`, `matInf` of `Level11Kronecker.lean` |
| `T_mem_Gamma0`, `periodic_of_Gamma0_inv` | same names in `Level11Kronecker.lean` (level 11 → N) |
| `natCard_pic_mul_prime`, `natCard_ker_mapPic` | `natCard_ker_mapPic_mul` of `Level11HeegnerSystem.lean` (inert → any prime) |
| `primitiveReps_eq_image_orbitMat`, `card_primitiveReps` | `primitiveReps_prime_eq`, `card_primitiveReps_prime` of `Level11Kronecker.lean`; here by counting roots of Φ_N instead of a classification of matrices |
| `mem_integralIdealsPrimeTo_of_absNorm` | `N11_mem_primeTo` of `Level11HeegnerSystem.lean` (11 → N, generator → ideal of norm N) |

## 9. Searches (14 December 2026)

* `grep -rn "j_surjective\|surjective_j"` in `tau-track/TauTrack` and
  `.lake/packages/TauCeti`: no hit. Surjectivity of j is not used; `exists_j_eq_jPic` obtains a
  point of ℍ from `isRoot_hilbertClassPolynomial_iff` and `singularModulus_mk`.
* `find .lake/packages/TauCeti/TauCeti/NumberTheory/ModularForms -iname "*trace*"`: `Integral/Trace`,
  `Petersson/Trace`, `HeckeSlash/Trace`, `Norm/Trace`, `LevelOne/TraceFormula/*`. These are traces
  of modular forms between levels or trace formulas; `grep -rln "exists_aeval_j_eq"` finds its
  uses only in `Heegner/ModularPolynomialKronecker.lean` and in this folder. The trace of a
  function of level N with a ring of coefficients is new here.
* `grep -rln "Gamma0" Mathlib | xargs grep -l "[tT]race"`: `NumberTheory/ModularForms/Cusps.lean`
  only (no trace to level one).
* `grep` for `meromorphicAt_cuspFunction_` in TauCeti: `_add`, `_mul`, `_const`,
  `_comp_toGLReal_smul`, `_pnat_mul`, `_pos_real_smul`; no finite-sum version (done by induction).
* `grep` for the class-number step: `card_pic_intAddMulOrder_mul_index_eq` (TauCeti),
  `finrank_ringClassFieldOf_mul` (corpus, inert primes only).
* `grep -n "fricke"` in `Heegner/Level11*.lean`: six private lemmas of `Level11Kronecker.lean`: two
  matrix identities and four boundedness statements at the second cusp; no q-expansion of X∘w₁₁
  or Y∘w₁₁.

## 10. Background

Gross, *Heegner points on X₀(N)* (recalled): Heegner points as triples (O, 𝔫, [𝔞]), the action
of Gal(K[f]/K), of w_N and of the Hecke operators. Shimura reciprocity for modular functions with
rational q-expansions (recalled). The argument of this folder replaces the moduli description by
the count of roots of Φ_p at singular moduli; it was written for this corpus and is not a port of
either source.
