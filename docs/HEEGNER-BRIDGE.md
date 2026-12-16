# The Heegner bridge: Heegner points on X₀(N) without the level

Lean folder: `tau-track/TauTrack/HeegnerBridge/` (thirteen files, branch `deep/heegner-bridge`). Date of all searches recorded below: 14 December 2026.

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
| F(−τ̄) = conj F(τ) on 𝓕_N(ℚ) | `IsGamma0Fn.apply_J_smul` | TauCeti `hasSum_laurentQExpansion`; identity theorem on ℍ |
| conj j(c) = j(u) ⟹ conj j(ac) = j(a⁻¹u) | `conj_jPic_mul` | `res_conjGal_ringClassFieldOf` (dihedral relation), `ringClassArtinEquiv_jRCF` |
| complex conjugation on Heegner points | `isHeegnerPoint_J_smul` | the two rows above |
| (S4) | `conj_systemPoint` | `mapPointCoeffToC_conjPoint`, `ModularBridge.FrickeRelation` |

### Status against `RingClassHeegnerPoints` (details in §8 and §9)

| Field | Status |
|---|---|
| `y` (S1) | `systemPoint`, level-free |
| `trace` (S2) | `trace_systemPoint`, level-free, from the Hecke relation `hHecke` |
| `trace_y_empty` (S5) | `exists_yK`, `heegnerYK`, level-free |
| `frob_cong` (S3) | argument `hfrob` of `ringClassHeegnerPointsOfFricke` (task T007) |
| `τ₀`, `τ₀_not_mem`, `σ'`, `t`, `isOfFinAddOrder_t`, `conj_y` (S4) | `complexConj`, `conjSigma`, `conjTorsion`, `conj_systemPoint` (§12), from the Fricke relation `ModularBridge.FrickeRelation` |

Also open: an instance of `ModularBridge` at a concrete level (task T005 for 19 and 17), with its
Fricke relation, and the degenerate conductors, f with [𝔫] = [𝔫'] in Pic(O_f); these satisfy
f²|D| ≤ 4N² (`cls_ne_cls'_of_lt`, §12), so there are finitely many.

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
(grep `fricke` in `Heegner/Level11*.lean`: boundedness at the second cusp only, see §11).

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

(Written before `Transport.lean` and `System.lean`; (S1), (S2), (S5) below are now done, see §8,
and the plan for (S4) is refined in §9.)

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

## 8. The system over the Kolyvagin conductors (`Transport.lean`, `System.lean`)

**Transport.** `mapPointToC W K L φ : ((W⁄K)⁄L)(L) →+ (W⁄ℂ)(ℂ)` applies a ring homomorphism
φ : L →+* ℂ to the coordinates; it is `Affine.Point.mapAlong φ` followed by the cast along
`((W⁄K)⁄L).map φ = W⁄ℂ` (a ring homomorphism out of ℚ is unique), so no ℚ-algebra structure on L
enters and the map is the same term in every context. `mapPointCoeffToC W K ψ` is its form on
`(W⁄K).PointCoeff`; both are injective, and `mapPointCoeffToC_incl` identifies the composite with
the inclusion E(L) → E(Kˢ) of `abelianGaloisLevel`.

```lean
theorem mapPointToC_point (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf) (hunit)
    (hnd) (c : Pic (intAddMulOrder K f)) {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (B.point hK ψ H f hNf hunit hnd c) = B.pointC τ

theorem sum_pow_smul_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
    (hf_eq : f_s = f * q) (hqf : ¬ q ∣ f) (hinert) (hNf) (hNfs) (hunit) (hunit_s) (hnd) (hnd_s)
    (a : ℤ) (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ), B.pointC (toGLReal _ A • τ) =
      a • B.pointC τ)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f q))).ker)
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ H f_s hNfs hunit_s hnd_s 1) =
      a • B.pointC (heegnerTau hK ψ H f hNf 1)
```

The powers σ, σ², …, σ^{q+1} correspond under the Artin map to the q + 1 elements of the kernel of
Pic(O_{fq}) → Pic(O_f), and `ModularBridge.sum_pointC_fibre` evaluates the sum.

**The system.** With `kolyvaginConductor s = ∏_{ℓ ∈ s} q_ℓ`:

```lean
theorem HeegnerPrime.not_isPrime_span (H : HeegnerPrime K N) (hK : Module.finrank ℚ K = 2) :
    ¬ (Ideal.span {(N : 𝓞 K)}).IsPrime
theorem not_dvd_kolyvaginConductor (H : HeegnerPrime K N)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) : ¬ N ∣ kolyvaginConductor s
theorem cls_ne_cls'_of_one (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (f : ℕ)
    [NeZero f] (hNf : ¬ N ∣ f) : H.cls hK f hNf ≠ H.cls' hK f hNf

def systemPoint (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point

theorem trace_systemPoint (hN1) (hnd1)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (s) (q) (hq : q ∈ s) :
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _ (liftedNorm ℤ (ringClassGen hK hdiscr … s q)
          (kolyvaginPrime K W p B₁ q + 1)) (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q))

theorem exists_basePointCoeff_eq_incl_sum (WK : WeierstrassCurve K)
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    [Fintype (AbelianGal K L)] (P : (WK⁄L).toAffine.Point) :
    ∃ yK : WK.toAffine.Point, WK.basePointCoeff yK =
      (abelianGaloisLevel WK L).incl (∑ γ : AbelianGal K L, γ • P)

def heegnerYK … : (W⁄K).toAffine.Point            -- chosen by `exists_yK`
def ringClassHeegnerPointsOf (σ₀) (hgood) (ε : ℤ) (hN1) (hnd1) (hHecke) (hfrob) (τ₀) (hτ₀)
    (σ') (t) (ht) (hconj) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1)
```

`not_dvd_kolyvaginConductor` needs no hypothesis on the bad set: a Kolyvagin prime is inert and
N, carrying an ideal of norm N, is not. (S5) is pure Galois descent: the trace of a point of
E(L) is invariant, hence in the image of E(K) (TauCeti `mem_H0_pointCoeff_iff`). The arguments
`hfrob`, `τ₀`, `hτ₀`, `σ'`, `t`, `ht`, `hconj` of `ringClassHeegnerPointsOf` are the fields
`frob_cong`, `τ₀`, `τ₀_not_mem`, `σ'`, `t`, `isOfFinAddOrder_t`, `conj_y` stated for
`systemPoint`; they are (S3) and (S4), not yet derived from the bridge.

**The form of the Hecke relation asked of an instance.** For every Kolyvagin place q away from
the bad set, with ℓ its rational prime:
`∑ A ∈ primitiveReps (ℓ : ℤ), B.pointC (A • τ) = frobeniusTraceAt W q.1.v _ • B.pointC τ` for all
τ ∈ ℍ. This is the Eichler–Shimura relation ∑_A P(Aτ) = a_ℓ(f)·P(τ) of the parametrisation
combined with a_ℓ(f) = ℓ + 1 − #W(𝔽_ℓ).

## 9. The remaining conditions

**(S4), a route without lattices.** (Carried out in §12; the root count of step (b) turned out to
be unnecessary: the dihedral relation alone identifies the class.) The field `conj_y` leaves σ'_s free, so only the following
is needed. (a) j(−τ̄) = conj j(τ) and the same for j_N, hence conj F(τ) = F(−τ̄) for F ∈ 𝓕_N(ℚ)
at points where D(j(τ)) ≠ 0, by `RatExpr.eq_value`. (b) The Hilbert class polynomial and Φ_N are
rational, so for a Heegner point τ of the trivial class, j(−τ̄) = j(u) and j_N(−τ̄) = j(u') with
Φ_N(j(u), j(u')) = 0; by the root count u' is [𝔫]u or [𝔫']u. (c) The dihedral relation
τ₀σ_gτ₀⁻¹ = σ_{g⁻¹} on Gal(K[f]/K) (`Kolyvagin/RingClassDihedral.lean`) applied to
j([𝔫]) = σ_{[𝔫]}^{±1} j(1) gives u' = [𝔫]⁻¹u = [𝔫']u: −τ̄ is a Heegner point for (𝔫', u).
(d) `isHeegnerPoint_fricke` makes w_N(−τ̄) a Heegner point for (𝔫, [𝔫']u), whose point is
σ'·y_s with σ' the Artin element of [𝔫']u. (e) A bridge relation P∘w_N = ε·P + T₀ with T₀ the
image of a rational torsion point then gives conj y_s = ε·σ'y_s + t_s. Also needed is the
restatement for W of the private §2 of the level-11 file: an embedding ψ of Kˢ compatible with σ₀
and the element of G_ℚ inducing complex conjugation (`embQ`, `embK`, `complexConjQ`, about 150
lines), and the compatibility of `conjPoint` with `mapPointCoeffToC`. Searches: `grep -rn` for
`j.*conj`, `neg_conj`, `negConj` in TauCeti `NumberTheory/ModularForms` and in `TauTrack/Heegner`
finds `negConj`, `X_negConj`, `Y_negConj` in `Level11JMap.lean` (level 11 only, through a private
lemma on forms with real q-expansion) and no statement for j; `grep` for `jPic` with `starRingEnd`
or `conj` in `MainTheoremCM.lean` finds nothing.

**(S3).** As in §7: the Kronecker congruence for Φ_q transported through `RatExpr`, the
integrality of the coordinates at primes above q, and the comparison with `ringClassRedAt`,
`ringClassFrobRedAt`. This is the largest block and has not been started in level-free form.

**Non-degeneracy for large conductors.** cls = cls' in Pic(O_f) means 𝔫² ∩ O_f is principal,
generated by α ∈ O_f of norm N²; if α ∈ ℤ then α = ±N and 𝔫² = (N) = 𝔫𝔫', so 𝔫 = 𝔫'; otherwise
α = a + fβ with β ∉ ℤ and N² = |α|² ≥ f²·Im(β)² ≥ f²|D|/4. A Lean proof needs the membership
criterion of `intAddMulOrder K f` and a lower bound for the imaginary part of a non-rational
integer of K (at level 11 this bound is the field `HeegnerBase11.hIm_lower`, supplied per field).

**Degenerate conductor one.** For a field of class number one or two the two Heegner points of
conductor one have the same (j, j_N); the root count cannot tell which of them a Hecke orbit of
conductor q lies above, and `hecke_orbit_isHeegnerPoint` uses `hnd` at f exactly there. A system
for such a field needs the base point as data, as at level 11 (a point τ₁ and y_K ∈ W(K)), and a
statement tying the Hecke orbit of τ₁ to the class of 𝔫 in Pic(O_q) that does not go through
conductor one: either the lattice description of the corpus, or a second function separating the
two points.

**The chain at level 11.** Recovering the existing system as an instance is not inexpensive:
(i) `IsGamma0Fn 11 ℚ X0Eleven.X` and `…Y` need the private q-series of `Level11Kronecker.lean`
restated over ℚ and the expansions of X∘w₁₁, Y∘w₁₁, which follow from the action of w₁₁ on the
curve (a translation composed with −1) once quotients of Laurent expansions are available in the
class (`IsGamma0Fn` has sums and products, not quotients); (ii) the fields ℚ(√−7), ℚ(√−2) of the
existing system have class number one, so they fall under the degenerate conductor one;
`ringClassHeegnerPointsOf` applies at level 11 to ℚ(√−39), ℚ(√−17) (D = −68), ℚ(√−79), ℚ(√−83).

## 10. Restated corpus declarations

The following private declarations were restated and re-proved in general form (no existing file
was edited):

| Here | Private original |
|---|---|
| `shiftMat`, `shiftMat_mem_reps`, `infMat`, `infMat_mem_reps` | `matShift`, `matInfty` of `Heegner/ModularPolynomialKronecker.lean`; `matFin`, `matInf` of `Level11Kronecker.lean` |
| `T_mem_Gamma0`, `periodic_of_Gamma0_inv` | same names in `Level11Kronecker.lean` (level 11 → N) |
| `natCard_pic_mul_prime`, `natCard_ker_mapPic` | `natCard_ker_mapPic_mul` of `Level11HeegnerSystem.lean` (inert → any prime) |
| `primitiveReps_eq_image_orbitMat`, `card_primitiveReps` | `primitiveReps_prime_eq`, `card_primitiveReps_prime` of `Level11Kronecker.lean`; here by counting roots of Φ_N instead of a classification of matrices |
| `mem_integralIdealsPrimeTo_of_absNorm` | `N11_mem_primeTo` of `Level11HeegnerSystem.lean` (11 → N, generator → ideal of norm N) |
| `mapPointToC`, `mapPointToC_some`, `mapPointToC_injective`, `mapPointCoeffToC`, `mapPointCoeffToC_injective`, `mapPointCoeffToC_incl` | same names in `Level11HeegnerSystem.lean` §2 (`curve11a2` over ℤ → any W over ℚ; `Affine.Point.map` → `mapAlong`) |
| `exists_preimage_conj`, `complexConjOf`, `exists_embQ_comp_sigma0`, `embQ`, `embK`, `embK_algebraMap`, `complexConjQ`, `embQ_complexConjQ`, `not_mem_fixingSubgroup_of_isComplexConj` | `exists_preimage_conj_embQ`, `embQ`, `embK`, `complexConjQ`, `complexConjQ_not_mem_fixingSubgroup` of `Level11HeegnerSystem.lean` §2 (`embQ`-specific → any embedding of ℚˢ; complex conjugation stated for any ψ : Kˢ → ℂ via `IsComplexConj`) |
| `mapPointCoeffToC_conjPoint` | `mapPointCoeffToC_conjPoint` of `Level11HeegnerSystem.lean` §2 (`curve11a2` → any W; conjugation as `conjPointC`) |
| `conjGal_apply` | `conjGal_apply_eq` of `Kolyvagin/RingClassDihedral.lean` (private there) |
| `sum_pow_smul_point`, `trace_systemPoint` | `sum_pow_smul_yHeegner`, `trace_yAtLevel` of `Level11HeegnerSystem.lean` §4.2: the same passage from a generator of order q + 1 to the kernel of Pic(O_{fq}) → Pic(O_f); the evaluation of the sum is `ModularBridge.sum_pointC_fibre` |

## 11. Searches (14 December 2026)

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

## 12. Condition (S4) (`ConjJ.lean`, `CMConj.lean`, `SystemConj.lean`)

**Conjugation on the class.** `J • τ = −τ̄` (Mathlib's `UpperHalfPlane.J`).

```lean
theorem IsGamma0Fn.apply_J_smul (hF : IsGamma0Fn N ℚ F) (τ : ℍ) : F (J • τ) = conj (F τ)
theorem jN_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : jN N (J • τ) = conj (jN N τ)
theorem fricke_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : fricke N (J • τ) = J • fricke N τ
```

The Laurent expansion of F at i∞ has rational coefficients and q(−τ̄) = conj q(τ), so the identity
holds for Im τ ≥ A (`exists_apply_J_smul_of_le_im`, from TauCeti `hasSum_laurentQExpansion`); the
functions z ↦ F(z) and z ↦ conj F(−z̄) are holomorphic on the half-plane (Mathlib
`DifferentiableAt.conj_conj`) and agree on an open set, hence everywhere
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`). For j this is TauCeti
`TauCeti.ModularForm.j_J_smul`; the statement for every function of the class, and in particular
for j_N, x and y, is new here.

**Complex conjugation in G_ℚ.** For σ₀ : K → ℚˢ, ψ : Kˢ → ℂ and e : Kˢ ≃ ℚˢ the identification
along σ₀, `IsComplexConj σ₀ ψ τ` says ψ(e⁻¹(τz)) = conj ψ(e⁻¹z). `complexConj σ₀ ψ` is such an
element (`isComplexConj_complexConj`; the image of ℚˢ in ℂ is conj-stable because it consists of
roots of rational polynomials), and it does not fix σ₀(K) when K is totally complex
(`complexConj_not_mem_fixingSubgroup`). No compatibility between ψ and σ₀ is assumed.

**Singular moduli and Heegner points.**

```lean
theorem exists_conj_jPic (c : Pic (intAddMulOrder K f)) :
    ∃ u, conj (jPic K hK ψ f c) = jPic K hK ψ f u
theorem conj_jPic_star (hτ : IsComplexConj σ₀ ψ τ) (hτK : τ ∉ σ₀.fieldRange.fixingSubgroup) (g)
    (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u) :
    conj (jPic K hK ψ f (RatExpr.star hK ψ f g u)) = jPic K hK ψ f (RatExpr.star hK ψ f g⁻¹ c)
theorem conj_jPic_mul (hτ) (hτK) (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u) (a) :
    conj (jPic K hK ψ f (a * c)) = jPic K hK ψ f (a⁻¹ * u)
theorem isHeegnerPoint_J_smul (hτc : IsComplexConj σ₀ ψ τc) (hτK)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hNf) (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u)
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) : IsHeegnerPoint hK ψ H.swap f hNf u (J • τ)
```

Proof of `conj_jPic_star`: lift σ_g ∈ Gal(K[f]/K) to h ∈ G_K. With κ = e⁻¹τe, ψ∘κ = conj∘ψ, so
κ(j(c)) = j(u) by injectivity of ψ, and h(j(u)) = j(g ⋆ u). The dihedral relation says that
κ⁻¹hκ = `conjGal τ h` restricts to σ_g⁻¹ on K[f], so κ⁻¹hκ(j(c)) = j(g⁻¹ ⋆ c); applying ψ gives
conj j(g ⋆ u) = j(g⁻¹ ⋆ c). In `isHeegnerPoint_J_smul`: j(−τ̄) = conj j(c) = j(u) and
j_N(−τ̄) = conj j([𝔫]c) = j([𝔫]⁻¹u) = j([𝔫']u). Neither the root count of Φ_N nor the
non-degeneracy enters.

**The bridge-level input.** One new structure; `ModularBridge` is unchanged:

```lean
structure ModularBridge.FrickeRelation (B : ModularBridge N W) (ε : ℤ) where
  T₀ : W.toAffine.Point
  isOfFinAddOrder_T₀ : IsOfFinAddOrder T₀
  pointC_fricke : ∀ τ : ℍ, B.pointC (fricke N τ) = ε • B.pointC τ + ratPointC W T₀
```

For the modular parametrisation φ of an optimal curve, φ(w_N τ) = w·φ(τ) + φ(0) with w the
Atkin–Lehner eigenvalue of the newform (from f|w_N = w·f and φ(τ) = ∫_τ^{i∞} 2πi f(z) dz), and φ(0),
the image of the cusp 0, is a rational torsion point (Manin–Drinfeld; the cusp 0 of X₀(N) is
rational). So the relation holds with ε = w and T₀ = φ(0). (Corrected 14 Dec 2026: an earlier version said ε = −w. Since
f(w_N τ)·d(w_N τ) = w·f(τ) dτ, the sign is w itself; for 11a1, 17a1 and 19a1, w = −a_N = −1 and ε = −1.)

**(S4).**

```lean
theorem mapPointCoeffToC_conjPoint (hτ : IsComplexConj σ₀ ψ τ) (P : (W⁄K).PointCoeff) :
    mapPointCoeffToC W K ψ (conjPoint ℚ K σ₀ W τ P) = conjPointC W (mapPointCoeffToC W K ψ P)
theorem ModularBridge.pointC_J_smul (τ : ℍ) : B.pointC (J • τ) = conjPointC W (B.pointC τ)
theorem conj_systemPoint (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (F : B.FrickeRelation ε) (hN1) (hnd1) (s) :
    conjPoint ℚ K σ₀ W τc ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • conjSigma hK ψ H s • systemPoint hK hdiscr B ψ H hN1 hnd1 s + conjTorsion F.T₀ s)
```

Here `conjClass hK ψ s` is the class u_s with conj j(1) = j(u_s), `conjSigma` the Artin element
carrying 1 to [𝔫']u_s, `conjTorsion F.T₀ s` the image of T₀ in W(K[f_s]). Proof, in W(ℂ) through the
injective `mapPointCoeffToC`: conj P(τ_s) = P(−τ̄_s) = ε • P(w_N(−τ̄_s)) + T₀, and w_N(−τ̄_s) is a
Heegner point for (𝔫, [𝔫']u_s) (`isHeegnerPoint_J_smul`, then `isHeegnerPoint_fricke` for
`H.swap`), whose point is σ'_s y_s.

**The system.**

```lean
def ringClassHeegnerPointsOfFricke (σ₀) (hgood) (ε) (hN1) (hnd1) (hmul) (hHecke)
    (F : B.FrickeRelation ε) (hfrob) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1)
```

with τ₀ = `complexConj σ₀ ψ`. Its arguments: `hN1 : ¬ N ∣ 1` and `hnd1 : [𝔫] ≠ [𝔫']` in Cl(K)
(non-degeneracy, §6), `hmul : 𝔫𝔫' = (N)`, `hHecke` (Eichler–Shimura at the Kolyvagin primes, §8),
`F` (Fricke relation), and `hfrob`, the field `frob_cong` (S3) stated for `systemPoint`, which is the
only argument taken from the structure's own fields. (S3) is task T007.

**Searches (14 December 2026).** `grep -rn "j_J_smul\|J_smul\|negConj"` in TauCeti and
`tau-track/TauTrack`: TauCeti `TauCeti.ModularForm.j_J_smul` (j only),
`im_j_eq_zero_of_two_mul_re_eq_intCast`; the corpus has `negConj`, `X_negConj`, `Y_negConj`,
`point11C_negConj` in `Heegner/Level11JMap.lean` (level 11, via a private lemma for modular forms
with real q-expansion) and `Siegel/FundamentalDomain.lean` (Siegel space); no statement for
functions of a class with Laurent expansions. `grep -rn "conjGal_apply"`: private
`conjGal_apply_eq` in `Kolyvagin/RingClassDihedral.lean` only. `grep -rn "conjPoint"`:
`Kolyvagin/DescentConj.lean` (definition), the private level-11 compatibility lemma.

### Non-degeneracy of large conductors (`NonDegenerate.lean`)

```lean
theorem abs_discr_le_four_mul_im_sq (hK : finrank ℚ K = 2) (ι : K →+* ℂ) {y : 𝓞 K}
    (hy : y ∉ Set.range ((↑) : ℤ → 𝓞 K)) : |(discr K : ℝ)| ≤ 4 * (ι (y : K)).im ^ 2
theorem cls_ne_cls'_of_lt (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (hNf : ¬ N ∣ f) (hlt : 4 * (N : ℤ) ^ 2 < (f : ℤ) ^ 2 * |discr K|) :
    H.cls hK f hNf ≠ H.cls' hK f hNf
```

(K imaginary quadratic, Galois over ℚ.) The bound: the discriminant of the pair (1, y) is
Tr(1)Tr(y²) − Tr(y)² = −4 (Im ι y)², using Tr x = x + σx = 2 Re ι x for the complex conjugation
automorphism σ (`exists_conjAut`); it is also det(P)²·D for the integer matrix P expressing (1, y)
in an integral basis (Mathlib `Algebra.discr_of_matrix_mulVec`), and det P ≠ 0 because Im ι y ≠ 0
(`mem_range_intCast_of_im_eq_zero`). The lemma: [𝔫] = [𝔫'] and [𝔫][𝔫'] = 1 give 𝔫² = (α) with
α = a + fβ ∈ O_f (TauCeti `picClass_eq_one_iff`, `mem_toRingOfIntegers_intAddMulOrder`) and
|N(α)| = N². If β ∈ ℤ then α = ±N and 𝔫² = 𝔫𝔫', so 𝔫 = 𝔫'; otherwise
N² = |ια|² ≥ f²(Im ιβ)² ≥ f²|D|/4. The hypothesis 𝔫 ≠ 𝔫' is necessary: for N ramified in K the
two classes coincide for every f. At f = 1 the lemma gives `hnd1` whenever |D| > 4N².

Searches: `grep -rn "discr" | grep -i "im\b\|\.im"` over `TauTrack` and TauCeti NumberTheory;
TauCeti `Quadratic/EmbeddingBound.lean` has bounds for the `QuadraticAlgebra` model only,
`Quadratic/ChowlaSelberg.lean` the covolume `N(I)√|d_K| = 2|c|² Im τ` of an ideal lattice; no
bound on Im ι y for integers of an abstract imaginary quadratic field was found.

## 13. Background

Gross, *Heegner points on X₀(N)* (recalled): Heegner points as triples (O, 𝔫, [𝔞]), the action
of Gal(K[f]/K), of w_N and of the Hecke operators. Shimura reciprocity for modular functions with
rational q-expansions (recalled). The argument of this folder replaces the moduli description by
the count of roots of Φ_p at singular moduli; it was written for this corpus and is not a port of
either source.
