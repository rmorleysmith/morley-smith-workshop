import TauTrack.FontaineLaffaille.TateModel

/-!
# Construction sheet: good ordinary reduction (Serre–Tate) and `T*(M) ≅ E[p]`

No declarations yet; this header is the plan for the next round.

## Goal

For `E/ℤ_p` (`p` odd) with good ordinary reduction, give a rank-two Fontaine–Laffaille module `M`
with weights `{0, 1}` and an additive `G_{ℚ_p}`-equivariant bijection `T*(M) ≅ E[p](K̄)`, with the
class `c` of `M` the Kummer class of the Serre–Tate parameter. Then the bridge
(`resSplit_of_flComparison`, `not_resSplit_of_flComparison`) applies to `E[p]`, and the analogue of
`resSplit_iff_of_tateComparison` holds: `E[p]` splits iff `c = 0`. This is the last input of
1.150 that is not yet a theorem for an actual curve.

## Objects

1. `E`: a minimal Weierstrass equation over `ℤ_p` with good ordinary reduction (TauCeti
   `MinimalModel/OrdinaryReduction`, `WeierstrassCurve.IsOrdinary`; Mathlib `HasGoodReduction`).
2. `E[p](K̄)`, with `p²` points (TauCeti `Isogeny/MulByInt/KernelCard`,
   `torsion_addEquiv_prod : E[N] ≃+ ZMod N × ZMod N`). Galois acts by `Point.map σ`, as in
   `TateModel`.
3. The connected part `Ê[p] ⊆ E[p]`: the `p`-torsion of the kernel of reduction (TauCeti
   `kerReduction`, `formalPointAddEquivKerReduction : Ê(𝔪) ≃+ E₁`, over the completion of a
   Dedekind domain at a height-one prime). For each point, use the finite field of its coordinates,
   as in `tateAlgClHom_surjective`. It is a line: `[p](T) = p T u(T) + T^p h(T)` with `u(0) = 1`
   (`FormalGroup.exists_nsmulSeries_eq_of_prime`), and `h(0)` is a unit exactly at height one
   (`FormalGroup/Height/Classification`: height one iff ordinary). Its nonzero roots have
   valuation `1/(p − 1)`.
4. The étale quotient `E[p]/Ê[p] ≅ Ẽ[p](𝔽̄_p) ≅ ℤ/p` (ordinary).
5. The characters: inertia acts on `Ê[p]` by `ω` and trivially on the quotient. Frobenius acts on
   the quotient by the unit root `α ≡ a_p (mod p)` of `X² − a_p X + p`, and on `Ê[p]` by `ω α⁻¹`
   (the determinant is `ω`).
6. The FL side: `M = extModule 1 le_rfl u₀ u c` with `T*(M_0(u₀))` the étale quotient and
   `T*(M_1(u))` the connected sub (`isStrictExact_ext`). Since `T*(M_j(u)) = ω^j ⊗ unr(u)`
   (`hom_rankOne_cris_frob`, `hom_rankOne_cris_inertia_omega`), the characters of 5 give
   `u₀ = ā_p` and `u = ā_p⁻¹`. For the Tate curve `u₀ = u = 1`, `c = −k`.
7. The Serre–Tate parameter `q_E ∈ 1 + p W(𝔽̄_p)`: the class of the extension of `ℚ_p/ℤ_p` by
   `μ_{p^∞}` (both twisted) given by `E[p^∞]` over `W(𝔽̄_p)`. Its Kummer class mod `p`-th powers
   should be `c`, as `q = (1 + pk) γ^p ↦ c = −k` is for the Tate curve
   (`exists_eq_one_add_mul_mul_pow`).

## What is missing (Mathlib, TauCeti at our pin, our corpus; listed 8 Dec 2026)

* Serre–Tate local moduli and canonical lifts: in none of the three. Search used:
  `serre.tate`, `canonical lift`, `IsOrdinary` in TauCeti and Mathlib; `ls` of
  `TauCeti/AlgebraicGeometry/EllipticCurve` and `FormalGroup/`.
* `p`-divisible groups, finite flat group schemes and the connected–étale sequence: absent. A
  route avoiding them: steps (a)–(d) below.
* The isomorphism of a height-one formal group with `Ĝ_m` over `W(𝔽̄_p)` (Lubin; Lazard): absent.
  TauCeti `FormalGroup/Multiplicative` has `formalGroup_eq_rescale_𝔾ₘ` only for special
  coefficients.
* The unit root `α` as a Frobenius eigenvalue on the étale quotient, over `K̄`: not formalised. The
  point counts over `𝔽_p` exist (TauCeti `PointCount`, `Isogeny/Frobenius`).

## Route (own construction)

(a) `#Ê[p](K̄) = p`: the nonzero roots of `[p](T)` in the maximal ideal are those of
    `p u(T) + T^{p−1} h(T)`. A root has valuation `1/(p − 1)`, and Hensel at level `p − 1`
    (prime to `p`) counts them, as `exists_root_near_ss` and `exists_pow_eq_near_of_not_dvd` do
    for `X^{p²} + c p X` (`OmegaTwo`).
(b) Inertia on `Ê[p]` is `ω`: `t^{p−1} ≡ −p u(0)/h(0) (mod higher order)`, so `σ t / t` is the
    level-one Kummer character of `−p/h(0)`. `redRoot_omegaTwo_pow_succ` is the template.
(c) The comparison on the sub: send `t ∈ Ê[p]` to a solution of `M_1(u)` on `crisPeriod`. The
    solutions are `x ∈ Fil^1` with `φ_1 x = ū x`, all in `π (O/p)` with `π^{p−1} = −p`
    (`exists_eq_mk_pi_pow_mul`). Match them through the leading terms of `[p]` mod `p`.
(d) The class: extend (c) to all of `E[p]` by choosing a point over the étale generator. Match
    the cocycle with the `ζ^i β^j` coordinates of `TateComparison` (here `β` lifts a generator of
    `Ẽ[p]`). The class of `M` is then read off from `q_E`, or directly from the cocycle of
    `σ ↦ σ(P) − P`.

## What to read

* N. Katz, *Serre–Tate local moduli*, LNM 868 (1981), §1–2: `q(E) ∈ 1 + 𝔪`, its Kummer meaning.
* J. Lubin, J.-P. Serre, J. Tate, *Elliptic curves and formal groups*, Woods Hole notes (1964).
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques* (1972),
  §1.11–1.12 (the ordinary case, peu and très ramifié); Serre (1987), §2.4.
* J. Silverman, AEC IV (formal groups, height), VII (reduction); *Advanced Topics* V (the Tate
  curve, the parallel case done in `TateModel`).
* J.-M. Fontaine, G. Laffaille (1982); B. Conrad, *Finite group schemes over bases with low
  ramification*, Compositio Math. 119 (1999), for the dictionary FL modules ↔ finite flat groups.
* TauCeti: `FormalGroup/Point/{KerReduction, Torsion/Basic, Torsion/Free}`,
  `FormalGroup/Height/{Basic, Classification, Supersingular}`, `FormalGroup/Multiplicative`,
  `MinimalModel/OrdinaryReduction`, `Supersingular`, `Isogeny/MulByInt/{KernelCard,
  Torsion/Structure}`, `TateModule/{Inertia, GoodReduction}`.
* Ours: `OmegaTwo` (Hensel at levels prime to `p`, the Kummer character of `−p`), `TateModel`
  (descent from finite subfields, `continuous_algEquiv`), `RankTwoNonsplit` and `RankTwoBridge`
  (splitting criteria), `TateComparison` (Kummer coordinates).
-/
