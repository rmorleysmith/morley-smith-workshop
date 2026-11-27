# S54 progress: Dedekind's work on the tori

Plan: `docs/S54-PLAN.md`. Key fact behind it: `docs/S52-PROGRESS.md`, "Key fact: one ladder".

## The owner's words

- **27 Nov 2026, to this session** (choosing between S53 and S54): "Whichever will get us further towards pushing
  into unknown territory, I like the sound of pursuing Dedekinds as it underlies a lot of our constructions."
- **27 Nov 2026, to this session** (straight after): "Sorry -  I meant Dedekind's work, and I'm not suggesting it
  isn't classical, but I'm hoping we can reveal more about the results and find links between them and our tori"

Ideas log checked (`~/Math/private/ideas/IDEAS-LOG.md`). Dedekind zeta was given on 10, 11 and 16 Nov 2026. Dedekind
cuts, eta and sums appear as "three different things by the same person" in the entry of 16 Nov. New here:
Dedekind's work as a whole, read on the tori.

## Stage 0(a): the CM triangle and `H²(E × E)` by script (27 Nov 2026)

`scripts/numerics/s54_cm_ladder.py` (exact integer arithmetic, a few seconds). *Calibration*: these are classical
facts, checked so that the Lean stages state them correctly.

At level 27 (`y² + y = x³`, `η(3z)²η(9z)²`, `ℤ[ρ]`) and level 32 (`y² = x³ − x`, `η(4z)²η(8z)²`, `ℤ[i]`), at
every good prime below 3000 (429 at each level):
1. `a_p(E)` = the coefficient `c(p)` of the eta quotient.
2. **The eta quotient is Hecke's theta series** `Σ_{α ≡ 1 (mod m)} α·q^{N(α)}`, with `m = 3` in `ℤ[ρ]` and
   `m = 2 + 2i` in `ℤ[i]`. This holds coefficient by coefficient to `q³⁰⁰⁰`, with no factor `½`: only one associate
   of each `α` is `≡ 1 (mod m)`.
3. `a_p = π + π̄` at split `p`, with `π ≡ 1 (mod m)`, and `a_p = 0` at inert `p`. At 27 TauCeti's primary
   generator (`J(χ, χ) ≡ 2 (mod 3)`) is `−π` in this convention, so `a_p(27a3) = −(J + J̄)`.
4. **`L(H²(E × E), s) = ζ(s − 1)²·ζ_K(s − 1)·L(ψ², s)`** local factor by local factor (`K = ℚ(ρ)`, `ℚ(i)`). The
   `[hand]` line of the key fact is now `[script]`.
5. The mean of `tr(Frob_p | H²)/p` is 2.96 ± 0.07 (27) and 2.95 ± 0.07 (32) over all primes, and 3.99 ± 0.10 and
   3.93 ± 0.10 over split primes. That is three Hodge classes over `ℚ` and four over `K`: the fourth comes from
   `ζ_K`.

Source search (stage 0(b), first pass): LMFDB lists 27.2.a.a as `η(3z)²η(9z)²` with CM by `ℚ(√−3)`
(https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/27/2/a/a/). No source was found stating identity 2 in exactly
this form. The script is the check.

## Strand R, R1 and R2 (first part): Rademacher's `Φ` from Dedekind's sums (27 Nov 2026)

`[Lean]` `tau-track/TauTrack/S54/Rademacher.lean`. Standard axioms. No `sorry`, `axiom` or `native_decide`.

- `exists_rademacherPhi_eq_intCast`: **`Φ(γ) = (a + d)/c − 12·sgn(c)·s(d, |c|)` is an integer** for every
  `γ ∈ SL(2, ℤ)` (and `b/d` at `c = 0`). Dedekind's sum is a fraction, and `12·s(d, c)` differs from `(a + d)/c` by an
  integer. The proof reads this off TauCeti's eta multiplier: `ε(γ) = exp(πi(Φ(γ) − 3·sgn(c))/12)`
  (`etaMultiplier_eq_exp_rademacherPhi`) is a 24th root of unity.
- `etaMultiplier_mul_sq`, `etaCharSq`: **`ε²` is a character of `SL(2, ℤ)`**, with twelfth roots of unity as values,
  and `ε(T)² = e^{2πi/12}`. The square removes the sign of the principal root through the cocycle of `cτ + d`.
- `rademacherPhi_mul_modEq`: **`Φ(γ) − 3·sgn(c)` is additive modulo 12.** It is the abelianisation
  `SL(2, ℤ) → ℤ/12`, written with Dedekind sums.

`[script]` `scripts/numerics/s54_rademacher_phi.py` (exact fractions, 3000 random products of `S` and `T`):
- the exact law `Φ(AB) = Φ(A) + Φ(B) − 3·sgn(c_A c_B c_{AB})` holds every time;
- **correction to the plan**: `Φ` is not a class function. It moved under conjugation in 808 of 3000 cases.
  `Ψ(γ) = Φ(γ) − 3·sgn(c(a + d))` is a class function in all 3000. `Ψ` is the invariant attached to the mapping
  torus of `γ` `[memory: Rademacher; Atiyah 1987]`. The plan's R2 is corrected;
- on hyperbolic `γ`, `Ψ(γⁿ) = n·Ψ(γ)` for `n ≤ 8`. Arnold's cat map `(2 1; 1 1)`, a map of the torus to itself, has
  `Ψ = 0`, and `(3 1; 2 1)` has `Ψ = −1`.

On the tori: an element of `SL(2, ℤ)` is a linear automorphism of the torus `ℝ²/ℤ²`, and gluing the ends of
`torus × [0, 1]` by it gives a torus bundle over the circle. Through Dedekind's sums, `Ψ` assigns that 3-manifold an
integer. For hyperbolic `γ` (the cat map and its kin) the next check, R3, compares `Ψ` with the continued fraction
of the fixed point of `γ` (Hirzebruch's formula `[memory]`) and with the partial zeta values at `s = 0` of the real
quadratic field of the eigenvalue of `γ` (Meyer `[memory]`).
