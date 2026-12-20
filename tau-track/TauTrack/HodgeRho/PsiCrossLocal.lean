module

public import TauTrack.HodgeRho.PsiCross

/-!
# `Σ_{N𝔞 = n} Ψ(𝔞) = c(n)`: the cross character has the cross term as its `L`-function

`PsiCross.lean` built `Ψ(π) = χ_i(N₁π) χ_ρ(N₂π)` on the ideals of `ℤ[ζ₁₂]` and `Ψ₀ = Ψ N^{−1}`.
Here its ideal sums are matched with `c = crossFun`, the coefficients of
`L(H¹(E_i) ⊗ H¹(E_ρ), s)` (`CrossTerm.lean`), at every `n`.

* **Gauss's and Jacobi's primes** (`gauss_witness`, `eis_witness`): above `p ≡ 1 (4)` the
  primary `α = −(m + 2ki)` of S54's `gauss32` has `α + ᾱ = a_p(E_i)`, `αᾱ = p`; above
  `p ≡ 1 (3)` the primary `β = (a + 3d√−3)/2` of S54's `gauss27` has `β + β̄ = a_p(E_ρ)`.
* **Local values** (`gauss_splitC`, `gauss_split_sqC`, `gauss_inertC` and the three `eis_…C`):
  at a split prime `{χ_i(a), χ_i(ā)}` are the Frobenius roots of `E_i` (or their squares, for
  `aā = p²`); at an inert prime `χ_i(a) = −p`; the same for `χ_ρ`.
* **The local identity** (`localIdentityC`): for every `p ≥ 5`,
  `∏_{𝔓 ∣ p} (1 − Ψ(𝔓) X^f) = det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))`, case by case in
  `p mod 12` (S69's `PsiPrimes.localIdentity` with the characters of `32a2` and `27a3`):
  four primes of degree `1` with values `αᵢβⱼ` at `p ≡ 1 (12)`; two of degree `2` with values
  `−pα₁²`, `−pα₂²` at `p ≡ 5`, `−pβ₁²`, `−pβ₂²` at `p ≡ 7`, and `p²`, `p²` at `p ≡ 11`.
* **The coefficient identity** (`normCoeff_psiRaw_eq`, `natCast_mul_normCoeff_psiZero_eq`):
  `Σ_{N𝔞 = n} Ψ(𝔞) = c(n)`, hence **`n · Σ_{N𝔞 = n} Ψ₀(𝔞) = c(n)`**, the `coeff` field of
  `CrossHeckeInput`. Both sides are multiplicative; at `p ≥ 5` both coefficient series invert
  the same polynomial, at `p = 2, 3` both are `1, 0, 0, …`.
* `crossHeckeInput`: **`CrossHeckeInput` from the two cancellation bounds for `Ψ₀` and `Ψ₀²`**,
  the only analytic input left (`CrossEdge.lean`).

Exact check of the local identity for `5 ≤ p < 200`: `scripts/numerics/hrho_psi_local.py`.

Classical sources: Hecke (1920), Deuring (1953); the factorisation of the local factor of an
induced representation (Mackey; Artin formalism).
-/

@[expose] public section

open NumberField Ideal PowerSeries
open scoped nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S54 TauTrack.S56 TauTrack.S69
  TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal TauTrack.S69.PsiPrimes

local notation "ℤ[i]" => GaussianInt

open Lean.Parser.Tactic in
/-- Unfold the coordinates in `ℤ[ω]`. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### The four shapes of the local factor -/

section Shapes

variable {S : Type*} [CommRing S]

/-- `1 − ABX + (P(A² + B²) − 2P²)X² − ABP²X³ + P⁴X⁴`, S67's `mixedTensorCharPoly`. -/
def mixedS (A B P X : S) : S :=
  1 - A * B * X + (P * (A ^ 2 + B ^ 2) - 2 * P ^ 2) * X ^ 2 - A * B * P ^ 2 * X ^ 3 + P ^ 4 * X ^ 4

theorem mixedS_split_split {X x₁ x₂ u₁ u₂ : S} (h : x₁ * x₂ = u₁ * u₂) :
    mixedS (x₁ + x₂) (u₁ + u₂) (x₁ * x₂) X =
      (1 - x₁ * u₁ * X) * (1 - x₁ * u₂ * X) * (1 - x₂ * u₁ * X) * (1 - x₂ * u₂ * X) := by
  unfold mixedS
  linear_combination X ^ 2 * (X ^ 2 * u₁ * u₂ * x₁ ^ 2 * x₂ ^ 2 + X ^ 2 * x₁ ^ 3 * x₂ ^ 3 -
    X * u₁ * x₁ ^ 2 * x₂ - X * u₁ * x₁ * x₂ ^ 2 - X * u₂ * x₁ ^ 2 * x₂ - X * u₂ * x₁ * x₂ ^ 2 +
    x₁ ^ 2 + x₂ ^ 2) * h

theorem mixedS_split_inert (X x₁ x₂ : S) :
    mixedS (x₁ + x₂) 0 (x₁ * x₂) X =
      (1 - x₁ ^ 2 * -(x₁ * x₂) * X ^ 2) * (1 - x₂ ^ 2 * -(x₁ * x₂) * X ^ 2) := by
  unfold mixedS; ring

theorem mixedS_inert_split (X u₁ u₂ : S) :
    mixedS 0 (u₁ + u₂) (u₁ * u₂) X =
      (1 - -(u₁ * u₂) * u₁ ^ 2 * X ^ 2) * (1 - -(u₁ * u₂) * u₂ ^ 2 * X ^ 2) := by
  unfold mixedS; ring

theorem mixedS_inert_inert (X P : S) :
    mixedS 0 0 P X = (1 - -P * -P * X ^ 2) * (1 - -P * -P * X ^ 2) := by
  unfold mixedS; ring

end Shapes

variable {p : ℕ} [hp : Fact p.Prime]

/-- `det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))` as a power series over `ℂ`. -/
noncomputable def crossPS (p : ℕ) [Fact p.Prime] : PowerSeries ℂ :=
  map (Int.castRingHom ℂ) (crossPoly p : PowerSeries ℤ)

theorem crossPS_eq : crossPS p =
    mixedS (C ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (C ((curve27 (ZMod p)).frobeniusTrace : ℂ))
      (C (p : ℂ)) X := by
  have h2 : ((2 : Polynomial ℂ) : PowerSeries ℂ) = 2 := by
    rw [show (2 : Polynomial ℂ) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]
    norm_num
  rw [crossPS, ← Polynomial.polynomial_map_coe, crossPoly, map_mixedTensorCharPoly]
  simp only [Zeta12.mixedTensorCharPoly, mixedS, eq_intCast, Int.cast_natCast, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow, Polynomial.coe_one, map_mul, map_sub, map_add, map_pow, map_ofNat, h2]

/-! ### Gauss's and Jacobi's primes -/

/-- **Above `p ≡ 1 (4)`**: the primary `α = −(m + 2ki)` of `gauss32`, `αᾱ = p`,
`α + ᾱ = a_p(E_i)`. -/
theorem gauss_witness (h4 : p % 4 = 1) :
    ∃ α : ℤ[i], α * star α = (p : ℤ[i]) ∧ ladderGauss.Primary α ∧
      α + star α = ((curve32 (ZMod p)).frobeniusTrace : ℤ[i]) := by
  obtain ⟨m, k, ha, hp', hm⟩ := gauss32 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hp'
  refine ⟨⟨-m, -2 * k⟩, ?_, ?_, ?_⟩
  · rw [mul_star_eq, ← Int.cast_natCast, hp']
    congr 1
    ring
  · rw [ladderGauss_primary]
    show (4 : ℤ) ∣ -m - 1 + -2 * k ∧ (4 : ℤ) ∣ -2 * k - -m + 1
    omega
  · rw [ha]
    ext <;> simp
    ring

/-- **Above `p ≡ 1 (3)`**: the primary `β = (a + 3d√−3)/2` of `gauss27`, `ββ̄ = p`,
`β + β̄ = a_p(E_ρ)`. -/
theorem eis_witness (h3 : p % 3 = 1) :
    ∃ β : Zω, β * star β = (p : Zω) ∧ ladderRho.Primary β ∧
      β + star β = ((curve27 (ZMod p)).frobeniusTrace : Zω) := by
  obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hd
  have hmem : (((curve27 (ZMod p)).frobeniusTrace, d) : ℤ × ℤ) ∈ S54.Lattice.heckeFibre (p : ℤ) :=
    ⟨hd.symm, by show (curve27 (ZMod p)).frobeniusTrace % 3 = 2; omega⟩
  have hpar := parity_of_mem hmem
  obtain ⟨hfib, -⟩ := toE_mem hmem
  obtain ⟨hπ, hprim⟩ := ladderRho.mem_fib.mp hfib
  refine ⟨_, by rw [hπ, Int.cast_natCast], hprim, ?_⟩
  apply QuadraticAlgebra.ext
  · qs
    simp only [toE] at hpar ⊢
    omega
  · qs
    simp only [toE]
    ring

/-! ### Local values of `χ_i` and `χ_ρ` -/

theorem toComplex_natCast (n : ℕ) : GaussianInt.toComplex (n : ℤ[i]) = n := map_natCast _ n

theorem chiI_mono {u x y : ℤ[i]} (hu : u * star u = 1) (hx : ladderGauss.Primary x)
    (hy : ladderGauss.Primary y) (j m : ℕ) :
    chiI (u * x ^ j * y ^ m) = chiI x ^ j * chiI y ^ m := by
  rw [chiI, prim_mono _ hu hx hy, map_mul, map_pow, map_pow, chiI, chiI, prim_primary _ hx,
    prim_primary _ hy]

theorem chiR_mono {u x y : Zω} (hu : u * star u = 1) (hx : ladderRho.Primary x)
    (hy : ladderRho.Primary y) (j m : ℕ) :
    chiR (u * x ^ j * y ^ m) = chiR x ^ j * chiR y ^ m := by
  rw [chiR, prim_mono _ hu hx hy, map_mul, map_pow, map_pow, chiR, chiR, prim_primary _ hx,
    prim_primary _ hy]

/-- `p ≡ 1 (4)`, `aā = p`: `{χ_i(a), χ_i(ā)}` are the Frobenius roots of `E_i`. -/
theorem gauss_splitC (h4 : p % 4 = 1) {a : ℤ[i]} (ha : a * star a = (p : ℤ[i])) :
    ((curve32 (ZMod p)).frobeniusTrace : ℂ) = chiI a + chiI (star a) ∧
      (p : ℂ) = chiI a * chiI (star a) := by
  obtain ⟨α, hα, hprim, htr⟩ := gauss_witness h4
  have hnα : ladderGauss.nrm α = p := ladderGauss.nrm_eq (by rw [hα, Int.cast_natCast])
  have hpr : Prime α :=
    ladderGauss.prime_of_irreducible (ladderGauss.irreducible_of_nrm_prime hp.out hnα)
  have hp0 : (p : ℤ[i]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs := ladderGauss.primary_star hprim
  have e1 : chiI α + chiI (star α) = ((curve32 (ZMod p)).frobeniusTrace : ℂ) := by
    rw [chiI, chiI, prim_primary _ hprim, prim_primary _ hs, ← map_add, htr, map_intCast]
  have e2 : chiI α * chiI (star α) = (p : ℂ) := by
    rw [← chiI_mul, hα, chiI, prim_primary _ (by rw [← hα]; exact ladderGauss.primary_mul hprim hs),
      toComplex_natCast]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hα hpr hp0 1 a (by rw [pow_one]; exact ha)
  rw [star_mono, star_star, chiI_mono hu hprim hs, chiI_mono (unit_star hu) hs hprim]
  interval_cases j <;> simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] <;>
    constructor <;> first | exact e1.symm | exact e2.symm | (rw [← e1]; ring) | (rw [← e2]; ring)

/-- `p ≡ 1 (4)`, `aā = p²`, `a` not `p` times a unit: `χ_i(a), χ_i(ā)` are the squares of the
Frobenius roots of `E_i`. -/
theorem gauss_split_sqC (h4 : p % 4 = 1) {a : ℤ[i]}
    (ha : a * star a = (p : ℤ[i]) ^ 2) (hna : ∀ u : ℤ[i], u * star u = 1 → a ≠ u * p) :
    ∃ x₁ x₂ : ℂ, ((curve32 (ZMod p)).frobeniusTrace : ℂ) = x₁ + x₂ ∧ (p : ℂ) = x₁ * x₂ ∧
      chiI a = x₁ ^ 2 ∧ chiI (star a) = x₂ ^ 2 := by
  obtain ⟨α, hα, hprim, htr⟩ := gauss_witness h4
  have hnα : ladderGauss.nrm α = p := ladderGauss.nrm_eq (by rw [hα, Int.cast_natCast])
  have hpr : Prime α :=
    ladderGauss.prime_of_irreducible (ladderGauss.irreducible_of_nrm_prime hp.out hnα)
  have hp0 : (p : ℤ[i]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs := ladderGauss.primary_star hprim
  have e1 : chiI α + chiI (star α) = ((curve32 (ZMod p)).frobeniusTrace : ℂ) := by
    rw [chiI, chiI, prim_primary _ hprim, prim_primary _ hs, ← map_add, htr, map_intCast]
  have e2 : chiI α * chiI (star α) = (p : ℂ) := by
    rw [← chiI_mul, hα, chiI, prim_primary _ (by rw [← hα]; exact ladderGauss.primary_mul hprim hs),
      toComplex_natCast]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hα hpr hp0 2 a ha
  rw [star_mono, star_star, chiI_mono hu hprim hs, chiI_mono (unit_star hu) hs hprim]
  interval_cases j
  · exact ⟨chiI (star α), chiI α, by rw [← e1]; ring, by rw [← e2]; ring, by simp, by simp⟩
  · exact absurd (by rw [← hα]; ring) (hna u hu)
  · exact ⟨chiI α, chiI (star α), e1.symm, e2.symm, by simp, by simp⟩

/-- `p ≡ 3 (4)`, `aā = p²`: `χ_i(a) = −p`. -/
theorem gauss_inertC (h4 : p % 4 = 3) {a : ℤ[i]} (ha : a * star a = (p : ℤ[i]) ^ 2) :
    chiI a = -(p : ℂ) := by
  have hpr : Prime (p : ℤ[i]) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
  obtain ⟨δ, rfl, hδ⟩ := LadderRing.inert_norm hpr 1 a (by rw [mul_one]; exact ha)
  have hδ' : (-δ) * star (-δ) = 1 := by rw [star_neg]; linear_combination hδ
  rw [show (p : ℤ[i]) ^ 1 * δ = (-δ) * (-(p : ℤ[i])) by ring, chiI, prim_unit_mul _ hδ',
    prim_primary _ (primary_neg_p h4), map_neg, toComplex_natCast]

theorem rnrm_natCast (n : ℕ) : embRhoC (n : Zω) = n := map_natCast _ n

/-- `p ≡ 1 (3)`, `bb̄ = p`: `{χ_ρ(b), χ_ρ(b̄)}` are the Frobenius roots of `E_ρ`. -/
theorem eis_splitC (h3 : p % 3 = 1) {b : Zω} (hb : b * star b = (p : Zω)) :
    ((curve27 (ZMod p)).frobeniusTrace : ℂ) = chiR b + chiR (star b) ∧
      (p : ℂ) = chiR b * chiR (star b) := by
  obtain ⟨β, hβ, hprim, htr⟩ := eis_witness h3
  have hnβ : ladderRho.nrm β = p := ladderRho.nrm_eq (by rw [hβ, Int.cast_natCast])
  have hpr : Prime β :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnβ)
  have hp0 : (p : Zω) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs := ladderRho.primary_star hprim
  have e1 : chiR β + chiR (star β) = ((curve27 (ZMod p)).frobeniusTrace : ℂ) := by
    rw [chiR, chiR, prim_primary _ hprim, prim_primary _ hs, ← map_add, htr, map_intCast]
  have e2 : chiR β * chiR (star β) = (p : ℂ) := by
    rw [← chiR_mul, hβ, chiR, prim_primary _ (by rw [← hβ]; exact ladderRho.primary_mul hprim hs),
      rnrm_natCast]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hβ hpr hp0 1 b (by rw [pow_one]; exact hb)
  rw [star_mono, star_star, chiR_mono hu hprim hs, chiR_mono (unit_star hu) hs hprim]
  interval_cases j <;> simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] <;>
    constructor <;> first | exact e1.symm | exact e2.symm | (rw [← e1]; ring) | (rw [← e2]; ring)

/-- `p ≡ 1 (3)`, `bb̄ = p²`, `b` not `p` times a unit. -/
theorem eis_split_sqC (h3 : p % 3 = 1) {b : Zω}
    (hb : b * star b = (p : Zω) ^ 2) (hnb : ∀ u : Zω, u * star u = 1 → b ≠ u * p) :
    ∃ u₁ u₂ : ℂ, ((curve27 (ZMod p)).frobeniusTrace : ℂ) = u₁ + u₂ ∧ (p : ℂ) = u₁ * u₂ ∧
      chiR b = u₁ ^ 2 ∧ chiR (star b) = u₂ ^ 2 := by
  obtain ⟨β, hβ, hprim, htr⟩ := eis_witness h3
  have hnβ : ladderRho.nrm β = p := ladderRho.nrm_eq (by rw [hβ, Int.cast_natCast])
  have hpr : Prime β :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnβ)
  have hp0 : (p : Zω) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs := ladderRho.primary_star hprim
  have e1 : chiR β + chiR (star β) = ((curve27 (ZMod p)).frobeniusTrace : ℂ) := by
    rw [chiR, chiR, prim_primary _ hprim, prim_primary _ hs, ← map_add, htr, map_intCast]
  have e2 : chiR β * chiR (star β) = (p : ℂ) := by
    rw [← chiR_mul, hβ, chiR, prim_primary _ (by rw [← hβ]; exact ladderRho.primary_mul hprim hs),
      rnrm_natCast]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hβ hpr hp0 2 b hb
  rw [star_mono, star_star, chiR_mono hu hprim hs, chiR_mono (unit_star hu) hs hprim]
  interval_cases j
  · exact ⟨chiR (star β), chiR β, by rw [← e1]; ring, by rw [← e2]; ring, by simp, by simp⟩
  · exact absurd (by rw [← hβ]; ring) (hnb u hu)
  · exact ⟨chiR β, chiR (star β), e1.symm, e2.symm, by simp, by simp⟩

omit hp in
theorem primary_neg_p_rho (h3 : p % 3 = 2) : ladderRho.Primary (-(p : Zω)) := by
  show (3 : Zω) ∣ -(p : Zω) - 1
  refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
  · qs
    omega
  · qs
    norm_num

/-- `p ≡ 2 (3)`, `bb̄ = p²`: `χ_ρ(b) = −p`. -/
theorem eis_inertC (h3 : p % 3 = 2) {b : Zω} (hb : b * star b = (p : Zω) ^ 2) :
    chiR b = -(p : ℂ) := by
  have hpr := prime_natCast_of_mod_three p h3
  obtain ⟨δ, rfl, hδ⟩ := LadderRing.inert_norm hpr 1 b (by rw [mul_one]; exact hb)
  have hδ' : (-δ) * star (-δ) = 1 := by rw [star_neg]; linear_combination hδ
  rw [show (p : Zω) ^ 1 * δ = (-δ) * (-(p : Zω)) by ring, chiR, prim_unit_mul _ hδ',
    prim_primary _ (primary_neg_p_rho h3), map_neg, rnrm_natCast]

/-! ### The local identity `∏_{𝔓 ∣ p} (1 − Ψ(𝔓) X^f) = det(1 − X·Frob_p)` -/

theorem psiCHom_span_coord (d : Fin 4 → ℤ) :
    psiCHom (span {coord d}) = chiI (toGI (normI d)) * chiR (toZw (normRho d)) := by
  rw [psiCHom_span, psiC, n1, n2, coords_coord]

/-- The statement of the local identity at `p`. -/
def LocalIdentityC (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)),
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz), (p : 𝓞 Kz) ∈ P.asIdeal → P ∈ S) ∧
    ∃ f : ℕ, f ≠ 0 ∧ (∀ P ∈ S, absNorm P.asIdeal = p ^ f) ∧
      ∏ P ∈ S, (1 - C (psiCHom P.asIdeal) * X ^ f) = crossPS p

theorem finish_twoC (h5 : 5 ≤ p) (hf : orderOf (p : ZMod 12) = 2) {d e : Fin 4 → ℤ}
    (hNd : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hNe : normC e = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hcov : ∀ Q : Ideal (𝓞 Kz), Q.IsPrime → (p : 𝓞 Kz) ∈ Q →
      Q = span {coord d} ∨ Q = span {coord e})
    (hde : span {coord d} ≠ span {coord e})
    (hval : (1 - C (psiCHom (span {coord d})) * X ^ 2) *
      (1 - C (psiCHom (span {coord e})) * X ^ 2) = crossPS p) :
    LocalIdentityC p := by
  classical
  have hne : mkH h5 hNd ≠ mkH h5 hNe := fun h ↦ hde (congrArg (·.asIdeal) h)
  refine ⟨{mkH h5 hNd, mkH h5 hNe}, fun P hP ↦ ?_, 2, two_ne_zero, fun P hP ↦ ?_, ?_⟩
  · rcases hcov P.asIdeal P.isPrime hP with h | h
    · exact Finset.mem_insert.mpr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hNd).asIdeal from h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (IsDedekindDomain.HeightOneSpectrum.ext (show P.asIdeal = (mkH h5 hNe).asIdeal from h))))
  · rcases Finset.mem_insert.mp hP with rfl | hP
    · rw [← hf]; exact absNorm_span_coord_eq hNd
    · rw [Finset.mem_singleton.mp hP, ← hf]; exact absNorm_span_coord_eq hNe
  · rw [Finset.prod_pair hne, mkH_asIdeal, mkH_asIdeal]; exact hval

theorem finish_fourC (h5 : 5 ≤ p) (hf : orderOf (p : ZMod 12) = 1) {c : Fin 4 → ℤ}
    (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hval : (1 - C (psiCHom (span {coord c})) * X ^ 1) *
      (1 - C (psiCHom (span {coord (gal5 c)})) * X ^ 1) *
      (1 - C (psiCHom (span {coord (gal7 c)})) * X ^ 1) *
      (1 - C (psiCHom (span {coord (gal11 c)})) * X ^ 1) = crossPS p) :
    LocalIdentityC p := by
  classical
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hprod := prod_spans c
  rw [hN, hf, pow_one, Int.cast_natCast] at hprod
  have key : ∀ {d e : Fin 4 → ℤ} (hNd : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
      (hNe : normC e = (p : ℤ) ^ orderOf (p : ZMod 12)),
      span {coord d} * span {coord e} ∣ span {(p : 𝓞 Kz)} → mkH h5 hNd ≠ mkH h5 hNe := by
    intro d e hNd hNe hdvd h
    have he : span {coord d} = span {coord e} := congrArg (·.asIdeal) h
    rw [← he] at hdvd
    have := isPrime_span_coord h5 hNd
    exact not_sq_dvd_span h5 _ (mem_of_coord_mem hNd _ (mem_span_singleton_self _))
      (by rwa [sq])
  set I1 := span {coord c}
  set I5 := span {coord (gal5 c)}
  set I7 := span {coord (gal7 c)}
  set I11 := span {coord (gal11 c)}
  have d15 : I1 * I5 ∣ span {(p : 𝓞 Kz)} := ⟨I7 * I11, by rw [← hprod]⟩
  have d17 : I1 * I7 ∣ span {(p : 𝓞 Kz)} := ⟨I5 * I11, by rw [← hprod]; ring⟩
  have d111 : I1 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I5 * I7, by rw [← hprod]; ring⟩
  have d57 : I5 * I7 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I11, by rw [← hprod]; ring⟩
  have d511 : I5 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I7, by rw [← hprod]; ring⟩
  have d711 : I7 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I5, by rw [← hprod]; ring⟩
  refine ⟨{mkH h5 hN, mkH h5 hN5, mkH h5 hN7, mkH h5 hN11}, fun P hP ↦ ?_, 1, one_ne_zero,
    fun P hP ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases conj_cover h5 hN P.asIdeal hP with h | h | h | h
    · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN).asIdeal from h))
    · exact Or.inr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN5).asIdeal from h)))
    · exact Or.inr (Or.inr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN7).asIdeal from h))))
    · exact Or.inr (Or.inr (Or.inr (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN11).asIdeal from h))))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [← hf]
    rcases hP with rfl | rfl | rfl | rfl
    · exact absNorm_span_coord_eq hN
    · exact absNorm_span_coord_eq hN5
    · exact absNorm_span_coord_eq hN7
    · exact absNorm_span_coord_eq hN11
  · rw [Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨key hN hN5 d15, key hN hN7 d17, key hN hN11 d111⟩),
      Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨key hN5 hN7 d57, key hN5 hN11 d511⟩),
      Finset.prod_pair (key hN7 hN11 d711), mkH_asIdeal, mkH_asIdeal, mkH_asIdeal, mkH_asIdeal,
      ← hval]
    ring

theorem trace32_eq_zero (h4 : p % 4 = 3) : (curve32 (ZMod p)).frobeniusTrace = 0 :=
  S56.frobeniusTrace_curve32_inert p (by omega)

theorem trace27_eq_zero (h3 : p % 3 = 2) : (curve27 (ZMod p)).frobeniusTrace = 0 :=
  frobeniusTrace_curve27_of_not_dvd (by rw [ZMod.card]; omega)

/-- **The local identity**: for `p ≥ 5`, `∏_{𝔓 ∣ p} (1 − Ψ(𝔓) X^f)` is
`det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))`, case by case in `p mod 12`. -/
theorem localIdentityC (h5 : 5 ≤ p) : LocalIdentityC p := by
  obtain ⟨c, hpc, hN⟩ := exists_prime_coord h5
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have v1 := psiCHom_span_coord c
  have v5 : psiCHom (span {coord (gal5 c)}) =
      chiI (toGI (normI c)) * chiR (star (toZw (normRho c))) := by
    rw [psiCHom_span_coord, normI_gal5, normRho_gal5, toZw_conjRho]
  have v7 : psiCHom (span {coord (gal7 c)}) =
      chiI (star (toGI (normI c))) * chiR (toZw (normRho c)) := by
    rw [psiCHom_span_coord, normI_gal7, toGI_star, normRho_gal7]
  have v11 : psiCHom (span {coord (gal11 c)}) =
      chiI (star (toGI (normI c))) * chiR (star (toZw (normRho c))) := by
    rw [psiCHom_span_coord, normI_gal11, toGI_star, normRho_gal11, toZw_conjRho]
  have ha : toGI (normI c) * star (toGI (normI c)) = (p : ℤ[i]) ^ orderOf (p : ZMod 12) := by
    rw [toGI_mul_star, hN]; push_cast; ring
  have hb : toZw (normRho c) * star (toZw (normRho c)) = (p : Zω) ^ orderOf (p : ZMod 12) := by
    rw [toZw_mul_star, hN]; push_cast; ring
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := RankinHecke.three_ne_of_five_le hp.out h5
  have hprod := prod_spans c
  by_cases h1 : p % 12 = 1
  · have hf := orderOf_one_mod h1
    rw [hf, pow_one] at ha hb
    obtain ⟨hs, hP⟩ := gauss_splitC (by omega) ha
    obtain ⟨hσ, hQ⟩ := eis_splitC (by omega) hb
    refine finish_fourC h5 hf hN ?_
    have hPQ : C (chiI (toGI (normI c))) * C (chiI (star (toGI (normI c)))) =
        C (chiR (toZw (normRho c))) * C (chiR (star (toZw (normRho c)))) := by
      rw [← map_mul, ← map_mul, ← hP, hQ]
    rw [v1, v5, v7, v11, crossPS_eq, hs, hσ, hP]
    simp only [map_mul, map_add, pow_one]
    rw [mixedS_split_split hPQ]
  have hf := orderOf_ne_one_mod h5 h1
  rw [hf] at ha hb
  have hq : p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hq with hq | hq | hq
  · -- `p ≡ 5 (12)`: `σ₅` is Frobenius, the primes are `(π)` and `(σ₇π)`.
    have e5 : span {coord c} = span {coord (gal5 c)} :=
      eq_span_of_coord_mem h5 hN5 _ (frob_mem5 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN7
    have hp7 := mem_of_coord_mem hN7 _ (mem_span_singleton_self (coord (gal7 c)))
    have e11 : span {coord (gal7 c)} = span {coord (gal11 c)} := by
      have := frob_mem5 hq _ hp7 (mem_span_singleton_self (coord (gal7 c)))
      rw [gal5_gal7] at this
      exact eq_span_of_coord_mem h5 hN11 _ this
    refine finish_twoC h5 hf hN hN7 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inl (h.trans e5.symm)
      · exact Or.inr h
      · exact Or.inr (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e5, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hG := eis_inertC (by omega) hb
      obtain ⟨x₁, x₂, hs, hP, hx₁, hx₂⟩ := gauss_split_sqC (by omega) ha
        (not_assoc_I h5 _ hpc hcc (by rw [e5]; exact mem_span_singleton_self _))
      rw [v1, v7, hx₁, hx₂, hG, crossPS_eq, hs, trace27_eq_zero (by omega), hP, Int.cast_zero,
        map_zero]
      simp only [map_mul, map_add, map_neg, map_pow]
      rw [mixedS_split_inert]
  · -- `p ≡ 7 (12)`: `σ₇` is Frobenius, the primes are `(π)` and `(σ₅π)`.
    have e7 : span {coord c} = span {coord (gal7 c)} :=
      eq_span_of_coord_mem h5 hN7 _ (frob_mem7 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN5
    have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
    have e11 : span {coord (gal5 c)} = span {coord (gal11 c)} := by
      have := frob_mem7 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
      rw [gal7_gal5] at this
      exact eq_span_of_coord_mem h5 hN11 _ this
    refine finish_twoC h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (h.trans e7.symm)
      · exact Or.inr (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e7, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hF := gauss_inertC (by omega) ha
      obtain ⟨u₁, u₂, hσ, hQ, hu₁, hu₂⟩ := eis_split_sqC (by omega) hb
        (not_assoc_R h5 _ hpc hcc (by rw [e7]; exact mem_span_singleton_self _))
      rw [v1, v5, hu₁, hu₂, hF, crossPS_eq, hσ, trace32_eq_zero (by omega), hQ, Int.cast_zero,
        map_zero]
      simp only [map_mul, map_add, map_neg, map_pow]
      rw [mixedS_inert_split]
  · -- `p ≡ 11 (12)`: `σ₁₁` is Frobenius, the primes are `(π)` and `(σ₅π)`.
    have e11 : span {coord c} = span {coord (gal11 c)} :=
      eq_span_of_coord_mem h5 hN11 _ (frob_mem11 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN5
    have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
    have e7 : span {coord (gal5 c)} = span {coord (gal7 c)} := by
      have := frob_mem11 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
      rw [gal11_gal5] at this
      exact eq_span_of_coord_mem h5 hN7 _ this
    refine finish_twoC h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (h.trans e7.symm)
      · exact Or.inl (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e11, ← e7, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hF := gauss_inertC (by omega) ha
      have hG := eis_inertC (by omega) hb
      have hG' := eis_inertC (p := p) (by omega) (b := star (toZw (normRho c)))
        (by rw [star_star, mul_comm]; exact hb)
      rw [v1, v5, hF, hG, hG', crossPS_eq, trace32_eq_zero (by omega),
        trace27_eq_zero (by omega), Int.cast_zero, map_zero]
      simp only [map_mul, map_neg]
      rw [mixedS_inert_inert]

/-! ### The coefficient identity -/

section Coefficients

open TauCeti

theorem normCoeff_series (h5 : 5 ≤ p) :
    mk (fun k ↦ normCoeff Kz psiRaw.toIdealArithmeticFunction (p ^ k)) * crossPS p = 1 := by
  classical
  obtain ⟨S, hcov, f, hf0, hnorm, hprod⟩ := localIdentityC h5
  have hmul := MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction psiRaw
  have hlaf : ∀ P ∈ S, IdealArithmeticFunction.localArithmeticFactor
      psiRaw.toIdealArithmeticFunction P = ArithmeticFunction.ofPowerSeries p
        ((mk fun n ↦ psiCHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f)) := by
    intro P hP
    rw [IdealArithmeticFunction.localArithmeticFactor_def, hnorm P hP,
      ArithmeticFunction.ofPowerSeries_pow p hf0]
    congr 2
    ext n
    rw [IdealArithmeticFunction.coeff_localPowerSeries, coeff_mk,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow, map_pow]
    rfl
  have key : mk (fun k ↦ normCoeff Kz psiRaw.toIdealArithmeticFunction (p ^ k)) =
      ∏ P ∈ S, (mk fun n ↦ psiCHom P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f) := by
    ext k
    rw [coeff_mk, IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      hmul hp.out S hcov k, Finset.prod_congr rfl hlaf, ← map_prod,
      ArithmeticFunction.ofPowerSeries_apply_pow hp.out.one_lt]
  rw [key, ← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun P _ ↦ PsiLSeries.subst_mul_one_sub _ hf0)

theorem crossFunC_series (h5 : 5 ≤ p) : mk (fun k ↦ crossFunC (p ^ k)) * crossPS p = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (bell_crossFun_mul p h5)
  rw [map_mul, map_one] at h
  rw [← h, crossPS]
  congr 1

theorem series_small (hp2 : p = 2 ∨ p = 3) :
    mk (fun k ↦ crossFunC (p ^ k)) = 1 ∧
      mk (fun k ↦ normCoeff Kz psiRaw.toIdealArithmeticFunction (p ^ k)) = 1 := by
  constructor
  · ext k
    have h := congrArg (coeff k) (bell_crossFun_of_lt p (by omega))
    rw [coeff_bell] at h
    rw [coeff_mk, crossFunC, h, coeff_one, coeff_one]
    split_ifs <;> simp
  · ext k
    rw [coeff_mk, coeff_one]
    rcases k with _ | k
    · simp only [pow_zero, normCoeff_apply_one, ↓reduceIte]
      exact (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction psiRaw).map_one
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [normCoeff_eq_sum_absNormFiber]
      apply Finset.sum_eq_zero
      intro I hI
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, psiRaw_apply,
        psiCHom_eq_zero_iff, Ideal.mem_absNormFiber.mp hI]
      intro h
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) h
      rcases hp2 with rfl | rfl <;> norm_num at this

/-- **At every prime the two coefficient series agree.** -/
theorem series_eq : mk (fun k ↦ normCoeff Kz psiRaw.toIdealArithmeticFunction (p ^ k)) =
    mk (fun k ↦ crossFunC (p ^ k)) := by
  by_cases h5 : 5 ≤ p
  · exact PsiLSeries.eq_of_mul_eq_one (normCoeff_series h5) (crossFunC_series h5)
  · have hp2 : p = 2 ∨ p = 3 := by
      have h2 := hp.out.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp.out (by decide)
    obtain ⟨h1, h2⟩ := series_small hp2
    rw [h1, h2]

omit hp in
/-- **`Σ_{N𝔞 = n} Ψ(𝔞) = c(n)`**: the ideal sums of the cross character are the coefficients of
`L(H¹(E_i) ⊗ H¹(E_ρ), s)`, as arithmetic functions. -/
theorem normCoeff_psiRaw_eq :
    normCoeff Kz psiRaw.toIdealArithmeticFunction = (crossFun : ArithmeticFunction ℂ) := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction psiRaw).normCoeff _
    crossFun_isMultiplicative.intCast]
  intro q i hq
  have : Fact q.Prime := ⟨hq⟩
  have h := congrArg (coeff i) (series_eq (p := q))
  rw [coeff_mk, coeff_mk] at h
  rw [h, ArithmeticFunction.intCoe_apply]
  rfl

omit hp in
theorem normCoeff_psiRaw_apply (n : ℕ) :
    normCoeff Kz psiRaw.toIdealArithmeticFunction n = crossFunC n := by
  rw [normCoeff_psiRaw_eq, ArithmeticFunction.intCoe_apply]
  rfl

omit hp in
/-- **The algebraic half of `CrossHeckeInput`**: `n · Σ_{N𝔞 = n} Ψ₀(𝔞) = c(n)` for every `n`. -/
theorem natCast_mul_normCoeff_psiZero_eq (n : ℕ) :
    (n : ℂ) * normCoeff Kz psiZero.toIdealArithmeticFunction n = crossFunC n := by
  rw [natCast_mul_normCoeff_psiZero, normCoeff_psiRaw_apply]

/-- **`CrossHeckeInput` from the two cancellation bounds** for `Ψ₀` and `Ψ₀²`: the weight and the
coefficient identity are now proved, so these two bounds are all that is left. -/
noncomputable def crossHeckeInput (h1 : HasCancellation psiZero)
    (h2 : HasCancellation (psiZero ^ 2)) : CrossHeckeInput where
  w := psiZero
  coeff := natCast_mul_normCoeff_psiZero_eq
  cancellation := h1
  cancellation_sq := h2

/-- **The double pole of `L(H²(E_i × E_ρ), s)` at `s = 2`, from the two cancellation bounds.** -/
theorem hasPoleOfOrder_LH2Mixed_of_cancellation (h1 : HasCancellation psiZero)
    (h2 : HasCancellation (psiZero ^ 2)) :
    S41.HasPoleOfOrder (LH2Mixed (crossHeckeInput h1 h2).continuesToTwo) 2 2 :=
  (hasPoleOfOrder_LH2Mixed_cross (crossHeckeInput h1 h2)).1

end Coefficients

end TauTrack.HodgeRho.PsiCross
