import TauTrack.HodgeRho.AlphaBeta
import TauTrack.HodgeRho.PsiCrossLocal
import TauTrack.S54.Hodge27
import TauTrack.Dedekind.Twelve
import TauTrack.S62.H2Package

/-!
# Artin formalism: `L_K(α²) = L(f₁₆) L(f₁₆ ⊗ χ₋₃)`, `L_K(β²) = L(f₂₇) L(f₂₇ ⊗ χ₋₄)`

`K = ℚ(ζ₁₂)` contains `ℚ(i)` and `ℚ(ρ)`. The characters `α² = ψ_i² ∘ N_{K/ℚ(i)}` and
`β² = ψ_ρ² ∘ N_{K/ℚ(ρ)}` (`AlphaBeta.lean`) are base changes, so their `L`-functions over `K`
factor as `L`-functions over `ℚ` of the induced representations:
`Ind_{ℚ(i)}^ℚ ψ_i² ⊗ Ind_K^{ℚ(i)} 1 = Ind ψ_i² ⊕ Ind ψ_i² ⊗ χ₋₃`, and `L(Ind ψ_i², s) = L(f₁₆, s)`
with `f₁₆ = η(4z)⁶`; likewise for `ρ`, with `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z)` and `χ₋₄`. Here the
identity is proved one prime at a time, as an identity of Euler factors at every `p ≥ 5`.

* `alphaPS`, `betaPS`: `(1 − c_p(f₁₆)X + χ₋₄(p)p²X²)(1 − χ₋₃(p)c_p(f₁₆)X + χ₋₄(p)χ₋₃(p)²p²X²)`,
  the product of the Euler factors of `f₁₆` and of its twist by `χ₋₃`, and the same for `f₂₇`
  and `χ₋₄`, with `c_p` the `q`-expansion coefficients (`eta16Series`, `eta27HexSeries`).
* `coeff_eta16Series_split`, `coeff_eta27HexSeries_split`: `c_p(f₁₆) = a_p(E_i)² − 2p` at
  `p ≡ 1 (4)` and `c_p(f₂₇) = a_p(E_ρ)² − 2p` at `p ≡ 1 (3)` (S54's `trace_H2_eq_eta`,
  `trace_H2_curve27`); both vanish at the inert primes.
* **The decomposition law** (`localW_one`, `localW_five`, `localW_seven`, `localW_eleven`), for
  any function `w` on ideals: above `p ≡ 1 (12)` the four primes `(π), (σ₅π), (σ₇π), (σ₁₁π)` of
  degree `1`; above `p ≡ 5` the two primes `(π), (σ₇π)` of degree `2` (`σ₅` is Frobenius); above
  `p ≡ 7, 11` the two primes `(π), (σ₅π)` of degree `2`.
* **The local identities** (`localIdentityAlpha`, `localIdentityBeta`): for every `p ≥ 5`,
  `∏_{𝔓 ∣ p} (1 − α²(𝔓) X^f) = alphaPS p` and `∏_{𝔓 ∣ p} (1 − β²(𝔓) X^f) = betaPS p`. With
  `x₁ + x₂ = a_p(E_i)`, `x₁x₂ = p`: at `p ≡ 1 (12)` the values are `x₁², x₁², x₂², x₂²`; at
  `p ≡ 5` they are `x₁⁴, x₂⁴` on primes of degree `2`, and
  `(1 − x₁⁴X²)(1 − x₂⁴X²) = F(X)F(−X)` is Graeffe's root-squaring (S73's `graeffe`, the
  Verschiebung `V₂`): the twist by `χ₋₃(p) = −1` is `X ↦ −X`; at `p ≡ 7, 11` both values are
  `(−p)² = p²`. For `β²` the roles of `p ≡ 5` and `p ≡ 7` are exchanged.
* **The ramified primes** (`exists_ramified_coord`, `localW_ramified`): above `2` and above `3`
  one prime of norm `4`, resp. `9` (TauCeti's cyclotomic splitting law). `α²` vanishes above `2`
  and is `χ_i(3)² = 9` above `3`; `β²` is `χ_ρ(2)² = 4` above `2` and vanishes above `3`. These
  match `L_2(f₁₆) L_2(f₁₆ ⊗ χ₋₃) = 1`, `L_3(f₁₆) = 1 − 9X²`, `L_2(f₂₇) = 1 − 4X²`,
  `L_3(f₂₇) L_3(f₂₇ ⊗ χ₋₄) = 1` (`localIdentityAlpha_two`, …, `localIdentityBeta_three`), so
  **the local identities hold at every prime** (`localIdentityAlpha_all`,
  `localIdentityBeta_all`).
* **The coefficient series** (`normCoeff_alpha_series_all`, `normCoeff_beta_series_all`): at
  every prime the ideal sums `Σ_{N𝔞 = p^k} α²(𝔞)` have generating series `1/alphaPS p`, and the
  same for `β²`.
* **Artin formalism as Dirichlet series** (`normCoeff_alphaRaw_eq`, `normCoeff_betaRaw_eq`):
  **`Σ_{N𝔞 = n} α²(𝔞) = Σ_{de = n} c₁₆(d) χ₋₃(e) c₁₆(e)`** and
  **`Σ_{N𝔞 = n} β²(𝔞) = Σ_{de = n} c₂₇(d) χ₋₄(e) c₂₇(e)`** for every `n`, i.e.
  `L_K(α², s) = L(f₁₆, s) L(f₁₆ ⊗ χ₋₃, s)` and `L_K(β², s) = L(f₂₇, s) L(f₂₇ ⊗ χ₋₄, s)` as
  formal Dirichlet series, with `f16AF = c₁₆` (S56's `rungFun 2`, the `q`-expansion of
  `η(4z)⁶`) and `f27AF = c₂₇` (`Zeta12.cRho`); the twists are pointwise products with the
  characters, whose Bell series are rescalings (`bell_pmul_charAF`).

Exact checks for `5 ≤ p < 100`: `scripts/numerics/hrho_fourfold.py` (Artin checks).

Classical sources: Artin (1923, 1931) for the formalism of induced representations; Hecke
(1920) and Deuring (1953) for the CM `L`-functions; Mackey for the restriction of an induced
representation; Graeffe (1837) for root-squaring.
-/

open NumberField Ideal PowerSeries
open scoped nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S54 TauTrack.S56 TauTrack.S69
  TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal TauTrack.S69.PsiPrimes

local notation "ℤ[i]" => GaussianInt

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The Euler factors of `f₁₆`, `f₂₇` and their twists -/

/-- `L_p(f₁₆) L_p(f₁₆ ⊗ χ₋₃)` as a power series in `X = p^{−s}`, inverted. -/
noncomputable def alphaPS (p : ℕ) : PowerSeries ℂ :=
  (1 - C ((coeff p eta16Series : ℤ) : ℂ) * X + C (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) * X ^ 2) *
    (1 - C (chiThree (p : ZMod 3) * ((coeff p eta16Series : ℤ) : ℂ)) * X +
      C (chiFour (p : ZMod 4) * chiThree (p : ZMod 3) ^ 2 * (p : ℂ) ^ 2) * X ^ 2)

/-- `L_p(f₂₇) L_p(f₂₇ ⊗ χ₋₄)` as a power series in `X = p^{−s}`, inverted. -/
noncomputable def betaPS (p : ℕ) : PowerSeries ℂ :=
  (1 - C ((coeff p eta27HexSeries : ℤ) : ℂ) * X +
      C (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) * X ^ 2) *
    (1 - C (chiFour (p : ZMod 4) * ((coeff p eta27HexSeries : ℤ) : ℂ)) * X +
      C (chiThree (p : ZMod 3) * chiFour (p : ZMod 4) ^ 2 * (p : ℂ) ^ 2) * X ^ 2)

/-- `c_p(f₁₆) = a_p(E_i)² − 2p` at a split prime. -/
theorem coeff_eta16Series_split (h4 : p % 4 = 1) :
    ((coeff p eta16Series : ℤ) : ℂ) =
      ((curve32 (ZMod p)).frobeniusTrace : ℂ) ^ 2 - 2 * (p : ℂ) := by
  have h := trace_H2_eq_eta p (by omega)
  rw [ZMod.χ₄_nat_one_mod_four h4] at h
  have h' : coeff p eta16Series = (curve32 (ZMod p)).frobeniusTrace ^ 2 - 2 * (p : ℤ) := by
    linarith
  rw [h']
  push_cast
  ring

/-- `c_p(f₂₇) = a_p(E_ρ)² − 2p` at a split prime. -/
theorem coeff_eta27HexSeries_split (h3 : p % 3 = 1) :
    ((coeff p eta27HexSeries : ℤ) : ℂ) =
      ((curve27 (ZMod p)).frobeniusTrace : ℂ) ^ 2 - 2 * (p : ℂ) := by
  have h := trace_H2_curve27 p (by omega)
  have hl : legendreSym 3 (p : ℤ) = 1 := by
    rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % (3 : ℕ) = 1 by push_cast; omega]
    exact legendreSym.at_one 3
  rw [hl] at h
  have h' : coeff p eta27HexSeries = (curve27 (ZMod p)).frobeniusTrace ^ 2 - 2 * (p : ℤ) := by
    linarith
  rw [h']
  push_cast
  ring

/-! ### The values of `α²` and `β²` at the conjugate primes -/

theorem alphaSqHom_span_coord (d : Fin 4 → ℤ) :
    alphaSqHom (span {coord d}) = chiI (toGI (normI d)) ^ 2 := by
  rw [alphaSqHom_span, alphaSqC, n1, coords_coord]

theorem betaSqHom_span_coord (d : Fin 4 → ℤ) :
    betaSqHom (span {coord d}) = chiR (toZw (normRho d)) ^ 2 := by
  rw [betaSqHom_span, betaSqC, n2, coords_coord]

/-! ### The decomposition law above `p`, for any function on ideals -/

/-- The local identity at `p` for a function `w` on the ideals of `ℤ[ζ₁₂]` and a series `T`. -/
def LocalIdentityW (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ) (p : ℕ) : Prop :=
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)),
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz), (p : 𝓞 Kz) ∈ P.asIdeal → P ∈ S) ∧
    ∃ f : ℕ, f ≠ 0 ∧ (∀ P ∈ S, absNorm P.asIdeal = p ^ f) ∧
      ∏ P ∈ S, (1 - C (w P.asIdeal) * X ^ f) = T

theorem finish_twoW (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ) (h5 : 5 ≤ p)
    (hf : orderOf (p : ZMod 12) = 2) {d e : Fin 4 → ℤ}
    (hNd : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hNe : normC e = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hcov : ∀ Q : Ideal (𝓞 Kz), Q.IsPrime → (p : 𝓞 Kz) ∈ Q →
      Q = span {coord d} ∨ Q = span {coord e})
    (hde : span {coord d} ≠ span {coord e})
    (hval : (1 - C (w (span {coord d})) * X ^ 2) * (1 - C (w (span {coord e})) * X ^ 2) = T) :
    LocalIdentityW w T p := by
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

/-- `p ≡ 1 (12)`: four primes `(π), (σ₅π), (σ₇π), (σ₁₁π)` of degree `1`. -/
theorem localW_one (h5 : 5 ≤ p) (h1 : p % 12 = 1) {c : Fin 4 → ℤ}
    (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12)) (w : Ideal (𝓞 Kz) → ℂ)
    (T : PowerSeries ℂ)
    (hval : (1 - C (w (span {coord c})) * X ^ 1) * (1 - C (w (span {coord (gal5 c)})) * X ^ 1) *
      (1 - C (w (span {coord (gal7 c)})) * X ^ 1) *
      (1 - C (w (span {coord (gal11 c)})) * X ^ 1) = T) :
    LocalIdentityW w T p := by
  classical
  have hf := orderOf_one_mod h1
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

/-- `p ≡ 5 (12)`: `σ₅` is Frobenius, the primes above `p` are `(π)` and `(σ₇π)`. -/
theorem localW_five (h5 : 5 ≤ p) (hq : p % 12 = 5) {c : Fin 4 → ℤ}
    (hpc : (p : 𝓞 Kz) ∈ span {coord c}) (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12))
    (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ)
    (hval : (1 - C (w (span {coord c})) * X ^ 2) *
      (1 - C (w (span {coord (gal7 c)})) * X ^ 2) = T) :
    LocalIdentityW w T p := by
  have hf := orderOf_ne_one_mod h5 (by omega : p % 12 ≠ 1)
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  have hprod := prod_spans c
  have e5 : span {coord c} = span {coord (gal5 c)} :=
    eq_span_of_coord_mem h5 hN5 _ (frob_mem5 hq _ hpc hcc)
  have := isPrime_span_coord h5 hN7
  have hp7 := mem_of_coord_mem hN7 _ (mem_span_singleton_self (coord (gal7 c)))
  have e11 : span {coord (gal7 c)} = span {coord (gal11 c)} := by
    have := frob_mem5 hq _ hp7 (mem_span_singleton_self (coord (gal7 c)))
    rw [gal5_gal7] at this
    exact eq_span_of_coord_mem h5 hN11 _ this
  refine finish_twoW w T h5 hf hN hN7 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) hval
  · rcases conj_cover h5 hN Q hpQ with h | h | h | h
    · exact Or.inl h
    · exact Or.inl (h.trans e5.symm)
    · exact Or.inr h
    · exact Or.inr (h.trans e11.symm)
  · apply span_sq_ne_pow_four h5 _ hpc
    rw [← e5, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
    exact hprod.symm.trans (by ring)

/-- `p ≡ 7 (12)`: `σ₇` is Frobenius, the primes above `p` are `(π)` and `(σ₅π)`. -/
theorem localW_seven (h5 : 5 ≤ p) (hq : p % 12 = 7) {c : Fin 4 → ℤ}
    (hpc : (p : 𝓞 Kz) ∈ span {coord c}) (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12))
    (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ)
    (hval : (1 - C (w (span {coord c})) * X ^ 2) *
      (1 - C (w (span {coord (gal5 c)})) * X ^ 2) = T) :
    LocalIdentityW w T p := by
  have hf := orderOf_ne_one_mod h5 (by omega : p % 12 ≠ 1)
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  have hprod := prod_spans c
  have e7 : span {coord c} = span {coord (gal7 c)} :=
    eq_span_of_coord_mem h5 hN7 _ (frob_mem7 hq _ hpc hcc)
  have := isPrime_span_coord h5 hN5
  have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
  have e11 : span {coord (gal5 c)} = span {coord (gal11 c)} := by
    have := frob_mem7 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
    rw [gal7_gal5] at this
    exact eq_span_of_coord_mem h5 hN11 _ this
  refine finish_twoW w T h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) hval
  · rcases conj_cover h5 hN Q hpQ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (h.trans e7.symm)
    · exact Or.inr (h.trans e11.symm)
  · apply span_sq_ne_pow_four h5 _ hpc
    rw [← e7, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
    exact hprod.symm.trans (by ring)

/-- `p ≡ 11 (12)`: `σ₁₁` is Frobenius, the primes above `p` are `(π)` and `(σ₅π)`. -/
theorem localW_eleven (h5 : 5 ≤ p) (hq : p % 12 = 11) {c : Fin 4 → ℤ}
    (hpc : (p : 𝓞 Kz) ∈ span {coord c}) (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12))
    (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ)
    (hval : (1 - C (w (span {coord c})) * X ^ 2) *
      (1 - C (w (span {coord (gal5 c)})) * X ^ 2) = T) :
    LocalIdentityW w T p := by
  have hf := orderOf_ne_one_mod h5 (by omega : p % 12 ≠ 1)
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  have hprod := prod_spans c
  have e11 : span {coord c} = span {coord (gal11 c)} :=
    eq_span_of_coord_mem h5 hN11 _ (frob_mem11 hq _ hpc hcc)
  have := isPrime_span_coord h5 hN5
  have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
  have e7 : span {coord (gal5 c)} = span {coord (gal7 c)} := by
    have := frob_mem11 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
    rw [gal11_gal5] at this
    exact eq_span_of_coord_mem h5 hN7 _ this
  refine finish_twoW w T h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) hval
  · rcases conj_cover h5 hN Q hpQ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (h.trans e7.symm)
    · exact Or.inl (h.trans e11.symm)
  · apply span_sq_ne_pow_four h5 _ hpc
    rw [← e11, ← e7, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
    exact hprod.symm.trans (by ring)

/-! ### The local identities -/

/-- The statement of the local identity for `α²` at `p`. -/
def LocalIdentityAlpha (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)),
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz), (p : 𝓞 Kz) ∈ P.asIdeal → P ∈ S) ∧
    ∃ f : ℕ, f ≠ 0 ∧ (∀ P ∈ S, absNorm P.asIdeal = p ^ f) ∧
      ∏ P ∈ S, (1 - C (alphaSqHom P.asIdeal) * X ^ f) = alphaPS p

/-- The statement of the local identity for `β²` at `p`. -/
def LocalIdentityBeta (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)),
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz), (p : 𝓞 Kz) ∈ P.asIdeal → P ∈ S) ∧
    ∃ f : ℕ, f ≠ 0 ∧ (∀ P ∈ S, absNorm P.asIdeal = p ^ f) ∧
      ∏ P ∈ S, (1 - C (betaSqHom P.asIdeal) * X ^ f) = betaPS p

theorem mod_twelve_cases (h5 : 5 ≤ p) (h1 : ¬ p % 12 = 1) :
    p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := RankinHecke.three_ne_of_five_le hp.out h5
  omega

/-- **`L_K(α²) = L(f₁₆) L(f₁₆ ⊗ χ₋₃)` at `p ≥ 5`**:
`∏_{𝔓 ∣ p} (1 − α²(𝔓) X^f) = (1 − c_pX + χ₋₄(p)p²X²)(1 − χ₋₃(p)c_pX + χ₋₄(p)p²X²)`. -/
theorem localIdentityAlpha (h5 : 5 ≤ p) : LocalIdentityAlpha p := by
  obtain ⟨c, hpc, hN⟩ := exists_prime_coord h5
  have v1 := alphaSqHom_span_coord c
  have v5 : alphaSqHom (span {coord (gal5 c)}) = chiI (toGI (normI c)) ^ 2 := by
    rw [alphaSqHom_span_coord, normI_gal5]
  have v7 : alphaSqHom (span {coord (gal7 c)}) = chiI (star (toGI (normI c))) ^ 2 := by
    rw [alphaSqHom_span_coord, normI_gal7, toGI_star]
  have v11 : alphaSqHom (span {coord (gal11 c)}) = chiI (star (toGI (normI c))) ^ 2 := by
    rw [alphaSqHom_span_coord, normI_gal11, toGI_star]
  have ha : toGI (normI c) * star (toGI (normI c)) = (p : ℤ[i]) ^ orderOf (p : ZMod 12) := by
    rw [toGI_mul_star, hN]; push_cast; ring
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  by_cases h1 : p % 12 = 1
  · rw [orderOf_one_mod h1, pow_one] at ha
    obtain ⟨hs, hP⟩ := gauss_splitC (by omega) ha
    refine localW_one h5 h1 hN alphaSqHom _ ?_
    rw [v1, v5, v7, v11, alphaPS, coeff_eta16Series_split (by omega), hs,
      chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_one (by omega), hP]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  rw [orderOf_ne_one_mod h5 h1] at ha
  rcases mod_twelve_cases h5 h1 with hq | hq | hq
  · obtain ⟨x₁, x₂, hs, hP, hx₁, hx₂⟩ :=
      gauss_split_sqC (by omega) ha (not_assoc_I h5 _ hpc hcc (frob_mem5 hq _ hpc hcc))
    refine localW_five h5 hq hpc hN alphaSqHom _ ?_
    rw [v1, v7, hx₁, hx₂, alphaPS, coeff_eta16Series_split (by omega), hs,
      chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_two (by omega), hP]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_ofNat]
    ring
  · have hF := gauss_inertC (by omega) ha
    refine localW_seven h5 hq hpc hN alphaSqHom _ ?_
    rw [v1, v5, hF, alphaPS, coeff_eta16Series_of_mod_four (by omega),
      chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_one (by omega)]
    simp only [map_mul, map_pow, map_one, map_neg, map_zero, Int.cast_zero]
    ring
  · have hF := gauss_inertC (by omega) ha
    refine localW_eleven h5 hq hpc hN alphaSqHom _ ?_
    rw [v1, v5, hF, alphaPS, coeff_eta16Series_of_mod_four (by omega),
      chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_two (by omega)]
    simp only [map_mul, map_pow, map_one, map_neg, map_zero, Int.cast_zero]
    ring

/-- **`L_K(β²) = L(f₂₇) L(f₂₇ ⊗ χ₋₄)` at `p ≥ 5`**:
`∏_{𝔓 ∣ p} (1 − β²(𝔓) X^f) = (1 − c_pX + χ₋₃(p)p²X²)(1 − χ₋₄(p)c_pX + χ₋₃(p)p²X²)`. -/
theorem localIdentityBeta (h5 : 5 ≤ p) : LocalIdentityBeta p := by
  obtain ⟨c, hpc, hN⟩ := exists_prime_coord h5
  have v1 := betaSqHom_span_coord c
  have v5 : betaSqHom (span {coord (gal5 c)}) = chiR (star (toZw (normRho c))) ^ 2 := by
    rw [betaSqHom_span_coord, normRho_gal5, toZw_conjRho]
  have v7 : betaSqHom (span {coord (gal7 c)}) = chiR (toZw (normRho c)) ^ 2 := by
    rw [betaSqHom_span_coord, normRho_gal7]
  have v11 : betaSqHom (span {coord (gal11 c)}) = chiR (star (toZw (normRho c))) ^ 2 := by
    rw [betaSqHom_span_coord, normRho_gal11, toZw_conjRho]
  have hb : toZw (normRho c) * star (toZw (normRho c)) = (p : Zω) ^ orderOf (p : ZMod 12) := by
    rw [toZw_mul_star, hN]; push_cast; ring
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  by_cases h1 : p % 12 = 1
  · rw [orderOf_one_mod h1, pow_one] at hb
    obtain ⟨hs, hP⟩ := eis_splitC (by omega) hb
    refine localW_one h5 h1 hN betaSqHom _ ?_
    rw [v1, v5, v7, v11, betaPS, coeff_eta27HexSeries_split (by omega), hs,
      chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_one (by omega), hP]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  rw [orderOf_ne_one_mod h5 h1] at hb
  rcases mod_twelve_cases h5 h1 with hq | hq | hq
  · have hG := eis_inertC (by omega) hb
    refine localW_five h5 hq hpc hN betaSqHom _ ?_
    rw [v1, v7, hG, betaPS, coeff_eta27HexSeries_of_mod_three (by omega),
      chiFour_of_mod_four_eq_one (by omega), chiThree_of_mod_three_eq_two (by omega)]
    simp only [map_mul, map_pow, map_one, map_neg, map_zero, Int.cast_zero]
    ring
  · obtain ⟨u₁, u₂, hs, hP, hu₁, hu₂⟩ :=
      eis_split_sqC (by omega) hb (not_assoc_R h5 _ hpc hcc (frob_mem7 hq _ hpc hcc))
    refine localW_seven h5 hq hpc hN betaSqHom _ ?_
    rw [v1, v5, hu₁, hu₂, betaPS, coeff_eta27HexSeries_split (by omega), hs,
      chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_one (by omega), hP]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_ofNat]
    ring
  · have hG := eis_inertC (by omega) hb
    have hG' := eis_inertC (p := p) (by omega) (b := star (toZw (normRho c)))
      (by rw [star_star, mul_comm]; exact hb)
    refine localW_eleven h5 hq hpc hN betaSqHom _ ?_
    rw [v1, v5, hG, hG', betaPS, coeff_eta27HexSeries_of_mod_three (by omega),
      chiFour_of_mod_four_eq_three (by omega), chiThree_of_mod_three_eq_two (by omega)]
    simp only [map_mul, map_pow, map_one, map_neg, map_zero, Int.cast_zero]
    ring

/-! ### The ramified primes `2` and `3` -/

/-- Above `p = 2` and above `p = 3` there is one prime `(π)`, of norm `p²`. -/
theorem exists_ramified_coord (hp23 : p = 2 ∨ p = 3) :
    ∃ c : Fin 4 → ℤ, normC c = (p : ℤ) ^ 2 ∧ (span {coord c}).IsPrime ∧
      ∀ Q : Ideal (𝓞 Kz), Q.IsPrime → (p : 𝓞 Kz) ∈ Q → Q = span {coord c} := by
  obtain ⟨k, m, hn, hm, hord, htot⟩ : ∃ k m : ℕ, 12 = p ^ k * m ∧ ¬ p ∣ m ∧
      orderOf (p : ZMod m) = 2 ∧ m.totient = 2 := by
    rcases hp23 with rfl | rfl
    · exact ⟨2, 3, by norm_num, by norm_num, orderOf_eq_prime (by decide) (by decide), by decide⟩
    · exact ⟨1, 4, by norm_num, by norm_num, orderOf_eq_prime (by decide) (by decide), by decide⟩
  have hcount :=
    TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul (K := Kz) hn hm
  rw [hord, htot] at hcount
  obtain ⟨M, hM⟩ := Set.ncard_eq_one.mp
    (by omega : (primesOver (span {(p : ℤ)}) (𝓞 Kz)).ncard = 1)
  have hMmem : M ∈ primesOver (span {(p : ℤ)}) (𝓞 Kz) := by
    rw [hM]; exact Set.mem_singleton M
  have hnorm := absNorm_eq_pow_orderOf (K := Kz) hn hm hMmem
  rw [hord] at hnorm
  obtain ⟨x, rfl⟩ := exists_span M
  refine ⟨coords x, ?_, by rw [coord_coords]; exact hMmem.1, fun Q hQ hpQ ↦ ?_⟩
  · have h1 := absNorm_span_coord (coords x)
    rw [coord_coords, hnorm] at h1
    have h2 := Int.toNat_of_nonneg (normC_nonneg (coords x))
    rw [← h2, ← h1, Nat.cast_pow]
  · have hQmem : Q ∈ primesOver (span {(p : ℤ)}) (𝓞 Kz) := ⟨hQ, liesOver_of_mem Q hpQ⟩
    rw [hM, Set.mem_singleton_iff] at hQmem
    rw [coord_coords]
    exact hQmem

/-- `p = 2, 3`: one prime `(π)` of degree `2`. -/
theorem localW_ramified (hp23 : p = 2 ∨ p = 3) (w : Ideal (𝓞 Kz) → ℂ) (T : PowerSeries ℂ)
    (hval : ∀ c : Fin 4 → ℤ, normC c = (p : ℤ) ^ 2 →
      1 - C (w (span {coord c})) * X ^ 2 = T) :
    LocalIdentityW w T p := by
  classical
  obtain ⟨c, hN, hpr, hcov⟩ := exists_ramified_coord hp23
  have habs : absNorm (span {coord c}) = p ^ 2 := by
    rw [absNorm_span_coord, hN, ← Nat.cast_pow, Int.toNat_natCast]
  have hne : span {coord c} ≠ ⊥ := by
    intro h
    rw [h, absNorm_bot] at habs
    exact pow_ne_zero 2 hp.out.ne_zero habs.symm
  let P₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz) := ⟨span {coord c}, hpr, hne⟩
  refine ⟨{P₀}, fun P hP ↦ ?_, 2, two_ne_zero, fun P hP ↦ ?_, ?_⟩
  · exact Finset.mem_singleton.mpr (IsDedekindDomain.HeightOneSpectrum.ext
      (show P.asIdeal = P₀.asIdeal from hcov P.asIdeal P.isPrime hP))
  · rw [Finset.mem_singleton.mp hP]
    exact habs
  · rw [Finset.prod_singleton]
    exact hval c hN

theorem not_isCoprime_sq_self {q : ℤ} (hq : ¬ IsUnit q) : ¬ IsCoprime (q ^ 2) q := by
  intro h
  exact hq (IsCoprime.isUnit_of_dvd' h (dvd_pow_self q two_ne_zero) dvd_rfl)

/-- **`α²` at `2`**: it vanishes on the prime above `2`, and `L_2(f₁₆) L_2(f₁₆ ⊗ χ₋₃) = 1`. -/
theorem localIdentityAlpha_two : LocalIdentityAlpha 2 := by
  refine localW_ramified (Or.inl rfl) alphaSqHom _ fun c hN ↦ ?_
  have h0 : alphaSqHom (span {coord c}) = 0 := by
    rw [alphaSqHom_span, alphaSqC_eq_zero_of_not_coprime]
    rw [coords_coord, hN]
    exact not_isCoprime_sq_self (by exact_mod_cast not_isUnit_two)
  rw [h0, alphaPS, coeff_eta16Series_of_mod_four (by norm_num),
    chiFour_of_even (by norm_num), chiThree_of_mod_three_eq_two (by norm_num)]
  simp only [map_zero, map_mul, map_pow, map_neg, map_one, Int.cast_zero]
  ring

/-- **`α²` at `3`**: one prime of norm `9`, with `α²(𝔓) = χ_i(3)² = 9`; and
`L_3(f₁₆) = 1 − 9X²`, `L_3(f₁₆ ⊗ χ₋₃) = 1`. -/
theorem localIdentityAlpha_three : LocalIdentityAlpha 3 := by
  refine localW_ramified (Or.inr rfl) alphaSqHom _ fun c hN ↦ ?_
  have ha : toGI (normI c) * star (toGI (normI c)) = ((3 : ℕ) : ℤ[i]) ^ 2 := by
    rw [toGI_mul_star, hN]; norm_num
  rw [alphaSqHom_span_coord, gauss_inertC (p := 3) (by norm_num) ha, alphaPS,
    coeff_eta16Series_of_mod_four (by norm_num), chiFour_of_mod_four_eq_three (by norm_num),
    chiThree_of_mod_three_eq_zero (by norm_num)]
  simp only [map_zero, map_mul, map_pow, map_neg, map_one, Int.cast_zero]
  ring

/-- **`β²` at `2`**: one prime of norm `4`, with `β²(𝔓) = χ_ρ(2)² = 4`; and
`L_2(f₂₇) = 1 − 4X²`, `L_2(f₂₇ ⊗ χ₋₄) = 1`. -/
theorem localIdentityBeta_two : LocalIdentityBeta 2 := by
  refine localW_ramified (Or.inl rfl) betaSqHom _ fun c hN ↦ ?_
  have hb : toZw (normRho c) * star (toZw (normRho c)) = ((2 : ℕ) : Zω) ^ 2 := by
    rw [toZw_mul_star, hN]; norm_num
  rw [betaSqHom_span_coord, eis_inertC (p := 2) (by norm_num) hb, betaPS,
    coeff_eta27HexSeries_of_mod_three (by norm_num), chiFour_of_even (by norm_num),
    chiThree_of_mod_three_eq_two (by norm_num)]
  simp only [map_zero, map_mul, map_pow, map_neg, map_one, Int.cast_zero]
  ring

/-- **`β²` at `3`**: it vanishes on the prime above `3`, and `L_3(f₂₇) L_3(f₂₇ ⊗ χ₋₄) = 1`. -/
theorem localIdentityBeta_three : LocalIdentityBeta 3 := by
  refine localW_ramified (Or.inr rfl) betaSqHom _ fun c hN ↦ ?_
  have h0 : betaSqHom (span {coord c}) = 0 := by
    rw [betaSqHom_span, betaSqC_eq_zero_of_not_coprime]
    rw [coords_coord, hN]
    exact not_isCoprime_sq_self (by exact_mod_cast not_isUnit_three)
  rw [h0, betaPS, coeff_eta27HexSeries_of_mod_three (by norm_num),
    chiFour_of_mod_four_eq_three (by norm_num), chiThree_of_mod_three_eq_zero (by norm_num)]
  simp only [map_zero, map_mul, map_pow, map_neg, map_one, Int.cast_zero]
  ring

theorem prime_lt_five (h5 : ¬ 5 ≤ p) : p = 2 ∨ p = 3 := by
  have h2 := hp.out.two_le
  interval_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp.out (by decide)

/-- **The local identity for `α²` at every prime.** -/
theorem localIdentityAlpha_all : LocalIdentityAlpha p := by
  by_cases h5 : 5 ≤ p
  · exact localIdentityAlpha h5
  rcases prime_lt_five h5 with rfl | rfl
  · exact localIdentityAlpha_two
  · exact localIdentityAlpha_three

/-- **The local identity for `β²` at every prime.** -/
theorem localIdentityBeta_all : LocalIdentityBeta p := by
  by_cases h5 : 5 ≤ p
  · exact localIdentityBeta h5
  rcases prime_lt_five h5 with rfl | rfl
  · exact localIdentityBeta_two
  · exact localIdentityBeta_three

/-! ### The coefficient series -/

section Coefficients

open TauCeti

/-- A local identity for a multiplicative ideal weight inverts its coefficient series at `p`. -/
theorem normCoeff_series_of_local (W : MultiplicativeIdealWeight Kz) {T : PowerSeries ℂ}
    (h : LocalIdentityW W T p) :
    mk (fun k ↦ normCoeff Kz W.toIdealArithmeticFunction (p ^ k)) * T = 1 := by
  classical
  obtain ⟨S, hcov, f, hf0, hnorm, hprod⟩ := h
  have hmul := MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction W
  have hlaf : ∀ P ∈ S, IdealArithmeticFunction.localArithmeticFactor
      W.toIdealArithmeticFunction P = ArithmeticFunction.ofPowerSeries p
        ((mk fun n ↦ W P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f)) := by
    intro P hP
    rw [IdealArithmeticFunction.localArithmeticFactor_def, hnorm P hP,
      ArithmeticFunction.ofPowerSeries_pow p hf0]
    congr 2
    ext n
    rw [IdealArithmeticFunction.coeff_localPowerSeries, coeff_mk,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow, map_pow]
  have key : mk (fun k ↦ normCoeff Kz W.toIdealArithmeticFunction (p ^ k)) =
      ∏ P ∈ S, (mk fun n ↦ W P.asIdeal ^ n).subst ((X : PowerSeries ℂ) ^ f) := by
    ext k
    rw [coeff_mk, IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      hmul hp.out S hcov k, Finset.prod_congr rfl hlaf, ← map_prod,
      ArithmeticFunction.ofPowerSeries_apply_pow hp.out.one_lt]
  rw [key, ← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun P _ ↦ PsiLSeries.subst_mul_one_sub _ hf0)

/-- **The `α²` ideal sums at `p ≥ 5`**: `Σ_k (Σ_{N𝔞 = p^k} α²(𝔞)) X^k = 1/alphaPS p`. -/
theorem normCoeff_alpha_series (h5 : 5 ≤ p) :
    mk (fun k ↦ normCoeff Kz alphaRaw.toIdealArithmeticFunction (p ^ k)) * alphaPS p = 1 :=
  normCoeff_series_of_local alphaRaw (localIdentityAlpha h5)

/-- **The `β²` ideal sums at `p ≥ 5`**: `Σ_k (Σ_{N𝔞 = p^k} β²(𝔞)) X^k = 1/betaPS p`. -/
theorem normCoeff_beta_series (h5 : 5 ≤ p) :
    mk (fun k ↦ normCoeff Kz betaRaw.toIdealArithmeticFunction (p ^ k)) * betaPS p = 1 :=
  normCoeff_series_of_local betaRaw (localIdentityBeta h5)

/-- The `α²` ideal sums at every prime. -/
theorem normCoeff_alpha_series_all :
    mk (fun k ↦ normCoeff Kz alphaRaw.toIdealArithmeticFunction (p ^ k)) * alphaPS p = 1 :=
  normCoeff_series_of_local alphaRaw localIdentityAlpha_all

/-- The `β²` ideal sums at every prime. -/
theorem normCoeff_beta_series_all :
    mk (fun k ↦ normCoeff Kz betaRaw.toIdealArithmeticFunction (p ^ k)) * betaPS p = 1 :=
  normCoeff_series_of_local betaRaw localIdentityBeta_all

end Coefficients

/-! ### Artin formalism as an identity of arithmetic functions -/

section Global

open ArithmeticFunction TauCeti

/-- `c(n)`, the coefficients of `f₁₆ = η(4z)⁶` (S56's `rungFun 2`). -/
noncomputable def f16AF : ArithmeticFunction ℂ :=
  ((rungFun 2 : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- `χ₋₃(n) c(n)`, the coefficients of `f₁₆ ⊗ χ₋₃`. -/
noncomputable def f16TwAF : ArithmeticFunction ℂ := (charAF chiThree).pmul f16AF

/-- `c(n)`, the coefficients of `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z)` (`Zeta12.cRho`). -/
noncomputable def f27AF : ArithmeticFunction ℂ :=
  ((Zeta12.cRho : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- `χ₋₄(n) c(n)`, the coefficients of `f₂₇ ⊗ χ₋₄`. -/
noncomputable def f27TwAF : ArithmeticFunction ℂ := (charAF chiFour).pmul f27AF

theorem f16AF_apply (n : ℕ) : f16AF n = ((coeff n eta16Series : ℤ) : ℂ) := by
  rw [f16AF, intCoe_apply, S62.rungFun_two_eq_coeff]

theorem f27AF_apply (n : ℕ) : f27AF n = ((coeff n eta27HexSeries : ℤ) : ℂ) := by
  rw [f27AF, intCoe_apply, Zeta12.cRho_apply]

theorem rescale_C_eq (a c : ℂ) : rescale a (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

theorem rescale_heckePoly (a c d : ℂ) :
    rescale a (TauTrack.heckePoly c d) = TauTrack.heckePoly (a * c) (a ^ 2 * d) := by
  simp only [TauTrack.heckePoly, map_sub, map_add, map_mul, map_one, map_pow, rescale_X,
    rescale_C_eq]
  ring

theorem map_heckePoly (a c : ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) (TauTrack.heckePoly a c) =
      TauTrack.heckePoly (a : ℂ) (c : ℂ) := by
  simp only [TauTrack.heckePoly, map_sub, map_add, map_mul, map_one, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, Int.coe_castRingHom]

theorem bell_intCoe (q : ℕ) (f : ArithmeticFunction ℤ) :
    TauTrack.bell q ((f : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell q f) := by
  ext k
  rw [TauTrack.coeff_bell, PowerSeries.coeff_map, TauTrack.coeff_bell, intCoe_apply, eq_intCast]

theorem bell_pmul_charAF {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ArithmeticFunction ℂ) :
    TauTrack.bell p ((charAF χ).pmul f) = rescale (χ p) (TauTrack.bell p f) := by
  ext k
  rw [TauTrack.coeff_bell, coeff_rescale, TauTrack.coeff_bell, pmul_apply]
  simp [toArithmeticFunction, hp.out.ne_zero]

theorem chi4_cube (x : ZMod 4) : ZMod.χ₄ x ^ (2 + 1) = ZMod.χ₄ x := by
  fin_cases x <;> decide

/-- `L_p(f₁₆)`: the Bell series of `c` inverts `1 − c_pX + χ₋₄(p)p²X²`. -/
theorem bell_f16AF :
    TauTrack.bell p f16AF * TauTrack.heckePoly ((coeff p eta16Series : ℤ) : ℂ)
      (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (bell_rungFun 2 p)
  rw [map_mul, map_one, map_heckePoly, chi4_cube, S62.rungFun_two_eq_coeff] at h
  rw [f16AF, bell_intCoe, chiFour_natCast]
  convert h using 3
  push_cast
  ring

/-- `L_p(f₂₇)`: the Bell series of `c` inverts `1 − c_pX + χ₋₃(p)p²X²`. -/
theorem bell_f27AF :
    TauTrack.bell p f27AF * TauTrack.heckePoly ((coeff p eta27HexSeries : ℤ) : ℂ)
      (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (Zeta12.bell_cRho p)
  rw [map_mul, map_one, map_heckePoly, Zeta12.cRho_apply] at h
  rw [f27AF, bell_intCoe, Zeta12.chiThree_natCast_eq]
  convert h using 3
  push_cast
  ring

theorem bell_f16_mul_alphaPS : TauTrack.bell p (f16AF * f16TwAF) * alphaPS p = 1 := by
  have h1 := bell_f16AF (p := p)
  have h2 := congrArg (rescale (chiThree (p : ZMod 3))) h1
  rw [map_mul, map_one, rescale_heckePoly] at h2
  have e : alphaPS p = TauTrack.heckePoly ((coeff p eta16Series : ℤ) : ℂ)
      (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) *
      TauTrack.heckePoly (chiThree (p : ZMod 3) * ((coeff p eta16Series : ℤ) : ℂ))
        (chiThree (p : ZMod 3) ^ 2 * (chiFour (p : ZMod 4) * (p : ℂ) ^ 2)) := by
    rw [alphaPS, TauTrack.heckePoly, TauTrack.heckePoly]
    simp only [map_mul, map_pow]
    ring
  rw [TauTrack.bell_mul hp.out, f16TwAF, bell_pmul_charAF, e]
  calc _ = (TauTrack.bell p f16AF * TauTrack.heckePoly ((coeff p eta16Series : ℤ) : ℂ)
      (chiFour (p : ZMod 4) * (p : ℂ) ^ 2)) *
      (rescale (chiThree (p : ZMod 3)) (TauTrack.bell p f16AF) *
        TauTrack.heckePoly (chiThree (p : ZMod 3) * ((coeff p eta16Series : ℤ) : ℂ))
          (chiThree (p : ZMod 3) ^ 2 * (chiFour (p : ZMod 4) * (p : ℂ) ^ 2))) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

theorem bell_f27_mul_betaPS : TauTrack.bell p (f27AF * f27TwAF) * betaPS p = 1 := by
  have h1 := bell_f27AF (p := p)
  have h2 := congrArg (rescale (chiFour (p : ZMod 4))) h1
  rw [map_mul, map_one, rescale_heckePoly] at h2
  have e : betaPS p = TauTrack.heckePoly ((coeff p eta27HexSeries : ℤ) : ℂ)
      (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) *
      TauTrack.heckePoly (chiFour (p : ZMod 4) * ((coeff p eta27HexSeries : ℤ) : ℂ))
        (chiFour (p : ZMod 4) ^ 2 * (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) := by
    rw [betaPS, TauTrack.heckePoly, TauTrack.heckePoly]
    simp only [map_mul, map_pow]
    ring
  rw [TauTrack.bell_mul hp.out, f27TwAF, bell_pmul_charAF, e]
  calc _ = (TauTrack.bell p f27AF * TauTrack.heckePoly ((coeff p eta27HexSeries : ℤ) : ℂ)
      (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) *
      (rescale (chiFour (p : ZMod 4)) (TauTrack.bell p f27AF) *
        TauTrack.heckePoly (chiFour (p : ZMod 4) * ((coeff p eta27HexSeries : ℤ) : ℂ))
          (chiFour (p : ZMod 4) ^ 2 * (chiThree (p : ZMod 3) * (p : ℂ) ^ 2))) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

omit hp in
/-- **`L_K(α², s) = L(f₁₆, s) L(f₁₆ ⊗ χ₋₃, s)` as Dirichlet series**:
`Σ_{N𝔞 = n} α²(𝔞) = Σ_{de = n} c(d) χ₋₃(e) c(e)` for every `n`. -/
theorem normCoeff_alphaRaw_eq :
    normCoeff Kz alphaRaw.toIdealArithmeticFunction = f16AF * f16TwAF := by
  have hf16 : f16AF.IsMultiplicative := (rungFun_isMultiplicative 2).intCast
  refine TauTrack.eq_of_bell_eq
    (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction alphaRaw).normCoeff
    (hf16.mul ((DirichletCharacter.isMultiplicative_toArithmeticFunction chiThree).pmul hf16))
    fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  exact PsiLSeries.eq_of_mul_eq_one normCoeff_alpha_series_all bell_f16_mul_alphaPS

omit hp in
/-- **`L_K(β², s) = L(f₂₇, s) L(f₂₇ ⊗ χ₋₄, s)` as Dirichlet series**:
`Σ_{N𝔞 = n} β²(𝔞) = Σ_{de = n} c(d) χ₋₄(e) c(e)` for every `n`. -/
theorem normCoeff_betaRaw_eq :
    normCoeff Kz betaRaw.toIdealArithmeticFunction = f27AF * f27TwAF := by
  have hf27 : f27AF.IsMultiplicative := Zeta12.cRho_isMultiplicative.intCast
  refine TauTrack.eq_of_bell_eq
    (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction betaRaw).normCoeff
    (hf27.mul ((DirichletCharacter.isMultiplicative_toArithmeticFunction chiFour).pmul hf27))
    fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  exact PsiLSeries.eq_of_mul_eq_one normCoeff_beta_series_all bell_f27_mul_betaPS

end Global

end TauTrack.HodgeRho.PsiCross
