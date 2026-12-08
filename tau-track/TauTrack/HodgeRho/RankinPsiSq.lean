import TauTrack.HodgeRho.FourfoldEuler
import TauTrack.Dedekind.Ramanujan

/-!
# The Rankin–Selberg `L`-function `L(f₁₆ ⊗ f₂₇, s)` is `L_K(Ψ², s)`

`f₁₆ = η(4z)⁶ = Σ aₙqⁿ` and `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z) = Σ bₙqⁿ` are the weight-`3` CM forms of
`ψ_i²` and `ψ_ρ²`, with characters `χ₋₄` and `χ₋₃`. Their Rankin–Selberg `L`-function is

  `L(f₁₆ ⊗ f₂₇, s) = L(χ₁₂, 2s − 4) · Σ aₙbₙ n^{−s}`,   `χ₁₂ = χ₋₄χ₋₃`,

the Dirichlet series of `rsAF(n) = Σ_{m²d = n} χ₁₂(m) m⁴ a_d b_d`. FourfoldEuler compared its Euler
factors `psiSqPS p` with those of `L_K(Ψ², s)`, `K = ℚ(ζ₁₂)`, `Ψ = αβ`, at every prime `p ≥ 5`
(`localIdentityPsiSq`). Here the comparison is completed at `2` and `3`, made an identity of
Dirichlet series, and the Rankin–Selberg function inherits the continuation of `L_K(Ψ², s)` by
Hecke cancellation (FourfoldEdge's `heckePsiSq`).

## Results

* `localIdentityPsiSq_two`, `localIdentityPsiSq_three`: **`Ψ²` vanishes on the primes above `2`
  and `3`, and `psiSqPS 2 = psiSqPS 3 = 1`** (`a₂ = 0`, `χ₋₄(2) = 0`; `b₃ = 0`, `χ₋₃(3) = 0`);
  with FourfoldEuler, `normCoeff_psiSq_series_all`: the `Ψ²` ideal sums invert `psiSqPS p` at
  every prime.
* `psiSqPS_mul_bell_abAF`: **the local Rankin identity at every prime**,
  `psiSqPS p · Σ_k a_{p^k} b_{p^k} X^k = 1 − χ₁₂(p) p⁴ X²` (S69's `rankin_local`).
* `bell_rsAF_mul`: the Bell series of `rsAF = sqChiAF * abAF` inverts `psiSqPS p` at every prime;
  `sqChiAF(m²) = χ₁₂(m) m⁴`, zero off the squares.
* `normCoeff_psiSq_eq_rsAF`: **`Σ_{N𝔞 = n} Ψ²(𝔞) = Σ_{m²d = n} χ₁₂(m) m⁴ a_d b_d` for every
  `n`**: `L_K(Ψ², s) = L(f₁₆ ⊗ f₂₇, s)` as formal Dirichlet series, the primes `2` and `3`
  included.
* `abAF_eq`: `abAF = sqMuAF * rsAF`, with `sqMuAF(m²) = μ(m) χ₁₂(m) m⁴` inverting `sqChiAF`
  (`sqChiAF_mul_sqMuAF`); so `Σ aₙbₙ n^{−s}` converges absolutely on `Re s > 3`
  (`summable_abAF`), the half-plane of `L_K(Ψ², s)`, not only on `Re s > 4`.
* `LRS`, `hasSum_rsAF`, `LRS_eq_mul`: **`L(f₁₆ ⊗ f₂₇, s) := L_K(Ψ², s)`, continued; on `Re s > 3`
  it is `Σ rsAF(n) n^{−s} = L(χ₁₂, 2s − 4) · Σ aₙbₙ n^{−s}`.**
* `differentiableAt_LRS`, `LRS_ne_zero`: **holomorphic on `Re s > 11/4`, no zero on
  `Re s ≥ 3`**, the edge of absolute convergence, where Tate's pole count of FourfoldTate
  needs it.

The functional equation `s ↦ 5 − s` (Rankin–Selberg unfolding at level `432`, or Hecke's theta
series over `K`) is not proved here.

Classical sources: R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n)*
(1939); A. Selberg, *Bemerkungen über eine Dirichletsche Reihe…* (1940); G. Shimura, *The special
values of the zeta functions associated with cusp forms* (1976), for characters; E. Hecke (1918,
1920) and M. Deuring (1953) for the CM forms as Hecke `L`-functions.
-/

open PowerSeries

namespace TauTrack.HodgeRho.RankinPsiSq

open NumberField Ideal TauTrack TauTrack.S54 TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve
  TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal TauTrack.S69.PsiPrimes TauTrack.HodgeRho.PsiCross
  TauTrack.HodgeRho.FourfoldEuler ArithmeticFunction TauCeti

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-! ### `Ψ²` at `2` and `3` -/

theorem not_isCoprime_sq_six {q : ℤ} (hq : q ∣ 6) (hu : ¬ IsUnit q) : ¬ IsCoprime (q ^ 2) 6 :=
  fun h ↦ hu (h.isUnit_of_dvd' (dvd_pow_self q two_ne_zero) hq)

/-- `Ψ` vanishes on the prime above `2` and on the prime above `3`. -/
theorem psiCHom_span_coord_eq_zero {p : ℕ} (hp23 : p = 2 ∨ p = 3) {c : Fin 4 → ℤ}
    (hN : normC c = (p : ℤ) ^ 2) : psiCHom (span {coord c}) = 0 := by
  rw [psiCHom_span, psiC_eq_zero_of_not_coprime]
  rw [coords_coord, hN]
  rcases hp23 with rfl | rfl
  · exact not_isCoprime_sq_six (by norm_num) (by norm_num [Int.isUnit_iff])
  · exact not_isCoprime_sq_six (by norm_num) (by norm_num [Int.isUnit_iff])

/-- `L_2(f₁₆ ⊗ f₂₇) = 1`: `a₂ = 0` and `χ₋₄(2) = 0`. -/
theorem psiSqPS_two : psiSqPS 2 = 1 := by
  rw [psiSqPS, coeff_eta16Series_of_mod_four (by norm_num), chiFour_of_even (by norm_num)]
  simp [tensorF]

/-- `L_3(f₁₆ ⊗ f₂₇) = 1`: `b₃ = 0` and `χ₋₃(3) = 0`. -/
theorem psiSqPS_three : psiSqPS 3 = 1 := by
  rw [psiSqPS, coeff_eta27HexSeries_of_mod_three (by norm_num),
    chiThree_of_mod_three_eq_zero (by norm_num)]
  simp [tensorF]

/-- **`Ψ²` at `2`**: one prime of degree `2`, where `Ψ² = 0`; and `psiSqPS 2 = 1`. -/
theorem localIdentityPsiSq_two : LocalIdentityW (fun I ↦ psiCHom I ^ 2) (psiSqPS 2) 2 := by
  refine localW_ramified (Or.inl rfl) _ _ fun c hN ↦ ?_
  rw [psiCHom_span_coord_eq_zero (p := 2) (Or.inl rfl) hN, psiSqPS_two]
  simp

/-- **`Ψ²` at `3`**: one prime of degree `2`, where `Ψ² = 0`; and `psiSqPS 3 = 1`. -/
theorem localIdentityPsiSq_three : LocalIdentityW (fun I ↦ psiCHom I ^ 2) (psiSqPS 3) 3 := by
  refine localW_ramified (Or.inr rfl) _ _ fun c hN ↦ ?_
  rw [psiCHom_span_coord_eq_zero (p := 3) (Or.inr rfl) hN, psiSqPS_three]
  simp

/-- **The local identity for `Ψ²` at every prime.** -/
theorem localIdentityPsiSq_all (p : ℕ) [Fact p.Prime] :
    LocalIdentityW (fun I ↦ psiCHom I ^ 2) (psiSqPS p) p := by
  by_cases h5 : 5 ≤ p
  · exact localIdentityPsiSq h5
  rcases prime_lt_five h5 with rfl | rfl
  · exact localIdentityPsiSq_two
  · exact localIdentityPsiSq_three

/-- **The `Ψ²` ideal sums at every prime**: `Σ_k (Σ_{N𝔞 = p^k} Ψ(𝔞)²) X^k = 1/psiSqPS p`. -/
theorem normCoeff_psiSq_series_all (p : ℕ) [Fact p.Prime] :
    mk (fun k ↦ normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction (p ^ k)) * psiSqPS p = 1 := by
  refine normCoeff_series_of_local (psiRaw ^ 2) ?_
  have e : (⇑(psiRaw ^ 2) : Ideal (𝓞 Kz) → ℂ) = fun I ↦ psiCHom I ^ 2 := funext fun I ↦ by
    rw [TauCeti.MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiRaw_apply]
  rw [e]
  exact localIdentityPsiSq_all p

/-! ### The local Rankin identity at every prime -/

/-- The Hecke recursion inverts `1 − aX + dX²`. -/
theorem mk_heckeSeq_mul {R : Type*} [CommRing R] (a d : R) :
    mk (S69.heckeSeq a d) * TauTrack.heckePoly a d = 1 := by
  rw [mul_comm, TauTrack.heckePoly]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_one]
  rw [show (X : PowerSeries R) * mk (S69.heckeSeq a d) = X ^ 1 * mk (S69.heckeSeq a d) by
    rw [pow_one], coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [S69.heckeSeq]
  · simp [S69.heckeSeq]
  · simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte, coeff_mk,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, S69.heckeSeq_add_two,
      show n + 2 ≠ 0 by omega]
    ring

theorem bell_eq_mk_heckeSeq {f : ArithmeticFunction ℂ} {p : ℕ} {a d : ℂ}
    (h : TauTrack.bell p f * TauTrack.heckePoly a d = 1) :
    TauTrack.bell p f = mk (S69.heckeSeq a d) :=
  PsiLSeries.eq_of_mul_eq_one h (mk_heckeSeq_mul a d)

/-- `aₙ bₙ`: the coefficients of `f₁₆` times those of `f₂₇`. -/
noncomputable def abAF : ArithmeticFunction ℂ := f16AF.pmul f27AF

theorem abAF_apply (n : ℕ) :
    abAF n = ((coeff n eta16Series : ℤ) : ℂ) * ((coeff n eta27HexSeries : ℤ) : ℂ) := by
  rw [abAF, pmul_apply, f16AF_apply, f27AF_apply]

theorem isMultiplicative_abAF : abAF.IsMultiplicative :=
  (rungFun_isMultiplicative 2).intCast.pmul Zeta12.cRho_isMultiplicative.intCast

/-- `a_{p^k} b_{p^k}` is the product of the two Hecke recursions at every prime. -/
theorem bell_abAF (p : ℕ) [Fact p.Prime] :
    TauTrack.bell p abAF = mk (S69.rsSeq ((coeff p eta16Series : ℤ) : ℂ)
      (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) ((coeff p eta27HexSeries : ℤ) : ℂ)
      (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) := by
  have h16 := bell_eq_mk_heckeSeq (bell_f16AF (p := p))
  have h27 := bell_eq_mk_heckeSeq (bell_f27AF (p := p))
  ext k
  have e16 := congrArg (coeff k) h16
  have e27 := congrArg (coeff k) h27
  rw [TauTrack.coeff_bell, coeff_mk] at e16 e27
  rw [TauTrack.coeff_bell, abAF, pmul_apply, coeff_mk, S69.rsSeq, e16, e27]

/-- `χ₋₄(p) χ₋₃(p) = χ₁₂(p)` at every prime (both sides vanish at `2` and `3`). -/
theorem chiFour_mul_chiThree (p : ℕ) [Fact p.Prime] :
    chiFour (p : ZMod 4) * chiThree (p : ZMod 3) = chiTwelve (p : ZMod 12) := by
  by_cases h5 : 5 ≤ p
  · exact (chiTwelve_of_coprime (coprime_twelve h5)).symm
  rcases prime_lt_five h5 with rfl | rfl
  · rw [chiFour_of_even (by norm_num), zero_mul, chiTwelve_of_not_coprime (by decide)]
  · rw [chiThree_of_mod_three_eq_zero (by norm_num), mul_zero,
      chiTwelve_of_not_coprime (by decide)]

/-- **The local Rankin identity at every prime**:
`det(1 − X·(Frob | f₁₆) ⊗ (Frob | f₂₇)) · Σ_k a_{p^k} b_{p^k} X^k = 1 − χ₁₂(p) p⁴ X²`. -/
theorem psiSqPS_mul_bell_abAF (p : ℕ) [Fact p.Prime] :
    psiSqPS p * TauTrack.bell p abAF = 1 - C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4) * X ^ 2 := by
  set A₁ : ℂ := ((coeff p eta16Series : ℤ) : ℂ)
  set D₁ : ℂ := chiFour (p : ZMod 4) * (p : ℂ) ^ 2
  set A₂ : ℂ := ((coeff p eta27HexSeries : ℤ) : ℂ)
  set D₂ : ℂ := chiThree (p : ZMod 3) * (p : ℂ) ^ 2
  have e : psiSqPS p = 1 - C (S69.e₁ A₁ A₂) * X + C (S69.e₂ A₁ D₁ A₂ D₂) * X ^ 2 -
      C (S69.e₃ A₁ D₁ A₂ D₂) * X ^ 3 + C (S69.e₄ D₁ D₂) * X ^ 4 := by
    simp only [psiSqPS, tensorF, S69.e₁, S69.e₂, S69.e₃, S69.e₄, A₁, D₁, A₂, D₂, map_sub, map_add,
      map_mul, map_pow, map_ofNat]
  have hDD : D₁ * D₂ = chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4 := by
    rw [← chiFour_mul_chiThree p]
    ring
  rw [e, bell_abAF, S69.rankin_local, hDD]

/-! ### `L(χ₁₂, 2s − 4)` and its inverse on the squares -/

theorem shiftAF_charAF_prime_pow {N : ℕ} (χ : DirichletCharacter ℂ N) (k p : ℕ) [Fact p.Prime]
    (j : ℕ) : shiftAF k (charAF χ) (p ^ j) = (χ p * (p : ℂ) ^ k) ^ j := by
  have h := congrArg (coeff j) (bell_shiftAF (p := p) k (charAF χ))
  rw [TauTrack.coeff_bell, coeff_rescale, TauTrack.bell_charAF χ Fact.out, geomSeries,
    coeff_mk] at h
  rw [h, mul_pow, mul_comm]

/-- `χ₁₂(m) m⁴` on `n = m²`, zero off the squares: the coefficients of `L(χ₁₂, 2s − 4)`. -/
noncomputable def sqChiAF : ArithmeticFunction ℂ := sqLift (shiftAF 4 (charAF chiTwelve))

theorem sqChiAF_sq (m : ℕ) : sqChiAF (m ^ 2) = chiTwelve (m : ZMod 12) * (m : ℂ) ^ 4 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sqChiAF]
  rw [sqChiAF, sqLift_sq, shiftAF_apply, mul_comm]
  simp [charAF, toArithmeticFunction, hm]

/-- `μ(m) χ₁₂(m) m⁴` on `n = m²`, zero off the squares: the coefficients of
`1/L(χ₁₂, 2s − 4)`. -/
noncomputable def sqMuAF : ArithmeticFunction ℂ :=
  sqLift (shiftAF 4 ((charAF chiTwelve).pmul μC))

theorem isMultiplicative_shiftAF {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (k : ℕ) :
    (shiftAF k f).IsMultiplicative :=
  isMultiplicative_pow.natCast.pmul hf

theorem isMultiplicative_sqChiAF : sqChiAF.IsMultiplicative :=
  isMultiplicative_sqLift (isMultiplicative_shiftAF
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chiTwelve) 4)

theorem isMultiplicative_sqMuAF : sqMuAF.IsMultiplicative :=
  isMultiplicative_sqLift (isMultiplicative_shiftAF
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction chiTwelve).pmul
      isMultiplicative_moebius.intCast) 4)

/-- `L_p(χ₁₂, 2s − 4)`: the Bell series of `sqChiAF` inverts `1 − χ₁₂(p) p⁴ X²`. -/
theorem bell_sqChiAF_mul (p : ℕ) [Fact p.Prime] :
    TauTrack.bell p sqChiAF * (1 - C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4) * X ^ 2) = 1 := by
  generalize ht : chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4 = t
  have hG : ∀ r, sqChiAF (p ^ r) = if Even r then t ^ (r / 2) else 0 := fun r ↦ by
    rw [sqChiAF, sqLift_prime_pow _ Fact.out, shiftAF_charAF_prime_pow, ht]
  rw [mul_comm]
  ext m
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one]
  simp only [TauTrack.coeff_bell, hG]
  rcases m with _ | _ | m
  · simp
  · simp
  · have h2 : m + 2 - 2 = m := by omega
    simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, h2, show m + 2 ≠ 0 by omega]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := hm.add even_two
      have hd : (m + 2) / 2 = m / 2 + 1 := by omega
      simp only [hm, hm2, ↓reduceIte, hd, pow_succ]
      ring
    · have hm2 : ¬ Even (m + 2) := fun h ↦ hm (by simpa [Nat.even_add] using h)
      simp [hm, hm2]

theorem coeff_one_sub_C_mul_X (t : ℂ) (j : ℕ) :
    coeff j (1 - C t * X : PowerSeries ℂ) = if j = 0 then 1 else if j = 1 then -t else 0 := by
  rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases j with _ | _ | j <;> simp

/-- The Bell series of `sqMuAF` is `1 − χ₁₂(p) p⁴ X²`. -/
theorem bell_sqMuAF (p : ℕ) [Fact p.Prime] :
    TauTrack.bell p sqMuAF = 1 - C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4) * X ^ 2 := by
  have hb : TauTrack.bell p (shiftAF 4 ((charAF chiTwelve).pmul μC)) =
      1 - C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4) * X := by
    rw [bell_shiftAF, bell_pmul_charAF, TauTrack.bell_moebius Fact.out]
    simp only [map_sub, map_one, rescale_X, map_mul, rescale_C_eq]
    rw [← mul_assoc, ← map_mul]
  generalize ht : chiTwelve (p : ZMod 12) * (p : ℂ) ^ 4 = t at hb ⊢
  have hv : ∀ j, shiftAF 4 ((charAF chiTwelve).pmul μC) (p ^ j) =
      if j = 0 then 1 else if j = 1 then -t else 0 := fun j ↦ by
    rw [← TauTrack.coeff_bell, hb, coeff_one_sub_C_mul_X]
  ext k
  rw [TauTrack.coeff_bell, sqMuAF, sqLift_prime_pow _ Fact.out, map_sub, coeff_one, coeff_C_mul,
    coeff_X_pow]
  simp only [hv]
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    by_cases he : Even (j + 3)
    · have he' := Nat.even_iff.mp he
      have h1 : (j + 3) / 2 ≠ 0 := by omega
      have h2 : (j + 3) / 2 ≠ 1 := by omega
      simp [he, h1, h2]
    · simp [he]

theorem sqChiAF_mul_sqMuAF : sqChiAF * sqMuAF = 1 := by
  refine TauTrack.eq_of_bell_eq (isMultiplicative_sqChiAF.mul isMultiplicative_sqMuAF)
    isMultiplicative_one fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  rw [TauTrack.bell_mul hq, bell_sqMuAF, TauTrack.bell_one hq.one_lt]
  exact bell_sqChiAF_mul q

/-! ### The Rankin–Selberg coefficients -/

/-- **The coefficients of `L(f₁₆ ⊗ f₂₇, s)`**: `rsAF(n) = Σ_{m²d = n} χ₁₂(m) m⁴ a_d b_d`. -/
noncomputable def rsAF : ArithmeticFunction ℂ := sqChiAF * abAF

theorem isMultiplicative_rsAF : rsAF.IsMultiplicative :=
  isMultiplicative_sqChiAF.mul isMultiplicative_abAF

/-- **The Euler factor of `L(f₁₆ ⊗ f₂₇)` at every prime**: the Bell series of `rsAF` inverts
`psiSqPS p`. -/
theorem bell_rsAF_mul (p : ℕ) [Fact p.Prime] : TauTrack.bell p rsAF * psiSqPS p = 1 := by
  rw [rsAF, TauTrack.bell_mul Fact.out]
  calc _ = TauTrack.bell p sqChiAF * (psiSqPS p * TauTrack.bell p abAF) := by ring
    _ = 1 := by rw [psiSqPS_mul_bell_abAF]; exact bell_sqChiAF_mul p

/-- **`L_K(Ψ², s) = L(f₁₆ ⊗ f₂₇, s)` as Dirichlet series**:
`Σ_{N𝔞 = n} Ψ²(𝔞) = Σ_{m²d = n} χ₁₂(m) m⁴ a_d b_d` for every `n`. -/
theorem normCoeff_psiSq_eq_rsAF : normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction = rsAF := by
  refine TauTrack.eq_of_bell_eq
    (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction (psiRaw ^ 2)).normCoeff
    isMultiplicative_rsAF fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  exact PsiLSeries.eq_of_mul_eq_one (normCoeff_psiSq_series_all q) (bell_rsAF_mul q)

/-- `Σ aₙbₙ n^{−s}` from the Rankin–Selberg coefficients: `abAF = sqMuAF * rsAF`. -/
theorem abAF_eq : abAF = sqMuAF * rsAF := by
  rw [rsAF, ← mul_assoc, mul_comm sqMuAF, sqChiAF_mul_sqMuAF, one_mul]

/-! ### Dirichlet series supported on the squares -/

theorem mul_self_injective' : Function.Injective fun m : ℕ ↦ m * m :=
  fun _ _ h ↦ Nat.mul_self_inj.mp h

theorem term_sqLift_mul_self (f : ArithmeticFunction ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term (fun n ↦ sqLift f n) s (m * m) = LSeries.term (fun n ↦ f n) (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h1 : sqLift f (m * m) = f m := by rw [← sq, sqLift_sq]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hm), LSeries.term_of_ne_zero hm, h1, Nat.cast_mul,
    Complex.natCast_mul_cpow, two_mul, Complex.cpow_add _ _ hm']

theorem term_sqLift_eq_zero (f : ArithmeticFunction ℂ) (s : ℂ) {n : ℕ}
    (hn : n ∉ Set.range fun m : ℕ ↦ m * m) : LSeries.term (fun n ↦ sqLift f n) s n = 0 := by
  have h : ¬ ∃ m, m ^ 2 = n := fun ⟨m, hm⟩ ↦ hn ⟨m, by rw [← hm, sq]⟩
  rw [LSeries.term_def, sqLift_of_not_sq f h, zero_div, ite_self]

theorem summable_sqLift {f : ArithmeticFunction ℂ} {s : ℂ}
    (h : LSeriesSummable (fun n ↦ f n) (2 * s)) : LSeriesSummable (fun n ↦ sqLift f n) s := by
  have h' : Summable (LSeries.term (fun n ↦ sqLift f n) s ∘ fun m : ℕ ↦ m * m) := by
    refine h.congr fun m ↦ ?_
    simp only [Function.comp_apply, term_sqLift_mul_self]
  exact (mul_self_injective'.summable_iff fun n hn ↦ term_sqLift_eq_zero f s hn).mp h'

theorem LSeries_sqLift (f : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries (fun n ↦ sqLift f n) s = LSeries (fun n ↦ f n) (2 * s) := by
  rw [LSeries, LSeries, ← mul_self_injective'.tsum_eq fun n hn ↦ ?_]
  · exact tsum_congr fun m ↦ term_sqLift_mul_self f s m
  · by_contra h
    exact hn (term_sqLift_eq_zero f s h)

theorem re_two_mul_sub_four {s : ℂ} (hs : 5 / 2 < s.re) : 1 < (2 * s - (4 : ℕ)).re := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Nat.cast_ofNat]
  linarith

/-- **`Σ sqChiAF(n) n^{−s} = L(χ₁₂, 2s − 4)`**, absolutely convergent on `Re s > 5/2`. -/
theorem hasSum_sqChiAF {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeriesHasSum (fun n ↦ sqChiAF n) s (chiTwelve.LFunction (2 * s - 4)) := by
  have h := re_two_mul_sub_four hs
  have h2 : LSeriesHasSum (fun n ↦ shiftAF 4 (charAF chiTwelve) n) (2 * s)
      (chiTwelve.LFunction (2 * s - 4)) := by
    refine hasSum_shiftAF ?_
    have e : (2 * s - ((4 : ℕ) : ℂ)) = 2 * s - 4 := by norm_num
    rw [e] at h ⊢
    exact LSeriesHasSum_iff.mpr ⟨LSeriesSummable_charAF chiTwelve h, LSeries_charAF chiTwelve h⟩
  refine LSeriesHasSum_iff.mpr ⟨summable_sqLift h2.LSeriesSummable, ?_⟩
  rw [sqChiAF, LSeries_sqLift]
  exact h2.LSeries_eq

theorem summable_sqMuAF {s : ℂ} (hs : 5 / 2 < s.re) : LSeriesSummable (fun n ↦ sqMuAF n) s := by
  have h := re_two_mul_sub_four hs
  have hμ : LSeriesSummable (fun n ↦ μC n) (2 * s - (4 : ℕ)) := by
    have e : (fun n ↦ μC n) = fun n ↦ ((ArithmeticFunction.moebius n : ℤ) : ℂ) :=
      funext fun n ↦ intCoe_apply
    rw [e]
    exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h
  have h2 := summable_pow_mul (k := 4) (summable_twist chiTwelve hμ)
  refine summable_sqLift ?_
  rw [funext (shiftAF_apply 4 ((charAF chiTwelve).pmul μC))]
  exact h2

/-! ### The analytic Rankin–Selberg function -/

/-- **`L(f₁₆ ⊗ f₂₇, s)`, continued**: FourfoldEdge's `L_K(Ψ², s) = heckePsiSq.L (s − 1)`. -/
noncomputable def LRS (s : ℂ) : ℂ := heckePsiSq.L (s - 1)

/-- **On `Re s > 3`, `L(f₁₆ ⊗ f₂₇, s)` is the absolutely convergent Dirichlet series
`Σ rsAF(n) n^{−s}`.** -/
theorem hasSum_rsAF {s : ℂ} (hs : 3 < s.re) : LSeriesHasSum (fun n ↦ rsAF n) s (LRS s) := by
  rw [← normCoeff_psiSq_eq_rsAF]
  exact hasSum_psiSq hs

/-- **`Σ aₙbₙ n^{−s}` converges absolutely on `Re s > 3`.** -/
theorem summable_abAF {s : ℂ} (hs : 3 < s.re) : LSeriesSummable (fun n ↦ abAF n) s := by
  rw [abAF_eq]
  exact ArithmeticFunction.LSeriesSummable_mul (summable_sqMuAF (by linarith))
    (hasSum_rsAF hs).LSeriesSummable

/-- **The Rankin–Selberg identity**: on `Re s > 3`,
`L(f₁₆ ⊗ f₂₇, s) = L(χ₁₂, 2s − 4) · Σ aₙbₙ n^{−s}`, and it is `L_K(Ψ², s)`. -/
theorem LRS_eq_mul {s : ℂ} (hs : 3 < s.re) :
    LRS s = chiTwelve.LFunction (2 * s - 4) * LSeries (fun n ↦ abAF n) s := by
  have hχ := hasSum_sqChiAF (s := s) (by linarith)
  rw [← (hasSum_rsAF hs).LSeries_eq, rsAF,
    ArithmeticFunction.LSeries_mul' hχ.LSeriesSummable (summable_abAF hs), hχ.LSeries_eq]

/-- **`L(f₁₆ ⊗ f₂₇, s)` is holomorphic on `Re s > 11/4`**, across the edge `Re s = 3`. -/
theorem differentiableAt_LRS {s : ℂ} (hs : 11 / 4 < s.re) : DifferentiableAt ℂ LRS s := by
  have h := heckePsiSq.differentiableAt (s := s - 1) (by
    rw [S69.CycloTwelve.finrank_Kz, Complex.sub_re, Complex.one_re]
    norm_num
    linarith)
  exact h.comp s (differentiableAt_id.sub_const 1)

/-- **`L(f₁₆ ⊗ f₂₇, s)` has no zero on `Re s ≥ 3`.** -/
theorem LRS_ne_zero {s : ℂ} (hs : 3 ≤ s.re) : LRS s ≠ 0 :=
  heckePsiSq.ne_zero one_lt_finrank_Kz (by rw [Complex.sub_re, Complex.one_re]; linarith)

end TauTrack.HodgeRho.RankinPsiSq
