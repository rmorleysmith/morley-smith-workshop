module

public import TauTrack.ShimuraKohnen.LiftHeckeN
public import TauTrack.Siegel.KohnenTwelve
public import TauTrack.Siegel.PlusSpaceCusps

/-!
# A second witness: `φ_{12,1}` goes to `−81920·ΔE₁₀`; the lift on lines

`LiftWitness.lean` lifted `φ_{10,1}` (`λ = 9`) to `−4096·ΔE₆`. The same chain one step up, at
`λ = 11`: `S⁺_{23/2}(Γ₀(4)) ↔ J^cusp_{12,1} ↔ S₂₂(SL(2, ℤ))`.

* **`liftLin_injective_of_finrank_eq_one`**: on a one-dimensional coefficient space a non-zero
  lift is injective. **`finrank_jacobiCuspCoeffs_eq_lift`**, **`liftLin_bijective_of_injective`**:
  an injective lift is an isomorphism `J^cusp_{λ+1,1} ≅ S_{2λ}`, by
  `dim J^cusp_{k,1} = dim S_{2k−2}` (`JacobiDimEq.lean`).
* **`liftLin_nine_injective`**, **`liftLin_nine_bijective`**: `J^cusp_{10,1} ≅ S₁₈ = ℂ·ΔE₆`.
  **`liftLin_eleven_injective`**, **`liftLin_eleven_bijective`**: `J^cusp_{12,1} ≅ S₂₂ = ℂ·ΔE₁₀`.
* **`exists_eq_smul_discriminant_mul_E₁₀`**: `S₂₂ = ℂ·ΔE₁₀`, through `f/Δ ∈ M₁₀ = ℂE₁₀`
  (Mathlib's `dimension_level_one`, `discriminantEquiv`) and `E₁₀ = E₄E₆`
  (`S55.E_ten_apply`). **`e10_zero`**, **`e10_one`**, **`e10_two`**:
  `E₁₀ = 1 − 264q − 135432q² + ⋯`; **`dE10_one`**, **`dE10_two`**, **`dE10_three`**:
  `ΔE₁₀ = q − 288q² − 128844q³ + ⋯`.
* **The witness** `hTwelve = phiTwelvePlus`, the plus form of `φ_{12,1}` (weight `23/2`), with
  `c(4) = 10`; **`liftC_eleven`**: `C₁₁ = −8192`; **`shkCusp_hTwelve_apply`**,
  **`liftCoeff_hTwelve`**: **`Φ(h₁₂) = C₁₁ c(4)·ΔE₁₀ = −81920·ΔE₁₀`**.
* **`heckeAF_evTwelve`**: the Hecke series of Kohnen's eigenvalues of `h₁₂` is `ΔE₁₀`;
  **`evTwelve_two`**, **`evTwelve_three`**: `τ₂₂(2) = −288`, `τ₂₂(3) = −128844`;
  **`phiTwelveC0_twelve`**, **`phiTwelveC0_twentySeven`**: `c(12) = 736`, `c(27) = −128844`.
* **`hecke_chiTwelve_two`**, **`hecke_chiTwelve_three`**: `T(2)χ₁₂ = 2784·χ₁₂`,
  `T(3)χ₁₂ = 107352·χ₁₂`, the Saito–Kurokawa eigenvalues `τ₂₂(p) + p¹¹ + p¹⁰`. These were
  numerics in `KohnenTwelve.lean` and script inputs in `Hub/SpinorFactor.lean` (`chi12_three`).
* **`heckeT_shkCusp_hTwelve_n`**: `T(n)(ΔE₁₀) = τ₂₂(n)·ΔE₁₀` for every `n ≥ 1`.

**Links reached.** With `LiftWitness.lean` the lift has two witnesses, on the two smallest
one-dimensional lines (`λ = 9, 11`), and on both it is an isomorphism: Kohnen's isomorphism
`S⁺_{λ+½} ≅ S_{2λ}` at `D = −4` in dimension one, through the corpus's `J^cusp_{k,1}`, Mathlib's
level-one dimension formula and TauCeti's Hecke operators. The Saito–Kurokawa chain
`φ_{12,1} → ΔE₁₀ → χ₁₂` now runs in Lean from the Jacobi side to the Siegel eigenvalues.

Sources: Eichler–Zagier, *The Theory of Jacobi Forms* (1985), §5 and §6; Kohnen, *Math. Ann.* 248
(1980); Maass, *Invent. Math.* 52 (1979) `[memory]`. No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm ArithmeticFunction EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The lift is injective, hence bijective, on one-dimensional spaces -/

section Injective

variable {lam m : ℕ} (hkm : (lam : ℤ) + 1 = 2 * m) (hm : 2 ≤ m)
include hkm hm

/-- **On a line, a non-zero lift is injective**: if `dim J^cusp_{λ+1,1} = 1` and `Φ(d₀) ≠ 0`,
then `ker Φ = 0`. -/
theorem liftLin_injective_of_finrank_eq_one
    (h1 : Module.finrank ℂ (jacobiCuspCoeffs ((lam : ℤ) + 1)) = 1)
    {d₀ : jacobiCuspCoeffs ((lam : ℤ) + 1)} (hd₀ : liftLin hkm hm d₀ ≠ 0) :
    Function.Injective (liftLin hkm hm) := by
  have hne : d₀ ≠ 0 := fun h ↦ hd₀ (by rw [h, _root_.map_zero])
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' d₀ hne).mp h1 d
  rw [map_smul] at hd
  rcases smul_eq_zero.mp hd with hc | hc
  · rw [hc, zero_smul]
  · exact absurd hc hd₀

omit hm in
/-- `dim J^cusp_{λ+1,1} = dim S_{2λ}` (`JacobiDimEq.finrank_jacobiCuspCoeffs_eq_cuspForm`), in the
indexing of `liftLin`. -/
theorem finrank_jacobiCuspCoeffs_eq_lift :
    Module.finrank ℂ (jacobiCuspCoeffs ((lam : ℤ) + 1)) =
      Module.finrank ℂ (CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ)) := by
  have he : Even (lam + 1) := ⟨m, by omega⟩
  have h := finrank_jacobiCuspCoeffs_eq_cuspForm he
  rw [show ((lam + 1 : ℕ) : ℤ) = (lam : ℤ) + 1 by push_cast; ring,
    show 2 * ((lam : ℤ) + 1) - 2 = ((2 * lam : ℕ) : ℤ) by push_cast; ring] at h
  exact h

/-- **An injective lift is an isomorphism** `J^cusp_{λ+1,1} ≅ S_{2λ}(SL(2, ℤ))`, by the equality of
dimensions. -/
theorem liftLin_bijective_of_injective (hinj : Function.Injective (liftLin hkm hm)) :
    Function.Bijective (liftLin hkm hm) := by
  have : FiniteDimensional ℂ (jacobiCuspCoeffs ((lam : ℤ) + 1)) :=
    Module.Finite.of_injective (liftLin hkm hm) hinj
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_jacobiCuspCoeffs_eq_lift hkm)).mp hinj⟩

end Injective

/-! ## `λ = 9`: `S⁺_{19/2} ≅ J_{10,1} ≅ S₁₈` -/

theorem nine_hkm : ((9 : ℕ) : ℤ) + 1 = 2 * ((5 : ℕ) : ℤ) := by norm_num

theorem finrank_jacobiCuspCoeffs_ten :
    Module.finrank ℂ (jacobiCuspCoeffs (((9 : ℕ) : ℤ) + 1)) = 1 := by
  have h : Module.finrank ℂ (jacobiCuspCoeffs ((10 : ℕ) : ℤ)) = 1 := by
    rw [finrank_jacobiCuspCoeffs ⟨5, rfl⟩]; decide
  exact h

/-- `Φ(c_{φ₁₀,₁}) = Φ(h) ≠ 0`. -/
theorem liftLin_hTen_ne_zero :
    liftLin nine_hkm (by norm_num) ⟨hTen.coeff, coeff_mem_jacobiCuspCoeffs nine_hkm
      (by norm_num) hTen⟩ ≠ 0 := by
  rw [liftLin_apply]
  rw [shkCusp_congr _ (plusOf_coeff nine_hkm (by norm_num) _)]
  exact shkCusp_hTen_ne_zero

/-- **The lift `J^cusp_{10,1} → S₁₈` is injective.** -/
theorem liftLin_nine_injective : Function.Injective (liftLin nine_hkm (by norm_num)) :=
  liftLin_injective_of_finrank_eq_one nine_hkm _ finrank_jacobiCuspCoeffs_ten liftLin_hTen_ne_zero

/-- **The lift is an isomorphism `J^cusp_{10,1} ≅ S₁₈ = ℂ·ΔE₆`.** -/
theorem liftLin_nine_bijective : Function.Bijective (liftLin nine_hkm (by norm_num)) :=
  liftLin_bijective_of_injective nine_hkm _ liftLin_nine_injective

/-! ## Weight `22`: `S₂₂ = ℂ·ΔE₁₀` -/

/-- `E₁₀ = E₄E₆` as an element of `M₁₀`. -/
noncomputable abbrev E₁₀ : ModularForm 𝒮ℒ 10 := E (by norm_num : 3 ≤ 10)

theorem rank_modularForm_ten : Module.rank ℂ (ModularForm 𝒮ℒ 10) = 1 := by
  have h := ModularForm.dimension_level_one 10 ⟨5, rfl⟩
  rw [ite_eq_right (by decide)] at h
  exact h

/-- **`S₂₂ = ℂ·ΔE₁₀`**: `f/Δ` lies in `M₁₀ = ℂE₁₀`, and `E₁₀ = E₄E₆` (`S55.E_ten_apply`). -/
theorem exists_eq_smul_discriminant_mul_E₁₀ (f : CuspForm 𝒮ℒ 22) :
    ∃ c : ℂ, ∀ z : ℍ, f z = c * (ModularForm.discriminant z * (E₄ z * E₆ z)) := by
  set g : ModularForm 𝒮ℒ 10 := ModularForm.mcast (by norm_num) (CuspForm.discriminantEquiv f)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₁₀ = g :=
    (finrank_eq_one_iff_of_ne_zero' E₁₀ (E_ne_zero _ ⟨5, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp rank_modularForm_ten) g
  refine ⟨c, fun z ↦ ?_⟩
  have h1 : g z = f z / ModularForm.discriminant z := CuspForm.discriminantEquiv_apply f z
  have h2 : g z = c * (E₄ z * E₆ z) := by
    rw [← hc, ← TauTrack.S55.E_ten_apply]; rfl
  have hne := discriminant_ne_zero z
  rw [h2, eq_div_iff hne] at h1
  rw [← h1]
  ring

/-- The coefficients of `E₁₀ = E₄E₆ = 1 − 264q − 135432q² + ⋯`. -/
noncomputable def e10 (j : ℕ) : ℂ := (qExpansion 1 E₄ * qExpansion 1 E₆).coeff j

/-- The coefficients of `ΔE₁₀ = q − 288q² − 128844q³ + ⋯`. -/
noncomputable def dE10 (j : ℕ) : ℂ :=
  (qExpansion 1 CuspForm.discriminant * (qExpansion 1 E₄ * qExpansion 1 E₆)).coeff j

theorem coeff_eq_of_eq_smul_E₁₀ {k : ℤ} (f : CuspForm 𝒮ℒ k) {c : ℂ}
    (hc : ∀ z : ℍ, f z = c * (ModularForm.discriminant z * (E₄ z * E₆ z))) (j : ℕ) :
    (qExpansion 1 f).coeff j = c * dE10 j := by
  have hfun : (f : ℍ → ℂ) = ⇑(c • CuspForm.discriminant) * ⇑(E₄.mul E₆) := funext fun z ↦ by
    rw [hc z, Pi.mul_apply, smul_apply, smul_eq_mul, CuspForm.coe_discriminant,
      ModularForm.coe_mul, Pi.mul_apply, mul_assoc]
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    show ⇑(c • CuspForm.discriminant) = c • ⇑CuspForm.discriminant from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, smul_mul_assoc,
    PowerSeries.coeff_smul, smul_eq_mul, dE10]

theorem e10_eq (j : ℕ) : e10 j = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
    (qExpansion 1 E₄).coeff p.1 * (qExpansion 1 E₆).coeff p.2 :=
  PowerSeries.coeff_mul _ _ _

theorem dE10_eq (j : ℕ) : dE10 j = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
    (qExpansion 1 CuspForm.discriminant).coeff p.1 * e10 p.2 :=
  PowerSeries.coeff_mul _ _ _

theorem e10_zero : e10 0 = 1 := by
  obtain ⟨e0, -, -, f0, -, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [e10_eq, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, e0, f0, mul_one]

theorem e10_one : e10 1 = -264 := by
  obtain ⟨e0, e1, -, f0, f1, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [e10_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [e0, e1, f0, f1]
  norm_num

theorem e10_two : e10 2 = -135432 := by
  obtain ⟨e0, e1, e2, f0, f1, f2, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [e10_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_succ,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd]
  rw [e0, e1, e2, f0, f1, f2]
  norm_num

theorem dE10_one : dE10 1 = 1 := by
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  rw [dE10_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, e10_zero]
  norm_num

theorem dE10_two : dE10 2 = -288 := by
  obtain ⟨d0, d1, d2, -⟩ := coeffs_discriminant
  rw [dE10_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_succ,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd]
  rw [d0, d1, d2, e10_zero, e10_one]
  norm_num

theorem dE10_three : dE10 3 = -128844 := by
  obtain ⟨d0, d1, d2, d3⟩ := coeffs_discriminant
  rw [dE10_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_succ,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_succ, Finset.map_cons,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd]
  rw [d0, d1, d2, d3, e10_zero, e10_one, e10_two]
  norm_num

/-! ## The second witness: `φ_{12,1}` and `λ = 11` -/

/-- `φ_{12,1}`'s plus form `h₁₂ = q³ + 10q⁴ + ⋯ ∈ S⁺_{23/2}`. -/
noncomputable def phiTwelvePlus : PlusCuspForm 12 :=
  toPlusCuspForm (m := 6) (by norm_num) (by norm_num) phiTwelveC0_nonpos phiTwelveForm
    hasSum_jc_phiTwelveC0

/-- The witness at `λ = 11`. -/
noncomputable abbrev hTwelve : PlusCuspForm (((11 : ℕ) : ℤ) + 1) := phiTwelvePlus

theorem even_eleven_add_one : Even (((11 : ℕ) : ℤ) + 1) := ⟨6, by norm_num⟩

theorem eleven_hkm : ((11 : ℕ) : ℤ) + 1 = 2 * ((6 : ℕ) : ℤ) := by norm_num

theorem hTwelve_coeff : hTwelve.coeff = phiTwelveCoeff := rfl

/-- `c(4) = 10` (`JacobiDimTwelve.phiTwelveC0_four`). -/
theorem hTwelve_coeff_four : hTwelve.coeff 4 = 10 := by
  rw [hTwelve_coeff]
  simp [phiTwelveCoeff, discPart, phiTwelveC0_four]

/-- Kohnen's eigenvalues of `h₁₂`: `ev(p) = c(3p²) + (−3/p) p¹⁰` (`HeckePlus.kohnenT_phiTwelve`). -/
noncomputable def evTwelve (p : ℕ) : ℂ :=
  phiTwelveCoeff ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((12 : ℕ) - 2 : ℤ)

theorem hev_twelve : ∀ p : ℕ, p.Prime →
    kohnenT (((11 : ℕ) : ℤ) + 1) p hTwelve.coeff = evTwelve p • hTwelve.coeff :=
  fun _ hp ↦ kohnenT_phiTwelve hp

/-- `C₁₁ = 8·(−4)⁵ = −8192`. -/
theorem liftC_eleven : liftC 11 = -8192 := by
  rw [show (11 : ℕ) = 2 * 5 + 1 by norm_num, liftC_two_mul_add_one]
  norm_num

/-- **The lift of `h₁₂` is non-zero.** -/
theorem shkCusp_hTwelve_ne_zero : shkCusp hTwelve even_eleven_add_one ≠ 0 :=
  shkCusp_ne_zero hTwelve even_eleven_add_one (by rw [hTwelve_coeff_four]; norm_num)

theorem exists_hTwelve :
    ∃ c : ℂ, ∀ z : ℍ, shkCusp hTwelve even_eleven_add_one z =
      c * (ModularForm.discriminant z * (E₄ z * E₆ z)) :=
  exists_eq_smul_discriminant_mul_E₁₀ (shkCusp hTwelve even_eleven_add_one : CuspForm 𝒮ℒ 22)

/-- **The coefficients of the lift of `h₁₂`**: `A(n) = C₁₁ c(4) τ₂₂(n) = −81920 τ₂₂(n)`, with
`ΔE₁₀ = Σ τ₂₂(n) qⁿ`. -/
theorem liftCoeff_hTwelve (j : ℕ) : liftCoeff hTwelve j = -81920 * dE10 j := by
  obtain ⟨c, hc⟩ := exists_hTwelve
  have hj := fun j ↦ (qExpansion_coeff_shkCusp hTwelve even_eleven_add_one j).symm.trans
    (coeff_eq_of_eq_smul_E₁₀ _ hc j)
  have h1 := hj 1
  rw [Nat.cast_one, liftCoeff_one hTwelve even_eleven_add_one, liftC_eleven, hTwelve_coeff_four,
    dE10_one] at h1
  have hc1 : c = -81920 := by linear_combination -h1
  rw [hj j, hc1]

/-- **`Φ(h₁₂) = C₁₁ c(4)·ΔE₁₀ = −81920·ΔE₁₀`.** -/
theorem shkCusp_hTwelve_apply (z : ℍ) :
    shkCusp hTwelve even_eleven_add_one z =
      -81920 * (ModularForm.discriminant z * (E₄ z * E₆ z)) := by
  obtain ⟨c, hc⟩ := exists_hTwelve
  have h1 := (qExpansion_coeff_shkCusp hTwelve even_eleven_add_one 1).symm.trans
    (coeff_eq_of_eq_smul_E₁₀ _ hc 1)
  rw [Nat.cast_one, liftCoeff_one hTwelve even_eleven_add_one, liftC_eleven, hTwelve_coeff_four,
    dE10_one] at h1
  have hc1 : c = -81920 := by linear_combination -h1
  rw [hc z, hc1]

/-- **The Hecke series of `h₁₂` is `ΔE₁₀`**: `a(N) = τ₂₂(N)` for `N ≥ 1`. -/
theorem heckeAF_evTwelve (N : ℕ) (hN : 0 < N) :
    heckeAF (((11 : ℕ) : ℤ) + 1) evTwelve N = dE10 N := by
  have h := liftCoeff_eq_hecke hTwelve hev_twelve hN
  rw [liftCoeff_hTwelve, liftC_eleven, hTwelve_coeff_four] at h
  linear_combination h / 81920

/-- **`ev(2) = τ₂₂(2) = −288`.** -/
theorem evTwelve_two : evTwelve 2 = -288 := by
  rw [← heckeAF_prime (((11 : ℕ) : ℤ) + 1) evTwelve Nat.prime_two,
    heckeAF_evTwelve 2 two_pos, dE10_two]

/-- **`ev(3) = τ₂₂(3) = −128844`.** -/
theorem evTwelve_three : evTwelve 3 = -128844 := by
  rw [← heckeAF_prime (((11 : ℕ) : ℤ) + 1) evTwelve Nat.prime_three,
    heckeAF_evTwelve 3 (by norm_num), dE10_three]

/-- **`c(12) = 736`**, read off from `ev(2) = c(12) + (−3/2)·2¹⁰`. -/
theorem phiTwelveCoeff_twelve : phiTwelveCoeff 12 = 736 := by
  have h := evTwelve_two
  have hk : kronDisc (-3) 2 = -1 := by decide
  simp only [evTwelve, hk] at h
  norm_num at h
  linear_combination h

/-- **`c(27) = −128844`**, read off from `ev(3) = c(27)` (`3 ∣ −3`). -/
theorem phiTwelveCoeff_twentySeven : phiTwelveCoeff 27 = -128844 := by
  have h := evTwelve_three
  have hk : kronDisc (-3) 3 = 0 := kronDisc_of_dvd Nat.prime_three (by norm_num)
  simp only [evTwelve, hk] at h
  norm_num at h
  exact h

theorem phiTwelveC0_twelve : phiTwelveC0 12 = 736 := by
  have h := phiTwelveCoeff_twelve
  simpa [phiTwelveCoeff, discPart] using h

theorem phiTwelveC0_twentySeven : phiTwelveC0 27 = -128844 := by
  have h := phiTwelveCoeff_twentySeven
  simpa [phiTwelveCoeff, discPart] using h

/-- **`T(2)χ₁₂ = 2784·χ₁₂`**: the Saito–Kurokawa eigenvalue `τ₂₂(2) + 2¹¹ + 2¹⁰`. -/
theorem hecke_chiTwelve_two : hecke 12 2 chiTwelveLift = (2784 : ℂ) • chiTwelveLift := by
  rw [hecke_chiTwelveLift_eigen Nat.prime_two]
  have hk : kronDisc (-3) 2 = -1 := by decide
  rw [hk, show ((2 : ℕ) : ℤ) ^ 2 * 3 = 12 by norm_num, phiTwelveC0_twelve]
  norm_num

/-- **`T(3)χ₁₂ = 107352·χ₁₂`**: `τ₂₂(3) + 3¹¹ + 3¹⁰`. -/
theorem hecke_chiTwelve_three : hecke 12 3 chiTwelveLift = (107352 : ℂ) • chiTwelveLift := by
  rw [hecke_chiTwelveLift_eigen Nat.prime_three]
  have hk : kronDisc (-3) 3 = 0 := kronDisc_of_dvd Nat.prime_three (by norm_num)
  rw [hk, show ((3 : ℕ) : ℤ) ^ 2 * 3 = 27 by norm_num, phiTwelveC0_twentySeven]
  norm_num

/-- **`T(n)(ΔE₁₀) = τ₂₂(n)·ΔE₁₀`** for every `n ≥ 1`, through the lift of `φ_{12,1}`. -/
theorem heckeT_shkCusp_hTwelve_n {n : ℕ} [NeZero n] :
    TauCeti.heckeTCuspLevelOne ((2 * 11 : ℕ) : ℤ) n (shkCusp hTwelve even_eleven_add_one) =
      dE10 n • shkCusp hTwelve even_eleven_add_one := by
  rw [heckeT_shkCusp_n_of_eigen (m := 6) eleven_hkm (by norm_num) hTwelve even_eleven_add_one
    hev_twelve, heckeAF_evTwelve n (Nat.pos_of_neZero n)]

/-! ## `λ = 11`: `S⁺_{23/2} ≅ J_{12,1} ≅ S₂₂` -/

theorem finrank_jacobiCuspCoeffs_twelve :
    Module.finrank ℂ (jacobiCuspCoeffs (((11 : ℕ) : ℤ) + 1)) = 1 := by
  have h : Module.finrank ℂ (jacobiCuspCoeffs ((12 : ℕ) : ℤ)) = 1 := by
    rw [finrank_jacobiCuspCoeffs ⟨6, rfl⟩]; decide
  exact h

theorem liftLin_hTwelve_ne_zero :
    liftLin eleven_hkm (by norm_num) ⟨hTwelve.coeff, coeff_mem_jacobiCuspCoeffs eleven_hkm
      (by norm_num) hTwelve⟩ ≠ 0 := by
  rw [liftLin_apply]
  rw [shkCusp_congr _ (plusOf_coeff eleven_hkm (by norm_num) _)]
  exact shkCusp_hTwelve_ne_zero

/-- **The lift `J^cusp_{12,1} → S₂₂` is injective.** -/
theorem liftLin_eleven_injective : Function.Injective (liftLin eleven_hkm (by norm_num)) :=
  liftLin_injective_of_finrank_eq_one eleven_hkm _ finrank_jacobiCuspCoeffs_twelve
    liftLin_hTwelve_ne_zero

/-- **The lift is an isomorphism `J^cusp_{12,1} ≅ S₂₂ = ℂ·ΔE₁₀`.** -/
theorem liftLin_eleven_bijective : Function.Bijective (liftLin eleven_hkm (by norm_num)) :=
  liftLin_bijective_of_injective eleven_hkm _ liftLin_eleven_injective

end TauTrack.ShimuraKohnen
