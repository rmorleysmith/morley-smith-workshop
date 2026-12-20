module

public import TauTrack.ShimuraKohnen.LiftCusp
public import TauTrack.Braiding.HeatSixteen
public import TauTrack.Siegel.KohnenTen
public import TauTrack.S55.EisensteinTable
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# A non-zero lift: `φ_{10,1}` goes to `−4096·ΔE₆`, and the Saito–Kurokawa chain

`LiftCusp.shkCusp` sends `h = Σ c(N)qᴺ ∈ S⁺_{λ+½}(Γ₀(4))` (`λ` odd) to the cusp form
`Φ(h) = C_λ Σ_N (Σ_{de=N} χ₋₄(d) d^{λ−1} c(4e²)) qᴺ` of weight `2λ` for `SL(2, ℤ)`. This file:

* **`liftC_of_odd`**: `C_λ = −4i(2i)^λ = (−1)^{(λ+3)/2} 2^{λ+2}` for odd `λ`
  (`liftC_two_mul_add_one`: `C_{2m+1} = 8(−4)^m`; `liftC_nine`: `C₉ = 2048`).
* **`qExpansion_coeff_shkCusp`**: Mathlib's `q`-expansion of `Φ(h)` has coefficients `A(m)`;
  `liftCoeff_one`: `A(1) = C_λ c(4)`; **`shkCusp_ne_zero`**: `Φ(h) ≠ 0` whenever `c(4) ≠ 0`.
* **`exists_eq_smul_discriminant_mul_E₆`**: `S₁₈ = ℂ·ΔE₆`, from Mathlib's `discriminantEquiv` and
  `levelOne_weight_six_rank_one`; `dE6_one`, `dE6_two`, `dE6_three`: the coefficients
  `1, −528, −4284` of `ΔE₆` (TauCeti's `discriminant_qExpansion_coeff_two/three`, S55's
  `coeffs_E₄E₆`).
* **The witness** `hTen = phiTenPlus`, the plus form of `φ_{10,1}` (weight `19/2`, `λ = 9`):
  `hTen_coeff_four` (`c(4) = −2`); **`hev_ten`**, Kohnen's eigen-hypothesis with
  `ev(p) = c(3p²) + (−3/p)p⁸` (`HeckePlus.kohnenT_phiTen`); **`shkCusp_hTen_ne_zero`**;
  **`shkCusp_hTen_apply`**: `Φ(h) = C₉ c(4)·ΔE₆ = −4096·ΔE₆`; **`liftCoeff_hTen`**.
* **`heckeAF_evTen`**: the Hecke series `Π_p (1 − ev(p)p^{−s} + p^{17−2s})⁻¹` is `ΔE₆`, so
  `ev(p)` is the `p`-th coefficient `τ₁₈(p)` of `ΔE₆` at every prime; **`evTen_two`**,
  **`evTen_three`**: `ev(2) = −528`, `ev(3) = −4284`.
* Down the Saito–Kurokawa chain `ΔE₆ → h → φ_{10,1} → χ₁₀`: **`phiTenCoeff_twelve`**,
  **`phiTenCoeff_twentySeven`** (`c(12) = −272`, `c(27) = −4284`, read off from `τ₁₈(2)`, `τ₁₈(3)`),
  and **`hecke_chiTen_two`**, **`hecke_chiTen_three`**: `T(2)χ₁₀ = 240·χ₁₀`, `T(3)χ₁₀ = 21960·χ₁₀`
  (`KohnenTen.kohnenTen_three`, `hecke_chiTen_eq`: `λ(p) = τ₁₈(p) + p⁹ + p⁸`).

**Links reached.** The `D = −4` lift of rounds 7–8 meets Mathlib's dimension formula: the lift of
`φ_{10,1}` is `−4096·ΔE₆`. Kohnen's eigenvalues of `φ_{10,1}` then equal the Hecke eigenvalues
`τ₁₈(p)` (the Shimura correspondence for this form), and the Jacobi and Siegel coefficients follow
from `ΔE₆`. `Hub/SpinorFactor.lean`'s `chi10_two` takes `λ(2) = 240` and `a_{ΔE₆}(2) = −528` from
`scripts/numerics/siegel_spinor_pencil.py`; `hecke_chiTen_two` and `evTen_two` derive both in Lean.

Sources: Shimura, *Ann. of Math.* 97 (1973); Kohnen, *Math. Ann.* 248 (1980); Eichler–Zagier,
*The Theory of Jacobi Forms* (1985), §6 and the table of `φ_{10,1}`; Maass, *Invent. Math.* 52, 53
(1979); Andrianov, *Invent. Math.* 53 (1979); Zagier, Sém. Delange–Pisot–Poitou 1979/80 (1981), for
the Saito–Kurokawa lift `[memory]`. No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm ArithmeticFunction EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The constant `C_λ` -/

theorem liftC_ne_zero (lam : ℕ) : liftC lam ≠ 0 := by
  unfold liftC
  have h2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero _ h2)

/-- `C_{2m+1} = 8·(−4)^m`. -/
theorem liftC_two_mul_add_one (m : ℕ) : liftC (2 * m + 1) = 8 * (-4) ^ m := by
  have h : (2 * I : ℂ) ^ (2 * m + 1) = (-4) ^ m * (2 * I) := by
    rw [pow_succ, pow_mul, mul_pow, I_sq]
    ring
  rw [liftC, h]
  linear_combination (-8 * (-4 : ℂ) ^ m) * I_sq

/-- **The closed form of the constant**: for odd `λ`, `C_λ = (−1)^{(λ+3)/2} 2^{λ+2}`. -/
theorem liftC_of_odd {lam : ℕ} (h : Odd lam) :
    liftC lam = (-1) ^ ((lam + 3) / 2) * 2 ^ (lam + 2) := by
  obtain ⟨m, rfl⟩ := h
  rw [liftC_two_mul_add_one, show (2 * m + 1 + 3) / 2 = m + 2 by omega,
    show 2 * m + 1 + 2 = 2 * m + 3 by ring, show (-4 : ℂ) = -1 * 2 ^ 2 by norm_num, mul_pow,
    ← pow_mul, pow_add, pow_add]
  ring

/-! ## The first coefficient, the `q`-expansion, non-vanishing -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- `A(1) = C_λ c(4)`. -/
theorem liftCoeff_one (hk : Even ((lam : ℤ) + 1)) : liftCoeff H 1 = liftC lam * H.coeff 4 := by
  simp only [liftCoeff, zero_lt_one, ↓reduceIte]
  rw [show (1 : ℤ).toNat = 1 from rfl, shimuraLift_four_apply H hk one_ne_zero]
  simp [chiM4]

theorem hasSum_qParam_shkCusp (hk : Even ((lam : ℤ) + 1)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ liftCoeff H m • Function.Periodic.qParam 1 τ ^ m) (shkCusp H hk τ) := by
  rw [shkCusp_apply]
  have h := hasSum_int_of_pnat (liftCoeff_nonpos H) τ (hasSum_shkLift_pnat H hk τ)
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
  have hf : ∀ x ∉ Set.range (fun m : ℕ ↦ (m : ℤ)),
      liftCoeff H x * cexp (2 * π * I * (x * τ)) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := by
      by_contra h0
      exact hx ⟨x.toNat, by simp only; omega⟩
    rw [liftCoeff_nonpos H x hx0, zero_mul]
  convert (hinj.hasSum_iff hf).mpr h using 1
  funext m
  simp only [Function.comp_apply, smul_eq_mul, Function.Periodic.qParam]
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- The `q`-expansion of the lift: `a_m(Φ) = A(m)`. -/
theorem qExpansion_coeff_shkCusp (hk : Even ((lam : ℤ) + 1)) (m : ℕ) :
    (qExpansion 1 (shkCusp H hk)).coeff m = liftCoeff H m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (hasSum_qParam_shkCusp H hk) m).symm

/-- **`Φ ≠ 0` when `c(4) ≠ 0`**, since `a₁(Φ) = C_λ c(4)`. -/
theorem shkCusp_ne_zero (hk : Even ((lam : ℤ) + 1)) (h4 : H.coeff 4 ≠ 0) : shkCusp H hk ≠ 0 := by
  intro h0
  have h1 := qExpansion_coeff_shkCusp H hk 1
  rw [h0] at h1
  simp only [FunLike.coe_zero, qExpansion_zero, _root_.map_zero, Nat.cast_one] at h1
  rw [liftCoeff_one H hk] at h1
  exact mul_ne_zero (liftC_ne_zero lam) h4 h1.symm

/-! ## Weight `18`: `S₁₈ = ℂ·ΔE₆` -/

/-- **`S₁₈ = ℂ·ΔE₆`**: `f/Δ` lies in `M₆ = ℂE₆` (Mathlib's `discriminantEquiv` and
`levelOne_weight_six_rank_one`). -/
theorem exists_eq_smul_discriminant_mul_E₆ (f : CuspForm 𝒮ℒ 18) :
    ∃ c : ℂ, ∀ z : ℍ, f z = c * (ModularForm.discriminant z * E₆ z) := by
  set g : ModularForm 𝒮ℒ 6 := ModularForm.mcast (by norm_num) (CuspForm.discriminantEquiv f)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₆ = g :=
    (finrank_eq_one_iff_of_ne_zero' E₆ (E_ne_zero _ ⟨3, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_six_rank_one) g
  refine ⟨c, fun z ↦ ?_⟩
  have h1 : g z = f z / ModularForm.discriminant z := CuspForm.discriminantEquiv_apply f z
  have h2 : g z = c * E₆ z := by rw [← hc]; rfl
  have hne := discriminant_ne_zero z
  rw [h2, eq_div_iff hne] at h1
  rw [← h1]
  ring

/-- The coefficients of `ΔE₆ = q − 528q² − 4284q³ + ⋯`. -/
noncomputable def dE6 (m : ℕ) : ℂ :=
  (qExpansion 1 CuspForm.discriminant * qExpansion 1 E₆).coeff m

theorem coeff_eq_of_eq_smul {k : ℤ} (f : CuspForm 𝒮ℒ k) {c : ℂ}
    (hc : ∀ z : ℍ, f z = c * (ModularForm.discriminant z * E₆ z)) (m : ℕ) :
    (qExpansion 1 f).coeff m = c * dE6 m := by
  have hfun : (f : ℍ → ℂ) = ⇑(c • CuspForm.discriminant) * ⇑E₆ := funext fun z ↦ by
    rw [hc z, Pi.mul_apply, smul_apply, smul_eq_mul, CuspForm.coe_discriminant, mul_assoc]
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    show ⇑(c • CuspForm.discriminant) = c • ⇑CuspForm.discriminant from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, smul_mul_assoc,
    PowerSeries.coeff_smul, smul_eq_mul, dE6]

theorem coeffs_discriminant :
    (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 ∧
      (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 ∧
      (qExpansion 1 CuspForm.discriminant).coeff 2 = -24 ∧
      (qExpansion 1 CuspForm.discriminant).coeff 3 = 252 :=
  ⟨CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL,
    discriminant_qExpansion_coeff_one, TauCeti.ModularForm.discriminant_qExpansion_coeff_two,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_three⟩

theorem dE6_eq (m : ℕ) : dE6 m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    (qExpansion 1 CuspForm.discriminant).coeff p.1 * (qExpansion 1 E₆).coeff p.2 :=
  PowerSeries.coeff_mul _ _ _

theorem dE6_one : dE6 1 = 1 := by
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  obtain ⟨-, -, -, e0, e1, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [dE6_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, e0, e1]
  norm_num

theorem dE6_two : dE6 2 = -528 := by
  obtain ⟨d0, d1, d2, -⟩ := coeffs_discriminant
  obtain ⟨-, -, -, e0, e1, e2, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [dE6_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_succ,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd]
  rw [d0, d1, d2, e0, e1, e2]
  norm_num

theorem dE6_three : dE6 3 = -4284 := by
  obtain ⟨d0, d1, d2, d3⟩ := coeffs_discriminant
  obtain ⟨-, -, -, e0, e1, e2, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [dE6_eq, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_succ,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_succ, Finset.map_cons,
    Finset.map_cons, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd]
  rw [d0, d1, d2, d3, e0, e1, e2]
  norm_num

/-! ## The witness: `φ_{10,1}` and `λ = 9` -/

/-- `φ_{10,1}`'s plus form `h = q³ − 2q⁴ + ⋯ ∈ S⁺_{19/2}`, with `λ = 9`. -/
noncomputable abbrev hTen : PlusCuspForm (((9 : ℕ) : ℤ) + 1) := phiTenPlus

theorem even_nine_add_one : Even (((9 : ℕ) : ℤ) + 1) := ⟨5, by norm_num⟩

theorem hTen_coeff : hTen.coeff = phiTenCoeff := rfl

/-- `c(4) = −2` (`HeatSixteen.phiC0_four`). -/
theorem hTen_coeff_four : hTen.coeff 4 = -2 := by
  rw [hTen_coeff]
  simp [phiTenCoeff, discPart, Braiding.HeatSixteen.phiC0_four]

/-- Kohnen's eigenvalues of `h`: `ev(p) = c(3p²) + (−3/p) p⁸` (`HeckePlus.kohnenT_phiTen`). -/
noncomputable def evTen (p : ℕ) : ℂ :=
  phiTenCoeff ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ ((10 : ℕ) - 2 : ℤ)

/-- **The eigen-hypothesis of `liftCoeff_eq_hecke` holds for a non-zero form.** -/
theorem hev_ten : ∀ p : ℕ, p.Prime →
    kohnenT (((9 : ℕ) : ℤ) + 1) p hTen.coeff = evTen p • hTen.coeff :=
  fun _ hp ↦ kohnenT_phiTen hp

theorem liftC_nine : liftC 9 = 2048 := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, liftC_two_mul_add_one]
  norm_num

/-- **The lift of `h` is non-zero.** -/
theorem shkCusp_hTen_ne_zero : shkCusp hTen even_nine_add_one ≠ 0 :=
  shkCusp_ne_zero hTen even_nine_add_one (by rw [hTen_coeff_four]; norm_num)

theorem exists_hTen :
    ∃ c : ℂ, ∀ z : ℍ, shkCusp hTen even_nine_add_one z =
      c * (ModularForm.discriminant z * E₆ z) :=
  exists_eq_smul_discriminant_mul_E₆ (shkCusp hTen even_nine_add_one : CuspForm 𝒮ℒ 18)

/-- **The coefficients of the lift of `h`**: `A(m) = C₉ c(4) τ₁₈(m) = −4096 τ₁₈(m)`, with
`ΔE₆ = Σ τ₁₈(m) qᵐ`. -/
theorem liftCoeff_hTen (m : ℕ) : liftCoeff hTen m = -4096 * dE6 m := by
  obtain ⟨c, hc⟩ := exists_hTen
  have hm := fun m ↦ (qExpansion_coeff_shkCusp hTen even_nine_add_one m).symm.trans
    (coeff_eq_of_eq_smul _ hc m)
  have h1 := hm 1
  rw [Nat.cast_one, liftCoeff_one hTen even_nine_add_one, liftC_nine, hTen_coeff_four,
    dE6_one] at h1
  have hc1 : c = -4096 := by linear_combination -h1
  rw [hm m, hc1]

/-- **`Φ = C₉ c(4)·ΔE₆ = −4096·ΔE₆`.** -/
theorem shkCusp_hTen_apply (z : ℍ) :
    shkCusp hTen even_nine_add_one z = -4096 * (ModularForm.discriminant z * E₆ z) := by
  obtain ⟨c, hc⟩ := exists_hTen
  have h1 := (qExpansion_coeff_shkCusp hTen even_nine_add_one 1).symm.trans
    (coeff_eq_of_eq_smul _ hc 1)
  rw [Nat.cast_one, liftCoeff_one hTen even_nine_add_one, liftC_nine, hTen_coeff_four,
    dE6_one] at h1
  have hc1 : c = -4096 := by linear_combination -h1
  rw [hc z, hc1]

/-- **The Hecke series of `h` is `ΔE₆`**: `a(N) = τ₁₈(N)` for `N ≥ 1`. -/
theorem heckeAF_evTen (N : ℕ) (hN : 0 < N) : heckeAF (((9 : ℕ) : ℤ) + 1) evTen N = dE6 N := by
  have h := liftCoeff_eq_hecke hTen hev_ten hN
  rw [liftCoeff_hTen, liftC_nine, hTen_coeff_four] at h
  linear_combination h / 4096

/-- **`ev(2) = τ₁₈(2) = −528`.** -/
theorem evTen_two : evTen 2 = -528 := by
  rw [← heckeAF_prime (((9 : ℕ) : ℤ) + 1) evTen Nat.prime_two, heckeAF_evTen 2 two_pos, dE6_two]

/-- **`ev(3) = τ₁₈(3) = −4284`.** -/
theorem evTen_three : evTen 3 = -4284 := by
  rw [← heckeAF_prime (((9 : ℕ) : ℤ) + 1) evTen Nat.prime_three, heckeAF_evTen 3 (by norm_num),
    dE6_three]

/-- **`c(12) = −272`**, read off from `ev(2) = c(12) + (−3/2)·2⁸`. -/
theorem phiTenCoeff_twelve : phiTenCoeff 12 = -272 := by
  have h := evTen_two
  have hk : kronDisc (-3) 2 = -1 := by decide
  simp only [evTen, hk] at h
  norm_num at h
  linear_combination h

/-- **`c(27) = −4284`**, read off from `ev(3) = c(27)` (`3 ∣ −3`). -/
theorem phiTenCoeff_twentySeven : phiTenCoeff 27 = -4284 := by
  have h := evTen_three
  have hk : kronDisc (-3) 3 = 0 := kronDisc_of_dvd Nat.prime_three (by norm_num)
  simp only [evTen, hk] at h
  norm_num at h
  exact h

theorem phiC0_twelve : phiC0 12 = -272 := by
  have h := phiTenCoeff_twelve
  simpa [phiTenCoeff, discPart] using h

theorem phiC0_twentySeven : phiC0 27 = -4284 := by
  have h := phiTenCoeff_twentySeven
  simpa [phiTenCoeff, discPart] using h

/-- **`T(2)χ₁₀ = 240·χ₁₀`**: the Saito–Kurokawa eigenvalue `τ₁₈(2) + 2⁹ + 2⁸`. -/
theorem hecke_chiTen_two : hecke 10 2 chiTen = (240 : ℂ) • chiTen := by
  rw [hecke_chiTen_eq Nat.prime_two, kohnenTen_three Nat.prime_two]
  have hk : kronDisc (-3) 2 = -1 := by decide
  rw [hk, show ((2 : ℕ) : ℤ) ^ 2 * 3 = 12 by norm_num, phiC0_twelve]
  norm_num

/-- **`T(3)χ₁₀ = 21960·χ₁₀`**: `τ₁₈(3) + 3⁹ + 3⁸`. -/
theorem hecke_chiTen_three : hecke 10 3 chiTen = (21960 : ℂ) • chiTen := by
  rw [hecke_chiTen_eq Nat.prime_three, kohnenTen_three Nat.prime_three]
  have hk : kronDisc (-3) 3 = 0 := kronDisc_of_dvd Nat.prime_three (by norm_num)
  rw [hk, show ((3 : ℕ) : ℤ) ^ 2 * 3 = 27 by norm_num, phiC0_twentySeven]
  norm_num

end TauTrack.ShimuraKohnen
