module

public import TauTrack.Szpiro.CurveLift
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import all TauTrack.S73.PrincipalPolarisation

/-!
# The real period of a curve with `Δ < 0` is the least positive real period

**Theorem** (Weierstrass; Silverman, *Advanced Topics*, V.2). Let `W` be a
Weierstrass curve over `ℝ` with `Δ < 0`, and `Λ` a lattice with `g₂ = c₄/12`, `g₃ = c₆/216`. If
the real points of `Λ` are `ℤω` with `ω > 0`, then TauCeti's real period
`Ω(W) = 2∫_{Ψ₂Sq(x) > 0} dx/√Ψ₂Sq(x)` equals `ω` (`realPeriod_eq_of_lattice`). For a curve over
`ℚ` the lattice is TauCeti's `periodLattice` of the base change to `ℂ`
(`realPeriod_baseChange_eq`).

## The argument

* `g₂`, `g₃` real: the conjugate pair `(ω̄₁, ω̄₂)` has invariants `ḡ₂ = g₂`, `ḡ₃ = g₃`, so it has
  the same lattice (TauCeti's `lattice_eq_iff_g₂_eq_and_g₃_eq`), `Λ̄ = Λ`, and `℘(z̄) = conj ℘(z)`
  (`weierstrassP_conj`). In particular `℘` and `℘'` are real on `ℝ`.
* `℘'(z) = 0` exactly at the points of order two (`derivWeierstrassP_eq_zero_iff`, from
  `CurveLift.sub_mem_lattice_of_eq`), so `℘'` has no zero on `(0, ω/2)`, and `e = ℘(ω/2)` is a real
  root of `4X³ − G₂X − G₃`.
* `Δ < 0`: with `G₃ = 4e³ − G₂e`, `G₂³ − 27G₃² = (12e² − G₂)²(G₂ − 3e²)`, so the quadratic factor
  `(2X + e)² + 3e² − G₂` is positive and the cubic is positive exactly on `(e, ∞)`.
* `℘` is injective on `(0, ω/2)` (`injOn_reP`: `℘(s) = ℘(t)` gives `℘'(s) = ±℘'(t)`, and then
  `s ∓ t` is a real period of absolute value below `ω`), tends to `+∞` at `0`, and takes the value
  `e` at `ω/2`; its image is `(e, ∞)`.
* The change of variables `X = ℘(t)`, `|dX| = |℘'(t)| dt = √(4X³ − G₂X − G₃) dt`, gives
  `∫_e^∞ dX/√(4X³ − G₂X − G₃) = ω/2` (`lintegral_inv_sqrt_cubic`), and the shift `X = x + b₂/12`
  turns `Ψ₂Sq(x)` into the cubic (`eval_Ψ₂Sq_eq`).

## Main results

* `conj_mem_lattice`, `weierstrassP_conj`, `derivWeierstrassP_conj`: a lattice with real `g₂`, `g₃`
  is stable under complex conjugation, and `℘(z̄) = conj ℘(z)`, `℘'(z̄) = conj ℘'(z)`.
* `derivWeierstrassP_eq_zero_iff`: `℘'(z) = 0 ↔ 2z ∈ Λ` for `z ∉ Λ`.
* `lintegral_inv_sqrt_cubic`: `∫ dX/√(4X³ − G₂X − G₃) = ω/2`.
* `realPeriod_eq_of_lattice`, `realPeriod_baseChange_eq`: `Ω(W) = ω`.

For `Δ > 0` the cubic is also positive on `(e₁, e₂)`, which contributes a second `ω/2`, and
`Ω = 2ω`; that case is not treated here.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, V.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VI.3 and Appendix C §16.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §3.7.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped PeriodPair ComplexConjugate

namespace TauTrack.Szpiro.RealPeriod

/-! ### The conjugate lattice -/

/-- The period pair `(ω̄₁, ω̄₂)`: its lattice is the complex conjugate of `Λ`. -/
noncomputable def conjPair (L : PeriodPair) : PeriodPair where
  ω₁ := conj L.ω₁
  ω₂ := conj L.ω₂
  indep := by
    convert L.indep.map' Complex.conjAe.toLinearEquiv.toLinearMap
      (LinearEquiv.ker Complex.conjAe.toLinearEquiv) using 1
    ext i
    fin_cases i <;> rfl

variable (L : PeriodPair)

theorem conj_mem_conjPair_iff {z : ℂ} : conj z ∈ (conjPair L).lattice ↔ z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    simpa [conjPair] using congrArg conj h
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; simp [conjPair]⟩

/-- Complex conjugation identifies `Λ` with the lattice of `conjPair L`. -/
noncomputable def latticeConjEquiv : L.lattice ≃ (conjPair L).lattice where
  toFun l := ⟨conj (l : ℂ), (conj_mem_conjPair_iff L).mpr l.2⟩
  invFun l := ⟨conj (l : ℂ), (conj_mem_conjPair_iff L).mp (by rw [conj_conj]; exact l.2)⟩
  left_inv l := Subtype.ext (conj_conj _)
  right_inv l := Subtype.ext (conj_conj _)

theorem G_conjPair (n : ℕ) : (conjPair L).G n = conj (L.G n) := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeConjEquiv L).tsum_eq, Complex.conj_tsum]
  congr 1 with l
  simp [latticeConjEquiv]

theorem weierstrassP_conjPair (z : ℂ) : ℘[conjPair L] (conj z) = conj (℘[L] z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticeConjEquiv L).tsum_eq,
    Complex.conj_tsum]
  congr 1 with l
  simp [latticeConjEquiv]

theorem derivWeierstrassP_conjPair (z : ℂ) : ℘'[conjPair L] (conj z) = conj (℘'[L] z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (latticeConjEquiv L).tsum_eq, map_neg, Complex.conj_tsum]
  congr 2 with l
  simp [latticeConjEquiv, map_ofNat]

/-- **The zeros of `℘'` are the points of order two.** -/
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    have hz' : -z ∉ L.lattice := fun h' ↦ hz (by simpa using L.lattice.neg_mem h')
    have h2 := CurveLift.sub_mem_lattice_of_eq L hz hz' (L.weierstrassP_neg z).symm
      (by rw [L.derivWeierstrassP_neg, h, neg_zero])
    rwa [sub_neg_eq_add, ← two_mul] at h2
  · intro h
    have h1 := L.derivWeierstrassP_sub_coe z ⟨2 * z, h⟩
    rw [show z - 2 * z = -z by ring, L.derivWeierstrassP_neg] at h1
    linear_combination -h1 / 2

/-- `℘` on the real line, as a real function. -/
noncomputable def reP (t : ℝ) : ℝ := (℘[L] t).re

theorem hasDerivAt_reP {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    HasDerivAt (reP L) (℘'[L] t).re t :=
  (L.hasDerivAt_weierstrassP ht).real_of_complex

/-! ### Lattices with real invariants -/

section Real

variable {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂) (h₃ : L.g₃ = G₃)
include h₂ h₃

theorem conjPair_lattice : (conjPair L).lattice = L.lattice := by
  rw [PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq]
  have e₂ : (conjPair L).g₂ = conj L.g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, G_conjPair, map_mul, map_ofNat]
  have e₃ : (conjPair L).g₃ = conj L.g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, G_conjPair, map_mul, map_ofNat]
  rw [e₂, e₃, h₂, h₃, conj_ofReal, conj_ofReal]
  exact ⟨rfl, rfl⟩

/-- **A lattice with real `g₂`, `g₃` is stable under complex conjugation.** -/
theorem conj_mem_lattice {z : ℂ} (hz : z ∈ L.lattice) : conj z ∈ L.lattice := by
  rw [← conjPair_lattice L h₂ h₃]
  exact (conj_mem_conjPair_iff L).mpr hz

theorem weierstrassP_conj (z : ℂ) : ℘[L] (conj z) = conj (℘[L] z) := by
  rw [← weierstrassP_conjPair, PeriodPair.weierstrassP_eq_of_lattice_eq (conjPair_lattice L h₂ h₃)]

theorem derivWeierstrassP_conj (z : ℂ) : ℘'[L] (conj z) = conj (℘'[L] z) := by
  rw [← derivWeierstrassP_conjPair,
    PeriodPair.derivWeierstrassP_eq_of_lattice_eq (conjPair_lattice L h₂ h₃)]

/-- `℘` is real on the real line. -/
theorem weierstrassP_ofReal (t : ℝ) : ℘[L] t = ((℘[L] t).re : ℂ) := by
  have h := weierstrassP_conj L h₂ h₃ (t : ℂ)
  rw [conj_ofReal] at h
  exact (conj_eq_iff_re.mp h.symm).symm

/-- `℘'` is real on the real line. -/
theorem derivWeierstrassP_ofReal (t : ℝ) : ℘'[L] t = ((℘'[L] t).re : ℂ) := by
  have h := derivWeierstrassP_conj L h₂ h₃ (t : ℂ)
  rw [conj_ofReal] at h
  exact (conj_eq_iff_re.mp h.symm).symm

/-- On the real line, `(℘')² = 4℘³ − G₂℘ − G₃` as real numbers. -/
theorem re_derivWeierstrassP_sq {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    (℘'[L] t).re ^ 2 = 4 * (℘[L] t).re ^ 3 - G₂ * (℘[L] t).re - G₃ := by
  have h := L.derivWeierstrassP_sq t ht
  rw [derivWeierstrassP_ofReal L h₂ h₃, weierstrassP_ofReal L h₂ h₃, h₂, h₃] at h
  exact_mod_cast h

end Real

/-! ### The half-line `(0, ω/2)` and the real branch of the cubic -/

section Period

variable {ω : ℝ} (hω : 0 < ω)
  (hreal : ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω)
include hω hreal

theorem ofReal_notMem {r : ℝ} (h0 : 0 < r) (h1 : r < ω) : (r : ℂ) ∉ L.lattice := by
  intro hr
  obtain ⟨n, hn⟩ := hreal _ hr (ofReal_im r)
  have hn' : r = n * ω := by exact_mod_cast hn
  have a : (0 : ℝ) < n := by
    by_contra h
    nlinarith [not_lt.mp h]
  have b : (n : ℝ) < 1 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

/-- `℘` is injective on `(0, ω/2)`: equal values of `℘` force equal values of `℘'` up to sign, and
then `s ∓ t` would be a real period of absolute value less than `ω`. -/
theorem injOn_reP {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂) (h₃ : L.g₃ = G₃) :
    InjOn (reP L) (Ioo 0 (ω / 2)) := by
  intro s hs t ht hst
  have hs' := ofReal_notMem L hω hreal hs.1 (by linarith [hs.2])
  have ht' := ofReal_notMem L hω hreal ht.1 (by linarith [ht.2])
  have hP : ℘[L] s = ℘[L] t := by
    rw [weierstrassP_ofReal L h₂ h₃ s, weierstrassP_ofReal L h₂ h₃ t]
    exact congrArg _ hst
  have hsq : ℘'[L] s ^ 2 = ℘'[L] t ^ 2 := by
    rw [L.derivWeierstrassP_sq _ hs', L.derivWeierstrassP_sq _ ht', hP]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have hmem := CurveLift.sub_mem_lattice_of_eq L hs' ht' hP h
    obtain ⟨n, hn⟩ := hreal _ hmem (by simp)
    have hn' : s - t = n * ω := by exact_mod_cast hn
    have a : (n : ℝ) < 1 := by
      by_contra h
      nlinarith [hs.2, ht.1, not_lt.mp h]
    have b : (-1 : ℝ) < n := by
      by_contra h
      nlinarith [hs.1, ht.2, not_lt.mp h]
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero, zero_mul] at hn'
    linarith
  · have hP' : ℘[L] s = ℘[L] (-(t : ℂ)) := by rw [L.weierstrassP_neg]; exact hP
    have hD' : ℘'[L] s = ℘'[L] (-(t : ℂ)) := by rw [L.derivWeierstrassP_neg]; exact h
    have ht'' : -(t : ℂ) ∉ L.lattice := fun h' ↦ ht' (by simpa using L.lattice.neg_mem h')
    have hmem := CurveLift.sub_mem_lattice_of_eq L hs' ht'' hP' hD'
    rw [sub_neg_eq_add] at hmem
    exact absurd (by push_cast; exact hmem)
      (ofReal_notMem L hω hreal (r := s + t) (by linarith [hs.1, ht.1]) (by linarith [hs.2, ht.2]))

/-- **The real half-period integral.** Let `Λ` have real invariants `G₂`, `G₃` with
`G₂³ − 27G₃² < 0` and real points `ℤω`. Then `∫ dX/√(4X³ − G₂X − G₃) = ω/2` over the half-line
where the cubic is positive: `X = ℘(t)` maps `(0, ω/2)` bijectively onto that half-line, with
`|dX| = √(4X³ − G₂X − G₃) dt` (Weierstrass). -/
theorem lintegral_inv_sqrt_cubic (hωL : (ω : ℂ) ∈ L.lattice) {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂)
    (h₃ : L.g₃ = G₃) (hΔ : G₂ ^ 3 - 27 * G₃ ^ 2 < 0) :
    ∫⁻ X, ENNReal.ofReal (√(4 * X ^ 3 - G₂ * X - G₃))⁻¹ = ENNReal.ofReal (ω / 2) := by
  have hnot : ∀ t : ℝ, 0 < t → t < ω → (t : ℂ) ∉ L.lattice :=
    fun t h0 h1 ↦ ofReal_notMem L hω hreal h0 h1
  set e := reP L (ω / 2) with he
  -- `e = ℘(ω/2)` is a root of the cubic
  have hroot : 4 * e ^ 3 - G₂ * e - G₃ = 0 := by
    have hh := hnot (ω / 2) (by positivity) (by linarith)
    have h0 : ℘'[L] ((ω / 2 : ℝ) : ℂ) = 0 :=
      (derivWeierstrassP_eq_zero_iff L hh).mpr (by push_cast; ring_nf; exact hωL)
    have := re_derivWeierstrassP_sq L h₂ h₃ hh
    rw [h0, zero_re] at this
    simp only [reP] at he
    rw [he]
    linarith [this]
  have hfac : ∀ X : ℝ, 4 * X ^ 3 - G₂ * X - G₃ = (X - e) * ((2 * X + e) ^ 2 + (3 * e ^ 2 - G₂)) :=
    fun X ↦ by linear_combination hroot
  have hdisc : 0 < 3 * e ^ 2 - G₂ := by
    have key : G₂ ^ 3 - 27 * G₃ ^ 2 = (12 * e ^ 2 - G₂) ^ 2 * (G₂ - 3 * e ^ 2) := by
      linear_combination 27 * (G₃ + 4 * e ^ 3 - G₂ * e) * hroot
    by_contra h
    have := mul_nonneg (sq_nonneg (12 * e ^ 2 - G₂)) (by linarith [not_lt.mp h] :
      (0 : ℝ) ≤ G₂ - 3 * e ^ 2)
    linarith
  have hQ : ∀ X : ℝ, 0 < (2 * X + e) ^ 2 + (3 * e ^ 2 - G₂) :=
    fun X ↦ by positivity
  have hpos : ∀ X : ℝ, 0 < 4 * X ^ 3 - G₂ * X - G₃ ↔ e < X := fun X ↦ by
    rw [hfac, mul_pos_iff_of_pos_right (hQ X), sub_pos]
  -- on `(0, ω/2)`: `℘'` is real and nonzero, and `(℘')² = 4℘³ − G₂℘ − G₃`
  have hsq : ∀ t ∈ Ioo 0 (ω / 2), (℘'[L] t).re ^ 2 = 4 * reP L t ^ 3 - G₂ * reP L t - G₃ :=
    fun t ht ↦ re_derivWeierstrassP_sq L h₂ h₃ (hnot t ht.1 (by linarith [ht.2]))
  have hne : ∀ t ∈ Ioo 0 (ω / 2), (℘'[L] t).re ≠ 0 := by
    intro t ht h0
    have hz : ℘'[L] t = 0 := by rw [derivWeierstrassP_ofReal L h₂ h₃, h0, ofReal_zero]
    have h2t := (derivWeierstrassP_eq_zero_iff L (hnot t ht.1 (by linarith [ht.2]))).mp hz
    exact hnot (2 * t) (by linarith [ht.1]) (by linarith [ht.2]) (by push_cast; exact h2t)
  have hgt : ∀ t ∈ Ioo 0 (ω / 2), e < reP L t := fun t ht ↦ by
    rw [← hpos, ← hsq t ht]
    exact sq_pos_of_ne_zero (hne t ht)
  -- `℘(t) → +∞` as `t → 0⁺`
  have hunb : ∀ y : ℝ, ∃ t ∈ Ioo 0 (ω / 2), y < reP L t := by
    intro y
    have hof : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := continuous_ofReal.tendsto 0
        rw [ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ofReal_ne_zero.mpr (ne_of_gt hs)
    have h1 := (CurveLift.tendsto_weierstrassP_cobounded L L.lattice.zero_mem).comp hof
    have h2 := (tendsto_norm_atTop_iff_cobounded.mpr h1).eventually_gt_atTop (|y| + |e|)
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (ω / 2) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨t, ht1, ht2⟩ := (h2.and h3).exists
    refine ⟨t, ht2, ?_⟩
    have hge := hgt t ht2
    simp only [Function.comp_apply] at ht1
    rw [weierstrassP_ofReal L h₂ h₃, norm_real, Real.norm_eq_abs] at ht1
    change |y| + |e| < |reP L t| at ht1
    cases abs_cases (reP L t) <;> cases abs_cases e <;> cases abs_cases y <;> linarith
  -- the image of `(0, ω/2)` is `(e, ∞)`
  have himage : reP L '' Ioo 0 (ω / 2) = Ioi e := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hgt t ht
    · intro hy
      obtain ⟨t₁, ht₁, hy₁⟩ := hunb y
      have hcont : ContinuousOn (reP L) (Icc t₁ (ω / 2)) := fun s hs ↦
        (hasDerivAt_reP L (hnot s (by linarith [hs.1, ht₁.1])
          (by linarith [hs.2]))).continuousAt.continuousWithinAt
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' ht₁.2.le hcont ⟨le_of_lt hy, hy₁.le⟩
      refine ⟨t, ⟨by linarith [ht.1, ht₁.1], lt_of_le_of_ne ht.2 ?_⟩, hft⟩
      rintro rfl
      exact (ne_of_lt (show e < y from hy)) hft
  -- the change of variables `X = ℘(t)`
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_reP L (hnot t ht.1 (by linarith [ht.2]))).hasDerivWithinAt)
    (injOn_reP L hω hreal h₂ h₃) (fun X ↦ ENNReal.ofReal (√(4 * X ^ 3 - G₂ * X - G₃))⁻¹)
  rw [himage] at hcv
  have hsupp : Function.support (fun X : ℝ ↦ ENNReal.ofReal (√(4 * X ^ 3 - G₂ * X - G₃))⁻¹) ⊆
      Ioi e := by
    intro X hX
    by_contra hXe
    apply hX
    have hle : 4 * X ^ 3 - G₂ * X - G₃ ≤ 0 := not_lt.mp fun h ↦ hXe ((hpos X).mp h)
    simp [Real.sqrt_eq_zero'.mpr hle]
  rw [← setLIntegral_eq_of_support_subset hsupp, hcv]
  have hone : ∀ t ∈ Ioo 0 (ω / 2), ENNReal.ofReal |(℘'[L] t).re| *
      ENNReal.ofReal (√(4 * reP L t ^ 3 - G₂ * reP L t - G₃))⁻¹ = 1 := by
    intro t ht
    rw [← hsq t ht, Real.sqrt_sq_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr (hne t ht)), ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo hone, setLIntegral_const, one_mul,
    Real.volume_Ioo, sub_zero]

end Period

/-! ### The real period of a Weierstrass curve with `Δ < 0` -/

/-- `Ψ₂Sq(x) = 4X³ − (c₄/12)X − c₆/216` with `X = x + b₂/12`. -/
theorem eval_Ψ₂Sq_eq (W : WeierstrassCurve ℝ) (x : ℝ) :
    W.Ψ₂Sq.eval x =
      4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- **The real period is the least positive real period** (`Δ < 0`). Let `W` be a Weierstrass
curve over `ℝ` with `Δ < 0`, and `Λ` a lattice with `g₂ = c₄/12`, `g₃ = c₆/216` whose real points
are `ℤω`, `ω > 0`. Then TauCeti's real period `Ω(W) = 2∫_{Ψ₂Sq > 0} dx/√Ψ₂Sq(x)` is `ω`. -/
theorem realPeriod_eq_of_lattice (W : WeierstrassCurve ℝ) (hΔ : W.Δ < 0) {L : PeriodPair}
    (h₂ : L.g₂ = ((W.c₄ / 12 : ℝ) : ℂ)) (h₃ : L.g₃ = ((W.c₆ / 216 : ℝ) : ℂ)) {ω : ℝ}
    (hω : 0 < ω) (hωL : (ω : ℂ) ∈ L.lattice)
    (hreal : ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω) :
    W.realPeriod = ω := by
  have hΔ' : (W.c₄ / 12) ^ 3 - 27 * (W.c₆ / 216) ^ 2 < 0 := by
    have : (W.c₄ / 12) ^ 3 - 27 * (W.c₆ / 216) ^ 2 = W.Δ := by
      linear_combination (-1 / 1728 : ℝ) * W.c_relation
    rwa [this]
  have hcore := lintegral_inv_sqrt_cubic L hω hreal hωL h₂ h₃ hΔ'
  have hL : W.realPeriodLIntegral = ENNReal.ofReal (ω / 2) := by
    rw [W.realPeriodLIntegral_eq_lintegral]
    simp_rw [eval_Ψ₂Sq_eq W]
    exact (lintegral_add_right_eq_self
      (fun X ↦ ENNReal.ofReal (√(4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216))⁻¹) (W.b₂ / 12)).trans
      hcore
  rw [W.realPeriod_def, hL, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The invariants of the period lattice of a curve over `ℚ`: `g₂ = c₄/12`, `g₃ = c₆/216`. -/
theorem exists_periodPair_baseChange (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ L : PeriodPair, L.lattice = (W.baseChange ℂ).periodLattice ∧
      L.g₂ = (((W.baseChange ℝ).c₄ / 12 : ℝ) : ℂ) ∧
      L.g₃ = (((W.baseChange ℝ).c₆ / 216 : ℝ) : ℂ) := by
  obtain ⟨L, hL⟩ := WeierstrassCurve.exists_periodPair_lattice_eq_periodLattice
    (E := W.baseChange ℂ)
  obtain ⟨C, hu, hC⟩ := WeierstrassCurve.periodLattice_eq_iff.mp hL.symm
  have h4 := congrArg WeierstrassCurve.c₄ hC
  have h6 := congrArg WeierstrassCurve.c₆ hC
  rw [WeierstrassCurve.variableChange_c₄, hu, inv_one, Units.val_one, one_pow, one_mul] at h4
  rw [WeierstrassCurve.variableChange_c₆, hu, inv_one, Units.val_one, one_pow, one_mul] at h6
  have hc4 : L.weierstrassCurve.c₄ = 12 * L.g₂ := by
    simp only [PeriodPair.weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hc6 : L.weierstrassCurve.c₆ = 216 * L.g₃ := by
    simp only [PeriodPair.weierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have e4 : (W.baseChange ℂ).c₄ = (W.c₄ : ℂ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have e6 : (W.baseChange ℂ).c₆ = (W.c₆ : ℂ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
  have r4 : (W.baseChange ℝ).c₄ = (W.c₄ : ℝ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have r6 : (W.baseChange ℝ).c₆ = (W.c₆ : ℝ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
  rw [hc4, e4] at h4
  rw [hc6, e6] at h6
  refine ⟨L, hL, ?_, ?_⟩
  · rw [r4]
    push_cast
    linear_combination h4 / 12
  · rw [r6]
    push_cast
    linear_combination h6 / 216

/-- **The real period of a curve over `ℚ` with `Δ < 0` is the least positive real point of its
period lattice.** -/
theorem realPeriod_baseChange_eq (W : WeierstrassCurve ℚ) [W.IsElliptic] (hΔ : W.Δ < 0)
    {ω : ℝ} (hω : 0 < ω) (hωL : (ω : ℂ) ∈ (W.baseChange ℂ).periodLattice)
    (hreal : ∀ z ∈ (W.baseChange ℂ).periodLattice, z.im = 0 → ∃ n : ℤ, z = n * ω) :
    (W.baseChange ℝ).realPeriod = ω := by
  obtain ⟨L, hL, h₂, h₃⟩ := exists_periodPair_baseChange W
  refine realPeriod_eq_of_lattice _ ?_ h₂ h₃ hω (hL ▸ hωL) (hL ▸ hreal)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast]
  exact_mod_cast hΔ

end TauTrack.Szpiro.RealPeriod
