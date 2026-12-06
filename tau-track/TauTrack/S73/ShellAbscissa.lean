import Mathlib
import TauTrack.S73.DyadicShell

/-!
# Moment blow-up is an abscissa crossing (S73 stage (c)(i))

S73-PLAN §2 (c) and §5 (i), modelling only. Shell energies `e_j ≥ 0` at wavenumbers `λ^j`
(`λ ≥ 2` an integer) define the Sobolev-type moments

  `M_s = ∑_j λ^{2sj} e_j ∈ [0, ∞]`,

with `M_0` the energy and `M_1` the enstrophy. Placing `e_j` at `n = λ^j` gives a Dirichlet
coefficient sequence `shellCoeff λ e`, and `M_s` is its Mathlib `LSeries` at `w = −2s`:

* `LSeries_shellCoeff`: `L(shellCoeff, −2s) = ∑ λ^{2sj} e_j`; `LSeries_shellCoeff_zero`: the value
  at `s = 0` is the energy `∑ e_j`;
* `moment_lt_top_iff`: `M_s < ∞ ⇔ LSeriesSummable (shellCoeff) (−2s)`;
* `moment_eq_top_of_lt_abscissa`, `moment_lt_top_of_abscissa_lt`: with `A` the abscissa of
  absolute convergence, `M_s = ∞` when `−2s < A` and `M_s < ∞` when `A < −2s`. In the moment
  variable, `σ = −A/2`: every moment above `σ` is infinite, every moment below it finite.

For a time-dependent family `e(t)`, `blowupTime s` is the first time `M_s = ∞` and
`crossingTime s` the first time `σ(t) < s` (both in `EReal`, `⊤` if never):

* `crossingTime_le_blowupTime`, `blowupTime_le_crossingTime`:
  `crossingTime s' ≤ blowupTime s ≤ crossingTime s` for `s < s'`;
* `blowupTime_eq_of_continuousAt`, `countable_blowupTime_ne`: the blow-up time of the `s`-th
  moment equals the abscissa crossing time for all but countably many `s`.

The exactly self-similar example is the constant-flux fixed point `a_j = c λ^{−j/3}` of the
(forced) dyadic model of `DyadicShell`, `e_j = a_j²`:

* `flux_fixedPoint`, `field_fixedPoint`: the flux is `c³λ^{−1/3}` at every shell, so inflow
  equals outflow at every shell `j ≥ 1`;
* `moment_fixedPoint_lt_top_iff`, `abscissa_fixedPoint`: `M_s < ∞ ⇔ s < 1/3`, abscissa `−2/3`
  (`σ = 1/3`, Onsager's exponent);
* `LSeries_fixedPoint`: for `Re s < 1/3`, `M(s) = c²/(1 − λ^{2s − 2/3})`;
* `cpow_eq_one_iff_poles`: the right side has its poles exactly at
  `s ∈ 1/3 + (πi/log λ)ℤ`, a vertical line of log-periodic poles.

Classical sources: Desnyansky–Novikov (1974), Katz–Pavlović (2005), Cheskidov (2008),
Cheskidov–Friedlander–Pavlović (2007) for the fixed point and the exponent `1/3`; the abscissa of
absolute convergence is Mathlib's `LSeries.abscissaOfAbsConv`.
-/

open LSeries Filter Topology

namespace TauTrack.S73.ShellAbscissa

variable {lam : ℕ}

/-! ### Shells as a Dirichlet coefficient sequence -/

/-- The shell energies placed on the powers `λ^j`: `e_j` at `n = λ^j`, zero elsewhere. -/
noncomputable def shellCoeff (lam : ℕ) (e : ℕ → ℝ) (n : ℕ) : ℂ :=
  if lam ^ Nat.log lam n = n then (e (Nat.log lam n) : ℂ) else 0

lemma pow_injective (hlam : 1 < lam) : Function.Injective (lam ^ · : ℕ → ℕ) :=
  Nat.pow_right_injective hlam

lemma shellCoeff_pow (hlam : 1 < lam) (e : ℕ → ℝ) (j : ℕ) : shellCoeff lam e (lam ^ j) = e j := by
  simp [shellCoeff, Nat.log_pow hlam]

lemma shellCoeff_eq_zero (e : ℕ → ℝ) {n : ℕ} (hn : n ∉ Set.range (lam ^ · : ℕ → ℕ)) :
    shellCoeff lam e n = 0 := by
  unfold shellCoeff
  split_ifs with h
  · exact absurd ⟨_, h⟩ hn
  · rfl

lemma term_shellCoeff_eq_zero (e : ℕ → ℝ) (w : ℂ) {n : ℕ}
    (hn : n ∉ Set.range (lam ^ · : ℕ → ℕ)) : term (shellCoeff lam e) w n = 0 := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rw [term_of_ne_zero h0, shellCoeff_eq_zero e hn, zero_div]

lemma real_weight (hl : 0 ≤ (lam : ℝ)) (s : ℝ) (j : ℕ) :
    ((lam : ℝ) ^ j) ^ (-2 * s) = ((lam : ℝ) ^ (2 * s * j))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl, ← Real.rpow_neg hl]
  congr 1; ring

/-- The `λ^j`-th term of the L-series at `w = −2s` is `λ^{2sj} e_j`. -/
lemma term_shellCoeff_pow (hlam : 1 < lam) (e : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    term (shellCoeff lam e) ((-2 * s : ℝ) : ℂ) (lam ^ j) =
      (((lam : ℝ) ^ (2 * s * j) * e j : ℝ) : ℂ) := by
  have h0 : lam ^ j ≠ 0 := pow_ne_zero _ (by omega)
  rw [term_of_ne_zero h0, shellCoeff_pow hlam]
  have : ((lam ^ j : ℕ) : ℂ) = (((lam : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_cpow (by positivity), real_weight (by positivity),
    Complex.ofReal_inv, div_inv_eq_mul, Complex.ofReal_mul, mul_comm]

/-! ### The moments and the L-series -/

/-- The `s`-th moment `M_s = ∑ λ^{2sj} e_j` in `[0, ∞]`. -/
noncomputable def moment (lam : ℕ) (e : ℕ → ℝ) (s : ℝ) : ENNReal :=
  ∑' j : ℕ, ENNReal.ofReal ((lam : ℝ) ^ (2 * s * j) * e j)

lemma moment_lt_top_iff_summable {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) (s : ℝ) :
    moment lam e s < ⊤ ↔ Summable fun j : ℕ => (lam : ℝ) ^ (2 * s * j) * e j := by
  have hx : ∀ j : ℕ, 0 ≤ (lam : ℝ) ^ (2 * s * j) * e j := fun j =>
    mul_nonneg (by positivity) (he j)
  rw [lt_top_iff_ne_top, moment]
  change (∑' j : ℕ, ((((lam : ℝ) ^ (2 * s * j) * e j).toNNReal : NNReal) : ENNReal)) ≠ ⊤ ↔ _
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact Iff.of_eq (congrArg Summable (funext fun j => Real.coe_toNNReal _ (hx j)))

/-- The moments are the L-series of the shells: `L(shellCoeff, −2s) = ∑ λ^{2sj} e_j`. -/
theorem LSeries_shellCoeff (hlam : 1 < lam) (e : ℕ → ℝ) (s : ℝ) :
    LSeries (shellCoeff lam e) ((-2 * s : ℝ) : ℂ) =
      ∑' j : ℕ, (((lam : ℝ) ^ (2 * s * j) * e j : ℝ) : ℂ) := by
  rw [LSeries, ← (pow_injective hlam).tsum_eq]
  · exact tsum_congr fun j => term_shellCoeff_pow hlam e s j
  · intro n hn
    by_contra h
    exact hn (term_shellCoeff_eq_zero e _ h)

/-- The energy is the value at `s = 0`. -/
theorem LSeries_shellCoeff_zero (hlam : 1 < lam) (e : ℕ → ℝ) :
    LSeries (shellCoeff lam e) 0 = ∑' j : ℕ, (e j : ℂ) := by
  simpa using LSeries_shellCoeff hlam e 0

/-- A moment is finite exactly when the L-series of the shells converges absolutely at `−2s`. -/
theorem moment_lt_top_iff (hlam : 1 < lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) (s : ℝ) :
    moment lam e s < ⊤ ↔ LSeriesSummable (shellCoeff lam e) ((-2 * s : ℝ) : ℂ) := by
  rw [moment_lt_top_iff_summable he, LSeriesSummable,
    ← (pow_injective hlam).summable_iff (fun n hn => term_shellCoeff_eq_zero e _ hn)]
  have : (term (shellCoeff lam e) ((-2 * s : ℝ) : ℂ) ∘ (lam ^ · : ℕ → ℕ)) =
      fun j : ℕ => (((lam : ℝ) ^ (2 * s * j) * e j : ℝ) : ℂ) :=
    funext fun j => term_shellCoeff_pow hlam e s j
  rw [this, Complex.summable_ofReal]

/-- A finite moment is the real value of the L-series. -/
theorem moment_toReal (hlam : 1 < lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {s : ℝ}
    (hs : moment lam e s < ⊤) :
    (((moment lam e s).toReal : ℝ) : ℂ) = LSeries (shellCoeff lam e) ((-2 * s : ℝ) : ℂ) := by
  have hx : ∀ j : ℕ, 0 ≤ (lam : ℝ) ^ (2 * s * j) * e j := fun j =>
    mul_nonneg (by positivity) (he j)
  rw [LSeries_shellCoeff hlam, moment, ← ENNReal.ofReal_tsum_of_nonneg hx
    ((moment_lt_top_iff_summable he s).1 hs), ENNReal.toReal_ofReal (tsum_nonneg hx),
    Complex.ofReal_tsum]

lemma moment_mono (hlam : 1 ≤ lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) : Monotone (moment lam e) := by
  intro s s' h
  refine tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hlam) ?_)
    (he j)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-! ### The abscissa -/

/-- Above the abscissa (`−2s < A`) the moment is infinite. -/
theorem moment_eq_top_of_lt_abscissa (hlam : 1 < lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {s : ℝ}
    (h : ((-2 * s : ℝ) : EReal) < abscissaOfAbsConv (shellCoeff lam e)) : moment lam e s = ⊤ := by
  by_contra hne
  have hs := (moment_lt_top_iff hlam he s).1 (lt_top_iff_ne_top.2 hne)
  have := hs.abscissaOfAbsConv_le
  rw [Complex.ofReal_re] at this
  exact (not_le.2 h) this

/-- Below the abscissa (`A < −2s`) the moment is finite. -/
theorem moment_lt_top_of_abscissa_lt (hlam : 1 < lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {s : ℝ}
    (h : abscissaOfAbsConv (shellCoeff lam e) < ((-2 * s : ℝ) : EReal)) : moment lam e s < ⊤ :=
  (moment_lt_top_iff hlam he s).2
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [Complex.ofReal_re]))

theorem le_abscissa_of_moment_eq_top (hlam : 1 < lam) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {s : ℝ}
    (h : moment lam e s = ⊤) : ((-2 * s : ℝ) : EReal) ≤ abscissaOfAbsConv (shellCoeff lam e) := by
  by_contra h'
  push Not at h'
  exact (moment_lt_top_of_abscissa_lt hlam he h').ne h

/-! ### Blow-up times -/

/-- The first time the `s`-th moment is infinite (`⊤` if never). -/
noncomputable def blowupTime (lam : ℕ) (e : ℝ → ℕ → ℝ) (s : ℝ) : EReal :=
  ⨅ (t : ℝ) (_ : moment lam (e t) s = ⊤), (t : EReal)

/-- The first time the abscissa passes `−2s`, i.e. `σ(t) = −A(t)/2` drops below `s`. -/
noncomputable def crossingTime (lam : ℕ) (e : ℝ → ℕ → ℝ) (s : ℝ) : EReal :=
  ⨅ (t : ℝ) (_ : ((-2 * s : ℝ) : EReal) < abscissaOfAbsConv (shellCoeff lam (e t))), (t : EReal)

variable {e : ℝ → ℕ → ℝ}

theorem blowupTime_le_crossingTime (hlam : 1 < lam) (he : ∀ t j, 0 ≤ e t j) (s : ℝ) :
    blowupTime lam e s ≤ crossingTime lam e s :=
  le_iInf₂ fun t ht => iInf₂_le t (moment_eq_top_of_lt_abscissa hlam (he t) ht)

theorem crossingTime_le_blowupTime (hlam : 1 < lam) (he : ∀ t j, 0 ≤ e t j) {s s' : ℝ}
    (hss : s < s') : crossingTime lam e s' ≤ blowupTime lam e s := by
  refine le_iInf₂ fun t ht => ?_
  have h : ((-2 * s' : ℝ) : EReal) < abscissaOfAbsConv (shellCoeff lam (e t)) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith))
      (le_abscissa_of_moment_eq_top hlam (he t) ht)
  unfold crossingTime
  exact iInf₂_le t h

theorem crossingTime_antitone (lam : ℕ) (e : ℝ → ℕ → ℝ) : Antitone (crossingTime lam e) := by
  intro s s' hss
  refine le_iInf₂ fun t ht => ?_
  have h : ((-2 * s' : ℝ) : EReal) < abscissaOfAbsConv (shellCoeff lam (e t)) :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by linarith)) ht
  unfold crossingTime
  exact iInf₂_le t h

theorem blowupTime_antitone (hlam : 1 < lam) (he : ∀ t j, 0 ≤ e t j) :
    Antitone (blowupTime lam e) :=
  fun _ _ hss => le_iInf₂ fun t ht => iInf₂_le t <|
    top_le_iff.1 (ht ▸ moment_mono hlam.le (he t) hss)

/-- At every continuity point of the crossing time, blow-up time = crossing time. -/
theorem blowupTime_eq_of_continuousAt (hlam : 1 < lam) (he : ∀ t j, 0 ≤ e t j) {s : ℝ}
    (hc : ContinuousAt (crossingTime lam e) s) : blowupTime lam e s = crossingTime lam e s := by
  refine le_antisymm (blowupTime_le_crossingTime hlam he s) ?_
  have ht : Tendsto (crossingTime lam e) (𝓝[>] s) (𝓝 (crossingTime lam e s)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht
    (eventually_nhdsWithin_of_forall fun _ hs' => crossingTime_le_blowupTime hlam he hs')

/-- **Moment blow-up is an abscissa crossing**: for all but countably many `s`, the first time the
`s`-th moment is infinite is the first time the abscissa `σ(t)` drops below `s`. -/
theorem countable_blowupTime_ne (hlam : 1 < lam) (he : ∀ t j, 0 ≤ e t j) :
    {s | blowupTime lam e s ≠ crossingTime lam e s}.Countable := by
  refine Set.Countable.mono ?_ (crossingTime_antitone lam e).countable_not_continuousAt
  intro s hs hc
  exact hs (blowupTime_eq_of_continuousAt hlam he hc)

/-! ### The constant-flux fixed point -/

/-- The fixed point `a_j = c λ^{−j/3}`. -/
noncomputable def fixedPoint (lam : ℕ) (c : ℝ) (j : ℕ) : ℝ := c * (lam : ℝ) ^ (-(j : ℝ) / 3)

lemma rpow_three (hx : 0 < (lam : ℝ)) (a b : ℝ) :
    (lam : ℝ) ^ a * (lam : ℝ) ^ b = (lam : ℝ) ^ (a + b) := (Real.rpow_add hx a b).symm

/-- The flux `λ^j a_j² a_{j+1}` of the fixed point is `c³ λ^{−1/3}` at every shell. -/
theorem flux_fixedPoint (hlam : 1 < lam) (c : ℝ) (j : ℕ) :
    DyadicShell.flux lam (fixedPoint lam c) j = c ^ 3 * (lam : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hx : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
  simp only [DyadicShell.flux, fixedPoint]
  rw [← Real.rpow_natCast (lam : ℝ) j]
  calc (lam : ℝ) ^ (j : ℝ) * (c * (lam : ℝ) ^ (-(j : ℝ) / 3)) ^ 2 *
        (c * (lam : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 3))
      = c ^ 3 * ((lam : ℝ) ^ (j : ℝ) * (lam : ℝ) ^ (-(j : ℝ) / 3) * (lam : ℝ) ^ (-(j : ℝ) / 3) *
          (lam : ℝ) ^ (-((j : ℝ) + 1) / 3)) := by push_cast; ring
    _ = c ^ 3 * (lam : ℝ) ^ ((j : ℝ) + -(j : ℝ) / 3 + -(j : ℝ) / 3 + -((j : ℝ) + 1) / 3) := by
        rw [rpow_three hx, rpow_three hx, rpow_three hx]
    _ = c ^ 3 * (lam : ℝ) ^ (-(1 : ℝ) / 3) := by congr 2; ring

/-- Constant flux: inflow equals outflow at every shell `j + 1 ≥ 1`, so the fixed point is a
steady state of the infinite dyadic model away from shell `0` (forced there). -/
theorem field_fixedPoint (hlam : 1 < lam) (c : ℝ) (hc : c ≠ 0) (j : ℕ) :
    (lam : ℝ) ^ j * fixedPoint lam c j ^ 2 -
      (lam : ℝ) ^ (j + 1) * fixedPoint lam c (j + 1) * fixedPoint lam c (j + 2) = 0 := by
  have hx : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
  have ha : fixedPoint lam c (j + 1) ≠ 0 := mul_ne_zero hc (Real.rpow_pos_of_pos hx _).ne'
  have h1 := flux_fixedPoint hlam c j
  have h2 := flux_fixedPoint hlam c (j + 1)
  simp only [DyadicShell.flux] at h1 h2
  refine (mul_eq_zero.1 ?_).resolve_left ha
  linear_combination h1 - h2

/-- The fixed point's shell energies `e_j = a_j²`. -/
noncomputable def fixedEnergy (lam : ℕ) (c : ℝ) (j : ℕ) : ℝ := fixedPoint lam c j ^ 2

lemma fixedEnergy_nonneg (c : ℝ) (j : ℕ) : 0 ≤ fixedEnergy lam c j := sq_nonneg _

lemma weight_fixedEnergy (hlam : 1 < lam) (c s : ℝ) (j : ℕ) :
    (lam : ℝ) ^ (2 * s * j) * fixedEnergy lam c j = c ^ 2 * ((lam : ℝ) ^ (2 * s - 2 / 3)) ^ j := by
  have hx : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
  simp only [fixedEnergy, fixedPoint]
  rw [← Real.rpow_natCast ((lam : ℝ) ^ (2 * s - 2 / 3)) j, ← Real.rpow_mul hx.le, mul_pow,
    ← Real.rpow_natCast ((lam : ℝ) ^ (-(j : ℝ) / 3)) 2, ← Real.rpow_mul hx.le]
  calc (lam : ℝ) ^ (2 * s * j) * (c ^ 2 * (lam : ℝ) ^ (-(j : ℝ) / 3 * ((2 : ℕ) : ℝ)))
      = c ^ 2 * ((lam : ℝ) ^ (2 * s * j) * (lam : ℝ) ^ (-(j : ℝ) / 3 * ((2 : ℕ) : ℝ))) := by ring
    _ = c ^ 2 * (lam : ℝ) ^ ((2 * s - 2 / 3) * j) := by
        rw [rpow_three hx]; congr 2; push_cast; ring

lemma rpow_lt_one_iff (hlam : 1 < lam) (y : ℝ) : (lam : ℝ) ^ y < 1 ↔ y < 0 := by
  have hx : (1 : ℝ) < lam := by exact_mod_cast hlam
  rw [Real.rpow_lt_one_iff_of_pos (by linarith)]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · linarith
  · exact fun h => Or.inl ⟨hx, h⟩

/-- The fixed point has finite `s`-th moment exactly for `s < 1/3`. -/
theorem moment_fixedPoint_lt_top_iff (hlam : 1 < lam) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    moment lam (fixedEnergy lam c) s < ⊤ ↔ s < 1 / 3 := by
  rw [moment_lt_top_iff_summable (fixedEnergy_nonneg c), funext (weight_fixedEnergy hlam c s),
    summable_mul_left_iff (pow_ne_zero 2 hc), summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg (by positivity), rpow_lt_one_iff hlam]
  constructor <;> intro h <;> linarith

/-- The abscissa of the fixed point is `−2/3`: `σ = 1/3`, Onsager's exponent. -/
theorem abscissa_fixedPoint (hlam : 1 < lam) {c : ℝ} (hc : c ≠ 0) :
    abscissaOfAbsConv (shellCoeff lam (fixedEnergy lam c)) = ((-2 / 3 : ℝ) : EReal) := by
  refine le_antisymm (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_) ?_
  · have hs : (-y / 2 : ℝ) < 1 / 3 := by linarith
    have := (moment_lt_top_iff hlam (fixedEnergy_nonneg c) _).1
      ((moment_fixedPoint_lt_top_iff hlam hc _).2 hs)
    convert this using 2
    ring
  · by_contra h
    push Not at h
    have h' : abscissaOfAbsConv (shellCoeff lam (fixedEnergy lam c)) <
        ((-2 * (1 / 3) : ℝ) : EReal) := by convert h using 2; norm_num
    have := moment_lt_top_of_abscissa_lt hlam (fixedEnergy_nonneg c) h'
    exact absurd ((moment_fixedPoint_lt_top_iff hlam hc _).1 this) (lt_irrefl _)

/-! ### Continuation and the log-periodic poles -/

lemma natCast_pow_cpow (n j : ℕ) (w : ℂ) : (((n ^ j : ℕ) : ℂ)) ^ w = ((n : ℂ) ^ w) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_cpow, ih, pow_succ]

lemma fixedEnergy_complex (hlam : 1 < lam) (c : ℝ) (j : ℕ) :
    ((fixedEnergy lam c j : ℝ) : ℂ) = (c : ℂ) ^ 2 * ((lam : ℂ) ^ (-(2 / 3 : ℂ))) ^ j := by
  have h := weight_fixedEnergy hlam c 0 j
  simp only [mul_zero, zero_mul, Real.rpow_zero, one_mul, zero_sub] at h
  rw [h]
  push_cast
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast; ring_nf

/-- **The continuation.** For `Re s < 1/3`,
`M(s) = L(shellCoeff, −2s) = c² / (1 − λ^{2s − 2/3})`. -/
theorem LSeries_fixedPoint (hlam : 1 < lam) (c : ℝ) {s : ℂ} (hs : s.re < 1 / 3) :
    LSeries (shellCoeff lam (fixedEnergy lam c)) (-2 * s) =
      (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ (2 * s - 2 / 3))⁻¹ := by
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hterm : ∀ j : ℕ, term (shellCoeff lam (fixedEnergy lam c)) (-2 * s) (lam ^ j) =
      (c : ℂ) ^ 2 * ((lam : ℂ) ^ (2 * s - 2 / 3)) ^ j := by
    intro j
    have h0 : lam ^ j ≠ 0 := pow_ne_zero _ (by omega)
    rw [term_of_ne_zero h0, shellCoeff_pow hlam, fixedEnergy_complex hlam, natCast_pow_cpow,
      mul_div_assoc, ← div_pow, ← Complex.cpow_sub _ _ hl0]
    congr 3; ring
  rw [LSeries, ← (pow_injective hlam).tsum_eq]
  · have hq : ‖(lam : ℂ) ^ (2 * s - 2 / 3)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      refine (rpow_lt_one_iff hlam _).2 ?_
      simp only [Complex.sub_re, Complex.mul_re]
      norm_num; linarith
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  · intro n hn
    by_contra h
    exact hn (term_shellCoeff_eq_zero _ _ h)

/-- **The poles.** `1 − λ^{2s − 2/3}` vanishes exactly on the vertical line
`s ∈ 1/3 + (πi / log λ) ℤ`: log-periodic poles with spacing `π / log λ`. -/
theorem cpow_eq_one_iff_poles (hlam : 1 < lam) (s : ℂ) :
    (lam : ℂ) ^ (2 * s - 2 / 3) = 1 ↔
      ∃ k : ℤ, s = 1 / 3 + k * Real.pi * Complex.I / Real.log lam := by
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  have hlog : (Real.log lam : ℂ) ≠ 0 := by
    have : 0 < Real.log lam := Real.log_pos (by exact_mod_cast hlam)
    exact_mod_cast this.ne'
  rw [Complex.cpow_def_of_ne_zero hl0, Complex.exp_eq_one_iff, ← Complex.natCast_log]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linear_combination (norm := skip) (1 / (2 * (Real.log lam : ℂ))) * hk
    field_simp
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp
    ring

end TauTrack.S73.ShellAbscissa
