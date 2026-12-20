module

public import TauTrack.Siegel.JacobiSL2
public import TauTrack.RankinSelberg.CosetSum
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence

/-!
# Round 13, steps (p1)–(p2): the Jacobi Poincaré series of weight 10, index 1, at `(n, r) = (1, 0)`

**The seed.** `seed τ z = Σ_t e((1 + t²)τ + 2tz) = e(τ) ϑ(2z, 2τ)` (`seed_eq`): the Heisenberg
translates `e^{1,0}|[t, 0]` of `e^{1,0}(τ, z) = e(τ)` summed over `t ∈ ℤ`; `seed_elliptic`.

**The slash and the series.** `jslash g f` is `f|_{10,1} g`; `jslash_mul` (an action),
`jslash_elliptic`, `jslash_of_row` (only the bottom row matters for a `T`-periodic `f`).
`pjSeries τ z = Σ_{(c,d) coprime} (seed|γ_{(c,d)})(τ, z)`, twice the sum over `Γ_∞\SL₂(ℤ)`;
`jslash_pjSeries` (`P^J|γ = P^J` by re-indexing the pairs with Mathlib's `gammaSetEquiv`),
`pjSeries_elliptic`.

**(p1) Convergence.** `summable_tsum_exp_shift_le` (the `λ`-theta sum after completing the
square: `Σ_t e^{−b(t + s)²} ≤ e^{b/4}(1 + 4/b)`), `norm_seed_le`, `im_index_add`
(`Im(cz²/j) + Im(z/j)²/Im(γτ) = y²/v`), `norm_jslash_seed_le_coarse`
(`|seed|γ| ≤ e^{2πy²/v}(|j|^{−10} + (2/πv)|j|^{−8})`), and **`exists_majorant`**: on every compact
`K ⊆ ℍ × ℂ` a summable majorant over the pairs, from Mathlib's Eisenstein lower bound
`r(τ)·‖(c, d)‖ ≤ |cτ + d|` (`EisensteinSeries.r`, `summable_one_div_norm_rpow`, exponents
`8, 10 > 2`); **`tendstoLocallyUniformlyOn_pjSeries`**.

**(p2) Holomorphy and the fields.** `differentiableAt_pjSeries` (separate holomorphy from the
locally uniform limit, then TauCeti's Osgood lemma on `ℂ²`), `pjFun_holo`, `pjFun_modular`
(`jLaw_pjSeries` for every `γ`), `pjFun_elliptic`, in the exact shape of `Siegel.JacobiForm`.

**Decay for the cusp condition.** `betaDecay`, `tendsto_betaDecay`, **`norm_pjSeries_le_decay`**:
`|P^J(τ, z)| ≤ e^{2πy²/v} β(v) S₈` for `|Re τ| ≤ 1`, `v ≥ 1`, with `β(v) → 0`.

No named inputs. No novelty is claimed.

**Links reached.** Mathlib's Eisenstein majorants (`EisensteinSeries.r`) bound a Jacobi
Poincaré series once the Heisenberg sum is a Gaussian theta sum; the absence check for Poincaré
series is in `PoincareFour` (8 Dec 2026).

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §§1–2 (Poincaré series, Thm. 2.3)
`[memory]`; Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §II.2 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel (jden jmob JLaw jden_ne_zero im_jmob im_jmob_pos jden_mul jmob_mul
  index_cocycle det_SL2 det_SL2_complex)

/-! ## The seed `φ₀(τ, z) = Σ_λ e((1 + λ²)τ + 2λz)` -/

section Seed

/-- `e((1 + t²)τ + 2tz)`. -/
noncomputable def seedTerm (τ z : ℂ) (t : ℤ) : ℂ :=
  cexp (2 * π * I * ((1 + (t : ℂ) ^ 2) * τ + 2 * t * z))

/-- **The seed** `φ₀(τ, z) = Σ_t e((1 + t²)τ + 2tz)`, the sum of the Heisenberg translates
`e^{1,0}|[t, 0]` of `e^{1,0}(τ, z) = e(τ)`. -/
noncomputable def seed (τ z : ℂ) : ℂ := ∑' t : ℤ, seedTerm τ z t

theorem seedTerm_eq (τ z : ℂ) (t : ℤ) :
    seedTerm τ z t = cexp (2 * π * I * τ) * jacobiTheta₂_term t (2 * z) (2 * τ) := by
  rw [seedTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- `φ₀(τ, z) = e(τ) θ(2z, 2τ)`, with Mathlib's `jacobiTheta₂`. -/
theorem seed_eq (τ z : ℂ) :
    seed τ z = cexp (2 * π * I * τ) * jacobiTheta₂ (2 * z) (2 * τ) := by
  rw [seed, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr (seedTerm_eq τ z)

theorem summable_seedTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : Summable (seedTerm τ z) := by
  have h2 : 0 < (2 * τ).im := by simp [hτ]
  have hs := ((summable_jacobiTheta₂_term_iff (2 * z) (2 * τ)).mpr h2).mul_left
    (cexp (2 * π * I * τ))
  exact hs.congr fun t ↦ (seedTerm_eq τ z t).symm

theorem differentiableAt_seed {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ seed q.1 q.2) p := by
  have h2 : 0 < (2 * p.1).im := by simp [hp]
  have hθ := (hasFDerivAt_jacobiTheta₂ (2 * p.2) h2).differentiableAt
  have hlin : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (2 * q.2, 2 * q.1)) p :=
    ((differentiableAt_snd.const_mul 2).prodMk (differentiableAt_fst.const_mul 2))
  have hc : DifferentiableAt ℂ ((fun x : ℂ × ℂ ↦ jacobiTheta₂ x.1 x.2) ∘
      (fun q : ℂ × ℂ ↦ (2 * q.2, 2 * q.1))) p :=
    hθ.comp p hlin
  have he : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ cexp (2 * π * I * q.1)) p :=
    (differentiableAt_fst.const_mul (2 * π * I)).cexp
  have hf : (fun q : ℂ × ℂ ↦ seed q.1 q.2) =
      fun q ↦ cexp (2 * π * I * q.1) * ((fun x : ℂ × ℂ ↦ jacobiTheta₂ x.1 x.2) ∘
        (fun q : ℂ × ℂ ↦ (2 * q.2, 2 * q.1))) q :=
    funext fun q ↦ seed_eq q.1 q.2
  rw [hf]
  exact he.mul hc

theorem seed_add_int (τ z : ℂ) (n : ℤ) : seed (τ + n) z = seed τ z := by
  refine tsum_congr fun t ↦ ?_
  rw [seedTerm, seedTerm]
  have e : 2 * π * I * ((1 + (t : ℂ) ^ 2) * (τ + n) + 2 * t * z) =
      2 * π * I * ((1 + (t : ℂ) ^ 2) * τ + 2 * t * z) +
        (((1 + t ^ 2) * n : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem seed_neg (τ z : ℂ) : seed τ (-z) = seed τ z := by
  rw [seed, seed, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  simp only [Equiv.neg_apply, seedTerm, Int.cast_neg]
  congr 1
  ring

/-- **The elliptic law of the seed**: `φ₀(τ, z + lτ + n) = e(−(l²τ + 2lz)) φ₀(τ, z)`. -/
theorem seed_elliptic (l n : ℤ) (τ z : ℂ) :
    seed τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * seed τ z := by
  have h := (Equiv.addRight l).tsum_eq
    (fun t ↦ cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * seedTerm τ z t)
  rw [seed, seed, ← tsum_mul_left, ← h]
  refine tsum_congr fun t ↦ ?_
  simp only [Equiv.coe_addRight, seedTerm, ← Complex.exp_add]
  have e : 2 * π * I * ((1 + (t : ℂ) ^ 2) * τ + 2 * t * (z + l * τ + n)) =
      -(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)) +
        2 * π * I * ((1 + ((t + l : ℤ) : ℂ) ^ 2) * τ + 2 * ((t + l : ℤ) : ℂ) * z) +
        ((2 * t * n : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Seed

/-! ## Gaussian sums over `ℤ` -/

section Gauss

theorem hasSum_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    HasSum (fun t : ℤ ↦ Real.exp (-(b * |(t : ℝ)|)))
      ((1 - Real.exp (-b))⁻¹ + Real.exp (-b) * (1 - Real.exp (-b))⁻¹) := by
  have hr0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hasSum_geometric_of_lt_one hr0 hr1 using 1
    funext n
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring
  · convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-b)) using 1
    funext n
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [abs_of_nonpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
    ring

theorem abs_le_sq_int (t : ℤ) : |(t : ℝ)| ≤ (t : ℝ) ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h1 : (1 : ℝ) ≤ |(t : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs ht
    nlinarith [sq_abs (t : ℝ)]

/-- `Σ_{t ∈ ℤ} e^{−bt²} ≤ 1 + 2/b`. -/
theorem summable_tsum_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) :
    Summable (fun t : ℤ ↦ Real.exp (-(b * (t : ℝ) ^ 2))) ∧
      ∑' t : ℤ, Real.exp (-(b * (t : ℝ) ^ 2)) ≤ 1 + 2 / b := by
  have hA := hasSum_exp_neg_mul_abs hb
  have hle : ∀ t : ℤ, Real.exp (-(b * (t : ℝ) ^ 2)) ≤ Real.exp (-(b * |(t : ℝ)|)) := fun t ↦
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (abs_le_sq_int t) hb.le))
  have hs : Summable (fun t : ℤ ↦ Real.exp (-(b * (t : ℝ) ^ 2))) :=
    hA.summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hA.summable).trans ?_⟩
  rw [hA.tsum_eq]
  set r := Real.exp (-b)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have key : r * (1 + b) ≤ 1 := by
    have := Real.add_one_le_exp b
    calc r * (1 + b) ≤ r * Real.exp b := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have e : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by field_simp
  rw [e, div_le_iff₀ h1r]
  have e2 : (1 + 2 / b) * (1 - r) - (1 + r) = 2 * (1 - r * (1 + b)) / b := by
    field_simp
    ring
  have : 0 ≤ 2 * (1 - r * (1 + b)) / b := div_nonneg (by linarith) hb.le
  linarith

/-- **The shifted Gaussian sum**: `Σ_{t ∈ ℤ} e^{−b(t + s)²} ≤ e^{b/4}(1 + 4/b)` for every
real `s`. -/
theorem summable_tsum_exp_shift_le {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Summable (fun t : ℤ ↦ Real.exp (-(b * ((t : ℝ) + s) ^ 2))) ∧
      ∑' t : ℤ, Real.exp (-(b * ((t : ℝ) + s) ^ 2)) ≤ Real.exp (b / 4) * (1 + 4 / b) := by
  set m : ℤ := round (-s)
  set t₀ : ℝ := s + m
  have ht₀ : |t₀| ≤ 1 / 2 := by
    have h := abs_sub_round (-s)
    rw [show -s - (round (-s) : ℝ) = -t₀ by simp [t₀, m]; ring, abs_neg] at h
    exact h
  have ht₀2 : t₀ ^ 2 ≤ 1 / 4 := by
    have := sq_abs t₀
    nlinarith [abs_nonneg t₀]
  obtain ⟨hs2, hle2⟩ := summable_tsum_exp_neg_mul_sq_le (by linarith : 0 < b / 2)
  set g : ℤ → ℝ := fun t ↦ Real.exp (-(b * ((t : ℝ) + s) ^ 2))
  have hg : ∀ t : ℤ, g (Equiv.addRight m t) ≤
      Real.exp (b / 4) * Real.exp (-(b / 2 * (t : ℝ) ^ 2)) := by
    intro t
    simp only [g, Equiv.coe_addRight, Int.cast_add]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : (t : ℝ) + m + s = t + t₀ := by simp [t₀]; ring
    rw [e]
    nlinarith [sq_nonneg ((t : ℝ) + 2 * t₀)]
  have hsg : Summable (g ∘ Equiv.addRight m) :=
    (hs2.mul_left _).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hg
  have hsum : Summable g := (Equiv.addRight m).summable_iff.mp hsg
  refine ⟨hsum, ?_⟩
  rw [← (Equiv.addRight m).tsum_eq]
  calc ∑' t : ℤ, g (Equiv.addRight m t)
      ≤ ∑' t : ℤ, Real.exp (b / 4) * Real.exp (-(b / 2 * (t : ℝ) ^ 2)) :=
        hsg.tsum_le_tsum hg (hs2.mul_left _)
    _ = Real.exp (b / 4) * ∑' t : ℤ, Real.exp (-(b / 2 * (t : ℝ) ^ 2)) := tsum_mul_left
    _ ≤ Real.exp (b / 4) * (1 + 2 / (b / 2)) := by gcongr
    _ = Real.exp (b / 4) * (1 + 4 / b) := by congr 1; field_simp; ring

end Gauss

/-! ## The bound on the seed -/

section SeedBound

theorem norm_seedTerm (τ z : ℂ) (t : ℤ) :
    ‖seedTerm τ z t‖ = Real.exp (-(2 * π * ((1 + (t : ℝ) ^ 2) * τ.im + 2 * t * z.im))) := by
  rw [seedTerm, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im, pow_two]
  ring

theorem norm_seedTerm_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (t : ℤ) :
    ‖seedTerm τ z t‖ = Real.exp (-(2 * π * τ.im)) * Real.exp (2 * π * z.im ^ 2 / τ.im) *
      Real.exp (-(2 * π * τ.im * ((t : ℝ) + z.im / τ.im) ^ 2)) := by
  rw [norm_seedTerm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **The seed bound**: `|φ₀(τ, z)| ≤ e^{−2πv} e^{2πy²/v} e^{πv/2} (1 + 2/(πv))`. -/
theorem norm_seed_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖seed τ z‖ ≤ Real.exp (-(2 * π * τ.im)) * Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (Real.exp (π * τ.im / 2) * (1 + 2 / (π * τ.im))) := by
  have hb : 0 < 2 * π * τ.im := by positivity
  obtain ⟨hs, hle⟩ := summable_tsum_exp_shift_le hb (z.im / τ.im)
  set C := Real.exp (-(2 * π * τ.im)) * Real.exp (2 * π * z.im ^ 2 / τ.im)
  have hn : (fun t ↦ ‖seedTerm τ z t‖) =
      fun t : ℤ ↦ C * Real.exp (-(2 * π * τ.im * ((t : ℝ) + z.im / τ.im) ^ 2)) :=
    funext fun t ↦ norm_seedTerm_eq hτ z t
  have hsn : Summable (fun t ↦ ‖seedTerm τ z t‖) := by rw [hn]; exact hs.mul_left C
  calc ‖seed τ z‖ ≤ ∑' t, ‖seedTerm τ z t‖ := norm_tsum_le_tsum_norm hsn
    _ = C * ∑' t : ℤ, Real.exp (-(2 * π * τ.im * ((t : ℝ) + z.im / τ.im) ^ 2)) := by
        rw [hn, tsum_mul_left]
    _ ≤ C * (Real.exp (2 * π * τ.im / 4) * (1 + 4 / (2 * π * τ.im))) := by gcongr
    _ = C * (Real.exp (π * τ.im / 2) * (1 + 2 / (π * τ.im))) := by
        congr 3
        · ring
        · field_simp; ring

end SeedBound

/-! ## The slash `|_{10,1}` -/

section Slash

/-- The slash `(f|_{10,1} g)(τ, z) = j^{−10} e(−c z²/j) f(gτ, z/j)`, `j = cτ + d`. -/
noncomputable def jslash (g : SL(2, ℤ)) (f : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  jden g τ ^ (-10 : ℤ) * cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
    f (jmob g τ) (z / jden g τ)

/-- **The slash is an action**: `(f|g)|h = f|(gh)`. -/
theorem jslash_mul (g h : SL(2, ℤ)) (f : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslash h (jslash g f) τ z = jslash (g * h) f τ z := by
  have ez : z / jden (g * h) τ = z / jden h τ / jden g (jmob h τ) := by
    rw [jden_mul g h hτ, div_div, mul_comm]
  simp only [jslash]
  rw [index_cocycle g h hτ z, ez, jden_mul g h hτ, jmob_mul g h hτ, mul_zpow, mul_add, neg_add,
    Complex.exp_add]
  ring

theorem jslash_congr (g : SL(2, ℤ)) {f f' : ℂ → ℂ → ℂ}
    (hff : ∀ τ : ℂ, 0 < τ.im → ∀ z, f τ z = f' τ z) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslash g f τ z = jslash g f' τ z := by
  simp only [jslash, hff _ (im_jmob_pos g hτ)]

/-- A matrix with bottom row `(0, 1)` acts as a translation. -/
theorem jslash_of_row {g : SL(2, ℤ)} (h0 : g 1 0 = 0) (h1 : g 1 1 = 1) {f : ℂ → ℂ → ℂ}
    (hf : ∀ τ z : ℂ, ∀ n : ℤ, f (τ + n) z = f τ z) (τ z : ℂ) : jslash g f τ z = f τ z := by
  have hdet := det_SL2 g
  rw [h0, h1] at hdet
  have ha : g 0 0 = 1 := by linarith
  have hj : jden g τ = 1 := by simp [jden, h0, h1]
  have hm : jmob g τ = τ + (g 0 1 : ℤ) := by simp [jmob, hj, ha]
  rw [jslash, hj, hm, hf, h0]
  simp

/-- **`f|g` depends only on the bottom row of `g`** when `f` is `1`-periodic in `τ`. -/
theorem jslash_eq_of_row {g g' : SL(2, ℤ)}
    (hrow : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 = (g' : Matrix (Fin 2) (Fin 2) ℤ) 1)
    {f : ℂ → ℂ → ℂ} (hf : ∀ τ z : ℂ, ∀ n : ℤ, f (τ + n) z = f τ z) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : jslash g f τ z = jslash g' f τ z := by
  have h10 : g 1 0 = g' 1 0 := congrFun hrow 0
  have h11 : g 1 1 = g' 1 1 := congrFun hrow 1
  have hu : g = (g * g'⁻¹) * g' := by group
  have hdet := det_SL2 g'
  have hu0 : (g * g'⁻¹) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h10, h11]
    ring
  have hu1 : (g * g'⁻¹) 1 1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h10, h11]
    linarith
  rw [hu, ← jslash_mul _ _ _ hτ]
  exact jslash_congr g' (fun τ _ z ↦ jslash_of_row hu0 hu1 hf τ z) hτ z

/-- **The elliptic law survives the slash.** -/
theorem jslash_elliptic (g : SL(2, ℤ)) {f : ℂ → ℂ → ℂ}
    (hf : ∀ (l n : ℤ) (τ z : ℂ),
      f τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * f τ z)
    (l n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslash g f τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * jslash g f τ z := by
  have hj := jden_ne_zero g hτ
  have hdet := det_SL2_complex g
  have hjm : jmob g τ * jden g τ = (g 0 0 : ℂ) * τ + g 0 1 := by rw [jmob, div_mul_cancel₀ _ hj]
  set l' : ℤ := l * g 1 1 - n * g 1 0
  set n' : ℤ := n * g 0 0 - l * g 0 1
  set j := jden g τ
  set w := jmob g τ
  have hjv : j = (g 1 0 : ℂ) * τ + g 1 1 := rfl
  have ez : (z + l * τ + n) / j = z / j + l' * w + n' := by
    rw [div_eq_iff hj, add_mul, add_mul, div_mul_cancel₀ _ hj, mul_assoc, hjm, hjv]
    simp only [l', n']
    push_cast
    linear_combination (-(l * τ + n)) * hdet
  have core : (g 1 0 : ℂ) * (z + l * τ + n) ^ 2 + (l' : ℂ) ^ 2 * (w * j) + 2 * l' * z =
      ((l : ℂ) ^ 2 * τ + 2 * l * z) * j + (g 1 0 : ℂ) * z ^ 2 +
        ((l * n - l' * n' : ℤ) : ℂ) * j := by
    rw [hjm, hjv]
    simp only [l', n']
    push_cast
    linear_combination ((l * g 1 1 - n * g 1 0) * (l * τ + n)) * hdet
  have ident : (g 1 0 : ℂ) * (z + l * τ + n) ^ 2 / j + ((l' : ℂ) ^ 2 * w + 2 * l' * (z / j)) =
      ((l : ℂ) ^ 2 * τ + 2 * l * z) + (g 1 0 : ℂ) * z ^ 2 / j + ((l * n - l' * n' : ℤ) : ℂ) := by
    rw [← mul_left_inj' hj]
    have e1 : ((g 1 0 : ℂ) * (z + l * τ + n) ^ 2 / j + ((l' : ℂ) ^ 2 * w + 2 * l' * (z / j))) * j =
        (g 1 0 : ℂ) * (z + l * τ + n) ^ 2 + (l' : ℂ) ^ 2 * (w * j) + 2 * l' * z := by
      field_simp
      ring
    have e2 : (((l : ℂ) ^ 2 * τ + 2 * l * z) + (g 1 0 : ℂ) * z ^ 2 / j +
        ((l * n - l' * n' : ℤ) : ℂ)) * j =
        ((l : ℂ) ^ 2 * τ + 2 * l * z) * j + (g 1 0 : ℂ) * z ^ 2 +
          ((l * n - l' * n' : ℤ) : ℂ) * j := by
      field_simp
    rw [e1, e2, core]
  have hexp : -(2 * π * I * ((g 1 0 : ℂ) * (z + l * τ + n) ^ 2 / j)) +
      -(2 * π * I * ((l' : ℂ) ^ 2 * w + 2 * l' * (z / j))) =
      -(2 * π * I * (l ^ 2 * τ + 2 * l * z)) + -(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / j)) +
        ((-(l * n - l' * n') : ℤ) : ℂ) * (2 * π * I) := by
    push_cast at ident ⊢
    linear_combination (-(2 * π * I)) * ident
  simp only [jslash]
  rw [ez, hf l' n', ← mul_assoc, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add,
    hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  ring

end Slash

/-! ## The Poincaré series as a sum over coprime pairs -/

section Series

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

/-- Right multiplication `v ↦ v γ` on coprime pairs. -/
def pairsEquiv (h : SL(2, ℤ)) : Pairs ≃ Pairs :=
  (EisensteinSeries.gammaSetEquiv (N := 1) (r := 1) 0 h).trans
    (EisensteinSeries.gammaSet_one_equiv 1 _ 0)

theorem pairsEquiv_apply (h : SL(2, ℤ)) (v : Pairs) :
    ((pairsEquiv h v : Pairs) : Fin 2 → ℤ) =
      Matrix.vecMul (v : Fin 2 → ℤ) (h : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

theorem row_pairLift_mul (v : Pairs) (h : SL(2, ℤ)) :
    ((pairLift v * h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 =
      ((pairLift (pairsEquiv h v) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
  rw [pairLift_row, pairsEquiv_apply]
  funext k
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    ← pairLift_row v]

/-- The term `φ₀|_{10,1} γ_v` at the coprime pair `v`, `γ_v = pairLift v`. -/
noncomputable def pjTerm (v : Pairs) (τ z : ℂ) : ℂ := jslash (pairLift v) seed τ z

/-- **The Jacobi Poincaré series** `P^J(τ, z) = Σ_{(c, d) = 1} (φ₀|_{10,1} γ_{(c,d)})(τ, z)`,
twice the sum over `Γ_∞\SL₂(ℤ)` (the weight is even and `φ₀` is even in `z`). -/
noncomputable def pjSeries (τ z : ℂ) : ℂ := ∑' v : Pairs, pjTerm v τ z

theorem jslash_tsum (h : SL(2, ℤ)) (F : Pairs → ℂ → ℂ → ℂ) (τ z : ℂ) :
    jslash h (fun τ z ↦ ∑' v, F v τ z) τ z = ∑' v, jslash h (F v) τ z := by
  simp only [jslash]
  rw [← tsum_mul_left]

/-- **The modular law of `P^J`**: `P^J|_{10,1} γ = P^J` for every `γ ∈ SL₂(ℤ)`. -/
theorem jslash_pjSeries (h : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslash h pjSeries τ z = pjSeries τ z := by
  have e1 : jslash h pjSeries τ z = ∑' v, jslash h (pjTerm v) τ z :=
    jslash_tsum h pjTerm τ z
  have e2 := (pairsEquiv h).tsum_eq (fun v ↦ pjTerm v τ z)
  rw [e1, pjSeries, ← e2]
  refine tsum_congr fun v ↦ ?_
  change jslash h (jslash (pairLift v) seed) τ z = jslash (pairLift (pairsEquiv h v)) seed τ z
  rw [jslash_mul _ _ _ hτ]
  exact jslash_eq_of_row (row_pairLift_mul v h) seed_add_int hτ z

/-- **The elliptic law of `P^J`**, term by term. -/
theorem pjSeries_elliptic (l n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjSeries τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * pjSeries τ z := by
  rw [pjSeries, pjSeries, ← tsum_mul_left]
  exact tsum_congr fun v ↦ jslash_elliptic _ seed_elliptic l n hτ z

theorem jden_pairLift (v : Pairs) (τ : ℂ) :
    jden (pairLift v) τ = ((v : Fin 2 → ℤ) 0 : ℂ) * τ + ((v : Fin 2 → ℤ) 1 : ℂ) := by
  have h := pairLift_row v
  rw [jden, ← h]

end Series

/-! ## The bound on a term -/

section TermBound

/-- `Im(c z²/j) + Im(z/j)²/Im(gτ) = Im(z)²/Im(τ)`: the factor `e^{2π m y²/v}` is invariant. -/
theorem im_index_add (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im + (z / jden g τ).im ^ 2 / (jmob g τ).im =
      z.im ^ 2 / τ.im := by
  have hj := jden_ne_zero g hτ
  have hN : 0 < Complex.normSq (jden g τ) := Complex.normSq_pos.mpr hj
  rw [im_jmob]
  have hre : (jden g τ).re = (g 1 0 : ℝ) * τ.re + g 1 1 := by simp [jden]
  have him : (jden g τ).im = (g 1 0 : ℝ) * τ.im := by simp [jden]
  have hNs : Complex.normSq (jden g τ) = (jden g τ).re ^ 2 + (jden g τ).im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  rw [Complex.div_im, Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, pow_two,
    zero_mul, sub_zero, add_zero]
  have hv := hτ.ne'
  field_simp
  rw [hNs, hre, him]
  ring

/-- **The term bound**: `|φ₀|γ (τ, z)| ≤ e^{2πy²/v} |j|^{−10} e^{−3πv'/2} (1 + 2/(πv'))`,
`v' = Im γτ = v/|j|²`. -/
theorem norm_jslash_seed_le (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖jslash g seed τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * ‖jden g τ‖ ^ (-10 : ℤ) *
      (Real.exp (-(3 * π / 2 * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im))) := by
  have hw := im_jmob_pos g hτ
  have hs := norm_seed_le hw (z / jden g τ)
  have hexp : ‖cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)))‖ =
      Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hid := im_index_add g hτ z
  rw [jslash, norm_mul, norm_mul, norm_zpow, hexp]
  calc ‖jden g τ‖ ^ (-10 : ℤ) * Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
        ‖seed (jmob g τ) (z / jden g τ)‖
      ≤ ‖jden g τ‖ ^ (-10 : ℤ) * Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
        (Real.exp (-(2 * π * (jmob g τ).im)) *
          Real.exp (2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im) *
          (Real.exp (π * (jmob g τ).im / 2) * (1 + 2 / (π * (jmob g τ).im)))) := by gcongr
    _ = ‖jden g τ‖ ^ (-10 : ℤ) * (Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
          Real.exp (2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im)) *
        ((Real.exp (-(2 * π * (jmob g τ).im)) * Real.exp (π * (jmob g τ).im / 2)) *
          (1 + 2 / (π * (jmob g τ).im))) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        have e1 : 2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im +
            2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im = 2 * π * z.im ^ 2 / τ.im := by
          linear_combination (2 * π) * hid
        have e2 : -(2 * π * (jmob g τ).im) + π * (jmob g τ).im / 2 =
            -(3 * π / 2 * (jmob g τ).im) := by ring
        rw [e1, e2]
        ring

/-- The coarse form: `|φ₀|γ (τ, z)| ≤ e^{2πy²/v} (|j|^{−10} + (2/(πv)) |j|^{−8})`. -/
theorem norm_jslash_seed_le_coarse (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖jslash g seed τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (‖jden g τ‖ ^ (-10 : ℤ) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (-8 : ℤ)) := by
  have hw := im_jmob_pos g hτ
  have hj := jden_ne_zero g hτ
  have hjn : 0 < ‖jden g τ‖ := norm_pos_iff.mpr hj
  refine (norm_jslash_seed_le g hτ z).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : Real.exp (-(3 * π / 2 * (jmob g τ).im)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hv' : (jmob g τ).im = τ.im / ‖jden g τ‖ ^ 2 := by
    rw [im_jmob, Complex.normSq_eq_norm_sq]
  have e : ‖jden g τ‖ ^ (-10 : ℤ) * (1 + 2 / (π * (jmob g τ).im)) =
      ‖jden g τ‖ ^ (-10 : ℤ) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (-8 : ℤ) := by
    rw [hv', mul_add, mul_one]
    congr 1
    have : ‖jden g τ‖ ^ (-8 : ℤ) = ‖jden g τ‖ ^ (-10 : ℤ) * ‖jden g τ‖ ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hjn.ne']
      norm_num
    rw [this]
    field_simp
  calc ‖jden g τ‖ ^ (-10 : ℤ) *
        (Real.exp (-(3 * π / 2 * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im)))
      ≤ ‖jden g τ‖ ^ (-10 : ℤ) * (1 * (1 + 2 / (π * (jmob g τ).im))) := by gcongr
    _ = _ := by rw [one_mul, e]

end TermBound

/-! ## Step (p1): absolute and locally uniform convergence -/

section Convergence

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

/-- The domain `{(τ, z) : Im τ > 0}` of Jacobi forms. -/
def jDom : Set (ℂ × ℂ) := {p | 0 < p.1.im}

theorem isOpen_jDom : IsOpen jDom :=
  isOpen_lt continuous_const (continuous_im.comp continuous_fst)

/-- **The majorant on compacta (p1).** On a compact `K ⊆ ℍ × ℂ`, with `|Re τ| ≤ A`, `Im τ ≥ B`,
`|Im z| ≤ Y`, the term at `v = (c, d)` is at most
`e^{2πY²/B} (r^{−10} ‖v‖^{−10} + (2/(πB)) r^{−8} ‖v‖^{−8})` (Mathlib's `r`, the Eisenstein
majorant), which is summable over `ℤ²` (`summable_one_div_norm_rpow`). -/
theorem exists_majorant {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKU : K ⊆ jDom) :
    ∃ u : Pairs → ℝ, Summable u ∧ ∀ v : Pairs, ∀ p ∈ K, ‖pjTerm v p.1 p.2‖ ≤ u v := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ h ↦ h.elim⟩
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_im.comp continuous_fst).continuousOn
  set B := p₀.1.im
  have hB : 0 < B := hKU hp₀
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ ↦ p.1.re) (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ ↦ p.2.im) (continuous_im.comp continuous_snd).continuousOn
  set r := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  set E := Real.exp (2 * π * Y ^ 2 / B)
  have h10 := (EisensteinSeries.summable_one_div_norm_rpow
    (by norm_num : (2 : ℝ) < 10)).subtype (· ∈ EisensteinSeries.gammaSet 1 1 0)
  have h8 := (EisensteinSeries.summable_one_div_norm_rpow
    (by norm_num : (2 : ℝ) < 8)).subtype (· ∈ EisensteinSeries.gammaSet 1 1 0)
  refine ⟨fun v ↦ E * (r ^ (-(10 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(10 : ℝ)) +
    2 / (π * B) * (r ^ (-(8 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ)))), ?_, ?_⟩
  · exact ((h10.mul_left _).add ((h8.mul_left _).mul_left _)).mul_left E
  intro v p hp
  have hτ : 0 < p.1.im := hKU hp
  have hBτ : B ≤ p.1.im := isMinOn_iff.mp hmin p hp
  refine (norm_jslash_seed_le_coarse _ hτ p.2).trans ?_
  have hexp : Real.exp (2 * π * p.2.im ^ 2 / p.1.im) ≤ E := by
    apply Real.exp_le_exp.mpr
    have hy : p.2.im ^ 2 ≤ Y ^ 2 := by
      have := hY p hp
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg p.2.im, sq_abs p.2.im]
    have h1 : 2 * π * p.2.im ^ 2 / p.1.im ≤ 2 * π * Y ^ 2 / p.1.im := by gcongr
    have h2 : 2 * π * Y ^ 2 / p.1.im ≤ 2 * π * Y ^ 2 / B := by gcongr
    linarith
  set zH : UpperHalfPlane := ⟨p.1, hτ⟩
  have hz : zH ∈ UpperHalfPlane.verticalStrip A B := by
    refine ⟨?_, hBτ⟩
    have := hA p hp
    rwa [Real.norm_eq_abs] at this
  have b10 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 10) (by norm_num)
    (v : Fin 2 → ℤ) hB hz
  have b8 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 8) (by norm_num)
    (v : Fin 2 → ℤ) hB hz
  have hj : (((v : Fin 2 → ℤ) 0 : ℂ) * (zH : ℂ) + ((v : Fin 2 → ℤ) 1 : ℂ)) =
      jden (pairLift v) p.1 := by rw [jden_pairLift]
  rw [hj] at b10 b8
  have z10 : ‖jden (pairLift v) p.1‖ ^ (-10 : ℤ) = ‖jden (pairLift v) p.1‖ ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_intCast]; norm_num
  have z8 : ‖jden (pairLift v) p.1‖ ^ (-8 : ℤ) = ‖jden (pairLift v) p.1‖ ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_intCast]; norm_num
  have hBi : 2 / (π * p.1.im) ≤ 2 / (π * B) := by gcongr
  rw [z10, z8]
  change _ ≤ E * (r ^ (-(10 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(10 : ℝ)) +
    2 / (π * B) * (r ^ (-(8 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))))
  gcongr

theorem summable_pjTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun v : Pairs ↦ pjTerm v τ z := by
  obtain ⟨u, hu, hb⟩ := exists_majorant (isCompact_singleton (x := (τ, z)))
    (by simpa [jDom] using hτ)
  exact Summable.of_norm_bounded hu fun v ↦ hb v (τ, z) rfl

/-- **(p1)** The partial sums of `P^J` converge locally uniformly on `ℍ × ℂ`. -/
theorem tendstoLocallyUniformlyOn_pjSeries :
    TendstoLocallyUniformlyOn (fun t : Finset Pairs ↦ fun p : ℂ × ℂ ↦ ∑ v ∈ t, pjTerm v p.1 p.2)
      (fun p ↦ pjSeries p.1 p.2) atTop jDom := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_jDom]
  intro K hKU hK
  obtain ⟨u, hu, hb⟩ := exists_majorant hK hKU
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ hb v p hp

end Convergence

/-! ## Step (p2): holomorphy -/

section Holomorphy

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

theorem differentiableAt_jslash_seed (g : SL(2, ℤ)) {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jslash g seed q.1 q.2) p := by
  have hj : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1) p :=
    (differentiableAt_fst.const_mul _).add_const _
  have hj0 : jden g p.1 ≠ 0 := jden_ne_zero g hp
  have hjz : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1 ^ (-10 : ℤ)) p :=
    hj.zpow (Or.inl hj0)
  have hnum : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (g 0 0 : ℂ) * q.1 + g 0 1) p :=
    (differentiableAt_fst.const_mul _).add_const _
  have hjinv : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (jden g q.1)⁻¹) p := hj.fun_inv hj0
  have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jmob g q.1) p := by
    have e : (fun q : ℂ × ℂ ↦ jmob g q.1) =
        fun q ↦ ((g 0 0 : ℂ) * q.1 + g 0 1) * (jden g q.1)⁻¹ :=
      funext fun q ↦ div_eq_mul_inv _ _
    rw [e]
    exact hnum.mul hjinv
  have hzj : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ q.2 / jden g q.1) p := by
    have e : (fun q : ℂ × ℂ ↦ q.2 / jden g q.1) = fun q ↦ q.2 * (jden g q.1)⁻¹ :=
      funext fun q ↦ div_eq_mul_inv _ _
    rw [e]
    exact differentiableAt_snd.mul hjinv
  have he : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 / jden g q.1)))) p := by
    have e : (fun q : ℂ × ℂ ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 / jden g q.1)))) =
        fun q ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 * (jden g q.1)⁻¹))) :=
      funext fun q ↦ by rw [div_eq_mul_inv]
    rw [e]
    exact ((((differentiableAt_snd.pow 2).const_mul _).mul hjinv).const_mul _).neg.cexp
  have hs : DifferentiableAt ℂ ((fun x : ℂ × ℂ ↦ seed x.1 x.2) ∘
      (fun q : ℂ × ℂ ↦ (jmob g q.1, q.2 / jden g q.1))) p :=
    (differentiableAt_seed (p := (jmob g p.1, p.2 / jden g p.1)) (im_jmob_pos g hp)).comp p
      (hm.prodMk hzj)
  exact (hjz.mul he).mul hs

theorem continuousOn_pjSeries : ContinuousOn (fun p : ℂ × ℂ ↦ pjSeries p.1 p.2) jDom := by
  refine tendstoLocallyUniformlyOn_pjSeries.continuousOn (Frequently.of_forall fun t ↦ ?_)
  refine continuousOn_finsetSum _ fun v _ ↦ fun p hp ↦ ?_
  exact (differentiableAt_jslash_seed (pairLift v) hp).continuousAt.continuousWithinAt

theorem differentiableAt_pjTerm_fst (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun τ' ↦ pjTerm v τ' z) τ := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (x, z)) τ :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have h := differentiableAt_jslash_seed (pairLift v) (p := (τ, z)) hτ
  exact h.comp τ hpair

theorem differentiableAt_pjTerm_snd (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun z' ↦ pjTerm v τ z') z := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (τ, x)) z :=
    (differentiableAt_const τ).prodMk differentiableAt_id
  have h := differentiableAt_jslash_seed (pairLift v) (p := (τ, z)) hτ
  exact h.comp z hpair

/-- `P^J` is holomorphic in `τ`. -/
theorem differentiableAt_pjSeries_fst {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun τ' ↦ pjSeries τ' z) τ := by
  set U : Set ℂ := {τ' | 0 < τ'.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hmaps : MapsTo (fun τ' : ℂ ↦ (τ', z)) U jDom := fun _ h ↦ h
  have hT := tendstoLocallyUniformlyOn_pjSeries.comp (fun τ' : ℂ ↦ (τ', z)) hmaps
    (continuous_id.prodMk continuous_const).continuousOn
  have hd : DifferentiableOn ℂ ((fun p : ℂ × ℂ ↦ pjSeries p.1 p.2) ∘ fun τ' : ℂ ↦ (τ', z)) U := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) hU
    intro τ' hτ'
    have : DifferentiableAt ℂ (fun τ'' : ℂ ↦ ∑ v ∈ t, pjTerm v τ'' z) τ' :=
      DifferentiableAt.fun_sum fun v _ ↦ differentiableAt_pjTerm_fst v hτ' z
    exact this.differentiableWithinAt
  exact hd.differentiableAt (hU.mem_nhds hτ)

/-- `P^J` is holomorphic in `z`. -/
theorem differentiableAt_pjSeries_snd {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun z' ↦ pjSeries τ z') z := by
  have hmaps : MapsTo (fun z' : ℂ ↦ (τ, z')) univ jDom := fun _ _ ↦ hτ
  have hT := tendstoLocallyUniformlyOn_pjSeries.comp (fun z' : ℂ ↦ (τ, z')) hmaps
    (continuous_const.prodMk continuous_id).continuousOn
  have hd : DifferentiableOn ℂ ((fun p : ℂ × ℂ ↦ pjSeries p.1 p.2) ∘ fun z' : ℂ ↦ (τ, z'))
      univ := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) isOpen_univ
    intro z' _
    have : DifferentiableAt ℂ (fun z'' : ℂ ↦ ∑ v ∈ t, pjTerm v τ z'') z' :=
      DifferentiableAt.fun_sum fun v _ ↦ differentiableAt_pjTerm_snd v hτ z'
    exact this.differentiableWithinAt
  exact hd.differentiableAt (isOpen_univ.mem_nhds (mem_univ z))

/-- **(p2) `P^J` is holomorphic on `ℍ × ℂ`**: continuous and separately holomorphic, so jointly
holomorphic by Osgood's lemma (TauCeti, `ContinuousOn.analyticOnNhd_of_differentiableAt_update`). -/
theorem differentiableAt_pjSeries {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ pjSeries q.1 q.2) p := by
  set F : (Fin 2 → ℂ) → ℂ := fun w ↦ pjSeries (w 0) (w 1) with hFdef
  set S : Set (Fin 2 → ℂ) := {w | 0 < (w 0).im} with hSdef
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_im.comp (continuous_apply 0))
  have hcont : Continuous fun w : Fin 2 → ℂ ↦ (w 0, w 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hc0 : ContinuousOn ((fun p : ℂ × ℂ ↦ pjSeries p.1 p.2) ∘ fun w : Fin 2 → ℂ ↦ (w 0, w 1))
      S := continuousOn_pjSeries.comp hcont.continuousOn fun w hw ↦ hw
  have hc : ContinuousOn F S := hc0
  have hd : ∀ y ∈ S, ∀ i, DifferentiableAt ℂ (fun x ↦ F (Function.update y i x)) (y i) := by
    intro y hy i
    have hy' : 0 < (y 0).im := hy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have e : (fun x ↦ F (Function.update y 0 x)) = fun x ↦ pjSeries x (y 1) := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [e]
      exact differentiableAt_pjSeries_fst hy' (y 1)
    · have e : (fun x ↦ F (Function.update y 1 x)) = fun x ↦ pjSeries (y 0) x := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [e]
      exact differentiableAt_pjSeries_snd hy' (y 1)
  have han := hc.analyticOnNhd_of_differentiableAt_update hS hd
  set L := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  have hLp : L p ∈ S := by
    show 0 < (L p 0).im
    simpa [L] using hp
  have hF : DifferentiableAt ℂ F (L p) := (han _ hLp).differentiableAt
  have hcomp : DifferentiableAt ℂ (F ∘ L) p := hF.comp p L.differentiableAt
  have e : F ∘ L = fun q : ℂ × ℂ ↦ pjSeries q.1 q.2 := by
    funext q
    simp [hFdef, L]
  rwa [e] at hcomp

end Holomorphy

/-! ## The fields `modular`, `elliptic`, `holo` -/

section Fields

/-- `P^J` on `ℍ × ℂ`, extended by `0` off it (the `JacobiForm` structure asks for the elliptic law
at every `τ`). -/
noncomputable def pjFun (τ z : ℂ) : ℂ := if 0 < τ.im then pjSeries τ z else 0

theorem pjFun_of_pos {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : pjFun τ z = pjSeries τ z := by
  simp [pjFun, hτ]

/-- The modular law of `P^J` at every `γ`, in the form of `Siegel.JLaw`. -/
theorem jLaw_pjSeries (g : SL(2, ℤ)) : JLaw 10 1 pjSeries g := by
  intro τ hτ z
  have h := jslash_pjSeries g hτ z
  have hj := jden_ne_zero g hτ
  rw [jslash] at h
  rw [← h]
  have e1 : jden g τ ^ (10 : ℤ) * jden g τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_add₀ hj]; norm_num
  have e2 : cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
      cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc pjSeries (jmob g τ) (z / jden g τ)
      = (jden g τ ^ (10 : ℤ) * jden g τ ^ (-10 : ℤ)) *
        (cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
          cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)))) *
        pjSeries (jmob g τ) (z / jden g τ) := by rw [e1, e2]; ring
    _ = _ := by ring

/-- **The field `modular`.** -/
theorem pjFun_modular (p q r s : ℤ) (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFun ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ (10 : ℤ) *
        cexp (2 * π * I * ((1 : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) * pjFun τ z := by
  let g : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩
  have hm : jmob g τ = (p * τ + q) / (r * τ + s) := by simp [jmob, jden, g]
  have hd : jden g τ = r * τ + s := by simp [jden, g]
  have hpos : 0 < ((p * τ + q) / (r * τ + s)).im := hm ▸ im_jmob_pos g hτ
  have hL := jLaw_pjSeries g τ hτ z
  rw [hm, hd] at hL
  rw [pjFun_of_pos hpos, pjFun_of_pos hτ, hL]
  simp [g]

/-- **The field `elliptic`.** -/
theorem pjFun_elliptic (l n : ℤ) (τ z : ℂ) :
    pjFun τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * τ + 2 * l * z))) * pjFun τ z := by
  by_cases hτ : 0 < τ.im
  · rw [pjFun_of_pos hτ, pjFun_of_pos hτ, pjSeries_elliptic l n hτ z]
    simp
  · simp [pjFun, hτ]

/-- **The field `holo`.** -/
theorem pjFun_holo (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ pjFun q.1 q.2) p := by
  refine (differentiableAt_pjSeries hp).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_jDom.mem_nhds hp] with q hq
  exact pjFun_of_pos hq q.2

/-- `P^J(τ + 1, z) = P^J(τ, z)`. -/
theorem pjSeries_add_one {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : pjSeries (τ + 1) z = pjSeries τ z := by
  have h := jLaw_pjSeries ModularGroup.T τ hτ z
  have e1 : jmob ModularGroup.T τ = τ + 1 := by simp [jmob, jden, ModularGroup.coe_T]
  have e2 : jden ModularGroup.T τ = 1 := by simp [jden, ModularGroup.coe_T]
  rw [e1, e2, div_one] at h
  rw [h]
  simp [ModularGroup.coe_T]

/-- `P^J(τ, z + 1) = P^J(τ, z)`. -/
theorem pjSeries_add_one_right {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjSeries τ (z + 1) = pjSeries τ z := by
  have h := pjSeries_elliptic 0 1 hτ z
  simpa using h

end Fields

/-! ## A bound with decay as `Im τ → ∞` (used for the cusp condition in step (p3)) -/

section Decay

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row isCoprime_pair)

/-- Mathlib's Eisenstein constant `r` on the strip `|Re τ| ≤ 1`, `Im τ ≥ 1`. -/
noncomputable def rOne : ℝ := EisensteinSeries.r ⟨⟨1, 1⟩, one_pos⟩

theorem rOne_pos : 0 < rOne := EisensteinSeries.r_pos _

/-- The decaying factor `β(t) = e^{−3πt/2}(1 + 2/(πt)) + (t^{−2} + 2/(πt)) r^{−8}`. -/
noncomputable def betaDecay (t : ℝ) : ℝ :=
  Real.exp (-(3 * π / 2 * t)) * (1 + 2 / (π * t)) + (t⁻¹ ^ 2 + 2 / (π * t)) * rOne ^ (-(8 : ℝ))

theorem tendsto_betaDecay : Tendsto betaDecay atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * π / 2 * t))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 3 * π / 2))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun t : ℝ ↦ 2 / (π * t)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 2
    simpa [Function.comp_def, div_eq_mul_inv] using this
  have h3 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).pow 2
    simpa using this
  have key : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * π / 2 * t)) * (1 + 2 / (π * t)) +
      (t⁻¹ ^ 2 + 2 / (π * t)) * rOne ^ (-(8 : ℝ))) atTop
      (𝓝 (0 * (1 + 0) + (0 + 0) * rOne ^ (-(8 : ℝ)))) :=
    (h1.mul (h2.const_add 1)).add ((h3.add h2).mul_const _)
  rw [show (0 : ℝ) * (1 + 0) + (0 + 0) * rOne ^ (-(8 : ℝ)) = 0 by ring] at key
  exact key

theorem betaDecay_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ betaDecay t := by
  unfold betaDecay
  have := rOne_pos
  positivity

/-- **The decay bound on a term**: for `|Re τ| ≤ 1`, `Im τ ≥ 1`,
`|φ₀|γ_v (τ, z)| ≤ e^{2πy²/v} β(v) ‖v‖^{−8}`. -/
theorem norm_pjTerm_le_decay (v : Pairs) {τ : ℂ} (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖pjTerm v τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecay τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := by
  have hτ : 0 < τ.im := by linarith
  have hπ := Real.pi_pos
  set x : Fin 2 → ℤ := (v : Fin 2 → ℤ)
  have hjv := jden_pairLift v τ
  by_cases hc : x 0 = 0
  · -- `c = 0`, `d = ±1`
    have hcop := isCoprime_pair v
    have hd : x 1 = 1 ∨ x 1 = -1 := by
      have : IsCoprime (0 : ℤ) (x 1) := by rw [← hc]; exact hcop
      exact Int.isUnit_iff.mp (isCoprime_zero_left.mp this)
    have hj1 : ‖jden (pairLift v) τ‖ = 1 := by
      rw [hjv]
      change ‖((x 0 : ℤ) : ℂ) * τ + ((x 1 : ℤ) : ℂ)‖ = 1
      rcases hd with h | h <;> simp [hc, h]
    have hx1 : ‖x‖ = 1 := by
      rw [EisensteinSeries.norm_eq_max_natAbs, hc]
      rcases hd with h | h <;> simp [h]
    have hw : (jmob (pairLift v) τ).im = τ.im := by
      rw [im_jmob, Complex.normSq_eq_norm_sq, hj1]
      simp
    refine (norm_jslash_seed_le _ hτ z).trans ?_
    rw [hj1, hw, hx1, Real.one_rpow, mul_one, one_zpow, mul_one]
    gcongr
    unfold betaDecay
    have := rOne_pos
    have : 0 ≤ (τ.im⁻¹ ^ 2 + 2 / (π * τ.im)) * rOne ^ (-(8 : ℝ)) := by positivity
    linarith
  · -- `c ≠ 0`: `|j| ≥ v`
    have hj : jden (pairLift v) τ ≠ 0 := jden_ne_zero _ hτ
    have hjn : 0 < ‖jden (pairLift v) τ‖ := norm_pos_iff.mpr hj
    have hjge : τ.im ≤ ‖jden (pairLift v) τ‖ := by
      have him : (jden (pairLift v) τ).im = (x 0 : ℝ) * τ.im := by
        rw [hjv]; simp [x]
      have hc1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      calc τ.im ≤ |(x 0 : ℝ)| * τ.im := le_mul_of_one_le_left hτ.le hc1
        _ = |(jden (pairLift v) τ).im| := by rw [him, abs_mul, abs_of_pos hτ]
        _ ≤ ‖jden (pairLift v) τ‖ := Complex.abs_im_le_norm _
    set zH : UpperHalfPlane := ⟨τ, hτ⟩
    have hz : zH ∈ UpperHalfPlane.verticalStrip 1 1 := ⟨hu, hv⟩
    have b8 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 8) (by norm_num) x
      one_pos hz
    have hj' : ((x 0 : ℂ) * (zH : ℂ) + (x 1 : ℂ)) = jden (pairLift v) τ := by rw [hjv]
    rw [hj'] at b8
    refine (norm_jslash_seed_le_coarse _ hτ z).trans ?_
    gcongr
    have z10 : ‖jden (pairLift v) τ‖ ^ (-10 : ℤ) =
        ‖jden (pairLift v) τ‖⁻¹ ^ 2 * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_intCast, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hjn.le,
        ← Real.rpow_add hjn]
      norm_num
    have z8 : ‖jden (pairLift v) τ‖ ^ (-8 : ℤ) = ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_intCast]; norm_num
    have hinv : ‖jden (pairLift v) τ‖⁻¹ ^ 2 ≤ τ.im⁻¹ ^ 2 := by
      gcongr
    rw [z10, z8]
    have hP : 0 ≤ ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by positivity
    calc ‖jden (pairLift v) τ‖⁻¹ ^ 2 * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) +
          2 / (π * τ.im) * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ))
        = (‖jden (pairLift v) τ‖⁻¹ ^ 2 + 2 / (π * τ.im)) *
          ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by ring
      _ ≤ (τ.im⁻¹ ^ 2 + 2 / (π * τ.im)) * (rOne ^ (-(8 : ℝ)) * ‖x‖ ^ (-(8 : ℝ))) := by
          gcongr
          exact b8
      _ ≤ betaDecay τ.im * ‖x‖ ^ (-(8 : ℝ)) := by
          unfold betaDecay
          have : 0 ≤ Real.exp (-(3 * π / 2 * τ.im)) * (1 + 2 / (π * τ.im)) *
              ‖x‖ ^ (-(8 : ℝ)) := by positivity
          nlinarith

/-- `S₈ = Σ_{(c, d) = 1} ‖(c, d)‖^{−8}`. -/
noncomputable def sEight : ℝ := ∑' v : Pairs, ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))

theorem summable_sEight : Summable fun v : Pairs ↦ ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ)) :=
  (EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 8)).subtype
    (· ∈ EisensteinSeries.gammaSet 1 1 0)

/-- **The decay bound on `P^J`**: for `|Re τ| ≤ 1`, `Im τ ≥ 1`,
`|P^J(τ, z)| ≤ e^{2πy²/v} β(v) S₈`, and `β(v) → 0`. -/
theorem norm_pjSeries_le_decay {τ : ℂ} (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖pjSeries τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * (betaDecay τ.im * sEight) := by
  have hτ : 0 < τ.im := by linarith
  have hb := fun v ↦ norm_pjTerm_le_decay v hu hv z
  have hs : Summable fun v : Pairs ↦ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecay τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) :=
    (summable_sEight.mul_left _).mul_left _
  have hn : Summable fun v : Pairs ↦ ‖pjTerm v τ z‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖pjSeries τ z‖ ≤ ∑' v, ‖pjTerm v τ z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' v : Pairs, Real.exp (2 * π * z.im ^ 2 / τ.im) *
        (betaDecay τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := hn.tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left, tsum_mul_left, sEight]

end Decay

end TauTrack.ShimuraKohnen
