module

public import TauTrack.ShimuraKohnen.PoincareSeed
public import TauTrack.ShimuraKohnen.PoincarePairing

/-!
# Round 15, phase A: the seed at `(n, r)` and the components of `P_{(n,r)}`

**The seed.** `seedN n r τ z = Σ_t e((n + rt + t²)τ + (r + 2t)z)`, the Heisenberg translates
`e^{n,r}|[t, 0]` of `e^{n,r}(τ, z) = e(nτ + rz)`. With `N = 4n − r²`:

* `hasSum_seedTermN`: `seedN n r = e(Nτ/4) θ_{1,r}` (`thZ r`), from `(r + 2t)²/4 = r²/4 + rt + t²`;
* `thZ_add_two`, `thZ_eq_emod`: `θ_{1,r}` depends only on `r mod 2`;
* `seedN_add_int`, `seedN_elliptic`, `differentiableAt_seedN` (Mathlib's
  `hasFDerivAt_jacobiTheta₂`), and **`norm_seedN_le`**: for `N ≥ 3`,
  `|seedN(τ, z)| ≤ e^{2πy²/v} e^{−πv} (1 + 2/(πv))`, after completing the square
  `(n + rt + t²)v + (r + 2t)y = Nv/4 − y²/v + v(t + r/2 + y/v)²`.

So `seedJ n r hN : JSeed`, and `pjPlusN n r hN = P_{(n,r)} ∈ S⁺_{19/2}` (the plus form of
Eichler–Zagier's Poincaré series of discriminant `N`).

**Components.** `pjFunG_eq_psiY` (`P^J = P₀θ₀ + P₁θ₁` for every seed), the generic unfolding
`hasSum_pjG_components`, `seedN_eq_psiY` (the seed is `e(Nτ/4)` in the component `μ ≡ r (2)`),
and **`hasSum_pjN_components`**: for every `Ψ_Y` with the Jacobi laws,
`Σ_{(c,d)} [(v^{19/2}/2) e(Nτ/4) Ȳ_μ](γτ) = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)(τ)`, `μ ≡ r (mod 2)`.

No named inputs. No novelty is claimed.

**Links reached.** The Jacobi Poincaré series `P_{(n,r)}` of Eichler–Zagier (Thm. 2.3) for every
`4n − r² ≥ 3`, and through the theta decomposition the vector-valued Poincaré series of weight
`19/2` attached to `(N, μ)`; at `(1, 0)` this is round 13's `P₄`.

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §§1–2, §5 `[memory]`;
Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §II.2 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Interval MatrixGroups

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel (jden jmob JLaw im_jmob_pos)
open TauTrack.Siegel.PlusSpace (PlusCuspForm)

/-! ## The seed at `(n, r)` -/

section SeedN

/-- `e((n + rt + t²)τ + (r + 2t)z)`. -/
noncomputable def seedTermN (n r : ℤ) (τ z : ℂ) (t : ℤ) : ℂ :=
  cexp (2 * π * I * ((n + r * t + (t : ℂ) ^ 2) * τ + (r + 2 * t) * z))

/-- **The seed at `(n, r)`**: `Σ_t e((n + rt + t²)τ + (r + 2t)z)`. -/
noncomputable def seedN (n r : ℤ) (τ z : ℂ) : ℂ := ∑' t : ℤ, seedTermN n r τ z t

/-- `e(Nτ/4)`. -/
noncomputable def eN (N : ℤ) (τ : ℂ) : ℂ := cexp (2 * π * I * (N * τ / 4))

theorem seedTermN_eq (n r : ℤ) (τ z : ℂ) (t : ℤ) :
    seedTermN n r τ z t = eN (4 * n - r ^ 2) τ * thT (2 * t + r) τ z := by
  rw [seedTermN, eN, thT, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`seedN n r = e(Nτ/4) θ_{1,r}`**, `N = 4n − r²`. -/
theorem hasSum_seedTermN (n r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (seedTermN n r τ z) (eN (4 * n - r ^ 2) τ * thZ r τ z) := by
  have e : seedTermN n r τ z = fun t ↦ eN (4 * n - r ^ 2) τ * thT (2 * t + r) τ z :=
    funext (seedTermN_eq n r τ z)
  rw [e]
  exact (hasSum_thZ r hτ z).mul_left _

theorem seedN_eq (n r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    seedN n r τ z = eN (4 * n - r ^ 2) τ * thZ r τ z :=
  (hasSum_seedTermN n r hτ z).tsum_eq

/-- `θ_{1,r+2} = θ_{1,r}`. -/
theorem thZ_add_two (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : thZ (μ + 2) τ z = thZ μ τ z := by
  have h1 := hasSum_thZ (μ + 2) hτ z
  have h2 := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_thZ μ hτ z)
  refine h1.unique ?_
  convert h2 using 2 with t
  simp only [Function.comp_apply, Equiv.coe_addRight]
  congr 1
  ring

theorem thZ_add_two_mul (μ k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thZ (μ + 2 * k) τ z = thZ μ τ z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show μ + 2 * ((k : ℤ) + 1) = μ + 2 * k + 2 by ring, thZ_add_two _ hτ, ih]
  | pred k ih =>
      rw [← ih, show μ + 2 * (-(k : ℤ)) = μ + 2 * (-(k : ℤ) - 1) + 2 by ring, thZ_add_two _ hτ]

/-- `θ_{1,r}` depends only on `r mod 2`. -/
theorem thZ_eq_emod (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : thZ r τ z = thZ (r % 2) τ z := by
  have e : r % 2 + 2 * (r / 2) = r := by omega
  conv_lhs => rw [← e]
  exact thZ_add_two_mul _ _ hτ z

theorem seedN_add_int (n r : ℤ) (τ z : ℂ) (m : ℤ) : seedN n r (τ + m) z = seedN n r τ z := by
  refine tsum_congr fun t ↦ ?_
  rw [seedTermN, seedTermN]
  have e : 2 * π * I * ((n + r * t + (t : ℂ) ^ 2) * (τ + m) + (r + 2 * t) * z) =
      2 * π * I * ((n + r * t + (t : ℂ) ^ 2) * τ + (r + 2 * t) * z) +
        (((n + r * t + t ^ 2) * m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The elliptic law of the seed**: `seedN(τ, z + lτ + k) = e(−(l²τ + 2lz)) seedN(τ, z)`. -/
theorem seedN_elliptic (n r l k : ℤ) (τ z : ℂ) :
    seedN n r τ (z + l * τ + k) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * seedN n r τ z := by
  have h := (Equiv.addRight l).tsum_eq
    (fun t ↦ cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * seedTermN n r τ z t)
  rw [seedN, seedN, ← tsum_mul_left, ← h]
  refine tsum_congr fun t ↦ ?_
  simp only [Equiv.coe_addRight, seedTermN, ← Complex.exp_add]
  have e : 2 * π * I * ((n + r * t + (t : ℂ) ^ 2) * τ + (r + 2 * t) * (z + l * τ + k)) =
      -(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z)) +
        2 * π * I * ((n + r * ((t + l : ℤ) : ℂ) + ((t + l : ℤ) : ℂ) ^ 2) * τ +
          (r + 2 * ((t + l : ℤ) : ℂ)) * z) +
        (((r + 2 * t) * k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem differentiableAt_seedN (n r : ℤ) {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ seedN n r q.1 q.2) p := by
  have h2 : 0 < (2 * p.1).im := by simp [hp]
  have hθ := (hasFDerivAt_jacobiTheta₂ (2 * p.2 + r * p.1) h2).differentiableAt
  have hlin : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (2 * q.2 + r * q.1, 2 * q.1)) p :=
    (((differentiableAt_snd.const_mul 2).add (differentiableAt_fst.const_mul _))).prodMk
      (differentiableAt_fst.const_mul 2)
  have hc : DifferentiableAt ℂ ((fun x : ℂ × ℂ ↦ jacobiTheta₂ x.1 x.2) ∘
      (fun q : ℂ × ℂ ↦ (2 * q.2 + r * q.1, 2 * q.1))) p :=
    hθ.comp p hlin
  have he : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
      eN (4 * n - r ^ 2) q.1 * cexp (2 * π * I * ((r : ℂ) ^ 2 * q.1 / 4 + r * q.2))) p := by
    unfold eN
    fun_prop
  have hU : {q : ℂ × ℂ | 0 < q.1.im} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_im.comp continuous_fst)).mem_nhds hp
  refine (he.mul hc).congr_of_eventuallyEq (Filter.eventually_of_mem hU fun q hq ↦ ?_)
  have hq' : 0 < q.1.im := hq
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [seedN_eq n r hq', thZ]
  ring

theorem norm_seedTermN_eq (n r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (t : ℤ) :
    ‖seedTermN n r τ z t‖ = Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * τ.im / 2)) *
      Real.exp (2 * π * z.im ^ 2 / τ.im) *
      Real.exp (-(2 * π * τ.im * ((t : ℝ) + ((r : ℝ) / 2 + z.im / τ.im)) ^ 2)) := by
  rw [seedTermN, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im, pow_two]
  push_cast
  field_simp
  ring

/-- **The seed bound** for `N = 4n − r² ≥ 3`:
`|seedN(τ, z)| ≤ e^{2πy²/v} e^{−πv} (1 + 2/(πv))`. -/
theorem norm_seedN_le {n r : ℤ} (hN : 3 ≤ 4 * n - r ^ 2) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖seedN n r τ z‖ ≤
      Real.exp (2 * π * z.im ^ 2 / τ.im) * (Real.exp (-(π * τ.im)) * (1 + 2 / (π * τ.im))) := by
  have hb : 0 < 2 * π * τ.im := by positivity
  set s : ℝ := (r : ℝ) / 2 + z.im / τ.im
  obtain ⟨hs, hle⟩ := summable_tsum_exp_shift_le hb s
  set C := Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * τ.im / 2)) *
    Real.exp (2 * π * z.im ^ 2 / τ.im)
  have hn : (fun t ↦ ‖seedTermN n r τ z t‖) =
      fun t : ℤ ↦ C * Real.exp (-(2 * π * τ.im * ((t : ℝ) + s) ^ 2)) :=
    funext fun t ↦ norm_seedTermN_eq n r hτ z t
  have hsn : Summable (fun t ↦ ‖seedTermN n r τ z t‖) := by rw [hn]; exact hs.mul_left C
  have hN' : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
  have hexp : Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * τ.im / 2)) *
      Real.exp (2 * π * τ.im / 4) ≤ Real.exp (-(π * τ.im)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  calc ‖seedN n r τ z‖ ≤ ∑' t, ‖seedTermN n r τ z t‖ := norm_tsum_le_tsum_norm hsn
    _ = C * ∑' t : ℤ, Real.exp (-(2 * π * τ.im * ((t : ℝ) + s) ^ 2)) := by
        rw [hn, tsum_mul_left]
    _ ≤ C * (Real.exp (2 * π * τ.im / 4) * (1 + 4 / (2 * π * τ.im))) := by gcongr
    _ = Real.exp (2 * π * z.im ^ 2 / τ.im) *
          ((Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * τ.im / 2)) *
            Real.exp (2 * π * τ.im / 4)) * (1 + 2 / (π * τ.im))) := by
        have : 4 / (2 * π * τ.im) = 2 / (π * τ.im) := by field_simp; ring
        rw [this]
        ring
    _ ≤ _ := by gcongr

/-- **The seed at `(n, r)`** as a `JSeed`, for `N = 4n − r² ≥ 3`. -/
noncomputable def seedJ (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) : JSeed where
  f := seedN n r
  add_int := seedN_add_int n r
  elliptic := seedN_elliptic n r
  diff := fun _ hp ↦ differentiableAt_seedN n r hp
  bound := fun _ hτ z ↦ norm_seedN_le hN hτ z

/-- **`P_{(n,r)} ∈ S⁺_{19/2}`**, the plus form of the Jacobi Poincaré series of discriminant
`N = 4n − r²`. -/
noncomputable def pjPlusN (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) : PlusCuspForm (((9 : ℕ) : ℤ) + 1) :=
  pjPlusG (seedJ n r hN)

end SeedN

/-! ## The components -/

section Components

open TauTrack.RankinSelberg (Pairs pairLift)
open TauTrack.Siegel (JacobiForm)
open TauTrack.Siegel.PlusSpace

/-- `P^J = P₀ θ_{1,0} + P₁ θ_{1,1}` for the Poincaré series of any seed. -/
theorem pjFunG_eq_psiY (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFunG sd τ z = psiY (pjPlusG sd).hMu0 (pjPlusG sd).hMu1 τ z := by
  have h := toJacobiForm_toPlusCuspForm (m := 5) nine_hkm (by norm_num) (indexOneC_pj_nonposG sd)
    (pjJacobiG sd) (fun _ hτ z ↦ hasSum_jc_pjG sd hτ z) hτ z
  rw [← pjJacobi_toFunG sd, ← h, psiY, thZ_zero, thZ_one]
  rfl

variable {Y0 Y1 : ℂ → ℂ} (hΨ : ∀ g : SL(2, ℤ), JLaw 10 1 (psiY Y0 Y1) g)
  (hΨe : ∀ (l n : ℤ) (τ z : ℂ), psiY Y0 Y1 τ (z + l * τ + n) =
    cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * psiY Y0 Y1 τ z)
  (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (psiY Y0 Y1 τ))

include hΨ hΨe hΨc in
/-- **The unfolding identity for any seed** `f = S₀θ₀ + S₁θ₁`:
`Σ_{(c,d)} [(v^{19/2}/2)(S₀Ȳ₀ + S₁Ȳ₁)](γτ) = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)(τ)`. -/
theorem hasSum_pjG_components (sd : JSeed) {S0 S1 : ℂ → ℂ}
    (hs : ∀ τ : ℂ, 0 < τ.im → ∀ z, sd.f τ z = psiY S0 S1 τ z) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ ((wv (jmob (pairLift v) τ).im : ℝ) : ℂ) *
        (S0 (jmob (pairLift v) τ) * conj (Y0 (jmob (pairLift v) τ)) +
          S1 (jmob (pairLift v) τ) * conj (Y1 (jmob (pairLift v) τ))))
      ((wv τ.im : ℂ) *
        ((pjPlusG sd).hMu0 τ * conj (Y0 τ) + (pjPlusG sd).hMu1 τ * conj (Y1 τ))) := by
  have h := hasSum_fib_pjFunG sd hΨ hΨe hΨc hτ
  rw [jdens_congr_left (fun z ↦ pjFunG_eq_psiY sd hτ z), fib_jdens_psiY hτ] at h
  unfold wv
  convert h using 2 with v
  have hτ' := im_jmob_pos (pairLift v) hτ
  rw [jdens_congr_left (fun z ↦ hs _ hτ' z), fib_jdens_psiY hτ']

/-- The component `Y_μ`, `μ ≡ r (mod 2)`. -/
noncomputable def compY (r : ℤ) (Y0 Y1 : ℂ → ℂ) : ℂ → ℂ := if Even r then Y0 else Y1

/-- **The seed in components**: `seedN n r = e(Nτ/4) θ_{1,μ}`, `μ ≡ r (mod 2)`. -/
theorem seedN_eq_psiY (n r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    seedN n r τ z =
      psiY (compY r (eN (4 * n - r ^ 2)) 0) (compY r 0 (eN (4 * n - r ^ 2))) τ z := by
  rw [seedN_eq n r hτ, thZ_eq_emod r hτ, psiY, compY, compY]
  rcases Int.even_or_odd r with he | ho
  · simp [he, Int.even_iff.mp he]
  · have hne : ¬Even r := Int.not_even_iff_odd.mpr ho
    simp [hne, Int.odd_iff.mp ho]

theorem compY_pair (r : ℤ) (E Y0 Y1 : ℂ → ℂ) (τ : ℂ) :
    compY r E 0 τ * conj (Y0 τ) + compY r 0 E τ * conj (Y1 τ) = E τ * conj (compY r Y0 Y1 τ) := by
  unfold compY
  split_ifs <;> simp

include hΨ hΨe hΨc in
/-- **The unfolding identity for `P_{(n,r)}`**:
`Σ_{(c,d)} [(v^{19/2}/2) e(Nτ/4) Ȳ_μ](γτ) = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)(τ)`. -/
theorem hasSum_pjN_components (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ ((wv (jmob (pairLift v) τ).im : ℝ) : ℂ) *
        (eN (4 * n - r ^ 2) (jmob (pairLift v) τ) *
          conj (compY r Y0 Y1 (jmob (pairLift v) τ))))
      ((wv τ.im : ℂ) * ((pjPlusN n r hN).hMu0 τ * conj (Y0 τ) +
        (pjPlusN n r hN).hMu1 τ * conj (Y1 τ))) := by
  have h := hasSum_pjG_components hΨ hΨe hΨc (seedJ n r hN)
    (fun τ hτ z ↦ seedN_eq_psiY n r hτ z) hτ
  simp only [compY_pair] at h
  exact h

end Components

end TauTrack.ShimuraKohnen
