module

public import TauTrack.ShimuraKohnen.PoincareExpansion

/-!
# Round 13, step (p4), first half: the unfolding of `P^J` on the fibre `ℂ/(ℤ + ℤτ)`

**The fibre integral.** `fib G τ = ∫₀¹∫₀¹ G(a + bτ) da db`; `LatPer G s` (periodic under
`ℤ + ℤs`). **`fibInv`**: for every `γ ∈ SL₂(ℤ)` and `G` continuous and periodic under
`ℤ + ℤ·γτ`, `∫∫ G((a + bτ)/(cτ + d)) da db = fib G (γτ)`: the parallelogram `(a + bτ)/(cτ + d)` is
another fundamental domain of the same lattice. Proved for `T` (a shear, periodicity in `a`),
`S` (a quarter turn: Fubini `swap_unit`, `a ↦ −a`, periodicity in `b`), and carried through
products and inverses (closure induction on `⟨S, T⟩ = SL₂(ℤ)`).

**The density.** `jdens φ ψ τ z = φ ψ̄ v¹⁰ e^{−4πy²/v}`; **`jdens_jslash`**:
`ρ(φ|γ, ψ|γ)(τ, z) = ρ(φ, ψ)(γτ, z/(cτ + d))` (from `im_index_add`); `latPer_jdens` (two
functions with the index-one elliptic law give a `ℤ + ℤτ`-periodic density);
`fib_jdens_jslash`.

**The unfolding on the fibre.** `hasSum_fib_of_bound` (termwise fibre integration under a
summable bound), `jslash_eq_self`, `fib_pjTerm`, and **`hasSum_fib_pjFun`**: for every `Ψ` with
the modular law of weight `10`, index `1` at every `γ`, the elliptic law and continuity in `z`,
`∫_{ℂ/Λ_τ} ρ(P^J, Ψ) = Σ_{(c,d)} ∫_{ℂ/Λ_{γτ}} ρ(φ₀, Ψ)`, `γ = γ_{(c,d)}` (`exists_majorant` gives
the bound on the compact parallelogram).

No named inputs. No novelty is claimed.

**Links reached.** `fibInv` with `jdens_jslash` is the invariance of the Petersson measure
`v^{−3} du dv dx dy` on `Γ^J∖(ℍ × ℂ)` (Eichler–Zagier), proved fibrewise: the `SL₂(ℤ)`-action
permutes the fundamental parallelograms of the lattices `ℤ + ℤτ`.

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §§2–3 (Petersson product,
Poincaré series) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups ComplexConjugate Interval

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel (jden jmob jden_ne_zero im_jmob im_jmob_pos jden_mul jmob_mul det_SL2_complex)

/-! ## The fibre integral over `ℂ/(ℤ + ℤτ)` and its invariance -/

section Fibre

/-- The fibre integral over the torus `ℂ/(ℤ + ℤτ)`, in the coordinates `w = a + bτ`. -/
noncomputable def fib (G : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, G (a + b * τ)

/-- `G` is periodic under the lattice `ℤ + ℤs`. -/
def LatPer (G : ℂ → ℂ) (s : ℂ) : Prop := (∀ w, G (w + 1) = G w) ∧ ∀ w, G (w + s) = G w

theorem LatPer.add_int {G : ℂ → ℂ} {s : ℂ} (h : LatPer G s) (m n : ℤ) (w : ℂ) :
    G (w + m + n * s) = G w := by
  rw [Function.Periodic.int_mul (h.2 : Function.Periodic G s) n (w + m)]
  have := Function.Periodic.int_mul (h.1 : Function.Periodic G 1) m w
  rwa [mul_one] at this

theorem swap_unit {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have h1 : IntegrableOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (volume.prod volume) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact integral_integral_swap hint

theorem integral_periodic_shift {f : ℝ → ℂ} (hf : Function.Periodic f 1) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, f (x + t) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right f t, zero_add, add_comm 1 t]
  have := hf.intervalIntegral_add_eq t 0
  rwa [zero_add] at this

/-- The fibre integral is carried along `τ ↦ gτ`, `w ↦ w/(cτ + d)`. -/
def FibInv (g : SL(2, ℤ)) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ G : ℂ → ℂ, Continuous G → LatPer G (jmob g τ) →
    ∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, G ((a + b * τ) / jden g τ) = fib G (jmob g τ)

theorem fibInv_one : FibInv 1 := by
  intro τ _ G _ _
  simp [jmob, jden, fib]

theorem fibInv_T : FibInv ModularGroup.T := by
  intro τ _ G _ hP
  have e1 : jmob ModularGroup.T τ = τ + 1 := by simp [jmob, jden, ModularGroup.coe_T]
  have e2 : jden ModularGroup.T τ = 1 := by simp [jden, ModularGroup.coe_T]
  rw [e1] at hP
  rw [e1, e2]
  unfold fib
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  have hper : Function.Periodic (fun a : ℝ ↦ G (a + b * τ)) 1 := fun a ↦ by
    simp only
    push_cast
    rw [show (a : ℂ) + 1 + b * τ = a + b * τ + 1 by ring, hP.1]
  have h := integral_periodic_shift hper b
  simp only [div_one]
  rw [← h]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  exact congrArg G (by push_cast; ring)

theorem fibInv_S : FibInv ModularGroup.S := by
  intro τ hτ G hG hP
  have e1 : jmob ModularGroup.S τ = -1 / τ := by simp [jmob, jden, ModularGroup.coe_S]
  have e2 : jden ModularGroup.S τ = τ := by simp [jden, ModularGroup.coe_S]
  rw [e1] at hP
  rw [e1, e2]
  set s := -1 / τ with hs
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have e3 : ∀ a b : ℝ, ((a : ℂ) + b * τ) / τ = b + ((-a : ℝ) : ℂ) * s := by
    intro a b
    rw [hs]
    field_simp
    push_cast
    ring
  simp_rw [e3]
  have hc0 : Continuous fun p : ℝ × ℝ ↦ G ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * s) :=
    Continuous.comp hG (f := fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * s))
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd.neg).mul continuous_const))
  have hc : Continuous (Function.uncurry fun b a : ℝ ↦ G (b + ((-a : ℝ) : ℂ) * s)) := hc0
  rw [swap_unit hc]
  set H : ℝ → ℂ := fun t ↦ ∫ b in (0 : ℝ)..1, G (b + t * s) with hHdef
  have hH : Function.Periodic H 1 := fun t ↦ by
    simp only [hHdef]
    refine intervalIntegral.integral_congr fun b _ ↦ ?_
    show G _ = G _
    push_cast
    rw [show (b : ℂ) + (t + 1) * s = b + t * s + s by ring, hP.2]
  show ∫ a in (0 : ℝ)..1, H (-a) = _
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  have h := hH.intervalIntegral_add_eq (-1) 0
  norm_num at h
  rw [h]
  rfl

theorem FibInv.mul {x y : SL(2, ℤ)} (hx : FibInv x) (hy : FibInv y) : FibInv (x * y) := by
  intro τ hτ G hG hP
  have hτ1 := im_jmob_pos y hτ
  have hm : jmob (x * y) τ = jmob x (jmob y τ) := jmob_mul x y hτ
  have hd : jden (x * y) τ = jden x (jmob y τ) * jden y τ := jden_mul x y hτ
  rw [hm] at hP ⊢
  rw [hd]
  set τ₁ := jmob y τ
  set j₁ := jden x τ₁ with hj₁def
  have hj₁ : j₁ ≠ 0 := jden_ne_zero x hτ1
  have hdet := det_SL2_complex x
  set G₁ : ℂ → ℂ := fun w ↦ G (w / j₁) with hG₁def
  have hG₁ : Continuous G₁ := hG.comp (continuous_id.div_const _)
  have hP₁ : LatPer G₁ τ₁ := by
    constructor
    · intro w
      have e : (w + 1) / j₁ = w / j₁ + ((x 0 0 : ℤ) : ℂ) + ((-(x 1 0) : ℤ) : ℂ) * jmob x τ₁ := by
        simp only [hj₁def, jmob, jden] at hj₁ ⊢
        field_simp
        push_cast
        linear_combination (-1 : ℂ) * hdet
      show G _ = G _
      rw [e, hP.add_int]
    · intro w
      have e : (w + τ₁) / j₁ = w / j₁ + ((-(x 0 1) : ℤ) : ℂ) + ((x 1 1 : ℤ) : ℂ) * jmob x τ₁ := by
        have hjm : jmob x τ₁ = ((x 0 0 : ℂ) * τ₁ + x 0 1) / j₁ := rfl
        have hjd : j₁ = (x 1 0 : ℂ) * τ₁ + x 1 1 := rfl
        rw [hjm, eq_comm, ← sub_eq_zero]
        have h0 : w / j₁ + ((-(x 0 1) : ℤ) : ℂ) + ((x 1 1 : ℤ) : ℂ) *
            (((x 0 0 : ℂ) * τ₁ + x 0 1) / j₁) - (w + τ₁) / j₁ =
            (-(x 0 1 : ℂ) * j₁ + (x 1 1 : ℂ) * ((x 0 0 : ℂ) * τ₁ + x 0 1) - τ₁) / j₁ := by
          field_simp
          push_cast
          ring
        rw [h0, div_eq_zero_iff]
        left
        rw [hjd]
        linear_combination τ₁ * hdet
      show G _ = G _
      rw [e, hP.add_int]
  have h1 := hy τ hτ G₁ hG₁ hP₁
  rw [← hx τ₁ hτ1 G hG hP]
  have e : ∀ a b : ℝ, ((a : ℂ) + b * τ) / (j₁ * jden y τ) = ((a : ℂ) + b * τ) / jden y τ / j₁ :=
    fun a b ↦ by rw [div_div, mul_comm (jden y τ)]
  simp_rw [e]
  exact h1

theorem FibInv.inv {x : SL(2, ℤ)} (hx : FibInv x) : FibInv x⁻¹ := by
  intro τ hτ G hG hP
  set τ' := jmob x⁻¹ τ with hτ'def
  have hτ' : 0 < τ'.im := im_jmob_pos _ hτ
  have hm : jmob x τ' = τ := by
    rw [hτ'def, ← jmob_mul x x⁻¹ hτ, mul_inv_cancel]
    simp [jmob, jden]
  have hd : jden x τ' * jden x⁻¹ τ = 1 := by
    rw [hτ'def, ← jden_mul x x⁻¹ hτ, mul_inv_cancel]
    simp [jden]
  set j := jden x τ' with hjdef
  have hj : j ≠ 0 := jden_ne_zero x hτ'
  have hdi : jden x⁻¹ τ = 1 / j := by
    rw [eq_div_iff hj, mul_comm]
    exact hd
  rw [hdi]
  set G₂ : ℂ → ℂ := fun w ↦ G (w * j) with hG₂def
  have hG₂ : Continuous G₂ := hG.comp (continuous_id.mul continuous_const)
  have hP₂ : LatPer G₂ (jmob x τ') := by
    rw [hm]
    constructor
    · intro w
      have e : (w + 1) * j = w * j + ((x 1 1 : ℤ) : ℂ) + ((x 1 0 : ℤ) : ℂ) * τ' := by
        simp only [hjdef, jden]
        ring
      show G _ = G _
      rw [e, hP.add_int]
    · intro w
      have e : (w + τ) * j = w * j + ((x 0 1 : ℤ) : ℂ) + ((x 0 0 : ℤ) : ℂ) * τ' := by
        have h2 : τ * j = (x 0 0 : ℂ) * τ' + x 0 1 := by
          rw [← hm, jmob, ← hjdef, div_mul_cancel₀ _ hj]
        linear_combination h2
      show G _ = G _
      rw [e, hP.add_int]
  have h1 := hx τ' hτ' G₂ hG₂ hP₂
  rw [hm] at h1
  have e1 : ∀ a b : ℝ, ((a : ℂ) + b * τ) / (1 / j) = ((a : ℂ) + b * τ) * j :=
    fun a b ↦ by rw [div_div_eq_mul_div, div_one]
  simp_rw [e1]
  have e2 : ∀ a b : ℝ, G₂ (((a : ℂ) + b * τ') / j) = G ((a : ℂ) + b * τ') :=
    fun a b ↦ by show G _ = _; rw [div_mul_cancel₀ _ hj]
  simp only [← hjdef] at h1
  simp_rw [e2] at h1
  exact h1.symm

/-- **The fibre integral is `SL₂(ℤ)`-equivariant**: for `G` periodic under `ℤ + ℤ·gτ`,
`∫∫ G((a + bτ)/(cτ + d)) da db = ∫∫ G(a + b·gτ) da db` (generators `S`, `T`). -/
theorem fibInv (g : SL(2, ℤ)) : FibInv g := by
  have hmem : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fibInv_S
    · exact fibInv_T
  | one => exact fibInv_one
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

end Fibre

/-! ## The Petersson density of weight `10`, index `1` -/

section Density

/-- The Petersson density of weight `10` and index `1`: `φ ψ̄ v¹⁰ e^{−4πy²/v}`. -/
noncomputable def jdens (φ ψ : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  φ τ z * conj (ψ τ z) * ((τ.im ^ 10 * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ)

theorem cexp_mul_conj (w : ℂ) : cexp (-(2 * π * I * w)) * conj (cexp (-(2 * π * I * w))) =
    ((Real.exp (4 * π * w.im) : ℝ) : ℂ) := by
  rw [Complex.mul_conj]
  congr 1
  have hre : (-(2 * (π : ℂ) * I * w)).re = 2 * π * w.im := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, sq, ← Real.exp_add]
  ring_nf

/-- **The density is invariant**: `ρ(φ|γ, ψ|γ)(τ, z) = ρ(φ, ψ)(γτ, z/(cτ + d))`. -/
theorem jdens_jslash (g : SL(2, ℤ)) (φ ψ : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jdens (jslash g φ) (jslash g ψ) τ z = jdens φ ψ (jmob g τ) (z / jden g τ) := by
  have hj := jden_ne_zero g hτ
  have hN : 0 < Complex.normSq (jden g τ) := Complex.normSq_pos.mpr hj
  have hidx := im_index_add g hτ z
  have him := im_jmob g τ
  set j := jden g τ with hjdef
  set w := (g 1 0 : ℂ) * z ^ 2 / j with hwdef
  have hE := cexp_mul_conj w
  have hJ : j ^ (-10 : ℤ) * conj (j ^ (-10 : ℤ)) = ((Complex.normSq j ^ (-10 : ℤ) : ℝ) : ℂ) := by
    rw [map_zpow₀, ← mul_zpow, Complex.mul_conj]
    push_cast
    rfl
  have key : ((τ.im ^ 10 * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ) *
      ((Complex.normSq j ^ (-10 : ℤ) : ℝ) : ℂ) * ((Real.exp (4 * π * w.im) : ℝ) : ℂ) =
      (((jmob g τ).im ^ 10 *
        Real.exp (-(4 * π * (z / j).im ^ 2 / (jmob g τ).im)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [him] at hidx ⊢
    have e1 : -(4 * π * (z / j).im ^ 2 / (τ.im / Complex.normSq j)) =
        -(4 * π * z.im ^ 2 / τ.im) + 4 * π * w.im := by
      have h' : (z / j).im ^ 2 / (τ.im / Complex.normSq j) = z.im ^ 2 / τ.im - w.im := by
        linarith [hidx]
      rw [mul_div_assoc, h']
      ring
    rw [e1, Real.exp_add, div_pow, zpow_neg, zpow_ofNat]
    field_simp
  unfold jdens jslash
  simp only [map_mul]
  rw [← key, ← hJ, ← hE]
  ring

/-- The density of two functions with the index-one elliptic law is `ℤ + ℤτ`-periodic. -/
theorem latPer_jdens {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hφ : ∀ (l n : ℤ) (z : ℂ),
      φ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * φ τ z)
    (hψ : ∀ (l n : ℤ) (z : ℂ),
      ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * ψ τ z) :
    LatPer (jdens φ ψ τ) τ := by
  have h1 : ∀ (f : ℂ → ℂ → ℂ), (∀ (l n : ℤ) (z : ℂ),
      f τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * f τ z) →
      ∀ z, f τ (z + 1) = f τ z := fun f hf z ↦ by
    have := hf 0 1 z
    simpa using this
  have h2 : ∀ (f : ℂ → ℂ → ℂ), (∀ (l n : ℤ) (z : ℂ),
      f τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * f τ z) →
      ∀ z, f τ (z + τ) = cexp (-(2 * π * I * (τ + 2 * z))) * f τ z := fun f hf z ↦ by
    have := hf 1 0 z
    simpa using this
  constructor
  · intro z
    unfold jdens
    rw [h1 φ hφ, h1 ψ hψ, Complex.add_im, Complex.one_im, add_zero]
  · intro z
    unfold jdens
    rw [h2 φ hφ, h2 ψ hψ, map_mul]
    have hE := cexp_mul_conj (τ + 2 * z)
    have e : ((τ.im ^ 10 * Real.exp (-(4 * π * (z + τ).im ^ 2 / τ.im)) : ℝ) : ℂ) *
        ((Real.exp (4 * π * (τ + 2 * z).im) : ℝ) : ℂ) =
        ((τ.im ^ 10 * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        add_zero]
      field_simp
      ring
    rw [← e, ← hE]
    ring

/-- **The fibre integral of a slashed density** is the fibre integral at `gτ`. -/
theorem fib_jdens_jslash (g : SL(2, ℤ)) {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hcont : Continuous (jdens φ ψ (jmob g τ)))
    (hper : LatPer (jdens φ ψ (jmob g τ)) (jmob g τ)) :
    fib (jdens (jslash g φ) (jslash g ψ) τ) τ = fib (jdens φ ψ (jmob g τ)) (jmob g τ) := by
  rw [← fibInv g τ hτ _ hcont hper]
  unfold fib
  simp_rw [jdens_jslash g φ ψ hτ]

theorem continuous_jdens {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hφ : Continuous (φ τ))
    (hψ : Continuous (ψ τ)) : Continuous (jdens φ ψ τ) := by
  unfold jdens
  refine (hφ.mul (Complex.continuous_conj.comp hψ)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp ?_)))
  exact ((continuous_const.mul ((Complex.continuous_im).pow 2)).div_const _).neg

end Density

/-! ## The fibre of `P^J` against a Jacobi-invariant function -/

section PoincareFibre

open TauTrack.RankinSelberg (Pairs pairLift)
open TauTrack.Siegel (JLaw)

/-- Termwise fibre integration under a uniform summable bound on the unit square. -/
theorem hasSum_fib_of_bound {ι : Type*} [Countable ι] {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {τ : ℂ}
    (hc : ∀ i, Continuous (F i)) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ‖F i (a + b * τ)‖ ≤ u i)
    (hs : ∀ a b : ℝ, HasSum (fun i ↦ F i (a + b * τ)) (f (a + b * τ))) :
    HasSum (fun i ↦ fib (F i) τ) (fib f τ) := by
  have hI : ∀ {t : ℝ}, t ∈ Ι (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hca : ∀ i (b : ℝ), Continuous fun a : ℝ ↦ F i (a + b * τ) := fun i b ↦
    Continuous.comp (hc i) (f := fun a : ℝ ↦ (a : ℂ) + b * τ)
      (Complex.continuous_ofReal.add continuous_const)
  have hcab : ∀ i, Continuous (Function.uncurry fun b a : ℝ ↦ F i (a + b * τ)) := fun i ↦
    Continuous.comp (hc i) (f := fun p : ℝ × ℝ ↦ (p.2 : ℂ) + p.1 * τ)
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have hin : ∀ b : ℝ, b ∈ Icc (0 : ℝ) 1 → HasSum (fun i ↦ ∫ a in (0 : ℝ)..1, F i (a + b * τ))
      (∫ a in (0 : ℝ)..1, f (a + b * τ)) := by
    intro b hb'
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
      (fun i ↦ (hca i b).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · exact fun i ↦ Eventually.of_forall fun a ha ↦ hb i a b (hI ha) hb'
    · exact Eventually.of_forall fun _ _ ↦ hu
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun a _ ↦ hs a b
  unfold fib
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
    (fun i ↦ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcab i) 0 1).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro i
    refine Eventually.of_forall fun b hb' ↦ ?_
    have h' : ∀ a ∈ Ι (0 : ℝ) 1, ‖F i (a + b * τ)‖ ≤ u i := fun a ha ↦ hb i a b (hI ha) (hI hb')
    have := intervalIntegral.norm_integral_le_of_norm_le_const h'
    simpa using this
  · exact Eventually.of_forall fun _ _ ↦ hu
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun b hb' ↦ hin b (hI hb')

theorem jslash_eq_self {Ψ : ℂ → ℂ → ℂ} {g : SL(2, ℤ)} (hΨ : JLaw 10 1 Ψ g) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) : jslash g Ψ τ z = Ψ τ z := by
  have hj := jden_ne_zero g hτ
  rw [jslash, hΨ τ hτ z]
  have e1 : cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
      cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have e2 : jden g τ ^ (-10 : ℤ) * jden g τ ^ (10 : ℤ) = 1 := by
    rw [← zpow_add₀ hj]
    norm_num
  calc _ = (jden g τ ^ (-10 : ℤ) * jden g τ ^ (10 : ℤ)) *
        (cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
          cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) * Ψ τ z := by
        ring
    _ = Ψ τ z := by rw [e1, e2, one_mul, one_mul]

theorem continuous_seed {τ : ℂ} (hτ : 0 < τ.im) : Continuous (seed τ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (differentiableAt_seed (p := (τ, z)) hτ).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)

theorem continuous_pjTerm (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) : Continuous (pjTerm v τ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (differentiableAt_pjTerm_snd v hτ z).continuousAt

variable {Ψ : ℂ → ℂ → ℂ} (hΨ : ∀ g : SL(2, ℤ), JLaw 10 1 Ψ g)
  (hΨe : ∀ (l n : ℤ) (τ z : ℂ),
    Ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * Ψ τ z)
  (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (Ψ τ))

include hΨ hΨe hΨc in
/-- **One term of `P^J` on the fibre**: `∫_{ℂ/Λ_τ} ρ(φ₀|γ, Ψ) = ∫_{ℂ/Λ_{γτ}} ρ(φ₀, Ψ)`. -/
theorem fib_pjTerm (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) :
    fib (jdens (pjTerm v) Ψ τ) τ =
      fib (jdens seed Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ) := by
  have hτ' := im_jmob_pos (pairLift v) hτ
  have e : jdens (pjTerm v) Ψ τ = jdens (jslash (pairLift v) seed) (jslash (pairLift v) Ψ) τ := by
    funext z
    unfold jdens
    rw [jslash_eq_self (hΨ _) hτ z]
    rfl
  rw [e]
  exact fib_jdens_jslash _ hτ (continuous_jdens (continuous_seed hτ') (hΨc _ hτ'))
    (latPer_jdens hτ' (fun l n z ↦ seed_elliptic l n _ z) (fun l n z ↦ hΨe l n _ z))

include hΨ hΨe hΨc in
/-- **The unfolding on the fibre**: `∫_{ℂ/Λ_τ} ρ(P^J, Ψ) = Σ_{(c,d)} ∫_{ℂ/Λ_{γτ}} ρ(φ₀, Ψ)`. -/
theorem hasSum_fib_pjFun {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ fib (jdens seed Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ))
      (fib (jdens pjFun Ψ τ) τ) := by
  have e : (fun v : Pairs ↦ fib (jdens seed Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ)) =
      fun v ↦ fib (jdens (pjTerm v) Ψ τ) τ := funext fun v ↦ (fib_pjTerm hΨ hΨe hΨc v hτ).symm
  rw [e]
  set S : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hcS : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hcS
  have hK : IsCompact ((fun w : ℂ ↦ (τ, w)) '' S) :=
    hS.image (continuous_const.prodMk continuous_id)
  have hKU : (fun w : ℂ ↦ (τ, w)) '' S ⊆ jDom := by
    rintro _ ⟨w, _, rfl⟩
    exact hτ
  obtain ⟨u, hu, hub⟩ := exists_majorant hK hKU
  set R : ℂ → ℂ := fun w ↦ conj (Ψ τ w) *
    ((τ.im ^ 10 * Real.exp (-(4 * π * w.im ^ 2 / τ.im)) : ℝ) : ℂ) with hRdef
  have hRc : Continuous R := (Complex.continuous_conj.comp (hΨc τ hτ)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul ((Complex.continuous_im).pow 2)).div_const _).neg))))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hRc.continuousOn
  have hd : ∀ (φ : ℂ → ℂ → ℂ) w, jdens φ Ψ τ w = φ τ w * R w := fun φ w ↦ by
    simp only [jdens, hRdef]
    ring
  refine hasSum_fib_of_bound (u := fun v ↦ u v * M)
    (fun v ↦ continuous_jdens (continuous_pjTerm v hτ) (hΨc τ hτ)) (hu.mul_right M) ?_ ?_
  · intro v a b ha hb
    have hw : (a : ℂ) + b * τ ∈ S := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have h1 := hub v (τ, (a : ℂ) + b * τ) ⟨_, hw, rfl⟩
    have h2 := hM _ hw
    rw [hd, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · intro a b
    have h := (summable_pjTerm hτ ((a : ℂ) + b * τ)).hasSum.mul_right (R ((a : ℂ) + b * τ))
    have e2 : jdens pjFun Ψ τ ((a : ℂ) + b * τ) =
        (∑' v : Pairs, pjTerm v τ ((a : ℂ) + b * τ)) * R ((a : ℂ) + b * τ) := by
      rw [hd, pjFun_of_pos hτ]
      rfl
    rw [e2]
    convert h using 1
    funext v
    exact hd _ _

end PoincareFibre

end TauTrack.ShimuraKohnen
