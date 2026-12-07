import TauTrack.S73.LevelTwoNewform
import TauTrack.S52.EtaPairEigen

/-!
# `S₁₀(Γ₀(2)) = ℂ f₂`, and Atkin–Lehner's `a₂ = −2⁴ w₂` (S73 §14, round 10)

S73-PLAN §14. The level-`2` newform `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` of `LevelTwoNewform.lean`.

* **The space is a line.** For `g ∈ S₁₀(Γ₀(2))`, the quotient `g/Δ₂` by `Δ₂ = η⁸(z)η⁸(2z)` is a
  modular form of weight `2` on `Γ₀(2)` (`ratio`): `Δ₂` has no zero in `ℍ` and vanishes to order
  exactly one step of the local parameter at both cusps, while `g` vanishes at least that much
  (S52's argument for weight `0`, `EtaPairEigen.lean`). Sturm's bound in weight `2` is
  `2 · 3/12 < 1`, so `g/Δ₂` is its constant term times `Θ_{D₄}`, and `g = a₁(g) f₂`
  (`cuspForm_eq_smul_f2`, `finrank_cuspForm_Γ₂_ten`). So `f₂` is an eigenvector of every
  endomorphism of `S₁₀(Γ₀(2))` (`apply_f2_eq_smul`), with no Sturm comparison against another form.
* **The trace to level one.** Mathlib's trace from `Γ₀(2)` to `SL(2, ℤ)` sends `g` to
  `g + g|S + g|ST` (cosets `1, S⁻¹, (ST)⁻¹`: `sum_Q2`, `trace_apply`), a cusp form of weight `10`
  and level one, hence `0` (`trace_eq_zero`). Since `S = W₂ · diag(2, 1)⁻¹`, `g|S` and `g|ST` are
  `(W₂ g)(z/2)/32` and `(W₂ g)((z + 1)/2)/32` (`slash_S_apply`, `slash_ST_apply`), so
  `g(z) + ((W₂ g)(z/2) + (W₂ g)((z + 1)/2))/32 = 0` (`trace_identity`).
* **`U₂ W₂ = −2⁴` on `S₁₀(Γ₀(2))`.** Reading off `q`-coefficients, the two half-period
  translates keep the even coefficients of `W₂ g` and cancel the odd ones:
  `a_{2n}(W₂ g) = −16 a_n(g)` for every `g` and `n` (`coeff_W2_two_mul`).
* **Atkin–Lehner's `a₂ = −2⁴ w₂`** (`atkinLehner_coeff_two`): a normalized `g` with `W₂ g = w g`
  has `w = ±1` (`sq_eq_one_of_W2_eq`) and `a₂(g) = −2⁴ w`. For `f₂`, `w₂ = −1` from the eta and `E₂`
  transformations gives `a₂ = 16` (`atkinLehner_f2`), and `a_{2n}(f₂) = 16 a_n(f₂)` for every `n`
  (`coeff_f2_two_mul`), independently of the Euler product of round 8.

Classical: Atkin and Lehner (1970), Theorem 3, for `a_p = −p^{k/2−1} w_p` at `p ∥ N`; the trace
argument is the standard one (Ogg, Li). Tau Ceti proves the general theorem for its `Newform`
structure (`Newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`, through Miyake's descent);
the route here is the level-one trace, with Mathlib's `CuspForm.trace` and
`CuspForm.rank_eq_zero_of_weight_lt_twelve`. The division argument is S52's. No novelty is
claimed.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Complex Function Filter Asymptotics ConjAct
open scoped Real MatrixGroups ModularForm Topology Manifold Pointwise

set_option linter.unusedSimpArgs false

namespace TauTrack.S73.LevelTwo

open TauTrack TauTrack.S52

/-! ## The space is a line -/

/-- The slash of a quotient in weight `k − a` is the quotient of the slashes in weights `k`
and `a`. -/
theorem div_slash_sub (g f : ℍ → ℂ) (k a : ℤ) (σ : SL(2, ℤ)) :
    (fun τ ↦ g τ / f τ) ∣[k - a] σ = fun τ ↦ (g ∣[k] σ) τ / (f ∣[a] σ) τ := by
  ext τ
  simp only [ModularForm.SL_slash_apply]
  have hd := UpperHalfPlane.denom_ne_zero σ τ
  rw [show -(k - a) = -k - -a by ring, zpow_sub₀ hd, div_mul_div_comm, mul_comm (f _)]

/-- **`g/Δ₂` is bounded at a cusp** where `Δ₂` has order `1/w` and `w` is a strict period. -/
theorem isBoundedAtImInfty_div_delta2 (g : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10)
    (σ : SL(2, ℤ)) {w : ℝ} (hw : 0 < w)
    (hper : w ∈ (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 2).map (mapGL ℝ)).strictPeriods)
    (hL : ((etaQuotientOrder 2 (fun _ ↦ ((8 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) = 1 / w) :
    IsBoundedAtImInfty ((fun τ ↦ g τ / etaPairCuspForm 2 8 h28 τ) ∣[(2 : ℤ)] σ) := by
  have hk : ∑ δ ∈ (2 : ℕ).divisors, (fun _ ↦ ((8 : ℕ) : ℤ)) δ = 2 * ((8 : ℕ) : ℤ) := by
    rw [Nat.prime_two.divisors, Finset.sum_pair (by norm_num)]; ring
  set G := CuspForm.translate g (mapGL ℝ σ) with hGdef
  set Φ := CuspForm.translate (etaPairCuspForm 2 8 h28) (mapGL ℝ σ) with hΦdef
  have hcusp : Fact (IsCusp OnePoint.infty
      (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 2).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hw hper⟩
  have hGcoe : (G : ℍ → ℂ) = (g : ℍ → ℂ) ∣[(10 : ℤ)] σ := rfl
  have hΦcoe : (Φ : ℍ → ℂ) = (etaPairCuspForm 2 8 h28 : ℍ → ℂ) ∣[((8 : ℕ) : ℤ)] σ := rfl
  have hG : (G : ℍ → ℂ) =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im / w) :=
    CuspFormClass.exp_decay_atImInfty G hw hper
  have hΦτ : ∀ τ : ℍ, Φ τ ≠ 0 := by
    intro τ
    have e : Φ τ = ((etaPairCuspForm 2 8 h28 : ℍ → ℂ) ∣[((8 : ℕ) : ℤ)] σ) τ := rfl
    rw [e, ModularForm.SL_slash_apply]
    exact mul_ne_zero (etaPairCuspForm_ne_zero 2 8 h28 _)
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero σ τ))
  have hΦne : (Φ : ℍ → ℂ) ≠ 0 := fun h0 ↦ hΦτ UpperHalfPlane.I (congrFun h0 _)
  have hord : orderAtInfty (Φ : ℍ → ℂ) =
      (((etaQuotientOrder 2 (fun _ ↦ ((8 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) : EReal) := by
    rw [hΦcoe]
    exact orderAtInfty_etaQuotient_slash 2 (fun _ ↦ ((8 : ℕ) : ℤ)) hk σ
  have hΦ := UpperHalfPlane.isTheta_orderAtInfty hw
    (SlashInvariantFormClass.periodic_comp_ofComplex Φ hper) (ModularFormClass.holo Φ)
    (ModularFormClass.bdd_at_infty Φ) hΦne
  rw [hord, EReal.toReal_coe, hL] at hΦ
  have hexp : (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / w)) =
      fun τ : ℍ ↦ Real.exp (-(2 * π * τ.im * (1 / w))) := by
    funext τ
    congr 1
    ring
  rw [hexp] at hG
  have hGΦ : (G : ℍ → ℂ) =O[atImInfty] (Φ : ℍ → ℂ) := hG.trans hΦ.isBigO_symm
  rw [show (2 : ℤ) = 10 - ((8 : ℕ) : ℤ) by norm_num, div_slash_sub _ _ 10 ((8 : ℕ) : ℤ),
    ← hGcoe, ← hΦcoe]
  obtain ⟨C, hC⟩ := hGΦ.bound
  refine IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
  rw [norm_div, Pi.one_apply, norm_one, mul_one]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hΦτ τ))).mpr hτ

/-- `g/Δ₂` slashed by any `σ ∈ SL(2, ℤ)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_div_delta2_all (g : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10)
    (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ ↦ g τ / etaPairCuspForm 2 8 h28 τ) ∣[(2 : ℤ)] σ) := by
  by_cases hc : ((2 : ℕ) : ℤ) ∣ σ 1 0
  · refine isBoundedAtImInfty_div_delta2 g σ one_pos (one_mem_strictPeriods_conj 2 σ hc) ?_
    rw [etaPairOrder_of_dvd 2 8 h28 hc]
    norm_num
  · refine isBoundedAtImInfty_div_delta2 g σ (by norm_num : (0 : ℝ) < (2 : ℕ))
      (natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (Subgroup.map_mono (Gamma_le_Gamma1 2)) σ) ?_
    rw [etaPairOrder_of_not_dvd 2 8 h28 hc]
    push_cast
    rfl

/-- `g` on `Γ₁(2)`. -/
noncomputable def toΓ₁ (g : CuspForm Γ₂ 10) : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10 :=
  CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 2)) g

theorem coe_toΓ₁ (g : CuspForm Γ₂ 10) : ⇑(toΓ₁ g) = ⇑g := rfl

/-- **`g/Δ₂` as a modular form of weight `2` on `Γ₀(2)`**, for `g ∈ S₁₀(Γ₀(2))`. -/
noncomputable def ratio (g : CuspForm Γ₂ 10) : ModularForm Γ₂ 2 where
  toFun τ := g τ / delta2 τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    have hg : (g : ℍ → ℂ) ∣[(10 : ℤ)] A = g :=
      SlashInvariantForm.slash_action_eqn g _ (Subgroup.mem_map_of_mem _ hA)
    have hf : (delta2 : ℍ → ℂ) ∣[((8 : ℕ) : ℤ)] A = delta2 :=
      SlashInvariantForm.slash_action_eqn delta2 _ (Subgroup.mem_map_of_mem _ hA)
    change (fun τ ↦ g τ / delta2 τ) ∣[(2 : ℤ)] A = _
    rw [show (2 : ℤ) = 10 - ((8 : ℕ) : ℤ) by norm_num, div_slash_sub _ _ 10 ((8 : ℕ) : ℤ), hg,
      hf]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hg := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)
    have hf := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo delta2)
    refine hg.div hf fun z _ ↦ ?_
    rw [coe_delta2]
    exact etaPairCuspForm_ne_zero 2 8 h28 _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    have h := isBoundedAtImInfty_div_delta2_all (toΓ₁ g) γ
    rwa [coe_toΓ₁, ← coe_delta2] at h

theorem ratio_apply (g : CuspForm Γ₂ 10) (τ : ℍ) : ratio g τ = g τ / delta2 τ := rfl

theorem delta2_ne_zero (τ : ℍ) : delta2 τ ≠ 0 := by
  rw [coe_delta2]
  exact etaPairCuspForm_ne_zero 2 8 h28 τ

/-- The coefficient functional `h ↦ a_n(h)` on `M₂(Γ₀(2))`. -/
noncomputable def c2 (n : ℕ) : ModularForm Γ₂ 2 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem c2_apply (n : ℕ) (h : ModularForm Γ₂ 2) : c2 n h = (qExpansion 1 h).coeff n := by
  rw [c2, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

/-- **`M₂(Γ₀(2)) = ℂ Θ_{D₄}`**: Sturm's bound in weight `2` is `2 · 3/12 < 1`, so a form is its
constant term times `Θ_{D₄} = 1 + 24q + ⋯`. -/
theorem modularForm_two_eq_smul_theta4 (h : ModularForm Γ₂ 2) :
    h = (qExpansion 1 h).coeff 0 • theta4 := by
  obtain ⟨c, hc⟩ : ∃ c, (qExpansion 1 h).coeff 0 = c := ⟨_, rfl⟩
  rw [hc]
  have hw : Γ₂.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 2
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₂] at hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  rw [hw, ← c2_apply, ← c2_apply, map_smul, smul_eq_mul, c2_apply, c2_apply, hc,
    coeff_theta4]
  simp [th4]

/-- **Every cusp form of weight `10` on `Γ₀(2)` is a multiple of `f₂`**: `g = a₁(g) f₂`. -/
theorem cuspForm_eq_smul_f2 (g : CuspForm Γ₂ 10) : g = (qExpansion 1 g).coeff 1 • f2 := by
  have hr := modularForm_two_eq_smul_theta4 (ratio g)
  set c := (qExpansion 1 (ratio g)).coeff 0
  have hg : g = c • f2 := by
    ext τ
    have h := congrArg (fun G : ModularForm Γ₂ 2 ↦ G τ) hr
    simp only [ratio_apply, smul_apply, smul_eq_mul] at h
    rw [div_eq_iff (delta2_ne_zero τ)] at h
    rw [smul_apply, coe_f2, Pi.mul_apply, smul_eq_mul, h]
    ring
  have h1 : (qExpansion 1 g).coeff 1 = c := by
    have hf : (⇑g : ℍ → ℂ) = c • ⇑f2 := by rw [hg]; rfl
    rw [hf, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Γ₂, map_smul,
      smul_eq_mul, coeff_f2_one, mul_one]
  rw [h1]
  exact hg

theorem f2_ne_zero : f2 ≠ 0 := by
  intro h
  have h1 := coeff_f2_one
  rw [h, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at h1
  exact zero_ne_one h1

/-- **`S₁₀(Γ₀(2))` is a line.** -/
theorem finrank_cuspForm_Γ₂_ten : Module.finrank ℂ (CuspForm Γ₂ 10) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' f2 f2_ne_zero).mpr fun g ↦ ⟨_, (cuspForm_eq_smul_f2 g).symm⟩

/-- **`f₂` is an eigenvector of every endomorphism of `S₁₀(Γ₀(2))`**, with eigenvalue the first
coefficient of its image; in particular of every Hecke operator. -/
theorem apply_f2_eq_smul (T : Module.End ℂ (CuspForm Γ₂ 10)) :
    T f2 = (qExpansion 1 (T f2)).coeff 1 • f2 :=
  cuspForm_eq_smul_f2 (T f2)

/-! ## The trace to level one, and Atkin–Lehner at `2` -/

section TraceToLevelOne

open ModularGroup

/-- An element of `SL(2, ℤ)` as an element of `𝒮ℒ`. -/
def toSL (γ : SL(2, ℤ)) : 𝒮ℒ := ⟨mapGL ℝ γ, γ, rfl⟩

theorem mk_toSL_eq_iff (a b : SL(2, ℤ)) :
    ((toSL a : 𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ) = toSL b) ↔ a⁻¹ * b ∈ Gamma0 2 := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have : (((toSL a)⁻¹ * toSL b : 𝒮ℒ) : GL (Fin 2) ℝ) = mapGL ℝ (a⁻¹ * b) := by
    simp [toSL]
  rw [this, Subgroup.mem_map_iff_mem mapGL_injective]

theorem q12 : (toSL 1 : 𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ) ≠ toSL S⁻¹ := by
  rw [Ne, mk_toSL_eq_iff, Gamma0_mem]
  simp [ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem q13 : (toSL 1 : 𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ) ≠ toSL (S * T)⁻¹ := by
  rw [Ne, mk_toSL_eq_iff, Gamma0_mem]
  simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem q23 : (toSL S⁻¹ : 𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ) ≠ toSL (S * T)⁻¹ := by
  rw [Ne, mk_toSL_eq_iff, Gamma0_mem, inv_inv, mul_inv_rev]
  have h : ((S * (T⁻¹ * S⁻¹) : SL(2, ℤ)) 1 0) = 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
  rw [h]
  decide

abbrev Q2 := 𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ

theorem sum_Q2 {M : Type*} [AddCommMonoid M] {_ : Fintype Q2} (F : Q2 → M) :
    ∑ q, F q = F (toSL 1) + F (toSL S⁻¹) + F (toSL (S * T)⁻¹) := by
  classical
  have huniv : ({(toSL 1 : Q2), (toSL S⁻¹ : Q2), (toSL (S * T)⁻¹ : Q2)} : Finset Q2) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_pair q23, Fintype.card_eq_nat_card,
      card_quotient_Γ₂]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨q12, q13⟩
  rw [← huniv, Finset.sum_insert, Finset.sum_pair q23, add_assoc]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨q12, q13⟩

theorem quotientFunc_toSL (g : CuspForm Γ₂ 10) (γ : SL(2, ℤ)) :
    SlashInvariantForm.quotientFunc g (toSL γ : Q2) = (⇑g ∣[(10 : ℤ)] γ⁻¹) := by
  rw [show (toSL γ : Q2) = ⟦toSL γ⟧ from rfl, SlashInvariantForm.quotientFunc_mk]
  simp [toSL, ModularForm.SL_slash]
  rfl

theorem trace_apply (g : CuspForm Γ₂ 10) (τ : ℍ) :
    CuspForm.trace 𝒮ℒ g τ =
      g τ + (⇑g ∣[(10 : ℤ)] S) τ + (⇑g ∣[(10 : ℤ)] (S * T)) τ := by
  rw [CuspForm.coe_trace, Finset.sum_apply, sum_Q2, quotientFunc_toSL, quotientFunc_toSL,
    quotientFunc_toSL]
  simp

theorem trace_eq_zero (g : CuspForm Γ₂ 10) : CuspForm.trace 𝒮ℒ g = 0 :=
  rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)) _

/-- The normalized Fricke operator `W₂` on `S₁₀(Γ₀(2))`, landing in `S₁₀(Γ₁(2))`. -/
noncomputable abbrev W2 (g : CuspForm Γ₂ 10) : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10 :=
  normalizedFrickeOperatorCusp 10 (toΓ₁ g)

theorem atkinLehnerNormalizer_two_ten : atkinLehnerNormalizer 2 10 = 1 / 16 := by
  have hs : ((√((2 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [atkinLehnerNormalizer_def, show (2 - 10 : ℤ) = -8 by norm_num, zpow_neg,
    show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast, show 8 = 2 * 4 by norm_num,
    pow_mul, hs]
  norm_num

/-- `(W₂ g)(u) = g(−1/(2u)) / (32u¹⁰)`. -/
theorem W2_apply (g : CuspForm Γ₂ 10) (u : ℍ) :
    32 * (u : ℂ) ^ 10 * W2 g u = g (frickeGL ℝ 2 • u) := by
  have hdet : (0 : ℝ) < ((frickeGL ℝ 2).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ 2) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 2) u = 2 * u := by simp [denom]
  have hu : (u : ℂ) ≠ 0 := ne_zero u
  rw [W2, coe_normalizedFrickeOperatorCusp, Pi.smul_apply, atkinLehnerNormalizer_two_ten,
    ModularForm.slash_apply, coe_toΓ₁, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

theorem S_smul_eq_frickeGL_smul (z : ℍ) : S • z = frickeGL ℝ 2 • div2 z := by
  obtain ⟨w, hw, -, hfw⟩ := frickeGL_two_smul (div2 z)
  rw [hfw]
  congr 1
  apply UpperHalfPlane.ext
  rw [hw, coe_div2]
  ring

/-- `(g|S)(z) = (W₂ g)(z/2)/32`. -/
theorem slash_S_apply (g : CuspForm Γ₂ 10) (z : ℍ) :
    (⇑g ∣[(10 : ℤ)] S) z = W2 g (div2 z) / 32 := by
  have h := W2_apply g (div2 z)
  rw [← S_smul_eq_frickeGL_smul, coe_div2] at h
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [ModularForm.SL_slash_apply, ← h]
  have hd : denom S z = z := by simp [denom, ModularGroup.coe_S]
  rw [hd]
  field_simp
  ring

/-- `(g|ST)(z) = (W₂ g)((z + 1)/2)/32`. -/
theorem slash_ST_apply (g : CuspForm Γ₂ 10) (z : ℍ) :
    (⇑g ∣[(10 : ℤ)] (S * T)) z = W2 g (div2 (T • z)) / 32 := by
  rw [SlashAction.slash_mul, ModularForm.SL_slash_apply, slash_S_apply]
  have hd : denom T z = 1 := by simp [denom, ModularGroup.coe_T]
  rw [hd, one_zpow, mul_one]

/-- **The trace to level one vanishes**: `g(z) + ((W₂g)(z/2) + (W₂g)((z + 1)/2))/32 = 0`. -/
theorem trace_identity (g : CuspForm Γ₂ 10) (z : ℍ) :
    g z + (W2 g (div2 z) + W2 g (div2 (T • z))) / 32 = 0 := by
  have h := congrArg (fun F : CuspForm 𝒮ℒ 10 ↦ F z) (trace_eq_zero g)
  simp only [trace_apply, slash_S_apply, slash_ST_apply] at h
  have h0 : (0 : CuspForm 𝒮ℒ 10) z = 0 := rfl
  rw [h0] at h
  linear_combination h

theorem one_mem_strictPeriods_Γ₁ : (1 : ℝ) ∈ ((Gamma1 2).map (mapGL ℝ)).strictPeriods := by
  have h := Subgroup.strictWidthInfty_mem_strictPeriods (𝒢 := (Gamma1 2).map (mapGL ℝ))
  rwa [show ((Gamma1 2).map (mapGL ℝ)).strictWidthInfty = 1 from
    CongruenceSubgroup.strictWidthInfty_Gamma1 2] at h

/-- **`U₂ W₂ = −2⁴` on `S₁₀(Γ₀(2))`**: `a_{2n}(W₂ g) = −16 a_n(g)` for every `g` and `n`. -/
theorem coeff_W2_two_mul (g : CuspForm Γ₂ 10) (n : ℕ) :
    (qExpansion 1 (W2 g)).coeff (2 * n) = -16 * (qExpansion 1 g).coeff n := by
  set b : ℕ → ℂ := fun m ↦ (qExpansion 1 (W2 g)).coeff m with hb
  have key : ∀ z : ℍ, HasSum (fun n : ℕ ↦ (-(1 / 16) * b (2 * n)) •
      Function.Periodic.qParam 1 (z : ℂ) ^ n) (g z) := by
    intro z
    have h1 := ModularForm.hasSum_qExpansion (f := W2 g) one_pos one_mem_strictPeriods_Γ₁ (div2 z)
    have h2 := ModularForm.hasSum_qExpansion (f := W2 g) one_pos one_mem_strictPeriods_Γ₁
      (div2 (T • z))
    set ζ := cexp (π * I * z) with hζ
    have hq1 : Function.Periodic.qParam 1 (div2 z : ℂ) = ζ := by
      rw [Function.Periodic.qParam, coe_div2, hζ]
      congr 1
      push_cast
      ring
    have hq2 : Function.Periodic.qParam 1 (div2 (T • z) : ℂ) = -ζ := by
      rw [Function.Periodic.qParam, coe_div2, modular_T_smul, coe_vadd, hζ]
      have : 2 * ↑π * I * (((((1 : ℝ) : ℂ) + z) / 2)) / ((1 : ℝ) : ℂ) =
          π * I + π * I * z := by
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hq : Function.Periodic.qParam 1 (z : ℂ) = ζ ^ 2 := by
      rw [Function.Periodic.qParam, hζ, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hq1] at h1
    rw [hq2] at h2
    have hs := h1.add h2
    have hodd : ∀ m ∉ Set.range (fun n : ℕ ↦ 2 * n), b m * ζ ^ m + b m * (-ζ) ^ m = 0 := by
      intro m hm
      have hmo : Odd m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
        · exact absurd ⟨k, show 2 * k = m by omega⟩ hm
        · exact h
      rw [hmo.neg_pow]
      ring
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a c h ↦ by simpa using h
    have hs2 := (hinj.hasSum_iff hodd).mpr hs
    have hval : g z = -(1 / 32) * (W2 g (div2 z) + W2 g (div2 (T • z))) := by
      linear_combination trace_identity g z
    rw [hval]
    convert hs2.mul_left (-(1 / 32)) using 1
    funext n
    simp only [Function.comp_apply, smul_eq_mul, hq]
    rw [show (-ζ) ^ (2 * n) = (ζ ^ 2) ^ n by rw [pow_mul, neg_sq], ← pow_mul]
    ring
  have h := ModularFormClass.qExpansion_coeff_unique (f := g)
    (c := fun n ↦ -(1 / 16) * b (2 * n)) one_pos one_mem_strictPeriods_Γ₂ key n
  linear_combination (-16) * h

/-- **Atkin–Lehner at `2`, in coefficients**: if `W₂ g = w g` then `w a_{2n}(g) = −16 a_n(g)`. -/
theorem coeff_two_mul_of_W2_eq (g : CuspForm Γ₂ 10) (w : ℂ) (hw : W2 g = w • toΓ₁ g)
    (n : ℕ) : w * (qExpansion 1 g).coeff (2 * n) = -16 * (qExpansion 1 g).coeff n := by
  have h := coeff_W2_two_mul g n
  have hf : (⇑(W2 g) : ℍ → ℂ) = w • ⇑g := by rw [hw]; rfl
  rw [hf, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Γ₂, map_smul,
    smul_eq_mul] at h
  exact h

/-- A Fricke eigenvalue on `S₁₀(Γ₀(2))` is `±1`: `W₂` is an involution in even weight. -/
theorem sq_eq_one_of_W2_eq (g : CuspForm Γ₂ 10) (hg : g ≠ 0) (w : ℂ)
    (hw : W2 g = w • toΓ₁ g) : w ^ 2 = 1 := by
  have hinv := normalizedFrickeOperatorCusp_involutive (N := 2) (k := 10) (by decide) (toΓ₁ g)
  change normalizedFrickeOperatorCusp 10 (W2 g) = toΓ₁ g at hinv
  rw [hw, map_smul, show normalizedFrickeOperatorCusp 10 (toΓ₁ g) = W2 g from rfl, hw,
    smul_smul] at hinv
  have hg1 : toΓ₁ g ≠ 0 := fun h0 ↦ hg (CuspForm.restrict_injective _ (h0.trans
    (by ext; rfl)))
  have := smul_left_injective ℂ hg1 (hinv.trans (one_smul ℂ _).symm)
  simpa [sq] using this

/-- **Atkin–Lehner (1970), Theorem 3, for `S₁₀(Γ₀(2))`**: a normalized form `g` (`a₁ = 1`) with
`W₂ g = w g` has `a₂ = −2⁴ w`. -/
theorem atkinLehner_coeff_two (g : CuspForm Γ₂ 10) (w : ℂ) (hw : W2 g = w • toΓ₁ g)
    (h1 : (qExpansion 1 g).coeff 1 = 1) : (qExpansion 1 g).coeff 2 = -2 ^ 4 * w := by
  have hg : g ≠ 0 := by
    rintro rfl
    rw [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have hw2 := sq_eq_one_of_W2_eq g hg w hw
  have h := coeff_two_mul_of_W2_eq g w hw 1
  rw [h1, mul_one] at h
  linear_combination w * h - (qExpansion 1 g).coeff 2 * hw2

theorem W2_f2 : W2 f2 = (-1 : ℂ) • toΓ₁ f2 := normalizedFrickeOperatorCusp_f2

/-- **`a₂(f₂) = −2⁴ w₂ = 16`**, from the Fricke sign `w₂ = −1` and the trace to level one. -/
theorem atkinLehner_f2 : (qExpansion 1 f2).coeff 2 = -2 ^ 4 * (-1 : ℂ) :=
  atkinLehner_coeff_two f2 (-1) W2_f2 coeff_f2_one

/-- **`U₂ f₂ = 16 f₂`**: `a_{2n}(f₂) = 16 a_n(f₂)` for every `n`. -/
theorem coeff_f2_two_mul (n : ℕ) :
    (qExpansion 1 f2).coeff (2 * n) = 16 * (qExpansion 1 f2).coeff n := by
  linear_combination -(coeff_two_mul_of_W2_eq f2 (-1) W2_f2 n)

end TraceToLevelOne

end TauTrack.S73.LevelTwo
