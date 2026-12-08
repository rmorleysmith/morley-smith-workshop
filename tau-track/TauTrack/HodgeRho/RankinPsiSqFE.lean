import TauTrack.HodgeRho.PsiSqConductor
import TauTrack.S75.HeckeRayXi

/-!
# The functional equation of `L(f₁₆ ⊗ f₂₇, s)`

`L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)` over `K = ℚ(ζ₁₂)` (`RankinPsiSq.LRS`) is completed through
Hecke's theta inversion for the Grössencharakter `Ψ²` of conductor `(6)` (`PsiSqConductor`), in
the form of S75's class sum `heckeXi` (`S75/HeckeRayXi.lean`, imported read-only).

* `harmonicExponent_place1`, `harmonicExponent_place5`: the harmonic exponents `|−4 − 0| = 4` at
  `τ₁` and `|−2 − (−2)| = 0` at `τ₅`; `mellinConst_psiSq`: with `|d_K| = 144` and `N𝔣 = 1296`,
  **the Mellin constant is `432^s Γ_ℂ(s + 2) Γ_ℂ(s)`**, since `144 · 1296 = 432²`.
* `heckeEpsilon_psiSq`: `ε(Ψ²) = 0`, as `Ψ²` is ramified.
* `LambdaRS`: `Λ(s) = 432² Ξ_{Ψ²}(s − 2)`. **`Λ` is entire** (`differentiable_LambdaRS`) and
  **`Λ(s) = 432^s Γ_ℂ(s) Γ_ℂ(s − 2) L(f₁₆ ⊗ f₂₇, s)`** on `Re s > 3` (`LambdaRS_eq`).
* `conj_rsAF`, `conj_LambdaRS_conj`: the coefficients are real, so `conj Λ(s̄) = Λ(s)`.
* `LambdaRS_five_sub`: **the functional equation `Λ(5 − s) = W Λ(s)`**, with `W = rootNumberRS`
  S75's root number `heckeXiRoot`; `rootNumberRS_eq_one_or`: **`W = ±1`**, from the functional
  equation applied twice at `s = 4`, where `Λ(4) ≠ 0`.
* `LRSEntire`: `Λ(s) 432^{−s} Γ_ℂ(s)⁻¹ Γ_ℂ(s − 2)⁻¹`, **`L(f₁₆ ⊗ f₂₇, s)` continued to the whole
  plane** (`differentiable_LRSEntire`); `LRSEntire_eq`: **it is `LRS` on `Re s > 11/4`**, by the
  identity theorem across the edge `Re s = 3`; `LambdaRS_eq_LRSEntire`: `Λ = 432^s Γ_ℂ(s)
  Γ_ℂ(s − 2) L` wherever the two gamma values are finite.

Classical sources: E. Hecke, Math. Z. 6 (1920), 11–51; J. Neukirch, *Algebraic Number Theory*,
Chapter VII, §8, Theorem (8.5); R. A. Rankin, Proc. Cambridge Philos. Soc. 35 (1939), 351–372;
A. Selberg, Arch. Math. Naturvid. 43 (1940), 47–50; G. Shimura, Comm. Pure Appl. Math. 29
(1976), 783–804.
-/

noncomputable section

namespace TauTrack.HodgeRho.RankinPsiSqFE

open Complex NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions TauTrack.Grossen
open TauTrack.S75 TauTrack.S75.HeckeCone
open TauTrack.S69.CycloTwelve TauTrack.HodgeRho.PsiCross TauTrack.HodgeRho.RankinPsiSq
  TauTrack.HodgeRho.PsiSqIdelic
open scoped ComplexConjugate

/-! ### The archimedean data of `Ψ²` -/

theorem toHeckeCharacter_psiSqGross : psiSqGross.toHeckeCharacter = psiSqData.toHeckeCharacter :=
  rfl

theorem infinityType_psiSqGross : psiSqGross.infinityType = infTypeSq := psiSqData_infType

open scoped Classical in
/-- `ℚ(ζ₁₂)` has exactly the two complex places of `τ₁` and `τ₅`. -/
theorem univ_complexPlaces :
    (Finset.univ : Finset {w : InfinitePlace Kz // w.IsComplex}) = {place1, place5} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_pair place5_ne_place1.symm]
  exact nrComplexPlaces_Kz.symm

instance isEmpty_realPlaces : IsEmpty {w : InfinitePlace Kz // w.IsReal} :=
  ⟨fun w ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1) w.2⟩

/-- **The harmonic exponent at `τ₁` is `|−4 − 0| = 4`.** -/
theorem harmonicExponent_place1 : psiSqGross.harmonicExponent (place1 : InfinitePlace Kz) = 4 := by
  rw [Grossencharacter.harmonicExponent_of_isComplex _ place1.2, infinityType_psiSqGross]
  have hp : (place1 : InfinitePlace Kz) = InfinitePlace.mk tau1 := rfl
  rcases InfinitePlace.embedding_mk_eq tau1 with e | e <;> rw [hp, e]
  · rw [infTypeSq_tau1, infTypeSq_conj_tau1]
    rfl
  · rw [conjugate_conjugate, infTypeSq_tau1, infTypeSq_conj_tau1]
    rfl

/-- **The harmonic exponent at `τ₅` is `|−2 − (−2)| = 0`.** -/
theorem harmonicExponent_place5 : psiSqGross.harmonicExponent (place5 : InfinitePlace Kz) = 0 := by
  rw [Grossencharacter.harmonicExponent_of_isComplex _ place5.2, infinityType_psiSqGross]
  have hp : (place5 : InfinitePlace Kz) = InfinitePlace.mk tau5 := rfl
  rcases InfinitePlace.embedding_mk_eq tau5 with e | e <;> rw [hp, e]
  · rw [infTypeSq_tau5, infTypeSq_conj_tau5]
    rfl
  · rw [conjugate_conjugate, infTypeSq_tau5, infTypeSq_conj_tau5]
    rfl

/-- `144 ^ (s/2) · 1296 ^ (s/2) = 432 ^ s`. -/
theorem cpow_144_mul_cpow_1296 (s : ℂ) :
    ((144 : ℕ) : ℂ) ^ (s / 2) * ((1296 : ℕ) : ℂ) ^ (s / 2) = (432 : ℂ) ^ s := by
  rw [← natCast_mul_cpow,
    show ((144 : ℕ) : ℂ) * ((1296 : ℕ) : ℂ) = ((432 : ℕ) : ℂ) ^ (2 : ℕ) by norm_num,
    ← natCast_cpow_natCast_mul, Nat.cast_ofNat]
  congr 1
  push_cast
  ring

open scoped Classical in
/-- **The Mellin constant of `Ψ²`**: `|d_K| N𝔣 = 144 · 1296 = 432²`, harmonic exponents `4, 0`,
so `mellinConst = 432 ^ s Γ_ℂ(s + 2) Γ_ℂ(s)`. -/
theorem mellinConst_psiSq (s : ℂ) :
    mellinConst psiSqGross s = (432 : ℂ) ^ s * Gammaℂ (s + 2) * Gammaℂ s := by
  rw [mellinConst_eq, toHeckeCharacter_psiSqGross, absNorm_finiteConductor_psiSq, discr_Kz,
    univ_complexPlaces, Finset.prod_pair place5_ne_place1.symm, harmonicExponent_place1,
    harmonicExponent_place5, Finset.univ_eq_empty, Finset.prod_empty,
    show ((|(144 : ℤ)| : ℤ) : ℂ) = ((144 : ℕ) : ℂ) by norm_num]
  rw [← cpow_144_mul_cpow_1296]
  push_cast
  ring_nf

/-! ### Hecke's data -/

/-- A choice of Hecke's data for `Ψ²` (S75's `HeckeXiData`). -/
def psiSqXiData : HeckeXiData psiSqGross := Classical.choice (nonempty_heckeXiData psiSqGross)

/-- **`ε(Ψ²) = 0`**: `Ψ²` is ramified at `(6)`. -/
theorem heckeEpsilon_psiSq : psiSqGross.heckeEpsilon = 0 := by
  refine heckeEpsilon_eq_zero_of_finitePart_ne_top _ ?_
  rw [Grossencharacter.finitePart_conductor, toHeckeCharacter_psiSqGross, finiteConductor_psiSq]
  intro h
  have h6 := absNorm_six
  rw [h, Ideal.absNorm_top] at h6
  norm_num at h6

/-! ### The completed function -/

/-- **The completed `L`-function** `Λ(s) = 432² Ξ_{Ψ²}(s − 2)`. -/
def LambdaRS (s : ℂ) : ℂ := (432 : ℂ) ^ 2 * heckeXi psiSqGross psiSqXiData (s - 2)

/-- **`Λ` is entire.** -/
theorem differentiable_LambdaRS : Differentiable ℂ LambdaRS :=
  ((differentiable_heckeXi psiSqXiData heckeEpsilon_psiSq).comp
    (differentiable_id.sub_const 2)).const_mul _

/-- **`Λ(s) = 432^s Γ_ℂ(s) Γ_ℂ(s − 2) L(f₁₆ ⊗ f₂₇, s)`** on `Re s > 3`. -/
theorem LambdaRS_eq {s : ℂ} (hs : 3 < s.re) :
    LambdaRS s = (432 : ℂ) ^ s * Gammaℂ s * Gammaℂ (s - 2) * LRS s := by
  have hs' : 1 < (s - 2).re := by
    rw [sub_re, show (2 : ℂ).re = 2 from rfl]
    linarith
  rw [LambdaRS, heckeXi_eq_of_one_lt_re _ _ hs', toHeckeCharacter_psiSqGross,
    LSeries_unitaryIdealWeight_psiSq hs', mellinConst_psiSq, sub_add_cancel,
    cpow_sub _ _ (by norm_num : (432 : ℂ) ≠ 0), cpow_ofNat]
  field_simp

/-! ### Reality -/

theorem conj_chiTwelve (n : ℕ) : conj (chiTwelve (n : ZMod 12)) = chiTwelve (n : ZMod 12) := by
  by_cases h : n.Coprime 12
  · rw [chiTwelve_of_coprime h, chiFour_natCast, chiThree_natCast, map_mul, map_intCast,
      map_intCast]
  · rw [chiTwelve_of_not_coprime h, map_zero]

theorem conj_sqChiAF (n : ℕ) : conj (sqChiAF n) = sqChiAF n := by
  by_cases h : ∃ m, m ^ 2 = n
  · obtain ⟨m, rfl⟩ := h
    rw [sqChiAF_sq, map_mul, conj_chiTwelve, map_pow, Complex.conj_natCast]
  · rw [sqChiAF, TauTrack.sqLift_of_not_sq _ h, map_zero]

theorem conj_abAF (n : ℕ) : conj (abAF n) = abAF n := by
  rw [abAF_apply, map_mul, map_intCast, map_intCast]

/-- **The coefficients of `L(f₁₆ ⊗ f₂₇, s)` are real.** -/
theorem conj_rsAF (n : ℕ) : conj (rsAF n) = rsAF n := by
  rw [rsAF, ArithmeticFunction.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, conj_sqChiAF, conj_abAF]

/-- `conj L(s̄) = L(s)` on `Re s > 3`. -/
theorem conj_LRS_conj {s : ℂ} (hs : 3 < s.re) : conj (LRS (conj s)) = LRS s := by
  have hs' : 3 < (conj s).re := by rwa [conj_re]
  rw [← (hasSum_rsAF hs').LSeries_eq, ← (hasSum_rsAF hs).LSeries_eq]
  have h := TauCeti.LSeries.LSeries_star (fun n ↦ rsAF n) (conj s)
  have hf : (star fun n ↦ rsAF n) = fun n ↦ rsAF n := funext fun n ↦ conj_rsAF n
  rw [conj_conj, hf] at h
  rw [h]
  rfl

theorem conj_LambdaRS_conj_of_three_lt {s : ℂ} (hs : 3 < s.re) :
    conj (LambdaRS (conj s)) = LambdaRS s := by
  have hs' : 3 < (conj s).re := by rwa [conj_re]
  have h432 := conj_natCast_cpow_conj 432 s
  rw [Nat.cast_ofNat] at h432
  have g1 : conj (Gammaℂ (conj s)) = Gammaℂ s := by rw [← Gammaℂ_conj, conj_conj]
  have g2 : conj (Gammaℂ (conj s - 2)) = Gammaℂ (s - 2) := by
    rw [← Gammaℂ_conj, map_sub, conj_conj, map_ofNat]
  rw [LambdaRS_eq hs', LambdaRS_eq hs, map_mul, map_mul, map_mul, conj_LRS_conj hs, h432, g1, g2]

theorem isOpen_three_lt_re : IsOpen {z : ℂ | 3 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem four_mem_three_lt_re : (4 : ℂ) ∈ {z : ℂ | 3 < z.re} := by
  show (3 : ℝ) < (4 : ℂ).re
  norm_num

/-- **`Λ` is real on the real axis**: `conj Λ(s̄) = Λ(s)`. -/
theorem conj_LambdaRS_conj (s : ℂ) : conj (LambdaRS (conj s)) = LambdaRS s := by
  have hF := differentiable_LambdaRS
  have hG : Differentiable ℂ fun s ↦ conj (LambdaRS (conj s)) := by
    intro z
    have h := (hF (conj z)).conj_conj
    rw [conj_conj] at h
    exact h
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hG.analyticAt z)
    (fun z _ ↦ hF.analyticAt z) (z₀ := 4) (by
      filter_upwards [isOpen_three_lt_re.mem_nhds four_mem_three_lt_re] with z hz
      exact conj_LambdaRS_conj_of_three_lt hz)
  exact congrFun heq s

/-! ### The functional equation -/

/-- **The root number** `W = W(Ψ²)`, S75's `heckeXiRoot`. -/
def rootNumberRS : ℂ := heckeXiRoot psiSqGross psiSqXiData

/-- **The functional equation** `Λ(5 − s) = W Λ(s)`. -/
theorem LambdaRS_five_sub (s : ℂ) : LambdaRS (5 - s) = rootNumberRS * LambdaRS s := by
  have h := heckeXi_one_sub psiSqXiData heckeEpsilon_psiSq (s - 2)
  rw [show (1 : ℂ) - (s - 2) = 5 - s - 2 by ring] at h
  rw [← conj_LambdaRS_conj s, LambdaRS, LambdaRS, h, rootNumberRS,
    show conj (s - 2) = conj s - 2 by rw [map_sub, map_ofNat], map_mul, map_pow,
    show conj (432 : ℂ) = 432 from map_ofNat _ _]
  ring

theorem LambdaRS_four_ne_zero : LambdaRS 4 ≠ 0 := by
  rw [LambdaRS_eq (by norm_num)]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (LRS_ne_zero (by norm_num))
  · exact cpow_ne_zero_iff.mpr (.inl (by norm_num))
  · exact Gammaℂ_ne_zero_of_re_pos (by norm_num)
  · exact Gammaℂ_ne_zero_of_re_pos (by norm_num)

/-- **`W = ±1`**: apply the functional equation twice at `s = 4`, where `Λ(4) ≠ 0`. -/
theorem rootNumberRS_eq_one_or : rootNumberRS = 1 ∨ rootNumberRS = -1 := by
  have h1 := LambdaRS_five_sub 4
  have h4 := LambdaRS_five_sub 1
  norm_num at h1 h4
  rw [h1] at h4
  refine mul_self_eq_one_iff.mp (mul_right_cancel₀ LambdaRS_four_ne_zero ?_)
  rw [one_mul, mul_assoc, ← h4]

/-! ### The continuation of `L` -/

/-- **`L(f₁₆ ⊗ f₂₇, s)` on the whole plane**: `Λ(s) · 432^{−s} Γ_ℂ(s)⁻¹ Γ_ℂ(s − 2)⁻¹`. -/
def LRSEntire (s : ℂ) : ℂ :=
  LambdaRS s * ((432 : ℂ) ^ (-s) * (Gammaℂ s)⁻¹ * (Gammaℂ (s - 2))⁻¹)

/-- **The continuation is entire.** -/
theorem differentiable_LRSEntire : Differentiable ℂ LRSEntire := by
  have h1 : Differentiable ℂ fun s : ℂ ↦ (432 : ℂ) ^ (-s) := fun s ↦
    (differentiableAt_id.neg).const_cpow (.inl (by norm_num))
  have h2 : Differentiable ℂ fun s : ℂ ↦ (Gammaℂ (s - 2))⁻¹ :=
    differentiable_Gammaℂ_inv.comp (differentiable_id.sub_const 2)
  exact differentiable_LambdaRS.mul ((h1.mul differentiable_Gammaℂ_inv).mul h2)

theorem LRSEntire_eq_of_three_lt {s : ℂ} (hs : 3 < s.re) : LRSEntire s = LRS s := by
  have hC := Gammaℂ_ne_zero_of_re_pos (s := s) (by linarith)
  have hC2 := Gammaℂ_ne_zero_of_re_pos (s := s - 2) (by rw [sub_re]; norm_num; linarith)
  have hA : (432 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [LRSEntire, LambdaRS_eq hs, cpow_neg]
  field_simp

/-- **The continuation is `L(f₁₆ ⊗ f₂₇, s)` on `Re s > 11/4`**, where `LRS` is holomorphic. -/
theorem LRSEntire_eq {s : ℂ} (hs : 11 / 4 < s.re) : LRSEntire s = LRS s := by
  have hU : IsOpen {z : ℂ | 11 / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ LRSEntire {z : ℂ | 11 / 4 < z.re} :=
    differentiable_LRSEntire.differentiableOn.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ LRS {z : ℂ | 11 / 4 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
    exact (differentiableAt_LRS hz).differentiableWithinAt
  have h4 : (4 : ℂ) ∈ {z : ℂ | 11 / 4 < z.re} := by
    show (11 / 4 : ℝ) < (4 : ℂ).re
    norm_num
  refine hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt _).isPreconnected
    h4 ?_ hs
  filter_upwards [isOpen_three_lt_re.mem_nhds four_mem_three_lt_re] with z hz
  exact LRSEntire_eq_of_three_lt hz

/-- **`Λ(s) = 432^s Γ_ℂ(s) Γ_ℂ(s − 2) L(s)` for the continuation `L`**, wherever the two gamma
values are finite (in Lean, nonzero). -/
theorem LambdaRS_eq_LRSEntire {s : ℂ} (h0 : Gammaℂ s ≠ 0) (h2 : Gammaℂ (s - 2) ≠ 0) :
    LambdaRS s = (432 : ℂ) ^ s * Gammaℂ s * Gammaℂ (s - 2) * LRSEntire s := by
  have hA : (432 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [LRSEntire, cpow_neg]
  field_simp

end TauTrack.HodgeRho.RankinPsiSqFE
