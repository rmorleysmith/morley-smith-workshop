/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.NeumannSetzer.Descent
public import TauTrack.HeegnerDenom.HeckePackaging
public import TauTrack.HeegnerDenom.FrickeLight

/-!
# Uniform Strong Birch–Swinnerton-Dyer for the Neumann–Setzer family `N = u² + 64`

Combines the symbolic curves, 2-isogeny, 2-descent (`#Sel_{φ̂} ≤ 2`, `Ш[2] = ⊥`), torsion `2`,
Tamagawa numbers `(2, 1)`, and `a₂ ≢ 3 (mod p)` of `NeumannSetzer/Descent.lean` with
`HeegnerDenom/HeckePackaging.lean` and `IsogenyBSD/Transfer.lean`:

* `strongBSD_nsE2_of_nsE1`: transfers `rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ StrongBSD`
  from `nsE1 k` to `nsE2 k` with zero extra hypotheses.
* `strongBSD_neumannSetzer_family_of_chart` & `strongBSD_neumannSetzer_family`: proves Strong BSD
  for **both** `nsE1 k` and `nsE2 k`, taking only the true per-level inputs (modularity,
  `L(f, 1)/Ω`, the separating Fricke or Hecke Bézout chart, and `y_K` with `(h5)` saturation).
* `strongBSD_of_variableChange`: transports the full Strong BSD package across any `VariableChange ℚ`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve ModularForm NumberField
open TauCeti TauCeti.Isogeny TauCeti.ModularForm HeckeRing.GL2
open TauTrack.IsogenyBSD TauTrack.HeegnerDenom TauTrack.BSDBridge TauTrack.Manin.LevelN

namespace TauTrack.NeumannSetzer

attribute [local instance] isElliptic_nsE1 isElliptic_nsE2

/-- **Uniform 2-isogeny Strong BSD transfer `nsE1 k → nsE2 k`**: given rank 0, `Ш = ⊥`,
`BirchSwinnertonDyer`, and analytic continuation for `nsE1 k`, concludes the full Strong BSD
package for `nsE2 k` with zero extra hypotheses. -/
theorem strongBSD_nsE2_of_nsE1 {k : ℤ} {N : ℕ} [hN : Fact N.Prime]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64)
    (hrank₁ : Module.finrank ℤ (nsE1 k).toAffine.Point = 0)
    (hsha₁ : (nsE1 k).sha = ⊥)
    (hBSD₁ : (nsE1 k).BirchSwinnertonDyer)
    (hcont₁ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ (nsE1 k).LFunction) F Set.univ) :
    Module.finrank ℤ (nsE2 k).toAffine.Point = 0 ∧
      (nsE2 k).sha = ⊥ ∧
      (nsE2 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 k).toAffine := by
  have hidx : (Hom.ofIsogeny (isogeny_ns k hN_eq).dual).pointMapHom.range.index = 2 := by
    have h := index_range_dual_mul_card_torsion_of_deg_two_ns (isogeny_ns k hN_eq)
      (degree_isogeny_ns k hN_eq) hrank₁
    rw [card_torsion_nsE1 hN.out hN_eq, card_torsion_nsE2 hN.out hN_eq] at h
    omega
  refine strongBSD_target_of_isogeny_of_dual_selmer_le (isogeny_ns k hN_eq)
    (isGlobalMinimal_nsE1 hN_eq) (isGlobalMinimal_nsE2 hN_eq)
    hrank₁ hsha₁ hBSD₁ hcont₁
    (fun _ ↦ IsSepClosed.lift)
    (by rw [hidx]; exact card_selmerGroup_dual_isogeny_ns_le hN.out hN_eq _)
    (pullbackDifferential_isogeny_ns k hN_eq) ?_
  rw [realKummerRatio_isogeny_ns k hN_eq, tamagawaProduct_nsE1 hN_eq, tamagawaProduct_nsE2 hN_eq,
    card_torsion_nsE1 hN.out hN_eq, card_torsion_nsE2 hN.out hN_eq]
  norm_num

/-- **Uniform Strong BSD for the Neumann–Setzer family `N = (4k + 1)² + 64`** (via `ChartSeparation`,
accepting either a Fricke or Hecke Bézout chart at each odd prime): takes only the true per-level
inputs (modularity, `L(f, 1)/Ω`, the separating chart, and `y_K` with `(h5)` saturation) and proves
`rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD` for **both** `nsE1 k` and
`nsE2 k`. -/
theorem strongBSD_neumannSetzer_family_of_chart {k : ℤ} {N : ℕ} [hN : Fact N.Prime] [NeZero N]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64)
    (D : DenomBridge N (nsE1 k))
    (fr : D.base.FrickeRelation (-1))
    (hT₀ : fr.T₀ ≠ 0)
    (hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
      heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f)
    (htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
      (((nsCurve1 k).map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff ℓ)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (2 : ℝ) * (ModularForm.L two_pos D.base.f 1).re <
      (3 : ℝ) * (nsE1 k).minimalRealPeriod)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hsep : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ChartSeparation D fr hK p) :
    (Module.finrank ℤ (nsE1 k).toAffine.Point = 0 ∧
      (nsE1 k).sha = ⊥ ∧
      (nsE1 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 k).toAffine) ∧
    (Module.finrank ℤ (nsE2 k).toAffine.Point = 0 ∧
      (nsE2 k).sha = ⊥ ∧
      (nsE2 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 k).toAffine) := by
  obtain ⟨x₀, y₀, α, heq, hdy, hdx, hα_dvd, _, _⟩ := exists_nsCurve1_split_I2_node hN_eq
  have hΔ_abs : (nsCurve1 k).Δ.natAbs = N ^ 2 := by
    rw [Δ_nsCurve1 hN_eq, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  have hΔQ_neg : (nsE1 k).Δ < 0 := by
    change ((nsCurve1 k).map (algebraMap ℤ ℚ)).Δ < 0
    rw [map_Δ, Δ_nsCurve1 hN_eq]
    push_cast
    have hNp : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN.out.pos
    nlinarith
  have hord : addOrderOf fr.T₀ = 2 := by
    have hmem : fr.T₀ ∈ AddCommGroup.torsion (nsE1 k).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr fr.isOfFinAddOrder_T₀
    have hdvd : addOrderOf fr.T₀ ∣ 2 := by
      rw [← card_torsion_nsE1 hN.out hN_eq]
      have h := addOrderOf_dvd_natCard (⟨fr.T₀, hmem⟩ : AddCommGroup.torsion (nsE1 k).toAffine.Point)
      rwa [← AddSubgroup.addOrderOf_coe] at h
    have hne1 : addOrderOf fr.T₀ ≠ 1 :=
      fun h1 ↦ hT₀ (by simpa [h1] using addOrderOf_nsmul_eq_zero fr.T₀)
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hL_eq : ModularForm.L two_pos D.base.f 1 =
      (((nsE1 k).minimalRealPeriod / ((2 : ℕ) : ℝ) : ℝ) : ℂ) :=
    fr.L_one_eq_minimalRealPeriod_div_of_lt (isGlobalMinimal_nsE1 hN_eq) hΔQ_neg hL_pos hord (r := 3)
      (fun m hm hcop ↦ by
        have hodd : m % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
        omega)
      (by simpa using hL_lt)
  have h1 := strongBSD_of_prime_level_chart_separation (nsCurve1 k) (N := N) (m := 2)
    (ns_ne_two hN_eq) (by norm_num) hΔ_abs (isCoprime_c₄_Δ_nsCurve1 hN_eq)
    (fun {p} hp hndvd ↦ frobeniusTrace_nsCurve1_two_ne_three k hp
      (fun h ↦ hndvd (by simp [h])))
    x₀ y₀ α heq hdy hdx hα_dvd
    (tamagawaProduct_nsE1 hN_eq) (card_torsion_nsE1 hN.out hN_eq)
    D fr hhecke htraces hL_eq
    (fun {p} hp hdvd ↦ by
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by simpa [sq] using hdvd : p ∣ 2 ^ 2))
      subst hp2
      exact sha_torsionBy_two_nsE1 hN.out hN_eq)
    hK
    (fun {p} hp hndvd ↦ hsep hp (fun h ↦ hndvd (by simp [h])))
  have h2 := strongBSD_nsE2_of_nsE1 hN_eq h1.1 h1.2.1 h1.2.2.1 D.base.exists_isContinuationOn_univ
  exact ⟨h1, h2⟩

/-- **Headline Strong BSD theorem for the Neumann–Setzer family `N = (4k + 1)² + 64`** using a
Fricke–Bézout chart `bez` and class-number-one base point `base` with `(h5)` saturation. -/
theorem strongBSD_neumannSetzer_family {k : ℤ} {N : ℕ} [hN : Fact N.Prime] [NeZero N]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64)
    (D : DenomBridge N (nsE1 k))
    (fr : D.base.FrickeRelation (-1))
    (hT₀ : fr.T₀ ≠ 0)
    (bez : D.FrickeBezout fr)
    (hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
      heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f)
    (htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
      (((nsCurve1 k).map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff ℓ)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (2 : ℝ) * (ModularForm.L two_pos D.base.f 1).re <
      (3 : ℝ) * (nsE1 k).minimalRealPeriod)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (base : DenomBaseOne D fr bez K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ∀ Q : ((nsE1 k).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    (Module.finrank ℤ (nsE1 k).toAffine.Point = 0 ∧
      (nsE1 k).sha = ⊥ ∧
      (nsE1 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 k).toAffine) ∧
    (Module.finrank ℤ (nsE2 k).toAffine.Point = 0 ∧
      (nsE2 k).sha = ⊥ ∧
      (nsE2 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 k).toAffine) :=
  strongBSD_neumannSetzer_family_of_chart hN_eq D fr hT₀ hhecke htraces hL_pos hL_lt hK
    fun {_} hp hp2 ↦ ChartSeparation.fricke bez base (h5 hp hp2)

/-- **Light Strong BSD theorem for the Neumann–Setzer family `N = (4k + 1)² + 64`** using
`HeckeBaseOne` (conductor-1 base point requiring only `d₀ ∈ Kˣ`, no `df₀/u₀/v₀` evaluations)
via `strongBSD_of_prime_level_fricke_light`. -/
theorem strongBSD_neumannSetzer_family_light {k : ℤ} {N : ℕ} [hN : Fact N.Prime] [NeZero N]
    (hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64)
    (D : DenomBridge N (nsE1 k))
    (fr : D.base.FrickeRelation (-1))
    (hT₀ : fr.T₀ ≠ 0)
    (bez : D.FrickeBezout fr)
    (hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
      heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f)
    (htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
      (((nsCurve1 k).map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
        (qExpansion 1 D.base.f).coeff ℓ)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (2 : ℝ) * (ModularForm.L two_pos D.base.f 1).re <
      (3 : ℝ) * (nsE1 k).minimalRealPeriod)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (base : HeckeBaseOne D fr K hK)
    (h5 : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ∀ Q : ((nsE1 k).baseChange K).toAffine.Point, p • Q ≠ base.yK) :
    (Module.finrank ℤ (nsE1 k).toAffine.Point = 0 ∧
      (nsE1 k).sha = ⊥ ∧
      (nsE1 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE1 k).toAffine) ∧
    (Module.finrank ℤ (nsE2 k).toAffine.Point = 0 ∧
      (nsE2 k).sha = ⊥ ∧
      (nsE2 k).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 k).toAffine) := by
  obtain ⟨x₀, y₀, α, heq, hdy, hdx, hα_dvd, _, _⟩ := exists_nsCurve1_split_I2_node hN_eq
  have hΔ_abs : (nsCurve1 k).Δ.natAbs = N ^ 2 := by
    rw [Δ_nsCurve1 hN_eq, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  have hΔQ_neg : (nsE1 k).Δ < 0 := by
    change ((nsCurve1 k).map (algebraMap ℤ ℚ)).Δ < 0
    rw [map_Δ, Δ_nsCurve1 hN_eq]
    push_cast
    have hNp : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN.out.pos
    nlinarith
  have hord : addOrderOf fr.T₀ = 2 := by
    have hmem : fr.T₀ ∈ AddCommGroup.torsion (nsE1 k).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr fr.isOfFinAddOrder_T₀
    have hdvd : addOrderOf fr.T₀ ∣ 2 := by
      rw [← card_torsion_nsE1 hN.out hN_eq]
      have h := addOrderOf_dvd_natCard (⟨fr.T₀, hmem⟩ : AddCommGroup.torsion (nsE1 k).toAffine.Point)
      rwa [← AddSubgroup.addOrderOf_coe] at h
    have hne1 : addOrderOf fr.T₀ ≠ 1 :=
      fun h1 ↦ hT₀ (by simpa [h1] using addOrderOf_nsmul_eq_zero fr.T₀)
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hL_eq : ModularForm.L two_pos D.base.f 1 =
      (((nsE1 k).minimalRealPeriod / ((2 : ℕ) : ℝ) : ℝ) : ℂ) :=
    fr.L_one_eq_minimalRealPeriod_div_of_lt (isGlobalMinimal_nsE1 hN_eq) hΔQ_neg hL_pos hord (r := 3)
      (fun m hm hcop ↦ by
        have hodd : m % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
        omega)
      (by simpa using hL_lt)
  have h1 := strongBSD_of_prime_level_fricke_light (nsCurve1 k) (N := N) (m := 2)
    (ns_ne_two hN_eq) (by norm_num) hΔ_abs (isCoprime_c₄_Δ_nsCurve1 hN_eq)
    (fun {p} hp hndvd ↦ frobeniusTrace_nsCurve1_two_ne_three k hp
      (fun h ↦ hndvd (by simp [h])))
    x₀ y₀ α heq hdy hdx hα_dvd
    (tamagawaProduct_nsE1 hN_eq) (card_torsion_nsE1 hN.out hN_eq)
    D fr bez hhecke htraces hL_eq
    (fun {p} hp hdvd ↦ by
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by simpa [sq] using hdvd : p ∣ 2 ^ 2))
      subst hp2
      exact sha_torsionBy_two_nsE1 hN.out hN_eq)
    hK base
    (fun {p} hp hndvd ↦ h5 hp (fun h ↦ hndvd (by simp [h])))
  have h2 := strongBSD_nsE2_of_nsE1 hN_eq h1.1 h1.2.1 h1.2.2.1 D.base.exists_isContinuationOn_univ
  exact ⟨h1, h2⟩

/-- **Transport of the full Strong BSD package across any `VariableChange ℚ`**:
if `C • E₁ = E₂` and `E₁` satisfies `rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ StrongBSD` with
entire analytic continuation, then so does `E₂`. -/
theorem strongBSD_of_variableChange {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange ℚ) (hC : C • E₁ = E₂)
    (hrank : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha : E₁.sha = ⊥)
    (hBSD : E₁.BirchSwinnertonDyer)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ) :
    Module.finrank ℤ E₂.toAffine.Point = 0 ∧
      E₂.sha = ⊥ ∧
      E₂.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E₂.toAffine := by
  subst hC
  let φ : Isogeny E₁.toAffine (C • E₁).toAffine := variableChangeIsogeny C rfl
  have hrank₂ : Module.finrank ℤ (C • E₁).toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank
  have hsha₂ : (C • E₁).sha = ⊥ :=
    TauTrack.Index11.eq_bot_of_torsionBy_prime_eq_bot
      (TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (C • E₁).PointCoeff)
      (C • E₁).sha fun p _ ↦
      TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange C⁻¹
        (by rw [inv_smul_smul]) p (by
          rw [AddSubgroup.eq_bot_iff_forall]
          rintro ⟨x, hx⟩ _
          rw [hsha] at hx
          exact Subtype.ext hx)
  have hBSD₂ : (C • E₁).BirchSwinnertonDyer :=
    (WeierstrassCurve.VariableChange.birchSwinnertonDyer_smul_iff C E₁).mpr hBSD
  have : Finite (C • E₁).sha := by rw [hsha₂]; infer_instance
  have hcont₂ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ (C • E₁).LFunction) F Set.univ :=
    (exists_isContinuationOn_univ_iff_of_isogeny φ).mp hcont
  exact ⟨hrank₂, hsha₂, hBSD₂, strongBSD_of_birchSwinnertonDyer (C • E₁) hBSD₂ hcont₂⟩

end TauTrack.NeumannSetzer