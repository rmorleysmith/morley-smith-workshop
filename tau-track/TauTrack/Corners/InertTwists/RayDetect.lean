/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrescribedSites

/-!
# Detection in a prescribed Frobenius class

Adapt the finite-field-of-definition and localization argument of
KolyvaginDeep/ChebotarevDeep.exists_kolyvaginPlacePow_ordExp_eq_pair
(Kolyvagin, Gross and McCallum). Separate the choice of prime,
so a ray condition can be imposed over a second field.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {k : Type} [Field k] [NumberField k]

/-- A condition that can be imposed together with any finite Galois
restriction of the chosen element, avoiding any finite list. -/
def Realizes (σ : AbsoluteGaloisGroup k) (A : HeightOneSpectrum (𝓞 k) → Prop) : Prop :=
  ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] [IsGalois k M]
    [NumberField M] (B : Set (HeightOneSpectrum (𝓞 k))), B.Finite →
      ∃ v ∈ Chebotarev.frobeniusPrimeSet k M (ConjClasses.mk (M.val.restrictNormalHom σ)),
        v ∉ B ∧ A v

variable {K : Type} [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  {p N : ℕ} [hp : Fact p.Prime]

set_option quotPrecheck false
local notation "T" => (W⁄K).TorsionCoeff (p ^ N)

theorem realize_detection (hN : 1 ≤ N) (hK : Module.finrank k K = 2)
    {σ : AbsoluteGaloisGroup k} (hσN : σ ∉ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff (p ^ N), σ • σ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, σ • P ≠ δ • P)
    (z : Z1 (AbsoluteGaloisGroup K) T)
    (hσσ : σ * σ ∈ σ₀.fieldRange.fixingSubgroup)
    (reading : (z : AbsoluteGaloisGroup K → T)
      ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨σ*σ,hσσ⟩) ≠ 0)
    {A : HeightOneSpectrum (𝓞 k) → Prop} (choose : Realizes σ A) :
    ∃ ℓ : KolyvaginPlacePow K W p N, A ℓ.v ∧ locAtPow W p N ℓ (z : H1 _ _) ≠ 0 := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  have hNnormal : (σ₀.fieldRange.fixingSubgroup).Normal := inferInstance
  have hp0 : (p : ℕ) ≠ 0 := hp.out.ne_zero
  have hpN0 : (p ^ N : ℕ) ≠ 0 := pow_ne_zero N hp0
  have hpNK : IsUnit ((p ^ N : ℕ) : K) := (Nat.cast_ne_zero.2 hpN0).isUnit
  -- The finite Galois field `M`.
  obtain ⟨M, hMfin, hMgal, hM⟩ := exists_isGalois_forall_mem_fixingSubgroup_pow σ₀ W z z
  have : NumberField M := NumberField.of_module_finite k M
  have hMP : ∀ g ∈ M.fixingSubgroup, ∀ P : W.TorsionCoeff (p ^ N), g • P = P := fun g hg P ↦ by
    obtain ⟨hgN, htk, -, -⟩ := hM g hg
    have := coe_smul_eq_self_of_smul_eq_self σ₀ W (p ^ N) (smul_eq_self_of_mem_torsionKernel htk) P
    simpa [e] using this
  -- Avoid places above `p`, and places ramified in `K` or `M`.
  set q₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
  set Bad : Set (HeightOneSpectrum (𝓞 k)) := HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 k) {q₀} ∪
    (ramifiedSupport k K : Set _) ∪ (ramifiedSupport k M : Set _)
  have hBad : Bad.Finite := ((HeightOneSpectrum.primesAbove_finite _ _
    (Set.finite_singleton q₀)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  obtain ⟨v, hvC, hvBad,hA⟩ := choose M Bad hBad
  obtain ⟨hur, hart⟩ := Chebotarev.mem_frobeniusPrimeSet_iff.1 hvC
  simp only [Bad, Set.mem_union, not_or] at hvBad
  obtain ⟨⟨hvp, hvK⟩, hvM⟩ := hvBad
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (B := 𝓞 K) v
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.1 hw
  set Φ := frobLift (v.adicCompletion k)
  set ι := sepLocalization σ₀ v w
  set X := absoluteGaloisGroupMap ι Φ
  have hconjM : IsConj (M.val.restrictNormalHom σ) (M.val.restrictNormalHom X) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hart]
    exact artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap M.val v hur ι
      (mk_frobLift _)
  obtain ⟨c, hc⟩ := isConj_iff.1 hconjM
  obtain ⟨g₀, hg₀⟩ := M.val.restrictNormalHom_surjective c
  obtain ⟨g, hgN, hgX⟩ : ∃ g ∈ σ₀.fieldRange.fixingSubgroup,
      M.val.restrictNormalHom (g * σ * g⁻¹) = M.val.restrictNormalHom X := by
    by_cases h0 : g₀ ∈ σ₀.fieldRange.fixingSubgroup
    · exact ⟨g₀, h0, by rw [map_mul, map_mul, map_inv, hg₀, hc]⟩
    · refine ⟨g₀ * σ, (Subgroup.mul_mem_iff_of_index_two
        (index_fixingSubgroup_fieldRange σ₀ hK)).2 (iff_of_false h0 hσN), ?_⟩
      rw [show g₀ * σ * σ * (g₀ * σ)⁻¹ = g₀ * σ * g₀⁻¹ by group, map_mul, map_mul, map_inv, hg₀,
        hc]
  set Y := g * σ * g⁻¹ with hY_def
  have hXY : X⁻¹ * Y ∈ M.fixingSubgroup := mem_fixingSubgroup_of_restrictNormalHom_eq M hgX.symm
  have hXXYY : (Y * Y)⁻¹ * (X * X) ∈ M.fixingSubgroup :=
    mem_fixingSubgroup_of_restrictNormalHom_eq M
      (by rw [map_mul _ Y Y, map_mul _ X X, hgX])
  -- Actions on `E[p^N]` (and hence on `E[p]`).
  have hYP : ∀ P : W.TorsionCoeff (p ^ N), Y • P = g • σ • g⁻¹ • P := fun P ↦ by
    rw [hY_def, mul_smul, mul_smul]
  have hXP : ∀ P : W.TorsionCoeff (p ^ N), X • P = Y • P := fun P ↦ by
    have h := hMP _ hXY P
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h.symm
  have hσσP : ∀ P : W.TorsionCoeff (p ^ N), (σ * σ) • P = P := fun P ↦ by
    rw [mul_smul, hτ2]
  have hXXP : ∀ P : W.TorsionCoeff (p ^ N), (X * X) • P = P := fun P ↦ by
    rw [mul_smul, hXP, hXP, hYP, hYP, inv_smul_smul, hτ2, smul_inv_smul]
  have hdvd1 : p ∣ p ^ N := by simpa using Nat.pow_dvd_pow p hN
  have hXP_p : ∀ P : W.TorsionCoeff p, X • P = g • σ • g⁻¹ • P := fun P ↦ by
    apply torsionCoeffCastIncl_injective W hdvd1
    rw [torsionCoeffCastIncl_smul, hXP, hYP,
      ← torsionCoeffCastIncl_smul, ← torsionCoeffCastIncl_smul, ← torsionCoeffCastIncl_smul]
  -- Local degrees.
  have hurK : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    NumberField.isUnramifiedAway_ramifiedSupport (K := k) (L := K) v hvK w.asIdeal
  have : IsUnramified (v.adicCompletion k) (w.adicCompletion K) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have he : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1 :=
    IsUnramified.ramificationIndex_eq_one
  have hXN : X ∉ σ₀.fieldRange.fixingSubgroup := fun h ↦ by
    have hY : Y ∉ σ₀.fieldRange.fixingSubgroup := fun hY ↦
      hσN (by simpa [hY_def, mul_assoc] using hNnormal.conj_mem _ hY g⁻¹)
    obtain ⟨hn, -⟩ := hM _ hXY
    exact hY (by simpa using mul_mem h hn)
  have hf := inertiaDegree_eq_two σ₀ v w hK he hXN
  have hΦ := mk_frobLift (v.adicCompletion k)
  have hΦN := mul_self_mem_fixingSubgroup (localEmb v w) he hf hΦ
  -- Torsion along embeddings.
  have hpNk : IsUnit ((p ^ N : ℕ) : k) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hpNkv : IsUnit ((p ^ N : ℕ) : v.adicCompletion k) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hpNKw : IsUnit ((p ^ N : ℕ) : w.adicCompletion K) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hbijι := torsionCoeffBaseChange_bijective_of_isUnit W ι hpNk hpNkv
  have hbijτ := torsionCoeffBaseChange_bijective_of_isUnit (W⁄K) (localization w) hpNK hpNKw
  have hfrob_sq : ∀ P : (W⁄(v.adicCompletion k)).TorsionCoeff (p ^ N), Φ • Φ • P = P := by
    intro P
    obtain ⟨Q, rfl⟩ := hbijι.2 P
    rw [← torsionCoeffBaseChange_smul, ← torsionCoeffBaseChange_smul, ← mul_smul, hXXP]
  have hfrob_ne : ∀ δ : ZMod p, δ * δ = 1 →
      ∃ P : (W⁄(v.adicCompletion k)).TorsionCoeff p, Φ • P ≠ δ • P := by
    intro δ hδ
    obtain ⟨Q₀, hQ₀⟩ := hτne δ hδ
    refine ⟨W.torsionCoeffBaseChange ι p (g • Q₀), fun h ↦ hQ₀ ?_⟩
    have hlin : W.torsionCoeffBaseChange ι p (δ • (g • Q₀)) =
        δ • W.torsionCoeffBaseChange ι p (g • Q₀) :=
      ((W.torsionCoeffBaseChange ι p).toZModLinearMap p).map_smul δ _
    rw [← torsionCoeffBaseChange_smul, ← hlin] at h
    have h2 := torsionCoeffBaseChange_injective W ι p h
    rw [hXP_p, inv_smul_smul] at h2
    have hcomm : g • (δ • Q₀) = δ • (g • Q₀) :=
      ((DistribSMul.toAddMonoidHom (W.TorsionCoeff p) g).toZModLinearMap p).map_smul δ Q₀
    rw [← hcomm] at h2
    exact smul_left_cancel g h2
  have hnot_dvd :
      ¬ ((Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w) : ℕ) ∣ p) := by
    intro hdvd
    have hunder : HeightOneSpectrum.under (𝓞 ℚ) w = HeightOneSpectrum.under (𝓞 ℚ) v := by
      rw [← HeightOneSpectrum.under_under (𝓞 k) w, hw]
    have hℓ := (Nat.prime_dvd_prime_iff_eq
      (Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w)).prop hp.out).1 hdvd
    apply hvp
    rw [HeightOneSpectrum.mem_primesAbove_iff, Set.mem_singleton_iff, ← hunder]
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (hℓ.trans (congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.out⟩)).symm)
  -- Local inertia lands in `G_M`.
  have hI : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
      ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff (p ^ N), i • P = P := fun i hi ↦
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ (by
      have hi' : (absoluteGaloisGroupEquivFixingSubgroup _ _ (localEmb v w) i :
          AbsoluteGaloisGroup (v.adicCompletion k)) ∈
            separableClosureInertiaSubgroup (v.adicCompletion k) := by
        rw [← absoluteGaloisGroupMap_sepEquiv]
        exact AlgHom.map_absoluteGaloisGroupMap_separableClosureInertiaSubgroup_le _ ⟨i, hi, rfl⟩
      have hM' :=
        IntermediateField.absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport
          M v hvM ι hi'
      rw [absoluteGaloisGroupMap_ι_eq σ₀ (localEmb v w) (localization w) ι
        (sepLocalization_spec σ₀ v w) i] at hM'
      obtain ⟨_, htk, -⟩ := hM _ hM'
      simp only [Subtype.coe_eta, ContinuousMulEquiv.symm_apply_apply] at htk
      exact smul_eq_self_of_mem_torsionKernel htk)
  let ℓ : KolyvaginPlacePow K W p N :=
    { v := v, w := w, isKolyvagin := ⟨he, hf, hnot_dvd, hI, hfrob_sq, hfrob_ne⟩ }
  -- Frobenius of `K_w` and its image `X²`.
  set fs := frobSq (localEmb v w) Φ hΦN
  have hfsX : (e (absoluteGaloisGroupMap (localization w) fs) : AbsoluteGaloisGroup k) = X * X := by
    rw [← absoluteGaloisGroupMap_ι_eq σ₀ (localEmb v w) (localization w) ι
      (sepLocalization_spec σ₀ v w) fs, coe_frobSq, map_mul]
  have hXXN : X * X ∈ σ₀.fieldRange.fixingSubgroup := hfsX ▸ (e _).2
  have hfs_eq : absoluteGaloisGroupMap (localization w) fs = e.symm ⟨X * X, hXXN⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hfsX
  have hgP : ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff (p ^ N), fs • P = P :=
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ
      (smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun Q ↦ by rw [hfsX, hXXP])
  -- `z(X²) = a • z(σ²)`.
  set a := e.symm ⟨g, hgN⟩
  have hσσt : ∀ m : (W⁄K).TorsionCoeff (p ^ N), e.symm ⟨σ * σ, hσσ⟩ • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun P ↦ by
      simp only [e, ContinuousMulEquiv.apply_symm_apply]
      exact hσσP P
  have hval : ∀ z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)),
      (∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨g', hg'N⟩) = 0) →
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨X * X, hXXN⟩) =
        a • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨σ * σ, hσσ⟩) := by
    intro z hzM
    obtain ⟨hmN, -⟩ := hM _ hXXYY
    have hYYN : Y * Y ∈ σ₀.fieldRange.fixingSubgroup := by
      have : Y * Y = g * (σ * σ) * g⁻¹ := by rw [hY_def]; group
      rw [this]
      exact hNnormal.conj_mem _ hσσ g
    have hdec : e.symm ⟨X * X, hXXN⟩ = e.symm ⟨Y * Y, hYYN⟩ * e.symm ⟨_, hmN⟩ := by
      apply e.injective
      apply Subtype.ext
      simp only [map_mul, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul]
      group
    have hconj : e.symm ⟨Y * Y, hYYN⟩ = a * e.symm ⟨σ * σ, hσσ⟩ * a⁻¹ := by
      apply e.injective
      apply Subtype.ext
      simp only [a, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, hY_def]
      group
    rw [hdec, (mem_Z1_iff.1 z.2).2, hzM _ hXXYY hmN, smul_zero, zero_add, hconj,
      apply_conj_of_smul_eq_self z hσσt]
  have hzM (g') (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup) :
      (z : AbsoluteGaloisGroup K → T) (e.symm ⟨g',hg'N⟩) = 0 := (hM g' hg').choose_spec.2.1
  refine ⟨ℓ,hA,?_⟩
  intro van
  change (W⁄K).torsionRes (localization w) (p ^ N) (z : H1 _ _) = 0 at van
  have gone := congrArg (evalH1 fs hgP) van
  rw [evalH1_torsionRes,hfs_eq,hval z hzM,map_zero] at gone
  exact reading ((smul_eq_zero_iff_eq a).mp
    (torsionCoeffBaseChange_injective (W⁄K) (localization w) (p ^ N)
      (gone.trans (map_zero _).symm)))

end TauTrack.Corners.InertTwists
