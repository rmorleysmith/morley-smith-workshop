module

public import TauTrack.Kolyvagin.FrobeniusValue
public import TauTrack.Kolyvagin.ChebotarevField
public import TauTrack.Kolyvagin.KolyvaginPrime
public import TauTrack.Kolyvagin.UnramifiedEvaluation
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.FieldTheory.Galois.Restriction

/-!
# Kolyvagin's choice of auxiliary primes

Let `K/k` be a quadratic extension of number fields embedded in `kˢ` by `σ₀`, `E/k` an elliptic
curve, `p` an odd prime with `ρ̄_p` surjective over `k`, and `τ ∈ G_k \ G_K` with `τ²` trivial on
`E[p]` and `τ` neither `1` nor `−1` on `E[p]` (complex conjugation for `k = ℚ`, `K` imaginary).

A **Kolyvagin place** (`KolyvaginPlace`) is a pair `w | v` of finite places, `w` unramified of
residue degree `2` over `v`, with residue characteristic prime to `p`, inertia of `K_w` trivial on
`E[p]`, and a Frobenius `Φ` of `k_v` acting on `E[p]` as an involution that is neither `1` nor
`−1` (`IsKolyvaginPlace`). These are the conditions under which the localization at `w` carries
the Lagrangian structure of `TauTrack.Kolyvagin.lagrangianInvolution_galoisConjOf`.

**Theorem** (`exists_kolyvaginPlace_localization_eq_zero_iff`). Let `z₁, z₂` be cocycles whose
classes in `H¹(K, E[p])` are linearly independent eigenvectors of `τ`, with eigenvalues `δ₁, δ₂`.
For any `y₁, y₂ ∈ E[p]` and any finite set `B` of places of `k`, there is a Kolyvagin place `w | v`
with `v ∉ B` such that the localization of `[zᵢ]` at `w` vanishes exactly when
`yᵢ + δᵢ T yᵢ = 0`, where `T` is the action of `τ`.

**Corollaries** (`exists_kolyvaginPlace_localization_ne_zero_ne_zero`,
`exists_kolyvaginPlace_localization_ne_zero_eq_zero`). For two linearly independent eigenclasses
`c₁, c₂` of `τ` and a finite set of places, there are Kolyvagin places outside it with both
localizations nonzero, and with the first nonzero and the second zero. Since `τ` is neither `1`
nor `−1` on `E[p]`, the value `y + δ T y` can be made nonzero, and `y = 0` makes it zero.

## The argument

1. *The element `σ`.* By the joint image (`exists_mem_torsionKernel_apply_mul_self`) there is
   `u ∈ G_{K(E[p])}` with `zᵢ((τu)²) = yᵢ + δᵢ T yᵢ`. Put `σ = τu`.
2. *The field `M`.* A finite Galois `M/k` with `G_M ⊆ G_{K(E[p])}` and `zᵢ = 0` on `G_M`
   (`exists_isGalois_forall_mem_fixingSubgroup`).
3. *Chebotarev.* Infinitely many `v` are unramified in `M` with Artin class that of `σ|_M`
   (Tau Ceti's `infinite_frobeniusPrimeSet`); discard `B`, the places ramified in `K` or `M`, and
   those above `p`. For the image `X` in `G_k` of a Frobenius of `k_v`, the restriction `X|_M` is
   conjugate to `σ|_M` (`artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap`), by an
   element that may be taken in `G_K`: if `g` conjugates, so does `gσ`.
4. *Local conditions.* `X ∉ G_K`, so `f(K_w/k_v) = 2` (`inertiaDegree_eq_two`); `X` acts on
   `E[p]` as a conjugate of `τ`; local inertia lands in `G_M` (Tau Ceti's
   `absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport`), so it is trivial on
   `E[p]` and the localized classes are unramified.
5. *Values.* The localization of `[zᵢ]` evaluated at the Frobenius `Φ²` of `K_w` is `zᵢ(X²)`, a
   translate by `G_K` of `zᵢ(σ²)`; an unramified class vanishes exactly when that value does
   (`eq_zero_of_mem_unramified_of_evalH1_eq_zero`).

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §9.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel
  IsDedekindDomain NumberField
open scoped AdicCompletionExtension

section Place

variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
  (W : WeierstrassCurve k) (p : ℕ) [Fact p.Prime]

/-- **The local conditions at a Kolyvagin place** `w | v`. -/
structure IsKolyvaginPlace (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver v.asIdeal] : Prop where
  ramificationIndex_eq : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1
  inertiaDegree_eq : inertiaDegree (v.adicCompletion k) (w.adicCompletion K) = 2
  not_dvd : ¬ ((Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w) : ℕ) ∣ p)
  inertia : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
    ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff p, i • P = P
  frob_sq : ∀ P : (W⁄(v.adicCompletion k)).TorsionCoeff p,
    frobLift (v.adicCompletion k) • frobLift (v.adicCompletion k) • P = P
  frob_ne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : (W⁄(v.adicCompletion k)).TorsionCoeff p,
    frobLift (v.adicCompletion k) • P ≠ δ • P

/-- **A Kolyvagin place**: a place `w` of `K` over a place `v` of `k` satisfying
`IsKolyvaginPlace`. -/
structure KolyvaginPlace where
  /-- The place of `k`. -/
  v : HeightOneSpectrum (𝓞 k)
  /-- The place of `K` above it. -/
  w : HeightOneSpectrum (𝓞 K)
  [liesOver : w.asIdeal.LiesOver v.asIdeal]
  isKolyvagin : IsKolyvaginPlace K W p v w

attribute [instance] KolyvaginPlace.liesOver

end Place

section Step

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  (p : ℕ) [Fact p.Prime]

omit [NumberField k] [NumberField K] [Algebra k K] [IsGalois k K] [W.IsElliptic] [Fact p.Prime] in
/-- An element of `G_k` with trivial restriction to `M` fixes `M`. -/
theorem mem_fixingSubgroup_of_restrictNormalHom_eq (M : IntermediateField k (SeparableClosure k))
    [Normal k M] {g h : AbsoluteGaloisGroup k}
    (hgh : M.val.restrictNormalHom g = M.val.restrictNormalHom h) :
    g⁻¹ * h ∈ M.fixingSubgroup := by
  have h1 : g⁻¹ * h ∈ M.val.restrictNormalHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
  rwa [AlgHom.ker_restrictNormalHom, fieldRange_val] at h1

/-- **The core of the Chebotarev step.** For cocycles `z₁, z₂` whose classes are linearly
independent eigenvectors of `τ`, any `y₁, y₂ ∈ E[p]` and any finite set `B` of places of `k`, some
Kolyvagin place `w | v` with `v ∉ B` has: the localization of `[zᵢ]` at `w` vanishes if and only if
`yᵢ + δᵢ T yᵢ = 0`. -/
theorem exists_kolyvaginPlace_localization_eq_zero_iff (hK : Module.finrank k K = 2)
    (hp : p ≠ 2) (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (hli : LinearIndependent (ZMod p)
      ![(z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)),
        (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))])
    {δ₁ δ₂ : ZMod p} (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1)
    (hz₁ : galoisConj k K σ₀ W p τ (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ₁ • (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    (hz₂ : galoisConj k K σ₀ W p τ (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ₂ • (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    (y₁ y₂ : (W⁄K).TorsionCoeff p) (B : Set (HeightOneSpectrum (𝓞 k))) (hB : B.Finite) :
    ∃ ℓ : KolyvaginPlace K W p, ℓ.v ∉ B ∧
      ((W⁄K).torsionRes (localization ℓ.w) p
          (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) = 0 ↔
        y₁ + δ₁ • conjCoeff (torsionEquiv k K σ₀ W p) τ y₁ = 0) ∧
      ((W⁄K).torsionRes (localization ℓ.w) p
          (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) = 0 ↔
        y₂ + δ₂ • conjCoeff (torsionEquiv k K σ₀ W p) τ y₂ = 0) := by
  classical
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  have hNnormal : (σ₀.fieldRange.fixingSubgroup).Normal := inferInstance
  have hp0 : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.2 hp0).isUnit
  have hsq := fun A => exists_smul_eq_sq_of_rhoBarSurjective p hK hρ A
  have hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ₀ hK)).2 Iff.rfl
  -- Step 1: the element `σ = τ u`.
  obtain ⟨u, hu, hσσ, hv₁, hv₂⟩ := exists_mem_torsionKernel_apply_mul_self σ₀ W p hp hpK hsq hτN
    hτ2 z₁ z₂ hli hδ₁ hδ₂ hz₁ hz₂ y₁ y₂
  set σ := τ * (e u : AbsoluteGaloisGroup k) with hσ_def
  have hσN : σ ∉ σ₀.fieldRange.fixingSubgroup := fun h =>
    hτ (by simpa [σ] using mul_mem h (inv_mem (e u).2))
  have hut : ∀ P : W.TorsionCoeff p, (e u : AbsoluteGaloisGroup k) • P = P :=
    coe_smul_eq_self_of_smul_eq_self σ₀ W p (smul_eq_self_of_mem_torsionKernel hu)
  have hσP : ∀ P : W.TorsionCoeff p, σ • P = τ • P := fun P => by
    rw [hσ_def, mul_smul, hut]
  -- Step 2: the field `M`.
  obtain ⟨M, hMfin, hMgal, hM⟩ := exists_isGalois_forall_mem_fixingSubgroup σ₀ W p z₁ z₂
  have : NumberField M := NumberField.of_module_finite k M
  have hMP : ∀ g ∈ M.fixingSubgroup, ∀ P : W.TorsionCoeff p, g • P = P := fun g hg P => by
    obtain ⟨hgN, htk, -, -⟩ := hM g hg
    have := coe_smul_eq_self_of_smul_eq_self σ₀ W p (smul_eq_self_of_mem_torsionKernel htk) P
    simpa [e] using this
  -- Step 3: Chebotarev, outside the bad places.
  set q₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
  set Bad : Set (HeightOneSpectrum (𝓞 k)) := B ∪ HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 k) {q₀} ∪
    (ramifiedSupport k K : Set _) ∪ (ramifiedSupport k M : Set _)
  have hBad : Bad.Finite := ((hB.union (HeightOneSpectrum.primesAbove_finite _ _
    (Set.finite_singleton q₀))).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  obtain ⟨v, hvC, hvBad⟩ := ((Chebotarev.infinite_frobeniusPrimeSet k M
    (ConjClasses.mk (M.val.restrictNormalHom σ))).sdiff hBad).nonempty
  obtain ⟨hur, hart⟩ := Chebotarev.mem_frobeniusPrimeSet_iff.1 hvC
  simp only [Bad, Set.mem_union, not_or] at hvBad
  obtain ⟨⟨⟨hvB, hvp⟩, hvK⟩, hvM⟩ := hvBad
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
  -- A conjugator in `G_K`: if `g₀` is not in `G_K`, then `g₀ σ` is.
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
  -- Actions on `E[p]`.
  have hYP : ∀ P : W.TorsionCoeff p, Y • P = g • τ • g⁻¹ • P := fun P => by
    rw [hY_def, mul_smul, mul_smul, hσP]
  have hXP : ∀ P : W.TorsionCoeff p, X • P = Y • P := fun P => by
    have h := hMP _ hXY P
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h.symm
  have hσσP : ∀ P : W.TorsionCoeff p, (σ * σ) • P = P := fun P => by
    rw [mul_smul, hσP, hσP, hτ2]
  have hXXP : ∀ P : W.TorsionCoeff p, (X * X) • P = P := fun P => by
    rw [mul_smul, hXP, hXP, hYP, hYP, inv_smul_smul, hτ2, smul_inv_smul]
  -- The local degrees.
  have hurK : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    NumberField.isUnramifiedAway_ramifiedSupport (K := k) (L := K) v hvK w.asIdeal
  have : IsUnramified (v.adicCompletion k) (w.adicCompletion K) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have he : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1 :=
    IsUnramified.ramificationIndex_eq_one
  have hXN : X ∉ σ₀.fieldRange.fixingSubgroup := fun h => by
    have hY : Y ∉ σ₀.fieldRange.fixingSubgroup := fun hY =>
      hσN (by simpa [hY_def, mul_assoc] using hNnormal.conj_mem _ hY g⁻¹)
    obtain ⟨hn, -⟩ := hM _ hXY
    exact hY (by simpa using mul_mem h hn)
  have hf := inertiaDegree_eq_two σ₀ v w hK he hXN
  have hΦ := mk_frobLift (v.adicCompletion k)
  have hΦN := mul_self_mem_fixingSubgroup (localEmb v w) he hf hΦ
  -- Torsion along the embeddings.
  have hpk : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp0).isUnit
  have hpkv : IsUnit (p : v.adicCompletion k) := (Nat.cast_ne_zero.2 hp0).isUnit
  have hpKw : IsUnit (p : w.adicCompletion K) := (Nat.cast_ne_zero.2 hp0).isUnit
  have hbijι := torsionCoeffBaseChange_bijective_of_isUnit W ι hpk hpkv
  have hbijτ := torsionCoeffBaseChange_bijective_of_isUnit (W⁄K) (localization w) hpK hpKw
  have hfrob_sq : ∀ P : (W⁄(v.adicCompletion k)).TorsionCoeff p, Φ • Φ • P = P := by
    intro P
    obtain ⟨Q, rfl⟩ := hbijι.2 P
    rw [← torsionCoeffBaseChange_smul, ← torsionCoeffBaseChange_smul, ← mul_smul, hXXP]
  have hfrob_ne : ∀ δ : ZMod p, δ * δ = 1 →
      ∃ P : (W⁄(v.adicCompletion k)).TorsionCoeff p, Φ • P ≠ δ • P := by
    intro δ hδ
    obtain ⟨Q₀, hQ₀⟩ := hτne δ hδ
    refine ⟨W.torsionCoeffBaseChange ι p (g • Q₀), fun h => hQ₀ ?_⟩
    have hlin : W.torsionCoeffBaseChange ι p (δ • (g • Q₀)) =
        δ • W.torsionCoeffBaseChange ι p (g • Q₀) :=
      ((W.torsionCoeffBaseChange ι p).toZModLinearMap p).map_smul δ _
    rw [← torsionCoeffBaseChange_smul, ← hlin] at h
    have h2 := torsionCoeffBaseChange_injective W ι p h
    rw [hXP, hYP, inv_smul_smul] at h2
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
      (Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w)).prop Fact.out).1 hdvd
    apply hvp
    rw [HeightOneSpectrum.mem_primesAbove_iff, Set.mem_singleton_iff, ← hunder]
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (hℓ.trans (congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, Fact.out⟩)).symm)
  -- Local inertia lands in `G_M`.
  have hinert : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) i ∈ torsionKernel (W⁄K) p ∧
      (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
        (absoluteGaloisGroupMap (localization w) i) = 0 ∧
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
        (absoluteGaloisGroupMap (localization w) i) = 0 := by
    intro i hi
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
    obtain ⟨hgN', htk, h1, h2⟩ := hM _ hM'
    simp only [Subtype.coe_eta, ContinuousMulEquiv.symm_apply_apply] at htk h1 h2
    exact ⟨htk, h1, h2⟩
  have hI : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
      ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff p, i • P = P := fun i hi =>
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ
      (smul_eq_self_of_mem_torsionKernel (hinert i hi).1)
  let ℓ : KolyvaginPlace K W p :=
    { v := v, w := w, isKolyvagin := ⟨he, hf, hnot_dvd, hI, hfrob_sq, hfrob_ne⟩ }
  -- The Frobenius of `K_w` and its image `X²`.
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
  have hgP : ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff p, fs • P = P :=
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ
      (smul_eq_self_of_coe_smul_eq_self σ₀ W p fun Q => by rw [hfsX, hXXP])
  have hFrob := frobSq_eq_unramifiedQuotientFrobenius (localEmb v w) he hf hΦ hΦN
  -- `z(X²)` is a translate of `z(σ²)`.
  set a := e.symm ⟨g, hgN⟩
  have hσσt : ∀ m : (W⁄K).TorsionCoeff p, e.symm ⟨σ * σ, hσσ⟩ • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W p fun P => by
      simp only [e, ContinuousMulEquiv.apply_symm_apply]
      exact hσσP P
  have hval : ∀ z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p),
      (∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨g', hg'N⟩) = 0) →
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨X * X, hXXN⟩) =
        a • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨σ * σ, hσσ⟩) := by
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
  -- The localizations.
  have key : ∀ (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) (y : (W⁄K).TorsionCoeff p)
      (δ : ZMod p),
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨σ * σ, hσσ⟩) =
        y + δ • conjCoeff (torsionEquiv k K σ₀ W p) τ y →
      (∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨g', hg'N⟩) = 0) →
      (∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
          (absoluteGaloisGroupMap (localization w) i) = 0) →
      ((W⁄K).torsionRes (localization w) p
          (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) = 0 ↔
        y + δ • conjCoeff (torsionEquiv k K σ₀ W p) τ y = 0) := by
    intro z y δ hzv hzM hzI
    have hev : evalH1 fs hgP ((W⁄K).torsionRes (localization w) p
        (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))) =
          (W⁄K).torsionCoeffBaseChange (localization w) p
            (a • (y + δ • conjCoeff (torsionEquiv k K σ₀ W p) τ y)) := by
      rw [evalH1_torsionRes, hfs_eq, hval z hzM, hzv]
    constructor
    · intro h0
      rw [h0, map_zero] at hev
      have h1 := torsionCoeffBaseChange_injective (W⁄K) (localization w) p
        (hev.symm.trans (map_zero _).symm)
      exact (smul_eq_zero_iff_eq a).1 h1
    · intro h0
      have hu : (W⁄K).torsionRes (localization w) p
          (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) ∈
            unramified ((W⁄K)⁄(w.adicCompletion K)) p := by
        rw [mem_unramified, mem_unramifiedTorsionCohomology_iff, torsionRes_eq_explicitMap1,
          explicitMap1_mk]
        exact explicitRes1_eq_zero_of_apply_eq_zero _ _ fun i hi => by
          rw [cocyclesMap1_apply, hzI i hi, map_zero]
      refine eq_zero_of_mem_unramified_of_evalH1_eq_zero _ p hFrob hgP hI hu ?_
      rw [hev, h0, smul_zero, map_zero]
  have hzM₁ : ∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
      (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨g', hg'N⟩) = 0 :=
    fun g' hg' _ => (hM g' hg').2.2.1
  have hzM₂ : ∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) (e.symm ⟨g', hg'N⟩) = 0 :=
    fun g' hg' _ => (hM g' hg').2.2.2
  exact ⟨ℓ, hvB, key z₁ y₁ δ₁ hv₁ hzM₁ fun i hi => (hinert i hi).2.1,
    key z₂ y₂ δ₂ hv₂ hzM₂ fun i hi => (hinert i hi).2.2⟩

/-- **Chebotarev for two eigenclasses, both localizations nonzero.** Two linearly independent
eigenclasses of `τ` have nonzero localizations at a common Kolyvagin place `w | v` with `v`
outside any finite set. -/
theorem exists_kolyvaginPlace_localization_ne_zero_ne_zero (hK : Module.finrank k K = 2)
    (hp : p ≠ 2) (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    (c₁ c₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) {δ₁ δ₂ : ZMod p}
    (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1) (hc₁ : galoisConj k K σ₀ W p τ c₁ = δ₁ • c₁)
    (hc₂ : galoisConj k K σ₀ W p τ c₂ = δ₂ • c₂) (hli : LinearIndependent (ZMod p) ![c₁, c₂])
    (B : Set (HeightOneSpectrum (𝓞 k))) (hB : B.Finite) :
    ∃ ℓ : KolyvaginPlace K W p, ℓ.v ∉ B ∧ (W⁄K).torsionRes (localization ℓ.w) p c₁ ≠ 0 ∧
      (W⁄K).torsionRes (localization ℓ.w) p c₂ ≠ 0 := by
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
  obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk_surjective c₂
  obtain ⟨y₁, hy₁⟩ := exists_add_smul_conjCoeff_ne_zero σ₀ W p hτne hδ₁
  obtain ⟨y₂, hy₂⟩ := exists_add_smul_conjCoeff_ne_zero σ₀ W p hτne hδ₂
  obtain ⟨ℓ, hℓB, h₁, h₂⟩ := exists_kolyvaginPlace_localization_eq_zero_iff σ₀ W p hK hp hρ hτ
    hτ2 hτne z₁ z₂ hli hδ₁ hδ₂ hc₁ hc₂ y₁ y₂ B hB
  refine ⟨ℓ, hℓB, ?_, ?_⟩
  · exact fun h => hy₁ (h₁.1 h)
  · exact fun h => hy₂ (h₂.1 h)

/-- **Chebotarev for two eigenclasses, one localization zero.** For two linearly independent
eigenclasses of `τ` there is a Kolyvagin place `w | v`, with `v` outside any finite set, at which
the first localization is nonzero and the second vanishes. -/
theorem exists_kolyvaginPlace_localization_ne_zero_eq_zero (hK : Module.finrank k K = 2)
    (hp : p ≠ 2) (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    (c₁ c₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) {δ₁ δ₂ : ZMod p}
    (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1) (hc₁ : galoisConj k K σ₀ W p τ c₁ = δ₁ • c₁)
    (hc₂ : galoisConj k K σ₀ W p τ c₂ = δ₂ • c₂) (hli : LinearIndependent (ZMod p) ![c₁, c₂])
    (B : Set (HeightOneSpectrum (𝓞 k))) (hB : B.Finite) :
    ∃ ℓ : KolyvaginPlace K W p, ℓ.v ∉ B ∧ (W⁄K).torsionRes (localization ℓ.w) p c₁ ≠ 0 ∧
      (W⁄K).torsionRes (localization ℓ.w) p c₂ = 0 := by
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
  obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk_surjective c₂
  obtain ⟨y₁, hy₁⟩ := exists_add_smul_conjCoeff_ne_zero σ₀ W p hτne hδ₁
  obtain ⟨ℓ, hℓB, h₁, h₂⟩ := exists_kolyvaginPlace_localization_eq_zero_iff σ₀ W p hK hp hρ hτ
    hτ2 hτne z₁ z₂ hli hδ₁ hδ₂ hc₁ hc₂ y₁ 0 B hB
  refine ⟨ℓ, hℓB, ?_, ?_⟩
  · exact fun h => hy₁ (h₁.1 h)
  · exact h₂.2 (by rw [map_zero, smul_zero, add_zero])

end Step

end TauTrack.Kolyvagin
