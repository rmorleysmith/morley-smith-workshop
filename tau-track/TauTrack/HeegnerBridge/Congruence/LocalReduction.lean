/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Kolyvagin.Main
public import TauTrack.HeegnerBridge.Congruence.AwayInt
public import TauCeti.RingTheory.Valuation.RootMonic

/-!
# Level-free local reduction and residue-field Frobenius for ring class fields

This module collects the level-free local-field lemmas used in the proof of the Eichler–Shimura
Frobenius congruence (S3) for any `ModularBridge N W` at any prime level `N`:

* `inertiaDeg_ringClassFieldOf_mul_eq_one`: at an inert prime `w = (ℓ)` with `ℓ ∤ f`, every prime
  `W` of `K[fℓ]` above `w` has inertia degree `1` over `K`, hence residue field of size `ℓ²`.
* `ringClassToLocal_residue_pow_sq`: every `ℤ`-integral element of `K[fℓ]` has residue satisfying
  `z̄^(ℓ²) = z̄` in `𝓀[ringClassLocalField K w (f * ℓ)]`.
* `ringClassToLocal_residue_pow_sq_of_pow_mul_int`: the same identity `z̄^(ℓ²) = z̄` for any
  element `z ∈ K[fℓ]` with `valuation ≤ 1` at `w` such that `M^e * z` is `ℤ`-integral for some
  integer `M` with `ℓ ∤ M`.
* `ringClassToLocal_inclusion`: compatibility of `ringClassToLocal` with `ringClassSplitToLocal`
  along `K[f] ↪ K[fℓ]`.
* `ringClassRedAt_eq_ringClassFrobRedAt_of_coords`: reducing a coordinatewise `n`-th power
  congruence at `w` to the elliptic-curve Frobenius congruence
  `ringClassRedAt W place hgood f_s P = ringClassFrobRedAt W place hgood f_s f hsplit Q`.
-/

@[expose] public section

open NumberField IsDedekindDomain IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ClassFieldTheory TauTrack.Kolyvagin
open scoped NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## Valuation bounds for `ℤ`-integral elements -/

theorem valuation_intCast_le_one {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (n : ℤ) : v (n : F) ≤ 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one]
    exact (v.map_add _ _).trans (max_le ih (by simp))
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_le_one_of_isIntegral_int {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x : F} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  obtain ⟨p, hpM, hp0⟩ := hx
  refine v.le_one_of_root_monic (hpM.map (Int.castRingHom F)) (fun n _ ↦ ?_) ?_
  · rw [Polynomial.coeff_map]
    exact valuation_intCast_le_one v (p.coeff n)
  · rw [Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hp0

theorem isIntegral_int_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) :=
  hx.map (f.toIntAlgHom)

/-! ## Inertia degree and `z̄^(ℓ²) = z̄` in `ringClassLocalField K w (f * ℓ)` -/

section ResidueField

variable {K : Type} [Field K] [NumberField K]

/-- Every prime `W` of `K[fℓ]` above an inert prime `w = (ℓ)` (`ℓ ∤ f`) has inertia degree `1`
over `K`. -/
theorem inertiaDeg_ringClassFieldOf_mul_eq_one (hK : Module.finrank ℚ K = 2)
    (f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (W : HeightOneSpectrum (𝓞 (ringClassFieldOf K (f * ℓ))))
    [W.asIdeal.LiesOver w.asIdeal] :
    W.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ := ringClassFieldOf K f
  let L₀' : IntermediateField K L := L₀.comap L.val
  have hle : L₀ ≤ L := ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K W.asIdeal W.ne_bot
  rw [Ideal.inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt W.asIdeal hσ,
    inertia_ringClassFieldOf_mul_eq hK f hℓ hndvd hw W]
  have hsplit : (w.asIdeal.primesOver (𝓞 L₀')).ncard = Module.finrank K L₀' := by
    let e : L₀ ≃ₐ[K] L₀' :=
      { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hfin : Module.finrank K L₀' = Module.finrank K L₀ := e.symm.toLinearEquiv.finrank_eq
    rw [hfin, ← ncard_primesOver_ringClassFieldOf_of_inert hK f hndvd hw]
    let eO : 𝓞 L₀ ≃+* 𝓞 L₀' :=
      { toFun := fun a ↦ ⟨e a.1, isIntegral_int_map e.toRingHom a.2⟩
        invFun := fun b ↦ ⟨e.symm b.1, isIntegral_int_map e.symm.toRingHom b.2⟩
        left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
        right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
    have heO_comm : ∀ c : 𝓞 K, eO (algebraMap (𝓞 K) (𝓞 L₀) c) = algebraMap (𝓞 K) (𝓞 L₀') c :=
      fun c ↦ Subtype.ext (by
        change e (algebraMap K L₀ (algebraMap (𝓞 K) K c)) =
          algebraMap K L₀' (algebraMap (𝓞 K) K c)
        exact e.commutes _)
    have heO_symm_comm : ∀ c : 𝓞 K,
        eO.symm (algebraMap (𝓞 K) (𝓞 L₀') c) = algebraMap (𝓞 K) (𝓞 L₀) c :=
      fun c ↦ eO.injective (by rw [eO.apply_symm_apply, heO_comm])
    have heO_surj : Function.Surjective eO.toRingHom := fun y ↦ ⟨eO.symm y, eO.apply_symm_apply y⟩
    have heO_symm_surj : Function.Surjective eO.symm.toRingHom :=
      fun x ↦ ⟨eO x, eO.symm_apply_apply x⟩
    have hmem_map : ∀ (P : Ideal (𝓞 L₀)) (x : 𝓞 L₀), eO x ∈ P.map eO.toRingHom ↔ x ∈ P := by
      intro P x
      rw [Ideal.mem_map_iff_of_surjective eO.toRingHom heO_surj]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ eO.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmem_map_symm : ∀ (Q : Ideal (𝓞 L₀')) (y : 𝓞 L₀'),
        eO.symm y ∈ Q.map eO.symm.toRingHom ↔ y ∈ Q := by
      intro Q y
      rw [Ideal.mem_map_iff_of_surjective eO.symm.toRingHom heO_symm_surj]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ eO.symm.injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    refine (Set.ncard_congr (fun P _ ↦ P.map eO.toRingHom) ?_ ?_ ?_).symm
    · intro P hP
      have : P.IsPrime := hP.1
      have : P.LiesOver w.asIdeal := hP.2
      refine ⟨Ideal.map_isPrime_of_equiv eO, ⟨?_⟩⟩
      ext a
      change a ∈ w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L₀') a ∈ P.map eO.toRingHom
      rw [← heO_comm a, hmem_map]
      exact SetLike.ext_iff.mp (Ideal.LiesOver.over (p := w.asIdeal) (P := P)) a
    · intro P₁ P₂ _ _ h
      ext x
      rw [← hmem_map P₁ x, h, hmem_map P₂ x]
    · intro Q hQ
      have : Q.IsPrime := hQ.1
      have : Q.LiesOver w.asIdeal := hQ.2
      refine ⟨Q.map eO.symm.toRingHom, ⟨Ideal.map_isPrime_of_equiv eO.symm, ⟨?_⟩⟩, ?_⟩
      · ext a
        change a ∈ w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L₀) a ∈ Q.map eO.symm.toRingHom
        rw [← heO_symm_comm a, hmem_map_symm]
        exact SetLike.ext_iff.mp (Ideal.LiesOver.over (p := w.asIdeal) (P := Q)) a
      · ext y
        conv_lhs => rw [← eO.apply_symm_apply y]
        rw [hmem_map, hmem_map_symm]
  have hstab := (Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le w.asIdeal L₀').mp
    hsplit W.asIdeal ⟨W.isPrime, inferInstance⟩
  exact hstab hσ.mem_stabilizer

/-- Every `ℤ`-integral element of `K[fℓ]` satisfies `z̄^(ℓ²) = z̄` in the residue field of
`ringClassLocalField K w (f * ℓ)` for an inert prime `w = (ℓ)` (`ℓ ∤ f`). -/
theorem ringClassToLocal_residue_pow_sq (hK : Module.finrank ℚ K = 2)
    (f ℓ f_s : ℕ) [NeZero f] [NeZero ℓ] [NeZero f_s]
    (hf_eq : f_s = f * ℓ) (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (z : ringClassFieldOf K f_s) (hz : IsIntegral ℤ z) :
    let Kw := w.adicCompletion K
    let F := ringClassLocalField K w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    have hval : valuation F (ringClassToLocal K w f_s z) ≤ 1 :=
      valuation_le_one_of_isIntegral_int (valuation F)
        (isIntegral_int_map (ringClassToLocal K w f_s).toRingHom hz)
    (residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩) ^ (ℓ ^ 2) =
      residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩ := by
  subst hf_eq
  dsimp only
  let L := ringClassFieldOf K (f * ℓ)
  let Kw := w.adicCompletion K
  let F := ringClassLocalField K w (f * ℓ)
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  have hF_lt : valuation F (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z)) < 1 := by
    let _ := algebraicExtensionValuativeRel Kw (AlgebraicClosure Kw)
    have _ : ValuativeExtension Kw (AlgebraicClosure Kw) :=
      algebraicExtension_valuativeExtension Kw (AlgebraicClosure Kw)
    obtain ⟨W, hW_over, emb, hcomm⟩ :=
      exists_algHom_adicCompletion_eq L w ((localization w).comp L.val)
    have _ : W.asIdeal.LiesOver w.asIdeal := hW_over
    have hinertDeg : W.asIdeal.inertiaDeg (𝓞 K) = 1 :=
      inertiaDeg_ringClassFieldOf_mul_eq_one hK f ℓ hℓ hndvd w hw W
    have habs_W : Ideal.absNorm W.asIdeal = ℓ ^ 2 := by
      rw [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hinertDeg]
      have hunder : W.under (𝓞 K) = w :=
        HeightOneSpectrum.ext (Ideal.LiesOver.over (p := w.asIdeal) (P := W.asIdeal)).symm
      rw [hunder, hw, Ideal.absNorm_span_singleton, Algebra.norm_natCast]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        rw [NumberField.RingOfIntegers.rank, hK]
      rw [hfin]
      norm_cast
    have hcard_Q : Nat.card (𝓞 L ⧸ W.asIdeal) = ℓ ^ 2 := by
      simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using habs_W
    have _ : W.asIdeal.IsMaximal := W.isMaximal
    let _ : Field (𝓞 L ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
    have _ : Finite (𝓞 L ⧸ W.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_Q]; exact pow_ne_zero 2 hℓ.ne_zero)
    let _ : Fintype (𝓞 L ⧸ W.asIdeal) := Fintype.ofFinite _
    have hFcard : Fintype.card (𝓞 L ⧸ W.asIdeal) = ℓ ^ 2 := by
      rw [← Nat.card_eq_fintype_card, hcard_Q]
    let zO : 𝓞 L := ⟨z, hz⟩
    have hpow_mem : zO ^ (ℓ ^ 2) - zO ∈ W.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hFcard, FiniteField.pow_card,
        sub_self]
    have hW_lt : Valued.v (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) < 1 := by
      have hcast : z ^ (ℓ ^ 2) - z = algebraMap (𝓞 L) L (zO ^ (ℓ ^ 2) - zO) := rfl
      rw [hcast, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, W.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hpow_mem
    have hW_vlt : valuation (W.adicCompletion L)
        (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) < 1 :=
      (ValuativeRel.isEquiv (valuation (W.adicCompletion L)) Valued.v).lt_one_iff_lt_one.mpr hW_lt
    let iSep : SeparableClosure Kw →ₐ[Kw] AlgebraicClosure Kw :=
      (separableClosure Kw (AlgebraicClosure Kw)).val
    let jEmb : W.adicCompletion L →ₐ[Kw] AlgebraicClosure Kw := iSep.comp emb
    have hval_jEmb : letI := jEmb.toAlgebra
        ValuativeExtension (W.adicCompletion L) (AlgebraicClosure Kw) :=
      jEmb.valuativeExtension
    have hval_F : letI := F.val.toAlgebra
        ValuativeExtension F (AlgebraicClosure Kw) :=
      F.val.valuativeExtension
    have hEqAlg : F.val (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z)) =
        jEmb (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) := by
      change (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) : AlgebraicClosure Kw) = _
      rw [ringClassToLocal_val, AlgHom.comp_apply, ← hcomm]
      rfl
    have hAlg_lt : valuation (AlgebraicClosure Kw)
        (F.val (ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z))) < 1 := by
      rw [hEqAlg]
      let _ := jEmb.toAlgebra
      have _ := hval_jEmb
      by_contra hge
      push Not at hge
      have hvle : (algebraMap (W.adicCompletion L) (AlgebraicClosure Kw) 1) ≤ᵥ
          algebraMap (W.adicCompletion L) (AlgebraicClosure Kw)
            (algebraMap L (W.adicCompletion L) (z ^ (ℓ ^ 2) - z)) := by
        rw [(valuation (AlgebraicClosure Kw)).vle_iff_le, map_one]
        exact hge
      have hvle' := (ValuativeExtension.vle_iff_vle (A := W.adicCompletion L)
        (B := AlgebraicClosure Kw)).mp hvle
      have hge' := (valuation (W.adicCompletion L)).vle_iff_le.mp hvle'
      rw [map_one] at hge'
      exact not_lt_of_ge hge' hW_vlt
    let _ := F.val.toAlgebra
    have _ := hval_F
    by_contra hge
    push Not at hge
    have hvle : (1 : F) ≤ᵥ ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) := by
      rw [(valuation F).vle_iff_le, map_one]
      exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := F) (B := AlgebraicClosure Kw)).mpr hvle
    have hge' := (valuation (AlgebraicClosure Kw)).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' hAlg_lt
  have hval : valuation F (ringClassToLocal K w (f * ℓ) z) ≤ 1 :=
    valuation_le_one_of_isIntegral_int (valuation F)
      (isIntegral_int_map (ringClassToLocal K w (f * ℓ)).toRingHom hz)
  let zOF : 𝒪[F] := ⟨ringClassToLocal K w (f * ℓ) z,
    ((valuation F).mem_valuationSubring_iff _).mpr hval⟩
  have hsub_zero : residue 𝒪[F] (zOF ^ (ℓ ^ 2) - zOF) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    have hcoe : ((zOF ^ (ℓ ^ 2) - zOF : 𝒪[F]) : F) =
        ringClassToLocal K w (f * ℓ) (z ^ (ℓ ^ 2) - z) := by
      simp [zOF]
    change valuation F ((zOF ^ (ℓ ^ 2) - zOF : 𝒪[F]) : F) < 1
    rw [hcoe]
    exact hF_lt
  rw [(residue 𝒪[F]).map_sub, (residue 𝒪[F]).map_pow, sub_eq_zero] at hsub_zero
  exact hsub_zero

/-- Extension of `ringClassToLocal_residue_pow_sq` to elements integral away from `M` (`ℓ ∤ M`):
if `M^e * z` is integral over `ℤ` and `valuation F (ringClassToLocal z) ≤ 1`, then
`z̄^(ℓ²) = z̄` in `𝓀[F]`. -/
theorem ringClassToLocal_residue_pow_sq_of_pow_mul_int (hK : Module.finrank ℚ K = 2)
    (f ℓ f_s : ℕ) [NeZero f] [NeZero ℓ] [NeZero f_s]
    (hf_eq : f_s = f * ℓ) (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    {M : ℤ} (hℓM : ¬ ((ℓ : ℤ) ∣ M)) {z : ringClassFieldOf K f_s}
    {e : ℕ} (hz_int : IsIntegral ℤ ((M : ringClassFieldOf K f_s) ^ e * z)) :
    let Kw := w.adicCompletion K
    let F := ringClassLocalField K w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    [CharP 𝓀[F] ℓ] →
    ∀ (hval : valuation F (ringClassToLocal K w f_s z) ≤ 1),
    (residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩) ^ (ℓ ^ 2) =
      residue 𝒪[F] ⟨ringClassToLocal K w f_s z,
        (valuation F).mem_valuationSubring_iff _ |>.mpr hval⟩ := by
  intro Kw F hchar hval
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let zO : 𝒪[F] := ⟨ringClassToLocal K w f_s z,
    ((valuation F).mem_valuationSubring_iff _).mpr hval⟩
  let uO : 𝒪[F] := (M : 𝒪[F]) ^ e
  have hprod_sq := ringClassToLocal_residue_pow_sq hK f ℓ f_s hf_eq hℓ hndvd w hw
    ((M : ringClassFieldOf K f_s) ^ e * z) hz_int
  have hprod_eq : (⟨ringClassToLocal K w f_s ((M : ringClassFieldOf K f_s) ^ e * z),
      ((valuation F).mem_valuationSubring_iff _).mpr
        (valuation_le_one_of_isIntegral_int (valuation F)
          (isIntegral_int_map (ringClassToLocal K w f_s).toRingHom hz_int))⟩ : 𝒪[F]) =
      uO * zO := by
    apply Subtype.ext
    simp [uO, zO, map_mul, map_pow]
  dsimp only at hprod_sq
  rw [hprod_eq, map_mul, mul_pow] at hprod_sq
  have hM_ne : (M : 𝓀[F]) ≠ 0 := fun h0 ↦ hℓM ((CharP.intCast_eq_zero_iff 𝓀[F] ℓ M).mp h0)
  have hu_res : residue 𝒪[F] uO = (M : 𝓀[F]) ^ e := by simp [uO]
  have hu_ne : residue 𝒪[F] uO ≠ 0 := by rw [hu_res]; exact pow_ne_zero e hM_ne
  have hM_frob : (M : 𝓀[F]) ^ ℓ = (M : 𝓀[F]) := by
    have hcast : (M : 𝓀[F]) = ZMod.castHom (dvd_refl ℓ) 𝓀[F] (M : ZMod ℓ) := by
      simp
    rw [hcast, ← map_pow, ZMod.pow_card]
  have hu_sq : (residue 𝒪[F] uO) ^ (ℓ ^ 2) = residue 𝒪[F] uO := by
    rw [hu_res, ← pow_mul, mul_comm e (ℓ ^ 2), pow_mul, sq, pow_mul, hM_frob, hM_frob]
  rw [hu_sq] at hprod_sq
  exact mul_left_cancel₀ hu_ne hprod_sq

theorem ringClassToLocal_inclusion (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s)
    (hsplit : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (a : ringClassFieldOf K f) :
    ringClassToLocal K w f_s (IntermediateField.inclusion hle a) =
      algebraMap (w.adicCompletion K) (ringClassLocalField K w f_s)
        (ringClassSplitToLocal K w f hsplit a) := by
  apply (ringClassLocalField K w f_s).val.injective
  let iSep : SeparableClosure (w.adicCompletion K) →ₐ[w.adicCompletion K]
      AlgebraicClosure (w.adicCompletion K) :=
    (separableClosure (w.adicCompletion K) (AlgebraicClosure (w.adicCompletion K))).val
  have h1 : (ringClassLocalField K w f_s).val
      (ringClassToLocal K w f_s (IntermediateField.inclusion hle a)) =
      iSep ((localization w) ((ringClassFieldOf K f).val a)) :=
    ringClassToLocal_val K w f_s (IntermediateField.inclusion hle a)
  have h2 : (ringClassLocalField K w f_s).val
      (algebraMap (w.adicCompletion K) (ringClassLocalField K w f_s)
        (ringClassSplitToLocal K w f hsplit a)) =
      iSep (algebraMap (w.adicCompletion K) (SeparableClosure (w.adicCompletion K))
        (ringClassSplitToLocal K w f hsplit a)) := by
    rw [AlgHom.commutes, iSep.commutes]
  exact h1.trans ((congrArg iSep (algebraMap_ringClassSplitToLocal K w f hsplit a).symm).trans
    h2.symm)

end ResidueField

/-! ## Coordinatewise congruence implies elliptic-curve Frobenius congruence -/

theorem isElliptic_integralModel_valExt {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

private theorem isElliptic_integralModel_eq {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) : (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_map_residue_valExt {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x ↦ (ResidueField.algebraMap_residue x).symm)

private theorem integralModel_map_residue_congr {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

theorem reductionHom_some_eq_mapAlong_quadFrob
    {kv Kw F : Type*} [Field kv] [ValuativeRel kv] [TopologicalSpace kv]
    [IsNonarchimedeanLocalField kv] [Fintype 𝓀[kv]]
    [Field Kw] [ValuativeRel Kw] [TopologicalSpace Kw] [IsNonarchimedeanLocalField Kw]
    [Algebra kv Kw] [ValuativeExtension kv Kw] [DecidableEq Kw] [Fintype 𝓀[Kw]] [DecidableEq 𝓀[Kw]]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra Kw F] [ValuativeExtension Kw F] [DecidableEq F] [DecidableEq 𝓀[F]]
    (E : WeierstrassCurve Kw) [IsIntegral 𝒪[Kw] E] [(integralModel 𝒪[Kw] E).IsElliptic]
    (C : WeierstrassCurve 𝓀[kv])
    (hKw_red : (integralModel (valuation Kw).valuationSubring E.toAffine).map
      (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw])
    {x₁ y₁ : F} {hns₁ : (E⁄F).toAffine.Nonsingular x₁ y₁}
    {x₀ y₀ : Kw} {hns₀ : E.toAffine.Nonsingular x₀ y₀}
    (hx₁ : valuation F x₁ ≤ 1) (hy₁ : valuation F y₁ ≤ 1)
    (hx₀ : valuation Kw x₀ ≤ 1) (hy₀ : valuation Kw y₀ ≤ 1)
    (n : ℕ) (hn : Fintype.card 𝓀[kv] = n)
    (hx_eq : residue 𝒪[F] ⟨x₁, (valuation F).mem_valuationSubring_iff _ |>.mpr hx₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨x₀, (valuation Kw).mem_valuationSubring_iff _ |>.mpr hx₀⟩) ^ n)
    (hy_eq : residue 𝒪[F] ⟨y₁, (valuation F).mem_valuationSubring_iff _ |>.mpr hy₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨y₀, (valuation Kw).mem_valuationSubring_iff _ |>.mpr hy₀⟩) ^ n) :
    haveI : IsIntegral 𝒪[F] (E⁄F) := isIntegral_valuationSubring_baseChange E
    haveI : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic :=
      isElliptic_integralModel_valExt (M := F) E
    haveI : (integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[Kw] E).IsElliptic)
    have hCF : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).map
        (residue (valuation F).valuationSubring) = (C⁄𝓀[Kw])⁄𝓀[F] := by
      rw [integralModel_map_residue_valExt (M := F) E]
      exact congrArg (·⁄𝓀[F]) hKw_red
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) (.some x₁ y₁ hns₁)) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (quadFrob C
          (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
            (Affine.Point.reductionHom (valuation Kw) (.some x₀ y₀ hns₀)))) := by
  have : IsIntegral 𝒪[F] (E⁄F) := isIntegral_valuationSubring_baseChange E
  have : (integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt (M := F) E
  have : (integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] E).IsElliptic)
  intro hCF
  rw [Affine.Point.reductionHom_some_of_valuation_le_one (valuation F) hns₁ hx₁
        ((WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff (valuation F) hns₁ hx₁).mp
          ((WeierstrassCurve.Affine.mem_nonsingularReduction_iff (valuation F)).mpr
            (WeierstrassCurve.Affine.Point.nonsingularLift_reduction (valuation F) _))),
      Affine.Point.reductionHom_some_of_valuation_le_one (valuation Kw) hns₀ hx₀
        ((WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff (valuation Kw) hns₀ hx₀).mp
          ((WeierstrassCurve.Affine.mem_nonsingularReduction_iff (valuation Kw)).mpr
            (WeierstrassCurve.Affine.Point.nonsingularLift_reduction (valuation Kw) _))),
      AddEquiv.cast_apply, Affine.Point.cast_some hCF,
      AddEquiv.cast_apply, Affine.Point.cast_some hKw_red]
  simp only [quadFrob, Affine.Point.map_some, Affine.Point.mapAlong_some,
    FiniteField.frobeniusAlgHom_apply, map_pow]
  exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr
    ⟨by rw [hn]; exact hx_eq, by rw [hn]; exact hy_eq⟩

open scoped Classical in
/-- Level-free reduction from a coordinatewise Frobenius congruence to
`ringClassRedAt = ringClassFrobRedAt` for any Weierstrass curve `W/ℚ`. -/
theorem ringClassRedAt_eq_ringClassFrobRedAt_of_coords {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    {P : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Point}
    {x₁ y₁ : ringClassFieldOf K f_s} {hns₁ : _} (hP : P = .some x₁ y₁ hns₁)
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {x₀ y₀ : ringClassFieldOf K f} {hns₀ : _} (hQ : Q = .some x₀ y₀ hns₀)
    (n : ℕ) (hn : Nat.card 𝓀[place.v.adicCompletion ℚ] = n) :
    let Kw := place.w.adicCompletion K
    let F := ringClassLocalField K place.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    letI := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∀ (hx₁ : valuation F (ringClassToLocal K place.w f_s x₁) ≤ 1)
      (hy₁ : valuation F (ringClassToLocal K place.w f_s y₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit x₀) ≤ 1)
      (hy₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit y₀) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s x₁,
          ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit x₀,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ n →
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s y₁,
          ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit y₀,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩) ^ n →
      ringClassRedAt W place hgood f_s P =
        ringClassFrobRedAt W place hgood f_s f hsplit Q := by
  let kv := place.v.adicCompletion ℚ
  intro Kw F hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let _ := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let ιF := ringClassToLocal K place.w f_s
  let ιKw := ringClassSplitToLocal K place.w f hsplit
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ place.v
  let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W place.v) := hgood.choose
  have _ : (integralModel 𝒪[kv] (ratAdicBaseChange W place.v)).IsElliptic := hgood.choose_spec
  have hW_sq : (ratAdicBaseChange W place.v)⁄Kw = (W⁄K)⁄Kw := by
    simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; exact RingHom.ext_rat _ _
  have _ : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W place.v)⁄Kw) :=
    isIntegral_valuationSubring_baseChange _
  have _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW_sq ▸ inferInstance
  have _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq hW_sq (isElliptic_integralModel_valExt _)
  have _ : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
  have _ : IsIntegral 𝒪[F] (((W⁄K)⁄Kw)⁄F) := isIntegral_valuationSubring_baseChange _
  have _ : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt (M := F) ((W⁄K)⁄Kw)
  let _ : Fintype 𝓀[kv] := Fintype.ofFinite _
  let _ : Fintype 𝓀[Kw] := Fintype.ofFinite _
  have hcard_kv : Fintype.card 𝓀[kv] = n := by rw [← Nat.card_eq_fintype_card]; exact hn
  have hbcF : ((W⁄K)⁄Kw)⁄F = (W⁄K)⁄F :=
    (W⁄K).map_baseChange (IsScalarTower.toAlgHom K Kw F)
  have hP_loc : ringClassLocalPoint K W place.w f_s P =
      .some (ιF x₁) (ιF y₁)
        (hbcF.symm ▸ ((W⁄K).toAffine.baseChange_nonsingular
          (f := ιF) ιF.injective x₁ y₁).mpr hns₁) := by
    rw [hP, ringClassLocalPoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    change AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hbcF.symm
        (Affine.Point.map (W' := (W⁄K).toAffine) ιF (.some x₁ y₁ hns₁)) = _
    rw [Affine.Point.map_some, AddEquiv.cast_apply, Affine.Point.cast_some hbcF.symm]
  have hQ_loc : ringClassSplitLocalPoint K W place.w f hsplit Q =
      .some (ιKw x₀) (ιKw y₀)
        (((W⁄K).toAffine.baseChange_nonsingular (f := ιKw) ιKw.injective x₀ y₀).mpr hns₀) := by
    rw [hQ, ringClassSplitLocalPoint]
    change Affine.Point.map (W' := (W⁄K).toAffine) ιKw (.some x₀ y₀ hns₀) = _
    rw [Affine.Point.map_some]
  have hKw_red : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).map
      (residue (valuation Kw).valuationSubring) =
      (reducedCurveAt W place.v hgood)⁄𝓀[Kw] :=
    (integralModel_map_residue_congr hW_sq.symm).trans
      (integralModel_map_residue_valExt (M := Kw) (ratAdicBaseChange W place.v))
  have hCF : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).map
      (residue (valuation F).valuationSubring) =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F] := by
    rw [integralModel_map_residue_valExt (M := F) ((W⁄K)⁄Kw)]
    exact congrArg (·⁄𝓀[F]) hKw_red
  unfold ringClassRedAt ringClassFrobRedAt ringClassSplitRedAt RingClassRedPoint
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) (ringClassLocalPoint K W place.w f_s P)) =
    Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
      (quadFrob (reducedCurveAt W place.v hgood)
        (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
          (Affine.Point.reductionHom (valuation Kw)
            (ringClassSplitLocalPoint K W place.w f hsplit Q))))
  rw [hP_loc, hQ_loc]
  exact reductionHom_some_eq_mapAlong_quadFrob ((W⁄K)⁄Kw)
    (reducedCurveAt W place.v hgood) hKw_red hx₁ hy₁ hx₀ hy₀ n hcard_kv hx_eq hy_eq

end TauTrack.HeegnerBridge.Congruence
