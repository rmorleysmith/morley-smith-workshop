/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.ModuleOrder
public import TauTrack.Kolyvagin.SelmerSystem
public import TauTrack.Kolyvagin.HeegnerSingular
public import TauTrack.Kolyvagin.RingClassDihedral
import all TauCeti.NumberTheory.LocalField.InertiaDegree

/-!
# Level-`p^N` Kolyvagin places, local duality, and automatic `p^N`-divisibility

Extends `TauTrack.Kolyvagin.KolyvaginPlace` to modulus `p ^ N` for an odd prime `p` and `N ≥ 1`:

* `IsKolyvaginPlacePow K W p N v w` and `KolyvaginPlacePow K W p N`: inert unramified places
  `w | v` away from `p` where inertia fixes `E[p^N]`, `Φ²` fixes `E[p^N]`, and `Φ` is neither
  `+1` nor `−1` on `E[p]`.
* Forgetful injective maps `KolyvaginPlacePow.ofLe` (`M ≤ N`) and
  `KolyvaginPlacePow.toKolyvaginPlace` (`1 ≤ N`).
* Local `ZMod (p ^ M)`-linear spaces `LocalH1Pow`, `localPairingAtPow`, `localConjAtPow`,
  `unramifiedAtPow`, `locAtPow`, `globalConjPow`, `selmerSpacePow`.
* **`lagrangianInvolutionDeep_at_kolyvaginPlacePow`**: for every `1 ≤ M ≤ N`, the local Tate
  pairing, Frobenius involution, and unramified submodule at `ℓ : KolyvaginPlacePow K W p N`
  form a `LagrangianInvolutionDeep p M`.
* **`pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow`** and
  **`pow_dvd_prime_add_one_and_trace_of_kolyvaginPlacePow`**: at good reduction,
  `p ^ N ∣ q + 1` and `(p ^ N : ℤ) ∣ a_q` hold automatically.
-/

@[expose] public section

namespace TauTrack.KolyvaginDeep

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel IsLocalRing
  IsDedekindDomain NumberField TauTrack.Kolyvagin
open scoped AdicCompletionExtension

section ZModPowHelpers

/-- In `ZMod (p ^ M)` for an odd prime `p`, the only square roots of `1` are `±1`. -/
theorem eq_one_or_eq_neg_one_of_mul_self_eq_one {p M : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {δ : ZMod (p ^ M)} (hδ : δ * δ = 1) : δ = 1 ∨ δ = -1 := by
  by_cases hM : M = 0
  · subst hM
    left
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  have hprod : (δ - 1) * (δ + 1) = 0 := by linear_combination hδ
  have hdvd : p ^ M ∣ (δ - 1).val * (δ + 1).val := by
    have h0 : (((δ - 1).val * (δ + 1).val : ℕ) : ZMod (p ^ M)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hprod]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hcases : p ^ M ∣ (δ - 1).val ∨ p ^ M ∣ (δ + 1).val := by
    by_cases h1 : p ∣ (δ - 1).val
    · have h2 : ¬ p ∣ (δ + 1).val := by
        intro h2
        have hsub : ((δ + 1) - (δ - 1) : ZMod (p ^ M)) = 2 := by ring
        have h2z : ((2 : ℕ) : ZMod p) = 0 := by
          have hcast := congrArg (ZMod.castHom (dvd_pow_self p hM) (ZMod p)) hsub
          rw [map_sub, map_ofNat] at hcast
          have hc1 : ZMod.castHom (dvd_pow_self p hM) (ZMod p) (δ - 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (δ - 1), map_natCast, ZMod.natCast_eq_zero_iff]
            exact h1
          have hc2 : ZMod.castHom (dvd_pow_self p hM) (ZMod p) (δ + 1) = 0 := by
            rw [← ZMod.natCast_zmod_val (δ + 1), map_natCast, ZMod.natCast_eq_zero_iff]
            exact h2
          rw [hc2, hc1, sub_self] at hcast
          exact hcast.symm
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))
      exact Or.inl (((hp.out.coprime_iff_not_dvd.mpr h2).pow_left M).dvd_of_dvd_mul_right hdvd)
    · exact Or.inr (((hp.out.coprime_iff_not_dvd.mpr h1).pow_left M).dvd_of_dvd_mul_left hdvd)
  rcases hcases with h1 | h2
  · left
    have h0 : (δ - 1).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (δ - 1).val_lt
    exact sub_eq_zero.mp (ZMod.val_injective (p ^ M) (by simpa using h0))
  · right
    have h0 : (δ + 1).val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (δ + 1).val_lt
    exact eq_neg_of_add_eq_zero_left (ZMod.val_injective (p ^ M) (by simpa using h0))

/-- For a finite `ZMod (p ^ M)`-module `X` (`M ≥ 1`) with `Nat.card X = p ^ M` and
`Nat.card X[p] ≤ p`, `X` is cyclic of order `p ^ M`: some `x₀ : X` has `ordExp p x₀ = M` and
every `x : X` is `c • x₀` for some `c : ZMod (p ^ M)`. -/
theorem exists_cyclic_gen_of_card_eq_pow {p M : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    {X : Type*} [AddCommGroup X] [Module (ZMod (p ^ M)) X] [Finite X]
    (hcard : Nat.card X = p ^ M)
    (htors : Nat.card (nsmulAddMonoidHom (α := X) p).ker ≤ p) :
    ∃ x₀ : X, ordExp p x₀ = M ∧ ∀ x : X, ∃ c : ZMod (p ^ M), x = c • x₀ := by
  have hp1 : 1 < p := hp.out.one_lt
  have h1 : Nat.card (nsmulAddMonoidHom (α := X) 1).ker ≤ 1 := by
    have : Subsingleton (nsmulAddMonoidHom (α := X) 1).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
        have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
        rw [ha, hb])⟩
    rw [Nat.card_unique]
  have hker_le : Nat.card (nsmulAddMonoidHom (α := X) (p ^ (M - 1))).ker ≤ p ^ (M - 1) := by
    simpa using natCard_ker_nsmul_pow_mul_le htors h1 (M - 1)
  have hlt : Nat.card (nsmulAddMonoidHom (α := X) (p ^ (M - 1))).ker < Nat.card X := by
    rw [hcard]
    calc Nat.card (nsmulAddMonoidHom (α := X) (p ^ (M - 1))).ker
        ≤ p ^ (M - 1) := hker_le
      _ < p ^ M := Nat.pow_lt_pow_right hp1 (by omega)
  have hex : ∃ x₀ : X, p ^ (M - 1) • x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbij : Function.Surjective (Subtype.val :
        (nsmulAddMonoidHom (α := X) (p ^ (M - 1))).ker → X) :=
      fun x ↦ ⟨⟨x, hall x⟩, rfl⟩
    have hle : Nat.card X ≤ Nat.card (nsmulAddMonoidHom (α := X) (p ^ (M - 1))).ker :=
      Nat.card_le_card_of_surjective _ hbij
    omega
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀_M := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x₀
  have hord_le : ordExp p x₀ ≤ M := ordExp_le_zmod (p := p) (N := M) x₀
  have hord_gt : M - 1 < ordExp p x₀ := by
    by_contra hle
    push Not at hle
    exact hx₀ ((pow_nsmul_eq_zero_iff_ordExp_le hx₀_M (M - 1)).mpr hle)
  have hord_eq : ordExp p x₀ = M := by omega
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  let φ : ZMod (p ^ M) →+ X :=
    { toFun := fun c ↦ c • x₀
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b x₀ }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hsub : (a - b) • x₀ = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    have hval : (a - b).val • x₀ = 0 := by
      rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ M)), ZMod.natCast_zmod_val]
    have hdvd : p ^ M ∣ (a - b).val := by
      have := addOrderOf_dvd_of_nsmul_eq_zero hval
      rwa [addOrderOf_eq_pow_ordExp hx₀_M, hord_eq] at this
    have h0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (a - b).val_lt
    exact sub_eq_zero.mp (ZMod.val_injective (p ^ M) (by simpa using h0))
  have hφ_surj : Function.Surjective φ :=
    (hφ_inj.bijective_of_nat_card_le (by rw [Nat.card_zmod, hcard])).2
  exact ⟨x₀, hord_eq, fun x ↦ by obtain ⟨c, rfl⟩ := hφ_surj x; exact ⟨c, rfl⟩⟩

end ZModPowHelpers

section TorsionCoeffIncl

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- Natural Galois-equivariant inclusion `E(Kˢ)[m₁] ↪ E(Kˢ)[m₂]` whenever `m₁ ∣ m₂`. -/
noncomputable def torsionCoeffCastIncl {m₁ m₂ : ℕ} (h : m₁ ∣ m₂) :
    W.TorsionCoeff m₁ →+ W.TorsionCoeff m₂ where
  toFun P := ⟨P.1, by
    obtain ⟨c, rfl⟩ := h
    rw [AddSubgroup.torsionBy.nsmul_iff, mul_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp P.2, nsmul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsionCoeffCastIncl_injective {m₁ m₂ : ℕ} (h : m₁ ∣ m₂) :
    Function.Injective (torsionCoeffCastIncl W h) :=
  fun _ _ hab ↦ Subtype.ext (congrArg (fun z : W.TorsionCoeff m₂ ↦ z.1) hab)

theorem torsionCoeffCastIncl_smul {m₁ m₂ : ℕ} (h : m₁ ∣ m₂) (g : AbsoluteGaloisGroup K)
    (P : W.TorsionCoeff m₁) :
    torsionCoeffCastIncl W h (g • P) = g • torsionCoeffCastIncl W h P :=
  rfl

end TorsionCoeffIncl

section PlacePow

variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
  (W : WeierstrassCurve k) (p : ℕ) [Fact p.Prime]

/-- **The local conditions at a level-`p^N` Kolyvagin place** `w | v`: unramified inert (`e = 1`,
`f = 2`), residue characteristic prime to `p`, inertia of `K_w` trivial on `E[p^N]`, `Φ²` trivial
on `E[p^N]`, and `Φ` neither `+1` nor `−1` on `E[p]`. -/
structure IsKolyvaginPlacePow (N : ℕ) (v : HeightOneSpectrum (𝓞 k))
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] : Prop where
  ramificationIndex_eq : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1
  inertiaDegree_eq : inertiaDegree (v.adicCompletion k) (w.adicCompletion K) = 2
  not_dvd : ¬ ((Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w) : ℕ) ∣ p)
  inertia : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
    ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff (p ^ N), i • P = P
  frob_sq : ∀ P : (W⁄(v.adicCompletion k)).TorsionCoeff (p ^ N),
    frobLift (v.adicCompletion k) • frobLift (v.adicCompletion k) • P = P
  frob_ne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : (W⁄(v.adicCompletion k)).TorsionCoeff p,
    frobLift (v.adicCompletion k) • P ≠ δ • P

/-- **A level-`p^N` Kolyvagin place**: `w | v` satisfying `IsKolyvaginPlacePow`. -/
structure KolyvaginPlacePow (N : ℕ) where
  v : HeightOneSpectrum (𝓞 k)
  w : HeightOneSpectrum (𝓞 K)
  [liesOver : w.asIdeal.LiesOver v.asIdeal]
  isKolyvagin : IsKolyvaginPlacePow K W p N v w

attribute [instance] KolyvaginPlacePow.liesOver

/-- Level-`p^N` Kolyvagin places with `v ∉ B₀`. -/
abbrev KolyvaginPlacePowAway (N : ℕ) (B₀ : Set (HeightOneSpectrum (𝓞 k))) :=
  {ℓ : KolyvaginPlacePow K W p N // ℓ.v ∉ B₀}

variable {K W p}

theorem KolyvaginPlacePow.w_injective {N : ℕ} :
    Function.Injective (KolyvaginPlacePow.w : KolyvaginPlacePow K W p N → HeightOneSpectrum (𝓞 K)) := by
  intro ℓ₁ ℓ₂ h
  have hv : ℓ₁.v = ℓ₂.v := by
    rw [← HeightOneSpectrum.under_eq_iff_liesOver.2 ℓ₁.liesOver,
      ← HeightOneSpectrum.under_eq_iff_liesOver.2 ℓ₂.liesOver, h]
  cases ℓ₁; cases ℓ₂
  dsimp only at h hv
  subst h hv
  rfl

/-- Forgetful level lowering `KolyvaginPlacePow K W p N → KolyvaginPlacePow K W p M` for `M ≤ N`. -/
def KolyvaginPlacePow.ofLe {M N : ℕ} (hMN : M ≤ N) (ℓ : KolyvaginPlacePow K W p N) :
    KolyvaginPlacePow K W p M where
  v := ℓ.v
  w := ℓ.w
  isKolyvagin :=
    { ramificationIndex_eq := ℓ.isKolyvagin.ramificationIndex_eq
      inertiaDegree_eq := ℓ.isKolyvagin.inertiaDegree_eq
      not_dvd := ℓ.isKolyvagin.not_dvd
      inertia := fun i hi P ↦ by
        have hdvd : p ^ M ∣ p ^ N := Nat.pow_dvd_pow p hMN
        apply torsionCoeffCastIncl_injective ((W⁄K)⁄(ℓ.w.adicCompletion K)) hdvd
        rw [torsionCoeffCastIncl_smul]
        exact ℓ.isKolyvagin.inertia i hi _
      frob_sq := fun P ↦ by
        have hdvd : p ^ M ∣ p ^ N := Nat.pow_dvd_pow p hMN
        apply torsionCoeffCastIncl_injective (W⁄(ℓ.v.adicCompletion k)) hdvd
        rw [torsionCoeffCastIncl_smul, torsionCoeffCastIncl_smul]
        exact ℓ.isKolyvagin.frob_sq _
      frob_ne := ℓ.isKolyvagin.frob_ne }

theorem KolyvaginPlacePow.ofLe_injective {M N : ℕ} (hMN : M ≤ N) :
    Function.Injective (KolyvaginPlacePow.ofLe (K := K) (W := W) (p := p) hMN) :=
  fun _ _ h ↦ KolyvaginPlacePow.w_injective (congrArg (fun z : KolyvaginPlacePow K W p M ↦ z.w) h)

/-- Forgetful embedding `KolyvaginPlacePow K W p N → KolyvaginPlace K W p` for `1 ≤ N`. -/
abbrev KolyvaginPlacePow.toKolyvaginPlace {N : ℕ} (hN : 1 ≤ N) (ℓ : KolyvaginPlacePow K W p N) :
    KolyvaginPlace K W p where
  v := ℓ.v
  w := ℓ.w
  liesOver := ℓ.liesOver
  isKolyvagin :=
    { ramificationIndex_eq := ℓ.isKolyvagin.ramificationIndex_eq
      inertiaDegree_eq := ℓ.isKolyvagin.inertiaDegree_eq
      not_dvd := ℓ.isKolyvagin.not_dvd
      inertia := fun i hi P ↦ by
        have hdvd : p ∣ p ^ N := by simpa using Nat.pow_dvd_pow p hN
        apply torsionCoeffCastIncl_injective ((W⁄K)⁄(ℓ.w.adicCompletion K)) hdvd
        rw [torsionCoeffCastIncl_smul]
        exact ℓ.isKolyvagin.inertia i hi _
      frob_sq := fun P ↦ by
        have hdvd : p ∣ p ^ N := by simpa using Nat.pow_dvd_pow p hN
        apply torsionCoeffCastIncl_injective (W⁄(ℓ.v.adicCompletion k)) hdvd
        rw [torsionCoeffCastIncl_smul, torsionCoeffCastIncl_smul]
        exact ℓ.isKolyvagin.frob_sq _
      frob_ne := ℓ.isKolyvagin.frob_ne }

theorem KolyvaginPlacePow.toKolyvaginPlace_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (KolyvaginPlacePow.toKolyvaginPlace (K := K) (W := W) (p := p) hN) :=
  fun _ _ h ↦ KolyvaginPlacePow.w_injective (congrArg KolyvaginPlace.w h)

end PlacePow

section LocalCohomologyPow

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  (p : ℕ) [hp : Fact p.Prime]

/-- Global `p^M`-Selmer group `Sel_{p^M}(E/K)` as a `ZMod (p ^ M)`-submodule of `H¹(K, E[p^M])`. -/
noncomputable def selmerSpacePow (M : ℕ) :
    Submodule (ZMod (p ^ M)) (H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :=
  AddSubgroup.toZModSubmodule (p ^ M) ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ M))

/-- The involution of `H¹(K, E[p^M])` induced by `τ ∈ G_k`. -/
noncomputable def globalConjPow (M : ℕ) (τ : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)) →ₗ[ZMod (p ^ M)]
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)) :=
  (galoisConj k K σ₀ W (p ^ M) τ).toZModLinearMap (p ^ M)

/-- Local cohomology `H¹(K_w, E[p^M])` at a level-`p^N` Kolyvagin place `ℓ`. -/
abbrev LocalH1Pow (M : ℕ) {N : ℕ} (ℓ : KolyvaginPlacePow K W p N) :=
  H1 (AbsoluteGaloisGroup (ℓ.w.adicCompletion K))
    (((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ M))

/-- Localization `H¹(K, E[p^M]) → H¹(K_w, E[p^M])`. -/
noncomputable def locAtPow (M : ℕ) {N : ℕ} (ℓ : KolyvaginPlacePow K W p N) :
    H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)) →ₗ[ZMod (p ^ M)]
      LocalH1Pow W p M ℓ :=
  ((W⁄K).torsionRes (localization ℓ.w) (p ^ M)).toZModLinearMap (p ^ M)

/-- Local Frobenius involution on `H¹(K_w, E[p^M])`. -/
noncomputable def localConjAtPow (M : ℕ) {N : ℕ} (ℓ : KolyvaginPlacePow K W p N) :
    LocalH1Pow W p M ℓ →ₗ[ZMod (p ^ M)] LocalH1Pow W p M ℓ :=
  (galoisConjOf (ℓ.v.adicCompletion k) (ℓ.w.adicCompletion K) (localEmb ℓ.v ℓ.w)
    (W⁄(ℓ.v.adicCompletion k)) (p ^ M)
    (baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K) (F := ℓ.w.adicCompletion K) W)
    (frobLift (ℓ.v.adicCompletion k))).toZModLinearMap (p ^ M)

/-- Local Tate pairing on `H¹(K_w, E[p^M])`. -/
noncomputable def localPairingAtPow (M : ℕ) {N : ℕ} (ℓ : KolyvaginPlacePow K W p N) :
    LocalH1Pow W p M ℓ →ₗ[ZMod (p ^ M)] LocalH1Pow W p M ℓ →ₗ[ZMod (p ^ M)] ZMod (p ^ M) :=
  localPairing ((W⁄K)⁄(ℓ.w.adicCompletion K)) (p ^ M)
    (Nat.cast_ne_zero.2 (pow_ne_zero M hp.out.ne_zero)).isUnit

/-- Unramified submodule `H¹_ur(K_w, E[p^M])`. -/
noncomputable def unramifiedAtPow (M : ℕ) {N : ℕ} (ℓ : KolyvaginPlacePow K W p N) :
    Submodule (ZMod (p ^ M)) (LocalH1Pow W p M ℓ) :=
  unramified ((W⁄K)⁄(ℓ.w.adicCompletion K)) (p ^ M)

variable {W p}

/-- Local Lagrangian involution over an unramified quadratic local extension `F/k` at modulus
`p ^ M`, transported along an equality `W⁄F = W'`. -/
theorem lagrangianInvolutionDeep_galoisConjOf
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra k F] [ValuativeExtension k F] [Normal k F]
    (σ₁ : F →ₐ[k] SeparableClosure k)
    (W : WeierstrassCurve k) [W.IsElliptic] (p M : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hM : 1 ≤ M)
    (ℓ₀ : ℕ) [Fact ℓ₀.Prime] [FinitePadicExtension F ℓ₀]
    {W' : WeierstrassCurve F} [W'.IsElliptic] (hW : W⁄F = W') (hℓp : ¬ ℓ₀ ∣ p)
    (hpM_k : IsUnit ((p ^ M : ℕ) : k)) (hpM_F : IsUnit ((p ^ M : ℕ) : F))
    (hp_k : IsUnit (p : k))
    (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₁.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff (p ^ M), Φ • Φ • P = P)
    (hFrob : (frobSq σ₁ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : W'.TorsionCoeff (p ^ M), i • P = P)
    (hΦne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    LagrangianInvolutionDeep p M (localPairing W' (p ^ M) hpM_F)
      ((galoisConjOf k F σ₁ W (p ^ M) hW Φ).toZModLinearMap (p ^ M))
      (unramified W' (p ^ M)) := by
  subst hW
  have hpM0 : p ^ M ≠ 0 := pow_ne_zero M hp.out.ne_zero
  have hℓpM : ¬ ℓ₀ ∣ p ^ M := fun h ↦ hℓp ((Fact.out : ℓ₀.Prime).dvd_of_dvd_pow h)
  refine
    { hp2 := hp2
      involutive := fun c ↦ galoisConj_galoisConj k F σ₁ W (p ^ M) hΦN c
      isometry := fun a b ↦
        localTateWeilPairing_galoisConj k F σ₁ W (p ^ M) hpM_k hpM_F Φ b a
      preserves := fun u hu ↦ galoisConj_mem_unramified σ₁ W (p ^ M) Φ hu
      orth_le := mem_unramified_of_forall_localPairing_eq_zero (W⁄F) ℓ₀ hℓpM hpM_F
      cyclic_eigen := ?_ }
  set τU := (galoisConj k F σ₁ W (p ^ M) Φ).toZModLinearMap (p ^ M)
  set cEquiv := torsionEquiv k F σ₁ W (p ^ M)
  set ev := evalH1 (frobSq σ₁ Φ hΦN) (frobSq_smul σ₁ W (p ^ M) Φ hΦN hΦ2)
  let evLin : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff (p ^ M)) →ₗ[ZMod (p ^ M)]
      W.TorsionCoeff (p ^ M) :=
    (cEquiv.symm.toAddMonoidHom.comp ev).toZModLinearMap (p ^ M)
  have hev_inj : ∀ u₁ u₂ : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff (p ^ M)),
      u₁ ∈ unramified (W⁄F) (p ^ M) → u₂ ∈ unramified (W⁄F) (p ^ M) →
      evLin u₁ = evLin u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    have hsub : u₁ - u₂ ∈ unramified (W⁄F) (p ^ M) :=
      (unramified (W⁄F) (p ^ M)).sub_mem hu₁ hu₂
    have h0 : ev (u₁ - u₂) = 0 := by
      apply cEquiv.symm.injective
      rw [map_zero, map_sub, map_sub]
      exact sub_eq_zero.mpr heq
    exact sub_eq_zero.mp (eq_zero_of_mem_unramified_of_evalH1_eq_zero (W⁄F) (p ^ M)
      hFrob (frobSq_smul _ _ _ _ _ hΦ2) hI hsub h0)
  have hev_surj : ∀ P : W.TorsionCoeff (p ^ M),
      ∃ u ∈ unramified (W⁄F) (p ^ M), evLin u = P := by
    intro P
    obtain ⟨u, hu, heu⟩ := exists_mem_unramified_evalH1_eq σ₁ W (p ^ M)
      (Nat.pos_of_ne_zero hpM0) Φ hΦN hΦ2 hFrob hI (cEquiv P)
    exact ⟨u, hu, by change cEquiv.symm (ev u) = P; rw [heu, AddEquiv.symm_apply_apply]⟩
  have hev_τ : ∀ u, evLin (τU u) = Φ • evLin u := by
    intro u
    change cEquiv.symm (ev (galoisConj k F σ₁ W (p ^ M) Φ u)) = Φ • cEquiv.symm (ev u)
    rw [evalH1_galoisConj σ₁ W (p ^ M) Φ hΦN hΦ2, AddEquiv.symm_apply_apply]
  let φLin : W.TorsionCoeff (p ^ M) →ₗ[ZMod (p ^ M)] W.TorsionCoeff (p ^ M) :=
    (DistribSMul.toAddMonoidHom (W.TorsionCoeff (p ^ M)) Φ).toZModLinearMap (p ^ M)
  have hφ_inv : ∀ P, φLin (φLin P) = P := hΦ2
  have hcardE : Nat.card (W.TorsionCoeff (p ^ M)) = p ^ (2 * M) := by
    have : NeZero (p ^ M) := ⟨hpM0⟩
    rw [W.natCard_torsionCoeff hpM_k, ← pow_mul, mul_comm M 2]
  have hsplit := eigenEquivProd (p := p) (N := M) hp2 hφ_inv (δ := 1) (mul_one 1)
  have hcard_prod : Nat.card (eigenSubmodule φLin 1) * Nat.card (eigenSubmodule φLin (-1)) =
      p ^ (2 * M) := by
    rw [← Nat.card_prod, ← Nat.card_congr hsplit.toEquiv, hcardE]
  have htors_bound : ∀ σ : ZMod (p ^ M), σ = 1 ∨ σ = -1 →
      Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin σ) p).ker ≤ p := by
    intro σ hσ
    let Ep := W.TorsionCoeff p
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have hcardEp : Nat.card Ep = p ^ 2 := W.natCard_torsionCoeff hp_k
    let σp : ZMod p := if σ = 1 then 1 else -1
    have hσp : σp * σp = 1 := by by_cases h1 : σ = 1 <;> simp [σp, h1]
    let Ep_σ : Submodule (ZMod p) Ep :=
      { carrier := { P : Ep | Φ • P = σp • P }
        add_mem' := fun ha hb ↦ by change Φ • _ = _; rw [smul_add, ha, hb, smul_add]
        zero_mem' := by change Φ • (0 : Ep) = _; rw [smul_zero, smul_zero]
        smul_mem' := fun r a ha ↦ by
          change Φ • (r • a) = σp • (r • a)
          have hlin := ((DistribSMul.toAddMonoidHom Ep Φ).toZModLinearMap p).map_smul r a
          change Φ • (r • a) = r • (Φ • a) at hlin
          rw [hlin, ha, smul_comm] }
    have hEp_ne : Ep_σ ≠ ⊤ := by
      intro htop
      obtain ⟨P, hP⟩ := hΦne σp hσp
      exact hP (by have : P ∈ Ep_σ := htop ▸ Submodule.mem_top; exact this)
    have hdimEp : Module.finrank (ZMod p) Ep = 2 := by
      have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Ep)
      rw [Nat.card_zmod, hcardEp] at h
      exact Nat.pow_right_injective hp.out.two_le h.symm
    have hdim_lt : Module.finrank (ZMod p) Ep_σ < 2 := by
      rw [← hdimEp]
      exact Submodule.finrank_lt hEp_ne
    have hcard_Epσ : Nat.card Ep_σ ≤ p := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Ep_σ), Nat.card_zmod]
      exact (Nat.pow_le_pow_right hp.out.pos (by omega : Module.finrank (ZMod p) Ep_σ ≤ 1)).trans_eq
        (pow_one p)
    let incl : (nsmulAddMonoidHom (α := eigenSubmodule φLin σ) p).ker → Ep_σ :=
      fun x ↦ ⟨⟨x.1.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (congrArg (fun z : eigenSubmodule φLin σ ↦ z.1.1) x.2)⟩, by
        have hx : Φ • x.1.1 = σ • x.1.1 := mem_eigenSubmodule.mp x.1.2
        apply Subtype.ext
        rw [coe_smul_torsionCoeff]
        have hx1 := congrArg Subtype.val hx
        rcases hσ with rfl | rfl
        · simpa [σp] using hx1
        · have hneg1 : (-1 : ZMod (p ^ M)) ≠ (1 : ZMod (p ^ M)) := by
            intro heq
            have h2 : (2 : ZMod (p ^ M)) = 0 := by linear_combination -heq
            have hd : p ^ M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ M)).mp (by exact_mod_cast h2)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
              ((dvd_pow_self p (by omega)).trans hd))
          have hneg : ((-1 : ZMod (p ^ M)) • x.1.1 : W.TorsionCoeff (p ^ M)).1 = -x.1.1.1 := by
            rw [neg_one_smul]; rfl
          rw [coe_smul_torsionCoeff, hneg] at hx1
          simp only [σp, hneg1, ite_false, neg_one_smul]
          exact hx1⟩
    have hincl_inj : Function.Injective incl :=
      fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : Ep_σ ↦ z.1.1) h)))
    exact (Nat.card_le_card_of_injective incl hincl_inj).trans hcard_Epσ
  have h1_one : Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) 1).ker ≤ 1 := by
    have : Subsingleton (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) 1).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
        have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
        rw [ha, hb])⟩
    rw [Nat.card_unique]
  have h1_neg : Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) 1).ker ≤ 1 := by
    have : Subsingleton (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) 1).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
        have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
        rw [ha, hb])⟩
    rw [Nat.card_unique]
  have hle_pos : Nat.card (eigenSubmodule φLin 1) ≤ p ^ M := by
    have h := natCard_ker_nsmul_pow_mul_le (htors_bound 1 (Or.inl rfl)) h1_one M
    have heq : Nat.card (eigenSubmodule φLin 1) =
        Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) (p ^ M * 1)).ker :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x, by
            change (p ^ M * 1) • x = 0
            rw [mul_one]
            exact pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]; exact h.trans_eq (mul_one _)
  have hle_neg : Nat.card (eigenSubmodule φLin (-1)) ≤ p ^ M := by
    have h := natCard_ker_nsmul_pow_mul_le (htors_bound (-1) (Or.inr rfl)) h1_neg M
    have heq : Nat.card (eigenSubmodule φLin (-1)) =
        Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) (p ^ M * 1)).ker :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x, by
            change (p ^ M * 1) • x = 0
            rw [mul_one]
            exact pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]; exact h.trans_eq (mul_one _)
  have hcard_pos : Nat.card (eigenSubmodule φLin 1) = p ^ M := by
    have hpos : 0 < Nat.card (eigenSubmodule φLin 1) := Nat.card_pos
    have hpos' : 0 < Nat.card (eigenSubmodule φLin (-1)) := Nat.card_pos
    have hpow : p ^ (2 * M) = p ^ M * p ^ M := by rw [two_mul, pow_add]
    nlinarith
  have hcard_neg : Nat.card (eigenSubmodule φLin (-1)) = p ^ M := by
    have hpos : 0 < Nat.card (eigenSubmodule φLin 1) := Nat.card_pos
    have hpos' : 0 < Nat.card (eigenSubmodule φLin (-1)) := Nat.card_pos
    have hpow : p ^ (2 * M) = p ^ M * p ^ M := by rw [two_mul, pow_add]
    nlinarith
  intro δ hδ
  have hδ_cases := eq_one_or_eq_neg_one_of_mul_self_eq_one hp2 hδ
  have hcard_δ : Nat.card (eigenSubmodule φLin δ) = p ^ M := by
    rcases hδ_cases with rfl | rfl
    · exact hcard_pos
    · exact hcard_neg
  obtain ⟨⟨P₀, hP₀⟩, hP₀_ord, hP₀_gen⟩ :=
    exists_cyclic_gen_of_card_eq_pow hM hcard_δ (htors_bound δ hδ_cases)
  obtain ⟨u₀, hu₀U, hev_u₀⟩ := hev_surj P₀
  have hu₀τ : τU u₀ = δ • u₀ := by
    apply hev_inj _ _ (galoisConj_mem_unramified _ _ _ _ hu₀U)
      ((unramified (W⁄F) (p ^ M)).smul_mem δ hu₀U)
    change evLin (τU u₀) = evLin (δ • u₀)
    rw [hev_τ, map_smul, hev_u₀]
    exact mem_eigenSubmodule.mp hP₀
  have hu₀_ord : ordExp p u₀ = M := by
    have h1 : ordExp p (evLin u₀) ≤ ordExp p u₀ :=
      ordExp_map_le evLin.toAddMonoidHom (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) u₀)
    have h2 : ordExp p u₀ ≤ M := ordExp_le_zmod (p := p) (N := M) u₀
    have hP₀_eq : ordExp p P₀ = M := by
      have h3 := ordExp_map_eq_of_injective (p := p) (N := M)
        (f := (eigenSubmodule φLin δ).subtype.toAddMonoidHom) Subtype.val_injective
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) (⟨P₀, hP₀⟩ : eigenSubmodule φLin δ))
      exact h3.trans hP₀_ord
    rw [hev_u₀, hP₀_eq] at h1
    omega
  refine ⟨u₀, hu₀U, hu₀τ, hu₀_ord, fun u huU huτ ↦ ?_⟩
  have hev_mem : evLin u ∈ eigenSubmodule φLin δ := by
    rw [mem_eigenSubmodule]
    change Φ • evLin u = δ • evLin u
    rw [← hev_τ]
    have huτ' : τU u = δ • u := huτ
    rw [huτ', map_smul]
  obtain ⟨c, hc⟩ := hP₀_gen ⟨evLin u, hev_mem⟩
  refine ⟨c, hev_inj u (c • u₀) huU ((unramified (W⁄F) (p ^ M)).smul_mem c hu₀U) ?_⟩
  rw [map_smul, hev_u₀]
  exact congrArg Subtype.val hc

/-- **Local Lagrangian involution at modulus `p ^ M`** (`1 ≤ M ≤ N`) at a level-`p^N` Kolyvagin
place `ℓ`: every eigenspace `(U_ℓ)^δ` (`δ² = 1`) is cyclic of order `p ^ M`, `U_ℓ` contains its
left orthogonal under the local Tate pairing, and `Φ` is an isometric involution. -/
theorem lagrangianInvolutionDeep_at_kolyvaginPlacePow (hp2 : p ≠ 2) {M N : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (ℓ : KolyvaginPlacePow K W p N) :
    LagrangianInvolutionDeep p M (localPairingAtPow W p M ℓ) (localConjAtPow W p M ℓ)
      (unramifiedAtPow W p M ℓ) := by
  obtain ⟨he, hf, hℓp, hI_N, hΦ2_N, hΦne⟩ := ℓ.isKolyvagin
  have hdvd : p ^ M ∣ p ^ N := Nat.pow_dvd_pow p hMN
  have hI : ∀ i ∈ separableClosureInertiaSubgroup (ℓ.w.adicCompletion K),
      ∀ P : ((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ M), i • P = P := fun i hi P ↦ by
    apply torsionCoeffCastIncl_injective ((W⁄K)⁄(ℓ.w.adicCompletion K)) hdvd
    rw [torsionCoeffCastIncl_smul]
    exact hI_N i hi _
  have hΦ2 : ∀ P : (W⁄(ℓ.v.adicCompletion k)).TorsionCoeff (p ^ M),
      frobLift (ℓ.v.adicCompletion k) • frobLift (ℓ.v.adicCompletion k) • P = P := fun P ↦ by
    apply torsionCoeffCastIncl_injective (W⁄(ℓ.v.adicCompletion k)) hdvd
    rw [torsionCoeffCastIncl_smul, torsionCoeffCastIncl_smul]
    exact hΦ2_N _
  have hpM0 : p ^ M ≠ 0 := pow_ne_zero M hp.out.ne_zero
  have hΦ := mk_frobLift (ℓ.v.adicCompletion k)
  have hΦN := mul_self_mem_fixingSubgroup (localEmb ℓ.v ℓ.w) he hf hΦ
  let := HeightOneSpectrum.finitePadicExtension ℓ.w
  have : Fact (Rat.HeightOneSpectrum.primesEquiv
      (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)).prop⟩
  exact lagrangianInvolutionDeep_galoisConjOf (localEmb ℓ.v ℓ.w) (W⁄(ℓ.v.adicCompletion k)) p M
    hp2 hM _ (baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K) (F := ℓ.w.adicCompletion K) W)
    hℓp (Nat.cast_ne_zero.2 hpM0).isUnit (Nat.cast_ne_zero.2 hpM0).isUnit
    (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit _ hΦN hΦ2
    (frobSq_eq_unramifiedQuotientFrobenius (localEmb ℓ.v ℓ.w) he hf hΦ hΦN) hI hΦne

end LocalCohomologyPow

section DivisibilityPow

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {W : WeierstrassCurve k} {p : ℕ} [hp : Fact p.Prime]

private theorem isIntegral_valExt_pow {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] : IsIntegral 𝒪[M] (E⁄M) := by
  refine ⟨(integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]), ?_⟩
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  have h1 : (algebraMap 𝒪[M] M).comp (algebraMap 𝒪[L] 𝒪[M]) =
      (algebraMap L M).comp (algebraMap 𝒪[L] L) :=
    RingHom.ext fun x ↦ by
      change algebraMap L M (x : L) = algebraMap L M (x : L)
      rfl
  rw [h1, ← WeierstrassCurve.map_map]
  exact congrArg (·.map (algebraMap L M)) (baseChange_integralModel_eq 𝒪[L] E).symm

private theorem isElliptic_integralModel_valExt_pow {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_pow E
    (integralModel 𝒪[M] (E⁄M)).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_pow E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  rw [h]; infer_instance

omit [IsGalois k K] in
/-- At a level-`p^N` Kolyvagin place, all of `G_{K_w}` acts trivially on `((W⁄k_v)⁄K_w)[p^N]`. -/
theorem KolyvaginPlacePow.smul_torsionCoeff_eq_self {N : ℕ}
    (ℓ : KolyvaginPlacePow K W p N)
    (T : ((W⁄(ℓ.v.adicCompletion k))⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ N))
    (g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K)) : g • T = T := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  obtain ⟨he, hf, _, hI, hΦ2, _⟩ := ℓ.isKolyvagin
  set Φ := frobLift kv
  have hΦ := mk_frobLift kv
  have hΦN := mul_self_mem_fixingSubgroup (localEmb ℓ.v ℓ.w) he hf hΦ
  have hFrob := frobSq_eq_unramifiedQuotientFrobenius (localEmb ℓ.v ℓ.w) he hf hΦ hΦN
  have hI' : ∀ i ∈ separableClosureInertiaSubgroup Kw, i • T = T := by
    intro i hi
    have heq := baseChange_square (k := kv) (F₀ := K) (F := Kw) W
    have h := hI i hi
      (AddEquiv.cast (M := fun V : WeierstrassCurve Kw ↦ V.TorsionCoeff (p ^ N)) heq T)
    rw [← cast_torsionCoeff_smul] at h
    exact (AddEquiv.cast (M := fun V : WeierstrassCurve Kw ↦ V.TorsionCoeff (p ^ N)) heq).injective h
  let S : Subgroup (AbsoluteGaloisGroup Kw) :=
    { carrier := {g | g • T = T}
      one_mem' := one_smul _ T
      mul_mem' := fun {a b} ha hb ↦ by change (a * b) • T = T; rw [mul_smul, hb, ha]
      inv_mem' := fun {a} ha ↦ by change a⁻¹ • T = T; rw [inv_smul_eq_iff]; exact ha.symm }
  have hclosed : IsClosed (S : Set (AbsoluteGaloisGroup Kw)) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hle : Subgroup.zpowers (frobSq (localEmb ℓ.v ℓ.w) Φ hΦN) ⊔
      separableClosureInertiaSubgroup Kw ≤ S :=
    sup_le (Subgroup.zpowers_le.mpr (frobSq_smul (localEmb ℓ.v ℓ.w) (W⁄kv) (p ^ N) Φ hΦN hΦ2 T))
      (fun i hi ↦ hI' i hi)
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup hFrob]
    exact Subgroup.topologicalClosure_minimal _ hle hclosed
  change g ∈ S
  rw [htop]
  trivial

omit [IsGalois k K] in
/-- At a level-`p^N` Kolyvagin place, all of `G_{K_w}` acts trivially on `((W⁄K)⁄K_w)[p^N]`. -/
theorem KolyvaginPlacePow.smul_torsionCoeff_base_eq_self {N : ℕ}
    (ℓ : KolyvaginPlacePow K W p N)
    (T : ((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ N))
    (g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K)) : g • T = T := by
  have heq := (baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K)
    (F := ℓ.w.adicCompletion K) W).symm
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve (ℓ.w.adicCompletion K) ↦ V.TorsionCoeff (p ^ N)) heq
  apply e.injective
  dsimp only [e]
  rw [cast_torsionCoeff_smul]
  exact ℓ.smul_torsionCoeff_eq_self (e T) g

/-- Finite-field core of automatic `p^N`-divisibility: if `#C(F₂)[p^N] ≥ p^{2N}` and `Fr` is
neither `+1` nor `−1` on `C(F₂)[p]`, then `p^N ∣ #F + 1` and `p^N ∣ a_q`. -/
private theorem pow_dvd_card_add_one_and_trace_of_card_torsion_ge
    {F F₂ : Type*} [Field F] [Fintype F] [Field F₂] [Fintype F₂] [Algebra F F₂] [DecidableEq F₂]
    (C : WeierstrassCurve F) [C.IsElliptic] (hdeg : Module.finrank F F₂ = 2)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpF : (p : F₂) ≠ 0) {N : ℕ}
    (hcard_red_ge : p ^ (2 * N) ≤
      Nat.card (AddSubgroup.torsionBy (C⁄F₂).toAffine.Point (p ^ N)))
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P) :
    p ^ N ∣ Nat.card F + 1 ∧ ((p ^ N : ℕ) : ℤ) ∣ C.frobeniusTrace := by
  have : Finite (C⁄F₂).toAffine.Point :=
    Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point ↦ match Q with
      | .zero => (none : Option (F₂ × F₂))
      | .some x y _ => some (x, y))
      (fun a b h ↦ by cases a <;> cases b <;> simp_all)
  set Kp := (nsmulAddMonoidHom (α := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker)
    (p ^ N)).ker
  set Km := (nsmulAddMonoidHom (α := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker)
    (p ^ N)).ker
  let splitMap : AddSubgroup.torsionBy (C⁄F₂).toAffine.Point (p ^ N) →+ Kp × Km :=
    { toFun := fun x ↦
        (⟨⟨x.1 + quadFrob C x.1, by
            change quadFrob C (x.1 + quadFrob C x.1) - (x.1 + quadFrob C x.1) = 0
            rw [map_add, quadFrob_quadFrob C hdeg]; abel⟩,
          Subtype.ext (by
            change p ^ N • (x.1 + quadFrob C x.1) = 0
            rw [nsmul_add, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero,
              add_zero])⟩,
         ⟨⟨x.1 - quadFrob C x.1, by
            change quadFrob C (x.1 - quadFrob C x.1) + (x.1 - quadFrob C x.1) = 0
            rw [map_sub, quadFrob_quadFrob C hdeg]; abel⟩,
          Subtype.ext (by
            change p ^ N • (x.1 - quadFrob C x.1) = 0
            rw [nsmul_sub, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero,
              sub_self])⟩)
      map_zero' := Prod.ext (Subtype.ext (Subtype.ext (by simp))) (Subtype.ext (Subtype.ext (by simp)))
      map_add' := fun a b ↦ Prod.ext
        (Subtype.ext (Subtype.ext (by
          change (a.1 + b.1) + quadFrob C (a.1 + b.1) =
            (a.1 + quadFrob C a.1) + (b.1 + quadFrob C b.1)
          rw [map_add]; abel)))
        (Subtype.ext (Subtype.ext (by
          change (a.1 + b.1) - quadFrob C (a.1 + b.1) =
            (a.1 - quadFrob C a.1) + (b.1 - quadFrob C b.1)
          rw [map_add]; abel))) }
  have hsplit_inj : Function.Injective splitMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hp0 : x.1 + quadFrob C x.1 = 0 := congrArg (fun z : Kp × Km ↦ z.1.1.1) hx
    have hm0 : x.1 - quadFrob C x.1 = 0 := congrArg (fun z : Kp × Km ↦ z.2.1.1) hx
    have h2x : 2 • x.1 = 0 := by
      rw [two_nsmul]
      calc x.1 + x.1 = (x.1 + quadFrob C x.1) + (x.1 - quadFrob C x.1) := by abel
        _ = 0 := by rw [hp0, hm0, add_zero]
    have hcop2 : Nat.Coprime 2 (p ^ N) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right N
    have hord : addOrderOf x.1 ∣ Nat.gcd 2 (p ^ N) :=
      Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2x)
        (addOrderOf_dvd_of_nsmul_eq_zero (AddSubgroup.torsionBy.nsmul_iff.mp x.2))
    rw [hcop2, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hord
  have hprod_ge : p ^ (2 * N) ≤ Nat.card Kp * Nat.card Km := by
    rw [← Nat.card_prod]
    exact hcard_red_ge.trans (Nat.card_le_card_of_injective splitMap hsplit_inj)
  obtain ⟨htp, htm⟩ := natCard_torsion_quadFrob_le C hdeg hp2 hpF hne1 hne2
  have hle_P : Nat.card Kp ≤ p ^ N := by
    let Hp := (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker
    have h1 : Nat.card (nsmulAddMonoidHom (α := Hp) 1).ker ≤ 1 := by
      have : Subsingleton (nsmulAddMonoidHom (α := Hp) 1).ker :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
          have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
          rw [ha, hb])⟩
      rw [Nat.card_unique]
    have hbound : Nat.card (nsmulAddMonoidHom (α := Hp) (p ^ N * 1)).ker ≤ p ^ N * 1 :=
      natCard_ker_nsmul_pow_mul_le htp h1 N
    rw [mul_one] at hbound
    exact hbound
  have hle_M : Nat.card Km ≤ p ^ N := by
    let Hm := (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker
    have h1 : Nat.card (nsmulAddMonoidHom (α := Hm) 1).ker ≤ 1 := by
      have : Subsingleton (nsmulAddMonoidHom (α := Hm) 1).ker :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
          have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
          rw [ha, hb])⟩
      rw [Nat.card_unique]
    have hbound : Nat.card (nsmulAddMonoidHom (α := Hm) (p ^ N * 1)).ker ≤ p ^ N * 1 :=
      natCard_ker_nsmul_pow_mul_le htm h1 N
    rw [mul_one] at hbound
    exact hbound
  have hpow2 : p ^ (2 * N) = p ^ N * p ^ N := by rw [two_mul, pow_add]
  have heq_P : Nat.card Kp = p ^ N := by nlinarith
  have heq_M : Nat.card Km = p ^ N := by nlinarith
  have hdvd_sub : p ^ N ∣ Nat.card (quadFrob C - AddMonoidHom.id (C⁄F₂).toAffine.Point).ker :=
    ⟨Kp.index, by rw [← heq_P, mul_comm, AddSubgroup.index_mul_card]⟩
  have hdvd_add : p ^ N ∣ Nat.card (quadFrob C + AddMonoidHom.id (C⁄F₂).toAffine.Point).ker :=
    ⟨Km.index, by rw [← heq_M, mul_comm, AddSubgroup.index_mul_card]⟩
  have hZ_sub : ((p ^ N : ℕ) : ℤ) ∣ (Nat.card F : ℤ) + 1 - C.frobeniusTrace := by
    rw [← natCard_ker_quadFrob_sub_id C hdeg]
    exact_mod_cast hdvd_sub
  have hZ_add : ((p ^ N : ℕ) : ℤ) ∣ (Nat.card F : ℤ) + 1 + C.frobeniusTrace := by
    rw [← natCard_ker_quadFrob_add_id C hdeg]
    exact_mod_cast hdvd_add
  have hcop : IsCoprime ((p ^ N : ℕ) : ℤ) 2 := by
    have h1 : IsCoprime (p : ℤ) 2 :=
      (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h))
    simpa [Nat.cast_pow] using h1.pow_left (m := N)
  have h2q : ((p ^ N : ℕ) : ℤ) ∣ 2 * ((Nat.card F : ℤ) + 1) := by
    convert dvd_add hZ_sub hZ_add using 1; ring
  have h2a : ((p ^ N : ℕ) : ℤ) ∣ 2 * C.frobeniusTrace := by
    convert dvd_sub hZ_add hZ_sub using 1; ring
  refine ⟨?_, hcop.dvd_of_dvd_mul_left h2a⟩
  have hqZ : ((p ^ N : ℕ) : ℤ) ∣ ((Nat.card F + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcop.dvd_of_dvd_mul_left h2q
  exact_mod_cast hqZ

omit [IsGalois k K] in
/-- At a level-`p^N` Kolyvagin place of good reduction, `#C(𝓀[K_w])[p^N] ≥ p^{2N}` because
`G_{K_w}` fixes `E[p^N]` and reduction injects `E(K_w)[p^N]` into `C(𝓀[K_w])[p^N]`. -/
private theorem card_reduced_torsion_ge_of_kolyvaginPlacePow {N : ℕ}
    (ℓ : KolyvaginPlacePow K W p N)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]] :
    let kv := ℓ.v.adicCompletion k
    let Kw := ℓ.w.adicCompletion K
    let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
    p ^ (2 * N) ≤ Nat.card (AddSubgroup.torsionBy (C⁄𝓀[Kw]).toAffine.Point (p ^ N)) := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let : DecidableEq Kw := Classical.decEq Kw
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_valExt_pow (W⁄kv)
  have hKw_ell_im : (integralModel 𝒪[Kw] ((W⁄kv)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_valExt_pow (W⁄kv)
  have : ((W⁄kv)⁄Kw).IsElliptic := by
    rw [← baseChange_integralModel_eq 𝒪[Kw] ((W⁄kv)⁄Kw)]; infer_instance
  have hpN0 : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have hpN_Kw : IsUnit ((p ^ N : ℕ) : Kw) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hpN_res : ((p ^ N : ℕ) : 𝓀[Kw]) ≠ 0 := by
    push_cast
    exact pow_ne_zero N hp_res
  have hcard_Kw : Nat.card (AddSubgroup.torsionBy ((W⁄kv)⁄Kw).toAffine.Point (p ^ N)) =
      p ^ (2 * N) := by
    have : NeZero (p ^ N) := ⟨hpN0⟩
    have heq : AddSubgroup.torsionBy ((W⁄kv)⁄Kw).toAffine.Point (p ^ N) ≃
        ((W⁄kv)⁄Kw).TorsionCoeff (p ^ N) :=
      (((W⁄kv)⁄Kw).baseTorsionEquivInvariants (p ^ N)).toEquiv.trans
        { toFun := Subtype.val
          invFun := fun T ↦ ⟨T, fun g ↦ ℓ.smul_torsionCoeff_eq_self T g⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, ((W⁄kv)⁄Kw).natCard_torsionCoeff hpN_Kw, ← pow_mul, mul_comm N 2]
  have hC_eq : (integralModel (valuation Kw).valuationSubring ((W⁄kv)⁄Kw).toAffine).map
      (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw] := by
    have h1 : integralModel 𝒪[Kw] ((W⁄kv)⁄Kw) =
        (integralModel 𝒪[kv] (W⁄kv)).map (algebraMap 𝒪[kv] 𝒪[Kw]) :=
      integralModel_baseChange (R := 𝒪[kv]) (S := 𝒪[Kw])
        (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation Kw) x)
        (W⁄kv)
    change (integralModel 𝒪[Kw] ((W⁄kv)⁄Kw)).map (residue 𝒪[Kw]) =
      ((integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])).map (algebraMap 𝓀[kv] 𝓀[Kw])
    rw [h1, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
  have : (integralModel (valuation Kw).valuationSubring ((W⁄kv)⁄Kw).toAffine).IsElliptic :=
    hKw_ell_im
  let eCast := AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hC_eq
  let redTors : AddSubgroup.torsionBy ((W⁄kv)⁄Kw).toAffine.Point (p ^ N) →+
      AddSubgroup.torsionBy (C⁄𝓀[Kw]).toAffine.Point (p ^ N) :=
    { toFun := fun P ↦ ⟨eCast (Affine.Point.reductionHom (valuation Kw) P.1),
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2,
            map_zero, map_zero])⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hred_inj : Function.Injective redTors := by
    intro a b hab
    apply Subtype.ext
    have hsub_red : Affine.Point.reductionHom (valuation Kw) (a.1 - b.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (eCast.injective (congrArg Subtype.val hab))
    have hsub_tors : p ^ N • (a.1 - b.1) = 0 := by
      rw [smul_sub, AddSubgroup.torsionBy.nsmul_iff.mp a.2,
        AddSubgroup.torsionBy.nsmul_iff.mp b.2, sub_self]
    have hmem : a.1 - b.1 ∈ ((W⁄kv)⁄Kw).toAffine.nonsingularReduction (valuation Kw) := by simp
    have hker : (⟨a.1 - b.1, hmem⟩ : ((W⁄kv)⁄Kw).toAffine.nonsingularReduction (valuation Kw)) ∈
        (((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw)).ker := by
      change ((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw) ⟨_, hmem⟩ = 0
      rw [← Affine.Point.reductionHom_apply (valuation Kw), hsub_red]
    have hinj := (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField
      ((W⁄kv)⁄Kw).toAffine hpN_res).1
    have h0 : (⟨⟨a.1 - b.1, hmem⟩, hker⟩ :
        (((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw)).ker) = 0 :=
      hinj (Subtype.ext (Subtype.ext (by
        change p ^ N • (a.1 - b.1) = p ^ N • (0 : ((W⁄kv)⁄Kw).toAffine.Point)
        rw [hsub_tors, nsmul_zero])))
    exact sub_eq_zero.mp (congrArg (fun z ↦ z.1.1) h0)
  have : Finite (C⁄𝓀[Kw]).toAffine.Point :=
    Finite.of_injective (fun Q : (C⁄𝓀[Kw]).toAffine.Point ↦ match Q with
      | .zero => (none : Option (𝓀[Kw] × 𝓀[Kw]))
      | .some x y _ => some (x, y))
      (fun a b h ↦ by cases a <;> cases b <;> simp_all)
  exact hcard_Kw ▸ Nat.card_le_card_of_injective redTors hred_inj

/-- **Automatic `p^N`-divisibility at a level-`p^N` Kolyvagin place** (over any base number field
`k`): for an odd prime `p`, `1 ≤ N`, and a level-`p^N` Kolyvagin place `ℓ` of good reduction, both
`p ^ N ∣ #𝓀[k_v] + 1` and `(p ^ N : ℤ) ∣ a_{k_v}(Ẽ)` hold automatically. -/
theorem pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow (hp2 : p ≠ 2) {N : ℕ} (hN : 1 ≤ N)
    (ℓ : KolyvaginPlacePow K W p N)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic] :
    p ^ N ∣ Nat.card 𝓀[ℓ.v.adicCompletion k] + 1 ∧
      ((p ^ N : ℕ) : ℤ) ∣ ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let : Fintype 𝓀[kv] := Fintype.ofFinite 𝓀[kv]
  let : Fintype 𝓀[Kw] := Fintype.ofFinite 𝓀[Kw]
  let : DecidableEq 𝓀[Kw] := Classical.decEq 𝓀[Kw]
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hdeg : Module.finrank 𝓀[kv] 𝓀[Kw] = 2 := ℓ.isKolyvagin.inertiaDegree_eq
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hcard_red_ge : p ^ (2 * N) ≤
      Nat.card (AddSubgroup.torsionBy (C⁄𝓀[Kw]).toAffine.Point (p ^ N)) :=
    card_reduced_torsion_ge_of_kolyvaginPlacePow ℓ
  have hne := (ℓ.toKolyvaginPlace hN).exists_torsion_quadFrob_ne
  exact pow_dvd_card_add_one_and_trace_of_card_torsion_ge C hdeg hp2 hp_res hcard_red_ge
    hne.1 hne.2

private theorem isElliptic_integralModel_congr_pow {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_frobeniusTrace_congr_pow {L : Type*} [Field L] [ValuativeRel L]
    [Finite 𝓀[L]] {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    ((integralModel 𝒪[L] E₁).map (residue 𝒪[L])).frobeniusTrace =
      ((integralModel 𝒪[L] E₂).map (residue 𝒪[L])).frobeniusTrace := by
  subst h; rfl

/-- **Automatic `p^N`-divisibility over `ℚ`**: at a level-`p^N` Kolyvagin place `ℓ` of good
reduction above a rational prime `q = primesEquiv ℓ.v`, both `p ^ N ∣ q + 1` and
`(p ^ N : ℤ) ∣ a_q` hold automatically. -/
theorem pow_dvd_prime_add_one_and_trace_of_kolyvaginPlacePow
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {N : ℕ} (hN : 1 ≤ N)
    (ℓ : KolyvaginPlacePow K W p N)
    [hint : IsIntegral 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))]
    [hell : (integralModel 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))).IsElliptic] :
    p ^ N ∣ (Rat.HeightOneSpectrum.primesEquiv ℓ.v : ℕ) + 1 ∧
      ((p ^ N : ℕ) : ℤ) ∣ ((integralModel 𝒪[ℓ.v.adicCompletion ℚ] (W⁄(ℓ.v.adicCompletion ℚ))).map
        (residue 𝒪[ℓ.v.adicCompletion ℚ])).frobeniusTrace := by
  have hWeq : W⁄(ℓ.v.adicCompletion ℚ) =
      @WeierstrassCurve.baseChange ℚ _ W (ℓ.v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v) := by
    change W.map _ = W.map _
    congr 1
    exact RingHom.ext fun q ↦ by simp
  have hint' : IsIntegral 𝒪[ℓ.v.adicCompletion ℚ]
      (@WeierstrassCurve.baseChange ℚ _ W (ℓ.v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v)) := hWeq ▸ hint
  have hell' := @isElliptic_integralModel_congr_pow _ _ _ _ _ hWeq hint hint' hell
  have h := @pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow ℚ K _ _ _ _ _ _ W p _ hp2 N hN ℓ
    hint' hell'
  rw [natCard_residueField_rat_eq_primesEquiv,
    ← @integralModel_frobeniusTrace_congr_pow _ _ _ _ _ _ hWeq hint hint'] at h
  exact h

end DivisibilityPow

end TauTrack.KolyvaginDeep
