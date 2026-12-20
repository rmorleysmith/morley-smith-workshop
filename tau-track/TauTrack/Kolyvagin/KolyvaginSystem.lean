module

public import TauTrack.Kolyvagin.ChebotarevStep
public import TauTrack.Kolyvagin.KolyvaginArgument

/-!
# Kolyvagin's bound from a Kolyvagin system

Let `K/k` be a quadratic Galois extension of number fields embedded in `kˢ` by `σ₀`, `E/k` an
elliptic curve, `p` an odd prime with `ρ̄_p` surjective over `k`, and `τ ∈ G_k \ G_K` acting on
`E[p]` as an involution that is neither `1` nor `−1`. Fix a finite set `B₀` of places of `k` and
index the local data by the Kolyvagin places `w | v` with `v ∉ B₀` (`KolyvaginPlace`). At such a
place the data of `KolyvaginArgument` are:

* `H = H¹(K, E[p])` with the involution `galoisConj τ`;
* `V_ℓ = H¹(K_w, E[p])` with the local Tate pairing, the involution induced by a Frobenius lift of
  `k_v`, and the unramified classes `U_ℓ`;
* `loc_ℓ` the restriction to the decomposition group at `w`.

**Theorem** (`kolyvaginArgument_of_isKolyvaginSystem`). Every hypothesis of `KolyvaginArgument`
other than those on `Sel` and on the classes `κ` holds:

* the involution and its compatibility with `loc_ℓ` (`torsionRes_galoisConj_frobLift`);
* the Lagrangian structure at each place (`lagrangianInvolution_galoisConjOf`, Tate's local
  duality and the unramified condition at `ℓ ∤ p`);
* both Chebotarev conditions (`exists_kolyvaginPlace_localization_ne_zero_ne_zero` and
  `exists_kolyvaginPlace_localization_ne_zero_eq_zero`).

The remaining inputs, the local conditions of `Sel` at Kolyvagin places and the eigen,
singularity and reciprocity properties of the classes `κ₁`, `κ_ℓ`, `κ_{ℓ₁ℓ₂}`, form
`IsKolyvaginSystem`. **Corollary** (`sel_eq_span_of_isKolyvaginSystem`): `Sel = 𝔽_p · κ₁`.

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel
  IsDedekindDomain NumberField
open scoped AdicCompletionExtension

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  (p : ℕ) [Fact p.Prime]

variable (K) in
/-- The Kolyvagin places `w | v` with `v` outside a given set `B₀` of places of `k`. -/
abbrev KolyvaginPlaceAway (B₀ : Set (HeightOneSpectrum (𝓞 k))) :=
  {ℓ : KolyvaginPlace K W p // ℓ.v ∉ B₀}

/-- The local cohomology `H¹(K_w, E[p])` at a Kolyvagin place. -/
abbrev LocalH1 (ℓ : KolyvaginPlace K W p) :=
  H1 (AbsoluteGaloisGroup (ℓ.w.adicCompletion K))
    (((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff p)

/-- The involution of `H¹(K, E[p])` induced by `τ`. -/
noncomputable def globalConj (τ : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p) :=
  (galoisConj k K σ₀ W p τ).toZModLinearMap p

/-- The localization `H¹(K, E[p]) → H¹(K_w, E[p])`. -/
noncomputable def locAt (ℓ : KolyvaginPlace K W p) :
    H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p) →ₗ[ZMod p] LocalH1 W p ℓ :=
  ((W⁄K).torsionRes (localization ℓ.w) p).toZModLinearMap p

/-- The involution of `H¹(K_w, E[p])` induced by a Frobenius lift of `k_v`. -/
noncomputable def localConjAt (ℓ : KolyvaginPlace K W p) :
    LocalH1 W p ℓ →ₗ[ZMod p] LocalH1 W p ℓ :=
  galoisConjLinOf (ℓ.v.adicCompletion k) (ℓ.w.adicCompletion K) (localEmb ℓ.v ℓ.w)
    (W⁄(ℓ.v.adicCompletion k)) p
    (baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K) (F := ℓ.w.adicCompletion K) W)
    (frobLift (ℓ.v.adicCompletion k))

/-- The local Tate pairing on `H¹(K_w, E[p])`. -/
noncomputable def localPairingAt (ℓ : KolyvaginPlace K W p) :
    LocalH1 W p ℓ →ₗ[ZMod p] LocalH1 W p ℓ →ₗ[ZMod p] ZMod p :=
  localPairing ((W⁄K)⁄(ℓ.w.adicCompletion K)) p
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit

/-- The unramified classes in `H¹(K_w, E[p])`. -/
noncomputable def unramifiedAt (ℓ : KolyvaginPlace K W p) : Submodule (ZMod p) (LocalH1 W p ℓ) :=
  unramified ((W⁄K)⁄(ℓ.w.adicCompletion K)) p

variable {W p}

/-- **The local structure at a Kolyvagin place**: the local Tate pairing, the Frobenius involution
and the unramified classes form a `LagrangianInvolution`. -/
theorem lagrangianInvolution_at (ℓ : KolyvaginPlace K W p) :
    LagrangianInvolution (localPairingAt W p ℓ) (localConjAt W p ℓ) (unramifiedAt W p ℓ) := by
  obtain ⟨he, hf, hℓp, hI, hΦ2, hΦne⟩ := ℓ.isKolyvagin
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hΦ := mk_frobLift (ℓ.v.adicCompletion k)
  have hΦN := mul_self_mem_fixingSubgroup (localEmb ℓ.v ℓ.w) he hf hΦ
  let := HeightOneSpectrum.finitePadicExtension ℓ.w
  have : Fact (Rat.HeightOneSpectrum.primesEquiv
      (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)).prop⟩
  exact lagrangianInvolution_galoisConjOf (localEmb ℓ.v ℓ.w) (W⁄(ℓ.v.adicCompletion k)) p _
    (baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K) (F := ℓ.w.adicCompletion K) W) hℓp
    (Nat.cast_ne_zero.2 hp0).isUnit (Nat.cast_ne_zero.2 hp0).isUnit _ hΦN hΦ2
    (frobSq_eq_unramifiedQuotientFrobenius (localEmb ℓ.v ℓ.w) he hf hΦ hΦN) hI hΦne

/-- **The properties of a Kolyvagin system** for `Sel` and classes `κ₁`, `κ_ℓ`, `κ_{ℓ₁ℓ₂}`
indexed by the Kolyvagin places away from `B₀`: the local conditions of `Sel`, the eigenvalues
of `τ`, the singular parts (A4) and reciprocity. -/
structure IsKolyvaginSystem (τ : AbsoluteGaloisGroup k) (B₀ : Set (HeightOneSpectrum (𝓞 k)))
    (Sel : Submodule (ZMod p) (H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))) (ε : ZMod p)
    (κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (κ₂ : KolyvaginPlaceAway K W p B₀ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (κ₃ : KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₀ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) : Prop where
  ε_mul_ε : ε * ε = 1
  loc_mem : ∀ ℓ : KolyvaginPlaceAway K W p B₀, ∀ s ∈ Sel, locAt W p ℓ.1 s ∈ unramifiedAt W p ℓ.1
  κ₁_mem : κ₁ ∈ Sel
  κ₁_ne_zero : κ₁ ≠ 0
  map_κ₁ : globalConj σ₀ W p τ κ₁ = ε • κ₁
  map_κ₂ : ∀ ℓ, globalConj σ₀ W p τ (κ₂ ℓ) = (-ε) • κ₂ ℓ
  map_κ₃ : ∀ ℓ₁ ℓ₂, globalConj σ₀ W p τ (κ₃ ℓ₁ ℓ₂) = ε • κ₃ ℓ₁ ℓ₂
  sing₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₀, locAt W p ℓ.1 κ₁ ≠ 0 →
    locAt W p ℓ.1 (κ₂ ℓ) ∉ unramifiedAt W p ℓ.1
  sing₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₀, ℓ₁ ≠ ℓ₂ → locAt W p ℓ₂.1 (κ₂ ℓ₁) ≠ 0 →
    locAt W p ℓ₂.1 (κ₃ ℓ₁ ℓ₂) ∉ unramifiedAt W p ℓ₂.1
  recip₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₀, ∀ s ∈ Sel,
    localPairingAt W p ℓ.1 (locAt W p ℓ.1 s) (locAt W p ℓ.1 (κ₂ ℓ)) = 0
  recip₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₀, ℓ₁ ≠ ℓ₂ → ∀ s ∈ Sel,
    localPairingAt W p ℓ₁.1 (locAt W p ℓ₁.1 s) (locAt W p ℓ₁.1 (κ₃ ℓ₁ ℓ₂)) +
      localPairingAt W p ℓ₂.1 (locAt W p ℓ₂.1 s) (locAt W p ℓ₂.1 (κ₃ ℓ₁ ℓ₂)) = 0

/-- **Theorem A.** A Kolyvagin system over the Kolyvagin places away from a finite set `B₀`
satisfies all the hypotheses of the abstract argument `KolyvaginArgument`. -/
theorem kolyvaginArgument_of_isKolyvaginSystem (hK : Module.finrank k K = 2) (hp : p ≠ 2)
    (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    {B₀ : Set (HeightOneSpectrum (𝓞 k))} (hB₀ : B₀.Finite)
    {Sel : Submodule (ZMod p) (H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))} {ε : ZMod p}
    {κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₂ : KolyvaginPlaceAway K W p B₀ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₃ : KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₀ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    (hsys : IsKolyvaginSystem σ₀ τ B₀ Sel ε κ₁ κ₂ κ₃) :
    KolyvaginArgument (V := fun ℓ : KolyvaginPlaceAway K W p B₀ => LocalH1 W p ℓ.1)
      (globalConj σ₀ W p τ) Sel (fun ℓ => localPairingAt W p ℓ.1)
      (fun ℓ => localConjAt W p ℓ.1) (fun ℓ => unramifiedAt W p ℓ.1) (fun ℓ => locAt W p ℓ.1) ε
      κ₁ κ₂ κ₃ := by
  classical
  have hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ₀ hK)).2 Iff.rfl
  -- The finite set of places to avoid, given a finite set of Kolyvagin places.
  have away : ∀ S : Finset (KolyvaginPlaceAway K W p B₀), ∀ ℓ : KolyvaginPlace K W p,
      ℓ.v ∉ B₀ ∪ (S.image fun ℓ' => ℓ'.1.v : Set (HeightOneSpectrum (𝓞 k))) →
        ∃ hℓ : ℓ.v ∉ B₀, (⟨ℓ, hℓ⟩ : KolyvaginPlaceAway K W p B₀) ∉ S := fun S ℓ hℓ =>
    ⟨fun h => hℓ (Or.inl h), fun hS => hℓ (Or.inr (Finset.mem_coe.2
      (Finset.mem_image_of_mem (fun ℓ' : KolyvaginPlaceAway K W p B₀ => ℓ'.1.v) hS)))⟩
  have hfin : ∀ S : Finset (KolyvaginPlaceAway K W p B₀),
      (B₀ ∪ (S.image fun ℓ' => ℓ'.1.v : Set (HeightOneSpectrum (𝓞 k)))).Finite :=
    fun S => hB₀.union (Finset.finite_toSet _)
  refine
    { two_ne_zero := ?_
      ε_mul_ε := hsys.ε_mul_ε
      involutive := fun c => galoisConj_galoisConj k K σ₀ W p hτN c
      lagrangian := fun ℓ => lagrangianInvolution_at ℓ.1
      loc_map := fun ℓ c => ?_
      loc_mem := hsys.loc_mem
      κ₁_mem := hsys.κ₁_mem
      κ₁_ne_zero := hsys.κ₁_ne_zero
      map_κ₁ := hsys.map_κ₁
      map_κ₂ := hsys.map_κ₂
      map_κ₃ := hsys.map_κ₃
      sing₂ := hsys.sing₂
      sing₃ := hsys.sing₃
      recip₂ := hsys.recip₂
      recip₃ := hsys.recip₃
      cheb_both := ?_
      cheb_one := ?_ }
  · intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  · have hf : inertiaDegree (ℓ.1.v.adicCompletion k) (ℓ.1.w.adicCompletion K) ≠ 1 := by
      rw [ℓ.1.isKolyvagin.inertiaDegree_eq]
      decide
    exact torsionRes_galoisConj_frobLift σ₀ ℓ.1.v ℓ.1.w W p hK hτ hf c
  · intro c₁ c₂ δ₁ δ₂ hδ₁ hδ₂ hc₁ hc₂ hli S
    obtain ⟨ℓ, hℓB, h₁, h₂⟩ := exists_kolyvaginPlace_localization_ne_zero_ne_zero σ₀ W p hK hp hρ
      hτ hτ2 hτne c₁ c₂ hδ₁ hδ₂ hc₁ hc₂ hli _ (hfin S)
    obtain ⟨hℓ, hℓS⟩ := away S ℓ hℓB
    exact ⟨⟨ℓ, hℓ⟩, hℓS, h₁, h₂⟩
  · intro c₁ c₂ δ₁ δ₂ hδ₁ hδ₂ hc₁ hc₂ hli S
    obtain ⟨ℓ, hℓB, h₁, h₂⟩ := exists_kolyvaginPlace_localization_ne_zero_eq_zero σ₀ W p hK hp hρ
      hτ hτ2 hτne c₁ c₂ hδ₁ hδ₂ hc₁ hc₂ hli _ (hfin S)
    obtain ⟨hℓ, hℓS⟩ := away S ℓ hℓB
    exact ⟨⟨ℓ, hℓ⟩, hℓS, h₁, h₂⟩

/-- **Kolyvagin's bound.** For a Kolyvagin system over the Kolyvagin places away from a finite
set, `Sel = 𝔽_p · κ₁`. -/
theorem sel_eq_span_of_isKolyvaginSystem (hK : Module.finrank k K = 2) (hp : p ≠ 2)
    (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    {B₀ : Set (HeightOneSpectrum (𝓞 k))} (hB₀ : B₀.Finite)
    {Sel : Submodule (ZMod p) (H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))} {ε : ZMod p}
    {κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₂ : KolyvaginPlaceAway K W p B₀ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₃ : KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₀ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    (hsys : IsKolyvaginSystem σ₀ τ B₀ Sel ε κ₁ κ₂ κ₃) :
    Sel = Submodule.span (ZMod p) {κ₁} :=
  (kolyvaginArgument_of_isKolyvaginSystem σ₀ hK hp hρ hτ hτ2 hτne hB₀ hsys).sel_eq_span

end TauTrack.Kolyvagin
