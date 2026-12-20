module

public import TauTrack.Kolyvagin.KolyvaginSystem
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FiniteRamification

/-!
# Kolyvagin systems for the `p`-Selmer group

Let `E/K` be an elliptic curve over a number field and `p` a prime. The `p`-Selmer group
`Sel_p(E/K)` (`selmerSpace`) consists of the classes of `H¹(K, E[p])` whose image in `H¹(K, E)`
vanishes at every place of `K`, finite and infinite (Tau Ceti's `selmerGroup`). A class
*satisfies the Selmer conditions away from* a set `S` of finite places (`IsSelmerAway`) if this
holds at every place outside `S`.

**Theorem** (`sum_localTateWeilPairing_eq_zero_of_isSelmerAway`). If `a, b ∈ H¹(K, E[p])` satisfy
the Selmer conditions away from a finite set `S` of finite places, the local Tate pairings of
their restrictions at the places of `S` sum to zero. This is Tau Ceti's global reciprocity for
the Weil cup product (`finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero`),
with every place outside `S` contributing zero, since the local Kummer images are isotropic
(`localTateWeilPairing_kummerMap_kummerMap_eq_zero`, `infiniteTateWeilPairing_eq_zero_of_mem_ker`).
No hypothesis on the archimedean places of `K` is needed.

In the setting of `TauTrack.Kolyvagin.IsKolyvaginSystem` (`K/k` quadratic, `E = W⁄K`):

* **Reciprocity** (`IsKolyvaginFamily.recip₂`, `IsKolyvaginFamily.recip₃`). For `s ∈ Sel_p(E/K)`
  and a class `κ_ℓ` satisfying the Selmer conditions away from `w`, the sum collapses to
  `⟨s, κ_ℓ⟩_w = 0`; for `κ_{ℓ₁ℓ₂}`, satisfying them away from `w₁, w₂`, to the two-term relation.
* **Local conditions of the Selmer group** (`exists_finite_forall_locAt_mem_unramifiedAt`). Away
  from a finite set of places of `k`, every Selmer class is unramified at the Kolyvagin places:
  outside the places of bad reduction and those above `p` the local Kummer image is the
  unramified subgroup (Tau Ceti's `exists_finset_torsionRes_mem_unramifiedTorsionCohomology`).
* **Theorem B** (`selmerSpace_eq_span_of_isKolyvaginFamily`). A family `κ₁, κ_ℓ, κ_{ℓ₁ℓ₂}` with
  these local properties, the eigenvalues of `τ` and the singular parts (A4)
  (`IsKolyvaginFamily`) gives `Sel_p(E/K) = 𝔽_p · κ₁`.

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §§6–10;
Milne, *Arithmetic Duality Theorems*, I §§2–4.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields IntermediateField
  ValuativeRel IsDedekindDomain NumberField
open scoped AdicCompletionExtension

section Reciprocity

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ)
  [Fact p.Prime]

/-- The embeddings of separable closures at the places of `K`. -/
noncomputable def placeEmb (v : Place K) :
    SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
  IsSepClosed.lift

/-- **The `p`-Selmer group `Sel_p(E/K)`**, with local conditions at every place of `K`, as an
`𝔽_p`-subspace of `H¹(K, E[p])`. -/
noncomputable def selmerSpace :
    Submodule (ZMod p) (H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)) :=
  AddSubgroup.toZModSubmodule p (E.selmerGroup (placeEmb (K := K)) p)

/-- The image of `c ∈ H¹(K, E[p])` in `H¹(K, E)`. -/
noncomputable abbrev toPointH1 (c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)) :
    H1 (AbsoluteGaloisGroup K) E.PointCoeff :=
  explicitCoeff1 _ _ (E.torsionCoeffIncl p) continuous_of_discreteTopology c

/-- **The Selmer conditions away from `S`**: the image of `c` in `H¹(K_v, E)` vanishes at every
place `v` of `K`, finite or infinite, outside the set `S` of finite places. -/
def IsSelmerAway (S : Set (HeightOneSpectrum (𝓞 K)))
    (c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)) : Prop :=
  ∀ v : Place K, v ∉ Sum.inl '' S → E.pointRes (placeEmb v) (toPointH1 E p c) = 0

variable {E p}

omit [E.IsElliptic] in
theorem mem_selmerSpace_iff {c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)} :
    c ∈ selmerSpace E p ↔ ∀ v : Place K, E.pointRes (placeEmb v) (toPointH1 E p c) = 0 := by
  rw [selmerSpace, AddSubgroup.mem_toZModSubmodule, mem_selmerGroup_iff,
    mem_shafarevichTateGroup_iff]

omit [E.IsElliptic] in
/-- A Selmer class satisfies the Selmer conditions away from any set. -/
theorem isSelmerAway_of_mem_selmerSpace (S : Set (HeightOneSpectrum (𝓞 K)))
    {c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)} (hc : c ∈ selmerSpace E p) :
    IsSelmerAway E p S c := fun v _ => mem_selmerSpace_iff.1 hc v

omit [E.IsElliptic] [Fact p.Prime] in
/-- At a finite place where the Selmer condition holds, the restriction along any embedding lies
in the local Kummer condition. -/
theorem torsionRes_mem_ker_of_pointRes_eq_zero (v : HeightOneSpectrum (𝓞 K))
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)}
    (hc : E.pointRes (placeEmb (Sum.inl v)) (toPointH1 E p c) = 0) :
    E.torsionRes ρ p c ∈ (explicitCoeff1 _ _ ((E⁄(v.adicCompletion K)).torsionCoeffIncl p)
      continuous_of_discreteTopology).ker := by
  rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl, E.pointRes_eq_pointRes ρ
    (placeEmb (Sum.inl v))]
  exact hc

/-- **Reciprocity on a finite set of finite places.** If `a` and `b` satisfy the Selmer
conditions away from a finite set `S` of finite places, their local Tate pairings at the places
of `S` sum to zero. -/
theorem sum_localTateWeilPairing_eq_zero_of_isSelmerAway
    (ρ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a b : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)}
    (ha : IsSelmerAway E p S a) (hb : IsSelmerAway E p S b) :
    ∑ v ∈ S, (E⁄(v.adicCompletion K)).localTateWeilPairing p
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit
      (E.torsionRes (ρ v) p a) (E.torsionRes (ρ v) p b) = 0 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.2 hp0).isUnit
  have h := E.finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero p hpK a b ρ
    (fun w => placeEmb (Sum.inr w))
  dsimp only at h
  have hinf : ∀ w : InfinitePlace K, (E⁄w.Completion).infiniteTateWeilPairing p
      (E.torsionRes (placeEmb (Sum.inr w)) p a) (E.torsionRes (placeEmb (Sum.inr w)) p b) = 0 := by
    intro w
    have hw : (Sum.inr w : Place K) ∉ Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))) := by
      rintro ⟨u, -, hu⟩
      exact Sum.inl_ne_inr hu
    refine (E⁄w.Completion).infiniteTateWeilPairing_eq_zero_of_mem_ker p ?_ ?_
    · rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl]
      exact ha _ hw
    · rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl]
      exact hb _ hw
  rw [Finset.sum_eq_zero fun w _ => hinf w, add_zero,
    finsum_eq_sum_of_support_subset _ (s := S) fun v hv => by
      by_contra hvS
      apply hv
      have hv' : (Sum.inl v : Place K) ∉ Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))) := by
        rintro ⟨u, hu, huv⟩
        exact hvS (Sum.inl_injective huv ▸ hu)
      have ha' := torsionRes_mem_ker_of_pointRes_eq_zero v (ρ v) (ha _ hv')
      have hb' := torsionRes_mem_ker_of_pointRes_eq_zero v (ρ v) (hb _ hv')
      rw [← range_kummerMap _ _ (by simpa using hpK.map (algebraMap K (v.adicCompletion K)))]
        at ha' hb'
      obtain ⟨P, hP⟩ := ha'
      obtain ⟨Q, hQ⟩ := hb'
      beta_reduce
      rw [← hP, ← hQ]
      exact localTateWeilPairing_kummerMap_kummerMap_eq_zero _ _ _ P Q] at h
  exact h

end Reciprocity

section Kolyvagin

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ₀ : K →ₐ[k] SeparableClosure k) {W : WeierstrassCurve k} [W.IsElliptic]
  {p : ℕ} [Fact p.Prime]

omit [IsGalois k K] [W.IsElliptic] in
/-- A Kolyvagin place is determined by its place of `K`. -/
theorem KolyvaginPlace.w_injective :
    Function.Injective (KolyvaginPlace.w : KolyvaginPlace K W p → HeightOneSpectrum (𝓞 K)) := by
  intro ℓ₁ ℓ₂ h
  have hv : ℓ₁.v = ℓ₂.v := by
    rw [← HeightOneSpectrum.under_eq_iff_liesOver.2 ℓ₁.liesOver,
      ← HeightOneSpectrum.under_eq_iff_liesOver.2 ℓ₂.liesOver, h]
  cases ℓ₁
  cases ℓ₂
  dsimp only at h hv
  subst h hv
  rfl

omit [IsGalois k K] in
/-- **Reciprocity at one Kolyvagin place.** A Selmer class and a class satisfying the Selmer
conditions away from `w` are orthogonal at `w`. -/
theorem localPairingAt_locAt_eq_zero (ℓ : KolyvaginPlace K W p)
    {s κ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)} (hs : s ∈ selmerSpace (W⁄K) p)
    (hκ : IsSelmerAway (W⁄K) p {ℓ.w} κ) :
    localPairingAt W p ℓ (locAt W p ℓ s) (locAt W p ℓ κ) = 0 := by
  have h := sum_localTateWeilPairing_eq_zero_of_isSelmerAway (fun v => localization v) {ℓ.w}
    (by rwa [Finset.coe_singleton]) (isSelmerAway_of_mem_selmerSpace _ hs)
  rw [Finset.sum_singleton] at h
  exact h

omit [IsGalois k K] in
/-- **Reciprocity at two Kolyvagin places.** For a Selmer class and a class satisfying the
Selmer conditions away from `w₁, w₂`, the local pairings at `w₁` and `w₂` sum to zero. -/
theorem localPairingAt_locAt_add_eq_zero {ℓ₁ ℓ₂ : KolyvaginPlace K W p} (hne : ℓ₁ ≠ ℓ₂)
    {s κ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)} (hs : s ∈ selmerSpace (W⁄K) p)
    (hκ : IsSelmerAway (W⁄K) p {ℓ₁.w, ℓ₂.w} κ) :
    localPairingAt W p ℓ₁ (locAt W p ℓ₁ s) (locAt W p ℓ₁ κ) +
      localPairingAt W p ℓ₂ (locAt W p ℓ₂ s) (locAt W p ℓ₂ κ) = 0 := by
  classical
  have h := sum_localTateWeilPairing_eq_zero_of_isSelmerAway (fun v => localization v)
    {ℓ₁.w, ℓ₂.w} (by rwa [Finset.coe_pair]) (isSelmerAway_of_mem_selmerSpace _ hs)
  rw [Finset.sum_pair fun h => hne (KolyvaginPlace.w_injective h)] at h
  exact h

omit [IsGalois k K] in
/-- **The local conditions of the Selmer group at Kolyvagin places.** Given a finite set `B₁` of
places of `k`, there is a finite `B₀ ⊇ B₁` such that every class of `Sel_p(E/K)` is unramified at
every Kolyvagin place `w | v` with `v ∉ B₀`. Outside the places of bad reduction and those above
`p`, the local Kummer image is the unramified subgroup. -/
theorem exists_finite_forall_locAt_mem_unramifiedAt (B₁ : Set (HeightOneSpectrum (𝓞 k)))
    (hB₁ : B₁.Finite) :
    ∃ B₀ : Set (HeightOneSpectrum (𝓞 k)), B₀.Finite ∧ B₁ ⊆ B₀ ∧
      ∀ ℓ : KolyvaginPlace K W p, ℓ.v ∉ B₀ → ∀ s ∈ selmerSpace (W⁄K) p,
        locAt W p ℓ s ∈ unramifiedAt W p ℓ := by
  classical
  have hp0 : ((p : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨T, -, hT⟩ := exists_finset_torsionRes_mem_unramifiedTorsionCohomology (𝓞 K) (W⁄K)
    (fun v => localization v) hp0 ∅
  refine ⟨B₁ ∪ (T.image (HeightOneSpectrum.under (𝓞 k)) : Set (HeightOneSpectrum (𝓞 k))),
    hB₁.union (Finset.finite_toSet _), Set.subset_union_left, fun ℓ hℓ s hs => ?_⟩
  have hw : ℓ.w ∉ T := fun hw => hℓ (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2
    ⟨ℓ.w, hw, HeightOneSpectrum.under_eq_iff_liesOver.2 inferInstance⟩)))
  have hs' : s ∈ (W⁄K).selmerGroup (fun v : HeightOneSpectrum (𝓞 K) => localization v) p := by
    rw [(W⁄K).selmerGroup_eq_selmerGroup (fun v => localization v)
      (fun v => placeEmb (Sum.inl v)) p]
    exact (W⁄K).selmerGroup_le_comp placeEmb p Sum.inl hs
  exact hT s hs' ℓ.w hw

variable {σ₀} in
/-- The inclusion of the Kolyvagin places away from `B₀` into those away from `B₁ ⊆ B₀`. -/
def KolyvaginPlaceAway.inclusion {B₁ B₀ : Set (HeightOneSpectrum (𝓞 k))} (h : B₁ ⊆ B₀) :
    KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₁ :=
  fun ℓ => ⟨ℓ.1, fun hv => ℓ.2 (h hv)⟩

omit [IsGalois k K] [W.IsElliptic] in
theorem KolyvaginPlaceAway.inclusion_injective {B₁ B₀ : Set (HeightOneSpectrum (𝓞 k))}
    (h : B₁ ⊆ B₀) :
    Function.Injective (KolyvaginPlaceAway.inclusion (K := K) (W := W) (p := p) h) :=
  fun _ _ hℓ => by
    have h' := congrArg Subtype.val hℓ
    exact Subtype.ext h'

/-- **A Kolyvagin family** for `E = W⁄K` over the Kolyvagin places away from `B₀`: classes
`κ₁ ∈ Sel_p(E/K)`, `κ_ℓ` satisfying the Selmer conditions away from `w`, and `κ_{ℓ₁ℓ₂}`
satisfying them away from `w₁, w₂`, with the eigenvalues of `τ` and the singular parts (A4). -/
structure IsKolyvaginFamily (τ : AbsoluteGaloisGroup k) (B₀ : Set (HeightOneSpectrum (𝓞 k)))
    (ε : ZMod p) (κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (κ₂ : KolyvaginPlaceAway K W p B₀ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (κ₃ : KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₀ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) : Prop where
  ε_mul_ε : ε * ε = 1
  κ₁_mem : κ₁ ∈ selmerSpace (W⁄K) p
  κ₁_ne_zero : κ₁ ≠ 0
  selmerAway₂ : ∀ ℓ, IsSelmerAway (W⁄K) p {ℓ.1.w} (κ₂ ℓ)
  selmerAway₃ : ∀ ℓ₁ ℓ₂, IsSelmerAway (W⁄K) p {ℓ₁.1.w, ℓ₂.1.w} (κ₃ ℓ₁ ℓ₂)
  map_κ₁ : globalConj σ₀ W p τ κ₁ = ε • κ₁
  map_κ₂ : ∀ ℓ, globalConj σ₀ W p τ (κ₂ ℓ) = (-ε) • κ₂ ℓ
  map_κ₃ : ∀ ℓ₁ ℓ₂, globalConj σ₀ W p τ (κ₃ ℓ₁ ℓ₂) = ε • κ₃ ℓ₁ ℓ₂
  sing₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₀, locAt W p ℓ.1 κ₁ ≠ 0 →
    locAt W p ℓ.1 (κ₂ ℓ) ∉ unramifiedAt W p ℓ.1
  sing₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₀, ℓ₁ ≠ ℓ₂ → locAt W p ℓ₂.1 (κ₂ ℓ₁) ≠ 0 →
    locAt W p ℓ₂.1 (κ₃ ℓ₁ ℓ₂) ∉ unramifiedAt W p ℓ₂.1

namespace IsKolyvaginFamily

variable {σ₀} {τ : AbsoluteGaloisGroup k} {B₀ : Set (HeightOneSpectrum (𝓞 k))} {ε : ZMod p}
  {κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
  {κ₂ : KolyvaginPlaceAway K W p B₀ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
  {κ₃ : KolyvaginPlaceAway K W p B₀ → KolyvaginPlaceAway K W p B₀ →
    H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}

/-- **A Kolyvagin family is a Kolyvagin system for the Selmer group**, at the places where the
Selmer classes are unramified: reciprocity comes from the sum formula. -/
theorem isKolyvaginSystem (hfam : IsKolyvaginFamily σ₀ τ B₀ ε κ₁ κ₂ κ₃)
    (hB₀ : ∀ ℓ : KolyvaginPlace K W p, ℓ.v ∉ B₀ → ∀ s ∈ selmerSpace (W⁄K) p,
      locAt W p ℓ s ∈ unramifiedAt W p ℓ) :
    IsKolyvaginSystem σ₀ τ B₀ (selmerSpace (W⁄K) p) ε κ₁ κ₂ κ₃ where
  ε_mul_ε := hfam.ε_mul_ε
  loc_mem ℓ := hB₀ ℓ.1 ℓ.2
  κ₁_mem := hfam.κ₁_mem
  κ₁_ne_zero := hfam.κ₁_ne_zero
  map_κ₁ := hfam.map_κ₁
  map_κ₂ := hfam.map_κ₂
  map_κ₃ := hfam.map_κ₃
  sing₂ := hfam.sing₂
  sing₃ := hfam.sing₃
  recip₂ ℓ _ hs := localPairingAt_locAt_eq_zero ℓ.1 hs (hfam.selmerAway₂ ℓ)
  recip₃ ℓ₁ ℓ₂ hne _ hs := localPairingAt_locAt_add_eq_zero (fun h => hne (Subtype.ext h)) hs
    (hfam.selmerAway₃ ℓ₁ ℓ₂)

omit [W.IsElliptic] in
/-- A Kolyvagin family restricts to the Kolyvagin places away from a larger set. -/
theorem restrict (hfam : IsKolyvaginFamily σ₀ τ B₀ ε κ₁ κ₂ κ₃)
    {B : Set (HeightOneSpectrum (𝓞 k))} (h : B₀ ⊆ B) :
    IsKolyvaginFamily σ₀ τ B ε κ₁ (fun ℓ => κ₂ (KolyvaginPlaceAway.inclusion h ℓ))
      (fun ℓ₁ ℓ₂ => κ₃ (KolyvaginPlaceAway.inclusion h ℓ₁)
        (KolyvaginPlaceAway.inclusion h ℓ₂)) where
  ε_mul_ε := hfam.ε_mul_ε
  κ₁_mem := hfam.κ₁_mem
  κ₁_ne_zero := hfam.κ₁_ne_zero
  selmerAway₂ ℓ := hfam.selmerAway₂ (KolyvaginPlaceAway.inclusion h ℓ)
  selmerAway₃ ℓ₁ ℓ₂ := hfam.selmerAway₃ (KolyvaginPlaceAway.inclusion h ℓ₁)
    (KolyvaginPlaceAway.inclusion h ℓ₂)
  map_κ₁ := hfam.map_κ₁
  map_κ₂ ℓ := hfam.map_κ₂ (KolyvaginPlaceAway.inclusion h ℓ)
  map_κ₃ ℓ₁ ℓ₂ := hfam.map_κ₃ (KolyvaginPlaceAway.inclusion h ℓ₁)
    (KolyvaginPlaceAway.inclusion h ℓ₂)
  sing₂ ℓ := hfam.sing₂ (KolyvaginPlaceAway.inclusion h ℓ)
  sing₃ ℓ₁ ℓ₂ hne := hfam.sing₃ (KolyvaginPlaceAway.inclusion h ℓ₁)
    (KolyvaginPlaceAway.inclusion h ℓ₂) fun h' => hne (KolyvaginPlaceAway.inclusion_injective h h')

end IsKolyvaginFamily

/-- **Theorem B: Kolyvagin's bound for the `p`-Selmer group.** Let `K/k` be quadratic Galois,
`E/k` elliptic with `ρ̄_p` surjective for an odd prime `p`, and `τ ∈ G_k \ G_K` an involution on
`E[p]` other than `±1`. A Kolyvagin family over the Kolyvagin places away from a finite set gives
`Sel_p(E/K) = 𝔽_p · κ₁`. -/
theorem selmerSpace_eq_span_of_isKolyvaginFamily (hK : Module.finrank k K = 2) (hp : p ≠ 2)
    (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    {B₁ : Set (HeightOneSpectrum (𝓞 k))} (hB₁ : B₁.Finite) {ε : ZMod p}
    {κ₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₂ : KolyvaginPlaceAway K W p B₁ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    {κ₃ : KolyvaginPlaceAway K W p B₁ → KolyvaginPlaceAway K W p B₁ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)}
    (hfam : IsKolyvaginFamily σ₀ τ B₁ ε κ₁ κ₂ κ₃) :
    selmerSpace (W⁄K) p = Submodule.span (ZMod p) {κ₁} := by
  obtain ⟨B₀, hB₀, hB₁₀, hloc⟩ := exists_finite_forall_locAt_mem_unramifiedAt (K := K) (W := W)
    (p := p) B₁ hB₁
  exact sel_eq_span_of_isKolyvaginSystem σ₀ hK hp hρ hτ hτ2 hτne hB₀
    ((hfam.restrict hB₁₀).isKolyvaginSystem hloc)

end Kolyvagin

end TauTrack.Kolyvagin
