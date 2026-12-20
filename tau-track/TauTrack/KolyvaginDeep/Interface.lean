/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Kolyvagin.Main

/-!
# Depth-`n` Heegner-point interface (`RingClassHeegnerPointsDeep`)

Extends `TauTrack.Kolyvagin.RingClassHeegnerPoints` and `RingClassHeegnerPointsMul` from depth two
(`s.card ≤ 2`) to **every** finite set `s : Finset (KolyvaginPlaceAway K W p B₁)` of Kolyvagin
places, with the exact same five relations (S1)–(S5) and no extra hypotheses:

* `RingClassHeegnerPointsDeep`: Heegner points `y s ∈ E(K[s])` for all finite `s`, satisfying
  (S5) `trace_y_empty`, (S2) `trace`, (S3) `frob_cong`, and (S4) `conj_y`.
* `RingClassHeegnerPointsMulDeep`: the same with `(S3ₖ)` (`k • red(γ • y s) = k • Fr(red(...))`).
* `RingClassHeegnerPointsMulDeep.toRingClassHeegnerPointsDeep`: scaling `y_s ↦ k • y_s` converts
  `(S3ₖ)` into `(S3)` for `k • yK`.
* `nsmul_pow_ne_zsmul_of_zmod_ne_zero`: transfers `y ∉ p^{m+1} A` to `k • y ∉ p^{m+1} A`
  whenever `(k : ZMod p) ≠ 0`, via Bézout `u k + v p^{m+1} = 1`.
* `RingClassHeegnerPointsDeep.toDepthTwo`: forgets arbitrary `s` to recover the depth-two
  `RingClassHeegnerPoints`.

Because every level-`p^n` Kolyvagin place embeds injectively into `KolyvaginPlaceAway K W p B₁`
(`KolyvaginPlacePow.lean`), a single `RingClassHeegnerPointsDeep` supplies the entire depth-`n`
Kolyvagin derivative tower for every modulus `p^n` (`n ≥ 1`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain NumberField MonoidAlgebra
open TauCeti TauTrack.Kolyvagin
open scoped NumberField Classical

namespace TauTrack.KolyvaginDeep

section Interface

/-- **Depth-`n` Heegner-point interface** for an elliptic curve `W/ℚ` over an imaginary quadratic
field `K` (`discr K ∉ {-3, -4}`) at an odd prime `p` with good reduction outside `B₁`:
gives `y_s ∈ E(K[s])` for **every** finite set `s` of Kolyvagin places away from `B₁`, subject
only to the five classical Heegner relations (S1)–(S5). -/
structure RingClassHeegnerPointsDeep {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (ε : ℤ) (yK : (W⁄K).toAffine.Point) where
  /-- **(S1)** Heegner points `y_s ∈ E(K[s])` for every finite set `s` of Kolyvagin places. -/
  y : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point
  /-- **(S5)** `y_K = Tr_{K[1]/K}(y_∅)` inside `E(Kˢ)`. -/
  trace_y_empty :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
    (W⁄K).basePointCoeff yK =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • y ∅)
  /-- **(S2)** Norm/trace relation `Tr_{K[s]/K[s \ q]}(y_s) = a_q • y_{s \ q}` for all `s`, `q ∈ s`. -/
  trace : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K W p B₁ q + 1))
        (y s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (y (s.erase q))
  /-- **(S3)** Eichler–Shimura Frobenius congruence `red(γ • y_s) = Fr(red(proj γ • y_{s \ q}))`
  for all `s`, `q ∈ s`, and `γ ∈ Gal(K[s]/K)`. -/
  frob_cong : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
    ∀ (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))),
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s) (γ • y s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            y (s.erase q))
  /-- An element `τ₀ ∈ G_ℚ \ G_K` (any complex conjugation) for (S4). -/
  τ₀ : AbsoluteGaloisGroup ℚ
  τ₀_not_mem : τ₀ ∉ σ₀.fieldRange.fixingSubgroup
  /-- The Galois translate `σ'_s ∈ Gal(K[s]/K)` of (S4). -/
  σ' : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))
  /-- The torsion discrepancy `t_s ∈ E(K[s])_tors` of (S4). -/
  t : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point
  isOfFinAddOrder_t : ∀ s, IsOfFinAddOrder (t s)
  /-- **(S4)** Complex conjugation relation `τ₀ y_s = ε • (σ'_s • y_s) + t_s` for all `s`. -/
  conj_y : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    conjPoint ℚ K σ₀ W τ₀
      ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl (y s)) =
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (ε • σ' s • y s + t s)

/-- **Depth-`n` Heegner-point interface with multiplier `k` (`(S3ₖ)`)**:
extends `RingClassHeegnerPointsMul` from `s.card ≤ 2` to arbitrary finite `s`. -/
structure RingClassHeegnerPointsMulDeep {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (ε : ℤ) (k : ℤ) (yK : (W⁄K).toAffine.Point) where
  /-- **(S1)** Heegner points `y_s ∈ E(K[s])` for every finite set `s`. -/
  y : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point
  /-- **(S5)** `y_K = Tr_{K[1]/K}(y_∅)` inside `E(Kˢ)`. -/
  trace_y_empty :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
    (W⁄K).basePointCoeff yK =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • y ∅)
  /-- **(S2)** Norm/trace relation `Tr_{K[s]/K[s \ q]}(y_s) = a_q • y_{s \ q}` for all `s`, `q ∈ s`. -/
  trace : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K W p B₁ q + 1))
        (y s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (y (s.erase q))
  /-- **(S3ₖ)** Eichler–Shimura Frobenius congruence after multiplication by `k`. -/
  frob_cong_mul : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
    ∀ (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))),
    k • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s) (γ • y s) =
      k • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            y (s.erase q))
  /-- An element `τ₀ ∈ G_ℚ \ G_K` (any complex conjugation) for (S4). -/
  τ₀ : AbsoluteGaloisGroup ℚ
  τ₀_not_mem : τ₀ ∉ σ₀.fieldRange.fixingSubgroup
  /-- The Galois translate `σ'_s ∈ Gal(K[s]/K)` of (S4). -/
  σ' : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))
  /-- The torsion discrepancy `t_s ∈ E(K[s])_tors` of (S4). -/
  t : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point
  isOfFinAddOrder_t : ∀ s, IsOfFinAddOrder (t s)
  /-- **(S4)** Complex conjugation relation `τ₀ y_s = ε • (σ'_s • y_s) + t_s` for all `s`. -/
  conj_y : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    conjPoint ℚ K σ₀ W τ₀
      ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl (y s)) =
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (ε • σ' s • y s + t s)

open scoped Classical in
/-- **Scaling `y_s ↦ k • y_s` turns `(S3ₖ)` into `(S3)` at all depths**:
every `RingClassHeegnerPointsMulDeep` with multiplier `k` for `yK` yields a genuine
`RingClassHeegnerPointsDeep` for `k • yK`. -/
noncomputable def RingClassHeegnerPointsMulDeep.toRingClassHeegnerPointsDeep
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2}
    {hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε k : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsMulDeep hK hdiscr σ₀ W p B₁ hgood ε k yK) :
    RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε (k • yK) where
  y s := k • pts.y s
  trace_y_empty := by
    have h1 := congrArg (fun x : (W⁄K).PointCoeff ↦ k • x) pts.trace_y_empty
    rw [map_zsmul, h1, ← map_zsmul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_comm k γ]
  trace s q hq := by
    have h1 := congrArg (fun x : (W⁄K).PointCoeff ↦ k • x) (pts.trace s q hq)
    rw [map_zsmul, map_zsmul, h1, smul_comm k (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)),
      ← map_zsmul]
  frob_cong s q hq γ := by
    have h1 := pts.frob_cong_mul s q hq γ
    rw [← map_zsmul, ← map_zsmul, smul_comm k γ, smul_comm k] at h1
    exact h1
  τ₀ := pts.τ₀
  τ₀_not_mem := pts.τ₀_not_mem
  σ' := pts.σ'
  t s := k • pts.t s
  isOfFinAddOrder_t s := by
    obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (pts.isOfFinAddOrder_t s)
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    rw [smul_comm n k, hnt, zsmul_zero]
  conj_y s := by
    have h1 := congrArg (fun x : (W⁄K).PointCoeff ↦ k • x) (pts.conj_y s)
    rw [map_zsmul, map_zsmul, h1, ← map_zsmul, smul_add, smul_comm k ε,
      smul_comm k (pts.σ' s)]

/-- Embeds any `RingClassHeegnerPointsDeep` as a `RingClassHeegnerPointsMulDeep` with `k = 1`. -/
noncomputable def RingClassHeegnerPointsDeep.toMulOne
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2}
    {hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK) :
    RingClassHeegnerPointsMulDeep hK hdiscr σ₀ W p B₁ hgood ε 1 yK where
  y := pts.y
  trace_y_empty := pts.trace_y_empty
  trace := pts.trace
  frob_cong_mul s q hq γ := by simp only [one_zsmul]; exact pts.frob_cong s q hq γ
  τ₀ := pts.τ₀
  τ₀_not_mem := pts.τ₀_not_mem
  σ' := pts.σ'
  t := pts.t
  isOfFinAddOrder_t := pts.isOfFinAddOrder_t
  conj_y := pts.conj_y

/-- Restriction of a depth-`n` system to depth two (`s.card ≤ 2`). -/
noncomputable def RingClassHeegnerPointsDeep.toDepthTwo
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2}
    {hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK where
  y s _ := pts.y s
  trace_y_empty := pts.trace_y_empty
  trace s _ q hq := pts.trace s q hq
  frob_cong s _ q hq γ := pts.frob_cong s q hq γ
  τ₀ := pts.τ₀
  τ₀_not_mem := pts.τ₀_not_mem
  σ' s _ := pts.σ' s
  t s _ := pts.t s
  isOfFinAddOrder_t s _ := pts.isOfFinAddOrder_t s
  conj_y s _ := pts.conj_y s

/-- **Bézout transfer of `p^r`-non-divisibility across a multiplier `k` prime to `p`**:
if `(k : ZMod p) ≠ 0` and `y ∉ p^r · A`, then `k • y ∉ p^r · A`. -/
theorem nsmul_pow_ne_zsmul_of_zmod_ne_zero {A : Type*} [AddCommGroup A] {p : ℕ} [hp : Fact p.Prime]
    {k : ℤ} (hk : (k : ZMod p) ≠ 0) {r : ℕ} {y : A} (hy : ∀ Q : A, p ^ r • Q ≠ y) :
    ∀ Q : A, p ^ r • Q ≠ k • y := by
  intro Q hQ
  have hndvd : ¬ (p : ℤ) ∣ k := fun h ↦ hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr h)
  have hndvd_nat : ¬ p ∣ k.natAbs := fun h ↦ hndvd (Int.ofNat_dvd_left.mpr h)
  have hcop_nat : Nat.Coprime k.natAbs (p ^ r) :=
    ((hp.out.coprime_iff_not_dvd.mpr hndvd_nat).symm).pow_right r
  have hcop : IsCoprime k ((p ^ r : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_nat.gcd_eq_one)
  obtain ⟨u, v, huv⟩ := hcop
  apply hy (u • Q + v • y)
  have h1 : ((p ^ r : ℕ) : ℤ) • (u • Q + v • y) = y := by
    calc ((p ^ r : ℕ) : ℤ) • (u • Q + v • y)
        = u • (((p ^ r : ℕ) : ℤ) • Q) + v • (((p ^ r : ℕ) : ℤ) • y) := by
            rw [smul_add, smul_comm ((p ^ r : ℕ) : ℤ) u, smul_comm ((p ^ r : ℕ) : ℤ) v]
      _ = u • (k • y) + v • (((p ^ r : ℕ) : ℤ) • y) := by rw [natCast_zsmul, hQ]
      _ = (u * k + v * ((p ^ r : ℕ) : ℤ)) • y := by rw [add_smul, mul_smul, mul_smul]
      _ = (1 : ℤ) • y := by rw [huv]
      _ = y := one_zsmul y
  rwa [natCast_zsmul] at h1

end Interface

end TauTrack.KolyvaginDeep
