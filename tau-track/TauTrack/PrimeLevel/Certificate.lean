/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.HeckePackaging
import TauTrack.HeegnerDenom.FrickeLight
import TauTrack.IsogenyBSD.Transfer
import TauTrack.S56.ShaTransfer

/-!
# The Prime-Level Rule: `PrimeLevelCertificate` and `strongBSD_of_primeLevelCertificate`

Unifies all prime-conductor rank-0 Strong BSD pipelines — Fricke–Bézout (`DenomBaseOne` and
light `HeckeBaseOne`), Hecke–Bézout at any prime `ℓ` (including `ℓ = 3, 5` when `a₂ = 0`),
arbitrary prime-power discriminant exponent `k = v_N(Δ)`, decoupled Tamagawa/torsion/Ш
invariants `(c, t, s)` (including nontrivial 2-elementary `Ш` such as `#Ш(571a1) = 4`), arbitrary
good-prime large-image witness `ℓ`, and `VariableChange ℚ` model transport — into a single
structure and theorem:

* `rhoBarSurjective_of_prime_witness`: `RhoBarSurjective (W⁄ℚ) p` using any good prime `ℓ ≠ p, N`
  with `a_ℓ(W) ≢ 1 + ℓ (mod p)` (generalizing `LocalTamagawa.rhoBarSurjective_of_natAbs_disc`
  beyond `ℓ = 2`, needed when `a₂ = 0`).
* `UnifiedChartSeparation`: per-prime pole-separation witness supporting `.fricke`, `.frickeLight`,
  and `.hecke` (at any prime `ℓ ∤ N` with `p ∤ a_ℓ`).
* `ShaSpec`: descent specification at the finite bad-prime set `badPrimes`, supporting both
  `.trivial` (`#Ш = 1`) and `.twoElementary` (`Ш[p] = ⊥` for odd `p`, `Ш[4] = Ш[2]`,
  `#Ш[2] = s > 0`, yielding `Finite W.sha` and `Nat.card W.sha = s`).
* `birchSwinnertonDyer_of_rank_zero_of_card_sha`: general rank-0 exact BSD assembly for arbitrary
  `(c, t, s)` with `L(E, 1) = Ω · s · c / t²`.
* `PrimeLevelCertificate N E`: bundles the per-curve data for a prime `N` and elliptic curve `E/ℚ`.
* `strongBSD_full_of_primeLevelCertificate` and **`strongBSD_of_primeLevelCertificate`**:
  `PrimeLevelCertificate N E → FormalConjectures.StrongBSD E.toAffine`, proved once.
-/

open UpperHalfPlane hiding I
open Complex WeierstrassCurve IsDedekindDomain ModularForm NumberField
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.Isogeny TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin TauTrack.PeriodBridge
open TauTrack.BSDBridge TauTrack.Manin.LevelN TauTrack.GenusOneBSD TauTrack.IsogenyBSD
open TauTrack.HeegnerDenom TauTrack.LocalTamagawa TauTrack.LargeImage
open scoped MatrixGroups NumberField

noncomputable section

namespace TauTrack.PrimeLevel

/-! ## 1. Arbitrary good-prime large-image witness -/

/-- **Surjectivity of `ρ̄_{E,p}` for `|Δ| = N^k`** using any good prime `ℓ ≠ p, N` with
`a_ℓ(W) ≢ 1 + ℓ (mod p)`. Generalizes `LocalTamagawa.rhoBarSurjective_of_natAbs_disc` beyond
`ℓ = 2` (needed when `a₂ = 0`, e.g. `307a1` and `571a1`). -/
theorem rhoBarSurjective_of_prime_witness (W : WeierstrassCurve ℤ) {N k : ℕ} [hN : Fact N.Prime]
    (hΔ : W.Δ.natAbs = N ^ k) (hcop : IsCoprime W.c₄ W.Δ)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓp : ℓ ≠ p) (hℓN : ℓ ≠ N)
    (htr : ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ : ZMod p)) :
    RhoBarSurjective (W⁄ℚ) p := by
  have hk0 : k ≠ 0 := fun h ↦ hpk (h ▸ dvd_zero p)
  have hΔ0 : W.Δ ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hΔ
    exact pow_ne_zero k hN.out.ne_zero hΔ.symm
  have hΔN : ((N : ℕ) : ℤ) ∣ W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hΔ]
    exact dvd_pow_self N hk0
  have hΔℓ : ¬ ((ℓ : ℕ) : ℤ) ∣ W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hΔ]
    intro hdvd
    exact hℓN ((Nat.prime_dvd_prime_iff_eq hℓ.out hN.out).mp (hℓ.out.dvd_of_dvd_pow hdvd))
  have hv : ¬ p ∣ padicValInt N W.Δ := by
    rw [padicValInt_of_natAbs_eq_prime_pow hΔ]
    exact hpk
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  exact LargeImage.torsionCoeff_surjective (W⁄ℚ) p
    (LargeImage.galRep_surjective (ℓ := ℓ) (r := N) W hp2 hΔ0 hcop hℓp hΔℓ htr hΔN hv)

/-- Convenience constructor when `ℓ = 2` (`a₂ ≢ 3 (mod p)`) already works for every odd `p`. -/
theorem prime_witness_of_two (W : WeierstrassCurve ℤ) {N : ℕ} (hN2 : N ≠ 2)
    {p : ℕ} (hp2 : p ≠ 2)
    (htr : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ ℓ ≠ N ∧
      ∀ [Fact ℓ.Prime], ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ : ZMod p) :=
  ⟨2, Nat.prime_two, Ne.symm hp2, hN2.symm, fun [_] h ↦ by
    rw [show (1 : ZMod p) + ((2 : ℕ) : ZMod p) = 3 by norm_num] at h
    exact htr h⟩

/-- Convenience constructor using two primes `ℓ₁, ℓ₂` (e.g. `ℓ₁ = 2` for `p ≠ 3` and `ℓ₂ = 5`
for `p = 3` when `a₂ = 0`). -/
theorem prime_witness_of_two_primes (W : WeierstrassCurve ℤ) {N ℓ₁ ℓ₂ : ℕ}
    (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ₁N : ℓ₁ ≠ N) (hℓ₂N : ℓ₂ ≠ N)
    {p : ℕ}
    (h : (ℓ₁ ≠ p ∧ ∀ [Fact ℓ₁.Prime], ((W⁄(ZMod ℓ₁)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ₁ : ZMod p)) ∨
         (ℓ₂ ≠ p ∧ ∀ [Fact ℓ₂.Prime], ((W⁄(ZMod ℓ₂)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ₂ : ZMod p))) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ ℓ ≠ N ∧
      ∀ [Fact ℓ.Prime], ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ : ZMod p) := by
  rcases h with ⟨h1, ht1⟩ | ⟨h2, ht2⟩
  · exact ⟨ℓ₁, hℓ₁, h1, hℓ₁N, ht1⟩
  · exact ⟨ℓ₂, hℓ₂, h2, hℓ₂N, ht2⟩

/-! ## 2. Unified per-prime chart separation -/

/-- **Unified per-prime pole-separation witness**: covers all three chart types in the corpus:
* `.fricke`: `FrickeBezout` + full `DenomBaseOne` (T012 `73a1`);
* `.frickeLight`: `FrickeBezout` + light `HeckeBaseOne` (T017 `89b1, 113a1, 233a1`, T018 `353a1, 593a1`);
* `.hecke`: `HeckeBezout ℓ` + light `HeckeBaseOne` with `(a_ℓ : ZMod p) ≠ 0` (T014 `67a1, 109a1`,
  T017 `139a1, 179a1`, and all T018 singleton classes including `ℓ = 3, 5` when `a₂ = 0`). -/
inductive UnifiedChartSeparation {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) (fr : D.base.FrickeRelation (-1))
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) : Prop where
  | fricke (bez : D.FrickeBezout fr) (base : DenomBaseOne D fr bez K hK)
      (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ base.yK)
  | frickeLight (bez : D.FrickeBezout fr) (base : HeckeBaseOne D fr K hK)
      (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ base.yK)
  | hecke {ℓ : ℕ} [NeZero ℓ] (hb : D.HeckeBezout ℓ) (base : HeckeBaseOne D fr K hK)
      (ha : (hb.a_ℓ : ZMod p) ≠ 0)
      (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ base.yK)

/-! ## 3. General `Ш` specification (trivial or 2-elementary) -/

/-- Descent specification on `W.sha` at the finite bad-prime set `badPrimes`:
* `.trivial`: `s = 1` and `Ш[p] = ⊥` for every prime `p ∈ badPrimes`;
* `.twoElementary`: `2 ∈ badPrimes`, `Ш[p] = ⊥` for every odd prime `p ∈ badPrimes`,
  `Ш[4] = Ш[2]`, and `#Ш[2] = s > 0` (covering e.g. `#Ш(571a1) = 4`). -/
inductive ShaSpec (W : WeierstrassCurve ℚ) (badPrimes : Finset ℕ) (s : ℕ) : Prop where
  | trivial (hs : s = 1)
      (hbad : ∀ p ∈ badPrimes, p.Prime → AddSubgroup.torsionBy W.sha p = ⊥)
  | twoElementary (hs_pos : 0 < s) (h2 : 2 ∈ badPrimes)
      (hbad_odd : ∀ p ∈ badPrimes, p ≠ 2 → p.Prime → AddSubgroup.torsionBy W.sha p = ⊥)
      (h4 : ∀ x ∈ W.sha, 4 • x = 0 → 2 • x = 0)
      (hcard2 : Nat.card (AddSubgroup.torsionBy W.sha 2) = s)

/-- If every element of an additive torsion group `A` has no odd prime torsion and satisfies
`4 • x = 0 → 2 • x = 0`, then `2 • x = 0` for all `x ∈ A`. -/
theorem two_nsmul_eq_zero_of_no_odd_torsion_of_four {A : Type*} [AddCommGroup A]
    (htors : IsAddTorsion A)
    (H : AddSubgroup A)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → AddSubgroup.torsionBy H p = ⊥)
    (h4 : ∀ x ∈ H, 4 • x = 0 → 2 • x = 0)
    (x : H) : (2 : ℕ) • x = 0 := by
  obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htors x.1)
  have hnH : n • x = 0 := Subtype.ext (by simpa using hn)
  clear hn
  revert hnH hn_pos x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn_pos hnH
    by_cases hn1 : n = 1
    · subst hn1; rw [one_nsmul] at hnH; rw [hnH, smul_zero]
    by_cases hn2 : n = 2
    · subst hn2; exact hnH
    -- `n ≥ 3`: pick smallest prime factor `p ∣ n`.
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    set p := n.minFac
    have hpn : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm⟩ := hpn
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm; omega
      · exact h
    have hm_lt : m < n := by
      have hp2 := hp.two_le
      nlinarith
    by_cases hp2 : p = 2
    · -- `n = 2 * m` with `n ≠ 2`, so `m ≥ 2`.
      by_cases hm2 : 2 ∣ m
      · obtain ⟨k, rfl⟩ := hm2
        have hn4 : n = 4 * k := by rw [hm, hp2]; ring
        have hk_pos : 0 < k := by omega
        have h4k : 4 • (k • x.1) = 0 := by
          have : (4 * k) • x = 0 := by rwa [← hn4]
          have hval : ((4 * k) • x).1 = 0 := congrArg Subtype.val this
          simpa [mul_nsmul'] using hval
        have h2k : 2 • (k • x.1) = 0 := h4 (k • x.1) (H.nsmul_mem x.2 k) h4k
        have h2kH : (2 * k) • x = 0 := Subtype.ext (by simpa [mul_nsmul'] using h2k)
        exact ih (2 * k) (by omega) x (by omega) h2kH
      · -- `m` is odd and `m ≥ 3` (since `n = 2 * m ≠ 2`), so `m.minFac` is an odd prime dividing `n`.
        have hm1 : m ≠ 1 := by
          intro h1; rw [hm, hp2, h1] at hn2; exact hn2 rfl
        have hq : m.minFac.Prime := Nat.minFac_prime hm1
        set q := m.minFac
        have hqm : q ∣ m := Nat.minFac_dvd m
        have hq2 : q ≠ 2 := fun h ↦ hm2 (h ▸ hqm)
        obtain ⟨k, hk⟩ := hqm
        have hqn : n = q * (2 * k) := by rw [hm, hp2, hk]; ring
        have hqk_pos : 0 < 2 * k := by
          rcases Nat.eq_zero_or_pos k with rfl | h
          · simp at hk; omega
          · omega
        have hqk_lt : 2 * k < n := by
          have hq2' := hq.two_le
          nlinarith
        have hmem : (2 * k) • x ∈ AddSubgroup.torsionBy H q := by
          change (q : ℤ) • ((2 * k) • x) = 0
          rw [natCast_zsmul, ← mul_nsmul', ← hqn]
          exact hnH
        rw [hodd q hq hq2, AddSubgroup.mem_bot] at hmem
        exact ih (2 * k) hqk_lt x hqk_pos hmem
    · -- `p` is an odd prime dividing `n = p * m`: `m • x ∈ H[p] = ⊥`, so `m • x = 0`.
      have hmem : m • x ∈ AddSubgroup.torsionBy H p := by
        change (p : ℤ) • (m • x) = 0
        rw [natCast_zsmul, ← mul_nsmul', ← hm]
        exact hnH
      rw [hodd p hp hp2, AddSubgroup.mem_bot] at hmem
      exact ih m hm_lt x hm_pos hmem

/-- Combine odd-prime Kolyvagin vanishing with `ShaSpec` to obtain `Finite W.sha` and
`Nat.card W.sha = s`. -/
theorem sha_finite_and_card_of_shaSpec (W : WeierstrassCurve ℚ)
    {badPrimes : Finset ℕ} {s : ℕ}
    (hspec : ShaSpec W badPrimes s)
    (hkol : ∀ p : ℕ, p.Prime → p ∉ badPrimes → AddSubgroup.torsionBy W.sha p = ⊥) :
    Finite W.sha ∧ Nat.card W.sha = s := by
  have htors := TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) W.PointCoeff
  rcases hspec with ⟨rfl, hbad⟩ | ⟨hs_pos, _, hbad_odd, h4, hcard2⟩
  · have hall : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy W.sha p = ⊥ :=
      fun p hp ↦ if hm : p ∈ badPrimes then hbad p hm hp else hkol p hp hm
    have hbot : W.sha = ⊥ := TauTrack.Index11.eq_bot_of_torsionBy_prime_eq_bot htors W.sha hall
    have hfin : Finite W.sha := by rw [hbot]; infer_instance
    exact ⟨hfin, by rw [hbot]; exact AddSubgroup.card_bot⟩
  · have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → AddSubgroup.torsionBy W.sha p = ⊥ :=
      fun p hp hp2 ↦ if hm : p ∈ badPrimes then hbad_odd p hm hp2 hp else hkol p hp hm
    have h2all : ∀ x : W.sha, (2 : ℕ) • x = 0 :=
      two_nsmul_eq_zero_of_no_odd_torsion_of_four htors W.sha hodd h4
    let e : AddSubgroup.torsionBy W.sha 2 ≃ W.sha :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, show (2 : ℤ) • x = 0 by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
          exact h2all x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard_eq : Nat.card W.sha = s := (Nat.card_congr e).symm.trans hcard2
    have hpos : 0 < Nat.card W.sha := hcard_eq.symm ▸ hs_pos
    exact ⟨(Nat.card_pos_iff.mp hpos).2, hcard_eq⟩

/-! ## 4. General rank-0 exact BSD assembly for arbitrary `(c, t, s)` -/

/-- **General rank-0 BSD quotient** for arbitrary Tamagawa product `c` and torsion order `t`. -/
theorem bsdQuotient_of_rank_zero_general (E : WeierstrassCurve ℚ) [E.IsElliptic] [Finite E.sha]
    {c t : ℕ}
    (hrank : Module.finrank ℤ E.toAffine.Point = 0)
    (htam : E.tamagawaProduct (R := ℤ) = c)
    (htors : Nat.card (AddCommGroup.torsion E.toAffine.Point) = t) :
    E.bsdQuotient = E.minimalRealPeriod * (Nat.card E.sha : ℝ) * (c : ℝ) / (t : ℝ) ^ 2 := by
  have hreg : E.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.toAffine.Point)
    rw [hrank] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, htam, htors]
  ring

/-- **General rank-0 `BirchSwinnertonDyer`** for arbitrary positive `(c, t, s)` with
`L(E, 1) = Ω · s · c / t²` and `Nat.card E.sha = s`. -/
theorem birchSwinnertonDyer_of_rank_zero_of_card_sha (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {c t s : ℕ} (hc : 0 < c) (ht : 0 < t) (hs : 0 < s)
    (hrank : Module.finrank ℤ E.toAffine.Point = 0)
    (htam : E.tamagawaProduct (R := ℤ) = c)
    (htors : Nat.card (AddCommGroup.torsion E.toAffine.Point) = t)
    (hcard : Nat.card E.sha = s)
    (hval : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        F 1 = ((E.minimalRealPeriod * (s * c : ℝ) / (t : ℝ) ^ 2 : ℝ) : ℂ)) :
    E.BirchSwinnertonDyer := by
  have hΩ_pos : 0 < E.minimalRealPeriod := E.minimalRealPeriod_pos
  have hnum_ne : E.minimalRealPeriod * (s * c : ℝ) / (t : ℝ) ^ 2 ≠ 0 := by
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    positivity
  refine ⟨?_, ?_⟩
  · intro F U hF h₁
    rw [hrank, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, hval hF h₁]
    exact Complex.ofReal_ne_zero.mpr hnum_ne
  · intro hfin F U hF h₁
    have h0 : analyticOrderAt F 1 = 0 := by
      rw [(hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, hval hF h₁]
      exact Complex.ofReal_ne_zero.mpr hnum_ne
    have h0' : analyticOrderNatAt F 1 = 0 := by
      rw [analyticOrderNatAt, h0]; rfl
    rw [h0', iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      hval hF h₁, bsdQuotient_of_rank_zero_general E hrank htam htors, hcard]
    congr 1
    ring

/-! ## 5. Transport of finite `Ш` and `StrongBSD` across `VariableChange ℚ` -/

/-- **General `VariableChange ℚ` transport**: carries `rank = 0`, `Finite Ш`, `Nat.card Ш = s`,
`BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD` across `C • E₁ = E₂` for any `s`. -/
theorem strongBSD_of_variableChange_general {E₁ E₂ : WeierstrassCurve ℚ}
    [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange ℚ) (hC : C • E₁ = E₂) {s : ℕ}
    (hrank : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hfin : Finite E₁.sha)
    (hcard : Nat.card E₁.sha = s)
    (hBSD : E₁.BirchSwinnertonDyer)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ) :
    Module.finrank ℤ E₂.toAffine.Point = 0 ∧
      Finite E₂.sha ∧
      Nat.card E₂.sha = s ∧
      E₂.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E₂.toAffine := by
  subst hC
  let φ : Isogeny E₁.toAffine (C • E₁).toAffine := variableChangeIsogeny C rfl
  have hrank₂ : Module.finrank ℤ (C • E₁).toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank
  let eSha : E₁.sha ≃+ (C • E₁).sha := TauTrack.S56.ShaTransfer.shaEquivOfVariableChange C rfl
  have hfin₂ : Finite (C • E₁).sha := Finite.of_equiv E₁.sha eSha.toEquiv
  have hcard₂ : Nat.card (C • E₁).sha = s := (Nat.card_congr eSha.toEquiv).symm.trans hcard
  have hBSD₂ : (C • E₁).BirchSwinnertonDyer :=
    (WeierstrassCurve.VariableChange.birchSwinnertonDyer_smul_iff C E₁).mpr hBSD
  have hcont₂ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ (C • E₁).LFunction) F Set.univ :=
    (exists_isContinuationOn_univ_iff_of_isogeny φ).mp hcont
  exact ⟨hrank₂, hfin₂, hcard₂, hBSD₂,
    TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer (C • E₁) hBSD₂ hcont₂⟩

/-! ## 6. The Prime-Level Certificate and General Theorem -/

/-- **Prime-level Strong BSD certificate** for a prime `N` and elliptic curve `E/ℚ`.
Bundles the minimal per-curve data: an integral working model `W` (with `VariableChange ℚ`
transport `vc • (W⁄ℚ) = E`), local prime-power discriminant and split-node invariants,
Tamagawa/torsion/Ш orders `(tam, tors, shaCard)`, a finite bad-prime set `badPrimes`,
large-image good-prime witness, modular parametrisation `DenomBridge`, central-value identity,
Heegner chart separation at every `p ∉ badPrimes`, and descent `ShaSpec` at `badPrimes`. -/
structure PrimeLevelCertificate (N : ℕ) [Fact N.Prime] [NeZero N]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] where
  /-- Working integral model `W` of `E`. -/
  W : WeierstrassCurve ℤ
  [isElliptic_W : (W.baseChange ℚ).IsElliptic]
  /-- Coordinate change from `W.baseChange ℚ` to `E` (`1` when `E = W.baseChange ℚ`). -/
  vc : VariableChange ℚ
  hvc : vc • (W.baseChange ℚ) = E
  /-- Prime conductor is odd. -/
  hN2 : N ≠ 2
  /-- Discriminant exponent `k = v_N(Δ) > 0`. -/
  discExp : ℕ
  hdiscExp_pos : 0 < discExp
  hΔ : W.Δ.natAbs = N ^ discExp
  hcop : IsCoprime W.c₄ W.Δ
  /-- Split multiplicative node `(x₀, y₀)` with tangent slope `α` mod `N`. -/
  x₀ : ℤ
  y₀ : ℤ
  α : ℤ
  heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
    (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃
  hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀
  hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂)
  /-- Tamagawa product `∏ c_v > 0`. -/
  tam : ℕ
  htam_pos : 0 < tam
  htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = tam
  /-- Rational torsion order `#E(ℚ)_tors > 0`. -/
  tors : ℕ
  htors_pos : 0 < tors
  htors : Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = tors
  /-- Order of `Ш(E/ℚ)` (`1` for trivial `Ш`, `4` for `571a1`, etc.). -/
  shaCard : ℕ
  hshaCard_pos : 0 < shaCard
  /-- Finite bad-prime set (always containing `2` and all primes dividing `discExp`). -/
  badPrimes : Finset ℕ
  h2_mem : 2 ∈ badPrimes
  hdvd_mem : ∀ p : ℕ, p.Prime → p ∣ discExp → p ∈ badPrimes
  /-- Large-image witness: for every prime `p ∉ badPrimes`, some good prime `ℓ ≠ p, N` has
  `a_ℓ(W) ≢ 1 + ℓ (mod p)`. -/
  hlarge : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ ℓ ≠ N ∧
      ∀ [Fact ℓ.Prime], ((W.baseChange (ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + (ℓ : ZMod p)
  /-- Modular parametrisation with denominator (`DenomBridge`) and Fricke relation (`ε = −1`). -/
  D : DenomBridge N (W.baseChange ℚ)
  fr : D.base.FrickeRelation (-1)
  hhecke : ∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → ℓ ≠ N →
    heckeTCuspNat (N := N) 2 ℓ (res D.base.f) =
      ((qExpansion 1 D.base.f).coeff ℓ) • res D.base.f
  htraces : ∀ {ℓ : ℕ} [Fact ℓ.Prime], ℓ ≠ N →
    ((W.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace : ℂ) =
      (qExpansion 1 D.base.f).coeff ℓ
  /-- Exact central value `L(f, 1) = Ω · shaCard · tam / tors²`. -/
  hL_eq : ModularForm.L two_pos D.base.f 1 =
    (((W.baseChange ℚ).minimalRealPeriod * (shaCard * tam : ℝ) / (tors : ℝ) ^ 2 : ℝ) : ℂ)
  /-- Class-number-one imaginary quadratic Heegner field `K`. -/
  K : Type
  [field_K : Field K]
  [nf_K : NumberField K]
  [gal_K : IsGalois ℚ K]
  [cm_K : IsTotallyComplex K]
  [dec_K : DecidableEq K]
  hK : Module.finrank ℚ K = 2
  /-- Per-prime pole-separation + `(h5)` witness for every prime `p ∉ badPrimes`. -/
  hsep : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes → UnifiedChartSeparation D fr hK p
  /-- Descent specification on `Ш` at `badPrimes`. -/
  hsha : ShaSpec (W.baseChange ℚ) badPrimes shaCard

attribute [instance] PrimeLevelCertificate.isElliptic_W PrimeLevelCertificate.field_K
  PrimeLevelCertificate.nf_K PrimeLevelCertificate.gal_K PrimeLevelCertificate.cm_K
  PrimeLevelCertificate.dec_K

private theorem not_dvd_Δ_of_natAbs_eq_prime_pow_cert {W : WeierstrassCurve ℤ} {N k p : ℕ}
    (hN : N.Prime) (hp : p.Prime) (hΔ : W.Δ.natAbs = N ^ k) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ W.Δ := by
  intro hdvd
  have hnat : p ∣ W.Δ.natAbs := Int.natCast_dvd.mp hdvd
  rw [hΔ] at hnat
  exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp (hp.dvd_of_dvd_pow hnat))

/-- **Full prime-level Strong BSD theorem**: from a `PrimeLevelCertificate N E`, proves
`rank E(ℚ) = 0`, `Finite E.sha`, `Nat.card E.sha = C.shaCard`, `E.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_full_of_primeLevelCertificate {N : ℕ} [hN : Fact N.Prime] [NeZero N]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (C : PrimeLevelCertificate N E) :
    Module.finrank ℤ E.toAffine.Point = 0 ∧
      Finite E.sha ∧
      Nat.card E.sha = C.shaCard ∧
      E.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E.toAffine := by
  classical
  -- Step 1: Good reduction outside `B₀ = {N}` and Eichler–Shimura Hecke action on `C.D.base.param`.
  let B₀ : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = N}
  have hB₀_fin : B₀.Finite := by
    change ((fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {N}).Finite
    refine Set.Finite.preimage ?_ (Set.finite_singleton N)
    exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn
  have hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ →
      HasGoodReductionAt (C.W.baseChange ℚ) v := by
    intro v hv
    refine hasGoodReductionAt_of_not_dvd C.W v ?_
    exact not_dvd_Δ_of_natAbs_eq_prime_pow_cert hN.out (Rat.HeightOneSpectrum.primesEquiv v).2
      C.hΔ (fun h ↦ hv h)
  have hHecke : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ B₀) (τ : ℍ),
      ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
          C.D.base.param
            (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
              A • τ) =
        frobeniusTraceAt (C.W.baseChange ℚ) v (hgood₀ v hv) • C.D.base.param τ := by
    intro v hv τ
    set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hℓN : ℓ ≠ N := fun h ↦ hv h
    have hndvd : ¬ ℓ ∣ N := fun hd ↦ hℓN ((Nat.prime_dvd_prime_iff_eq hℓ hN.out).mp hd)
    have hT : heckeTCuspNat (N := N) 2 ℓ (res C.D.base.f) =
        ((frobeniusTraceAt (C.W.baseChange ℚ) v (hgood₀ v hv) : ℂ)) • res C.D.base.f := by
      have htr : ((frobeniusTraceAt (C.W.baseChange ℚ) v (hgood₀ v hv) : ℂ)) =
          (qExpansion 1 C.D.base.f).coeff ℓ := by
        rw [frobeniusTraceAt_baseChange_eq C.W v (hgood₀ v hv)]
        exact C.htraces hℓN
      rw [htr]
      exact C.hhecke hℓ hℓN
    exact PeriodBridge.sum_param_primitiveReps_of_heckeT C.D.base hℓ hndvd _ hT τ
  -- Step 2: Per-prime Kolyvagin at every prime `p ∉ C.badPrimes`.
  let σ₀ : C.K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hkol : ∀ p : ℕ, p.Prime → p ∉ C.badPrimes →
      Module.finrank ℤ (C.W.baseChange ℚ).toAffine.Point = 0 ∧
        AddSubgroup.torsionBy (C.W.baseChange ℚ).sha p = ⊥ := by
    intro p hp hp_good
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hp_good (h ▸ C.h2_mem)
    have hpk : ¬ p ∣ C.discExp := fun hd ↦ hp_good (C.hdvd_mem p hp hd)
    obtain ⟨ℓ, hℓ, hℓp, hℓN, htr⟩ := C.hlarge hp hp_good
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hsurj : RhoBarSurjective (C.W⁄ℚ) p :=
      rhoBarSurjective_of_prime_witness C.W C.hΔ C.hcop hp2 hpk hℓp hℓN (htr)
    have hvan : ∀ w : HeightOneSpectrum (𝓞 C.K),
        Kolyvagin.DescentClassesVanishAt (C.W⁄ℚ) p w :=
      descentClassesVanishAt_forall_of_prime_power_disc C.W C.hK hN.out C.hΔ C.hcop
        C.x₀ C.y₀ C.α C.heq C.hdy C.hdx C.hα_dvd hp hp2 hpk
    rcases C.hsep hp hp_good with ⟨bez, base, h5⟩ | ⟨bez, base, h5⟩ | ⟨hb, base, ha, h5⟩
    · exact kolyvagin_over_rat_of_sign_neg_one_of_vanishing C.hK base.hdiscr σ₀ (C.W⁄ℚ) hp2
        hvan hsurj (finite_denomBadPrimes hB₀_fin N C.K bez)
        (ringClassHeegnerPointsOfDenomBase bez C.hK base B₀ σ₀ hgood₀
          fun q τ ↦ hHecke q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)
        h5
    · exact kolyvagin_over_rat_of_sign_neg_one_of_vanishing C.hK base.hdiscr σ₀ (C.W⁄ℚ) hp2
        hvan hsurj (finite_frickeLightBadPrimes hB₀_fin N C.K bez base)
        (ringClassHeegnerPointsOfFrickeLight bez C.hK base B₀ σ₀ hgood₀
          fun q τ ↦ hHecke q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl h)))) τ)
        h5
    · exact kolyvagin_over_rat_of_sign_neg_one_of_vanishing C.hK base.hdiscr σ₀ (C.W⁄ℚ) hp2
        hvan hsurj (finite_heckeBadPrimes hB₀_fin N _ C.K hb base)
        (ringClassHeegnerPointsOfHeckeBase hb C.hK base B₀ σ₀ hgood₀
          fun q τ ↦ hHecke q.1.v
            (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ).toRingClassHeegnerPoints
        (nsmul_ne_zsmul_of_zmod_ne_zero ha h5)
  -- Step 3: Rank 0, `Finite Ш`, `Nat.card Ш = C.shaCard`, `BirchSwinnertonDyer` on `W.baseChange ℚ`.
  obtain ⟨p₀, hp₀_gt, hp₀⟩ := Nat.exists_infinite_primes (C.badPrimes.sup id + 1)
  have hp₀_not_mem : p₀ ∉ C.badPrimes := by
    intro hmem
    have hle : p₀ ≤ C.badPrimes.sup id := Finset.le_sup (f := id) hmem
    omega
  have hrank_W : Module.finrank ℤ (C.W.baseChange ℚ).toAffine.Point = 0 :=
    (hkol p₀ hp₀ hp₀_not_mem).1
  obtain ⟨hfin_W, hcard_W⟩ := sha_finite_and_card_of_shaSpec (C.W.baseChange ℚ) C.hsha
    (fun p hp hp_good ↦ (hkol p hp hp_good).2)
  have hcont_W := C.D.base.exists_isContinuationOn_univ
  have hval_W : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (C.W.baseChange ℚ).LFunction) F U → (1 : ℂ) ∈ U →
      F 1 = (((C.W.baseChange ℚ).minimalRealPeriod * (C.shaCard * C.tam : ℝ) /
        (C.tors : ℝ) ^ 2 : ℝ) : ℂ) :=
    fun F U hF h₁ ↦ by rw [C.D.base.eqOn_L hF h₁, C.hL_eq]
  have hBSD_W : (C.W.baseChange ℚ).BirchSwinnertonDyer :=
    birchSwinnertonDyer_of_rank_zero_of_card_sha (C.W.baseChange ℚ)
      C.htam_pos C.htors_pos C.hshaCard_pos hrank_W C.htam C.htors hcard_W hval_W
  -- Step 4: Transport across `C.vc : VariableChange ℚ` to `E`.
  exact strongBSD_of_variableChange_general C.vc C.hvc hrank_W hfin_W hcard_W hBSD_W hcont_W

/-- For an elliptic curve with `#E(ℚ)_tors = 2`, any nonzero torsion point has order `2`. -/
theorem addOrderOf_eq_two_of_card_torsion_eq_two {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hcard : Nat.card (AddCommGroup.torsion E.toAffine.Point) = 2)
    {T : E.toAffine.Point} (hfin : IsOfFinAddOrder T) (hne : T ≠ 0) :
    addOrderOf T = 2 := by
  have hmem : T ∈ AddCommGroup.torsion E.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  have hdvd : addOrderOf T ∣ 2 := by
    rw [← hcard]
    have h := addOrderOf_dvd_natCard (⟨T, hmem⟩ : AddCommGroup.torsion E.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe] at h
  have hne1 : addOrderOf T ≠ 1 :=
    fun h1 ↦ hne (by simpa [h1] using addOrderOf_nsmul_eq_zero T)
  exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-- Exact `hL_eq` helper for `Δ < 0`, `T₀ = 0`, `0 < L(f, 1).re < 2 Ω` (`tam = tors = sha = 1`). -/
theorem L_one_eq_of_fricke_trivial_torsion_neg {N : ℕ} [NeZero N] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {D : DenomBridge N E} (fr : D.base.FrickeRelation (-1))
    (hmin : E.IsGlobalMinimal ℤ) (hΔ : E.Δ < 0) (hT₀ : fr.T₀ = 0)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (ModularForm.L two_pos D.base.f 1).re < 2 * E.minimalRealPeriod) :
    ModularForm.L two_pos D.base.f 1 =
      (((E.minimalRealPeriod * ((1 : ℕ) * (1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hord : addOrderOf fr.T₀ = 1 := by rw [hT₀, addOrderOf_zero]
  have hL := fr.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔ hL_pos hord (r := 2)
    (fun k hk _ ↦ by omega) (by simpa using hL_lt)
  rw [hL]
  congr 1
  push_cast
  ring

/-- Exact `hL_eq` helper for `Δ < 0`, `#E(ℚ)_tors = 2`, `T₀ ≠ 0`, `0 < 2 L(f, 1).re < 3 Ω`
(`tam = tors = 2`, `sha = 1`). -/
theorem L_one_eq_of_fricke_torsion_two_neg {N : ℕ} [NeZero N] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {D : DenomBridge N E} (fr : D.base.FrickeRelation (-1))
    (hmin : E.IsGlobalMinimal ℤ) (hΔ : E.Δ < 0)
    (hcard : Nat.card (AddCommGroup.torsion E.toAffine.Point) = 2) (hT₀ : fr.T₀ ≠ 0)
    (hL_pos : 0 < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (2 : ℝ) * (ModularForm.L two_pos D.base.f 1).re < (3 : ℝ) * E.minimalRealPeriod) :
    ModularForm.L two_pos D.base.f 1 =
      (((E.minimalRealPeriod * ((1 : ℕ) * (2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hord := addOrderOf_eq_two_of_card_torsion_eq_two hcard fr.isOfFinAddOrder_T₀ hT₀
  have hL := fr.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔ hL_pos hord (r := 3)
    (fun k hk hcop ↦ by
      have hodd : k % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
      omega) (by simpa using hL_lt)
  rw [hL]
  congr 1
  push_cast
  ring

/-- Exact `hL_eq` helper for `Δ > 0` (`c_∞ = 2`), `T₀ = 0`, `Ω < 2 L(f, 1).re < 3 Ω`
(`tam = tors = sha = 1`, e.g. `443a1` and `557a1`). -/
theorem L_one_eq_of_fricke_trivial_torsion_pos {N : ℕ} [NeZero N] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {D : DenomBridge N E} (fr : D.base.FrickeRelation (-1))
    (hmin : E.IsGlobalMinimal ℤ) (hΔ : 0 < E.Δ) (hT₀ : fr.T₀ = 0)
    (hL_gt : E.minimalRealPeriod < 2 * (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : 2 * (ModularForm.L two_pos D.base.f 1).re < 3 * E.minimalRealPeriod) :
    ModularForm.L two_pos D.base.f 1 =
      (((E.minimalRealPeriod * ((1 : ℕ) * (1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hord : addOrderOf fr.T₀ = 1 := by rw [hT₀, addOrderOf_zero]
  have hre := fr.two_mul_mul_L_one_eq_of_bounds hmin hΔ (a := 1) (b := 3) (k₀ := 2)
    (by rw [hord]; simpa using hL_gt)
    (by rw [hord]; simpa using hL_lt)
    (fun k _ hlo hhi ↦ by
      have h1 : (1 : ℤ) < k := by exact_mod_cast hlo
      have h3 : k < (3 : ℤ) := by exact_mod_cast hhi
      omega)
  rw [hord, Nat.cast_one, mul_one] at hre
  rw [fr.L_one_eq_re]
  congr 1
  push_cast at hre ⊢
  linarith

/-- Exact `hL_eq` helper for `Δ < 0`, `T₀ = 0`, `(s - 1) Ω < L(f, 1).re < (s + 1) Ω`
(`tam = tors = 1`, arbitrary `sha = s`, e.g. `571a1` with `s = 4`). -/
theorem L_one_eq_of_fricke_trivial_torsion_neg_mul {N : ℕ} [NeZero N] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {D : DenomBridge N E} (fr : D.base.FrickeRelation (-1))
    (hmin : E.IsGlobalMinimal ℤ) (hΔ : E.Δ < 0) (hT₀ : fr.T₀ = 0) (s : ℕ)
    (hL_gt : ((s : ℝ) - 1) * E.minimalRealPeriod < (ModularForm.L two_pos D.base.f 1).re)
    (hL_lt : (ModularForm.L two_pos D.base.f 1).re < ((s : ℝ) + 1) * E.minimalRealPeriod) :
    ModularForm.L two_pos D.base.f 1 =
      (((E.minimalRealPeriod * ((s : ℕ) * (1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨k, _, hk_eq⟩ := fr.exists_int_mul_L_one_eq_mul_minimalRealPeriod hmin hΔ
  have hord : addOrderOf fr.T₀ = 1 := by rw [hT₀, addOrderOf_zero]
  rw [hord, Nat.cast_one, one_mul] at hk_eq
  have hΩ_pos : 0 < E.minimalRealPeriod := E.minimalRealPeriod_pos
  rw [hk_eq] at hL_gt hL_lt
  have hlo : (s : ℤ) - 1 < k := by
    exact_mod_cast (lt_of_mul_lt_mul_right hL_gt hΩ_pos.le)
  have hhi : k < (s : ℤ) + 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right hL_lt hΩ_pos.le)
  have hks : k = (s : ℤ) := by omega
  rw [fr.L_one_eq_re, hk_eq, hks]
  congr 1
  push_cast
  ring

/-- **The Prime-Level Rule**: any elliptic curve `E/ℚ` of prime conductor `N` carrying a
`PrimeLevelCertificate N E` satisfies `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_primeLevelCertificate {N : ℕ} [Fact N.Prime] [NeZero N]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (C : PrimeLevelCertificate N E) :
    FormalConjectures.StrongBSD E.toAffine :=
  (strongBSD_full_of_primeLevelCertificate C).2.2.2.2

end TauTrack.PrimeLevel
