/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.PrimeLevel.PolyTruncExtraPure
import TauTrack.HeegnerDenom.PolyTruncBridge
import TauTrack.PrimeLevel.HeckeProdPrime

/-!
# `TCert` bridges for `PolyTruncExtraPure`

Connects `negT`, `expandT`, `slicePartT`, `heckeProd2T`, `heckeProd3T`, `heckeProd5T` to
`PowerSeries ℤ` via `PolyTruncBridge.TCert`, enabling 100% `PolyTruncPure` certificates for
`X0`, `Bezout` (`wt4_fricke`, `wt2_hecke2`, `wt2_hecke3`, `wt2_hecke5`), and `BaseCert`.
-/

open PowerSeries
open TauTrack.HeegnerDenom.PolyTruncPure
open TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.DeltaFormN
open TauTrack.PrimeLevel.PolyTruncExtraPure

namespace TauTrack.PrimeLevel.PolyTruncExtraBridge

theorem tcert_mono {M₁ M₂ : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (h : TCert M₂ f l) (hle : M₁ ≤ M₂) : TCert M₁ f l :=
  fun n hn ↦ h n (le_trans hn hle)

theorem tcert_neg {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    TCert M (-f) (negT (M + 1) l) := fun n hn ↦ by
  rw [map_neg, hf n hn, getZ_negT (M + 1) l n (Nat.lt_succ_of_le hn)]

theorem tcert_X_mul {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    TCert M (X * f) (shiftT (M + 1) 1 l) := by
  simpa only [pow_one] using TCert.X_pow_mul (d := 1) hf

theorem tcert_expand {M ℓ : ℕ} (hℓ : ℓ ≠ 0) {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    TCert M (PowerSeries.expand ℓ hℓ f) (expandT ℓ (M + 1) l) := fun n hn ↦ by
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  rw [getZ_expandT ℓ (M + 1) hℓpos l n (Nat.lt_succ_of_le hn)]
  by_cases hdvd : ℓ ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul ℓ hℓ f m, Nat.mul_div_cancel_left m hℓpos]
    exact hf m (le_trans (Nat.le_mul_of_pos_left m hℓpos) hn)
  · simp only [hdvd, ↓reduceIte]
    exact PowerSeries.coeff_expand_of_not_dvd ℓ hℓ f hdvd

theorem tcert_slicePart {M ℓ : ℕ} (r : Fin ℓ) {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (ℓ * M + r.val) f l) :
    TCert M (TauTrack.PrimeLevel.slicePart ℓ r f) (slicePartT ℓ r.val (M + 1) l) := fun n hn ↦ by
  have hℓpos : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  rw [TauTrack.PrimeLevel.coeff_slicePart,
    getZ_slicePartT ℓ r.val (M + 1) hℓpos l n (Nat.lt_succ_of_le hn)]
  exact hf (ℓ * n + r.val) (Nat.add_le_add_right (Nat.mul_le_mul_left ℓ hn) r.val)

theorem tcert_evenPart {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (2 * M) f l) :
    TCert M (evenPart f) (slicePartT 2 0 (M + 1) l) := fun n hn ↦ by
  rw [evenPart, PowerSeries.coeff_mk,
    getZ_slicePartT 2 0 (M + 1) (by norm_num) l n (Nat.lt_succ_of_le hn), Nat.add_zero]
  exact hf (2 * n) (by omega)

theorem tcert_oddPart {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (2 * M + 1) f l) :
    TCert M (oddPart f) (slicePartT 2 1 (M + 1) l) := fun n hn ↦ by
  rw [oddPart, PowerSeries.coeff_mk,
    getZ_slicePartT 2 1 (M + 1) (by norm_num) l n (Nat.lt_succ_of_le hn)]
  exact hf (2 * n + 1) (by omega)

theorem tcert_heckeProd2 {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (2 * M + 1) f l) :
    TCert M (heckeProdTwoZ f) (heckeProd2T (M + 1) l) := by
  have hexp : TCert M (PowerSeries.expand 2 (by norm_num) f) (expandT 2 (M + 1) l) :=
    tcert_expand (by norm_num) (tcert_mono hf (by omega))
  have h0 : TCert M (evenPart f) (slicePartT 2 0 (M + 1) l) :=
    tcert_evenPart (tcert_mono hf (by omega))
  have h1 : TCert M (oddPart f) (slicePartT 2 1 (M + 1) l) :=
    tcert_oddPart hf
  have h0sq : TCert M (evenPart f ^ 2)
      (mulT (M + 1) (slicePartT 2 0 (M + 1) l) (slicePartT 2 0 (M + 1) l)) := by
    rw [sq]; exact h0.mul h0
  have h1sq : TCert M (oddPart f ^ 2)
      (mulT (M + 1) (slicePartT 2 1 (M + 1) l) (slicePartT 2 1 (M + 1) l)) := by
    rw [sq]; exact h1.mul h1
  exact hexp.mul (h0sq.sub (tcert_X_mul h1sq))

theorem tcert_heckeProd3 {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (3 * M + 2) f l) :
    TCert M (TauTrack.PrimeLevel.heckeProd3Z f) (heckeProd3T (M + 1) l) := by
  have hexp := tcert_expand (M := M) (ℓ := 3) (by norm_num) (tcert_mono hf (by omega))
  have ha := tcert_slicePart (M := M) (ℓ := 3) ⟨0, by decide⟩ (tcert_mono hf (by omega))
  have hb := tcert_slicePart (M := M) (ℓ := 3) ⟨1, by decide⟩ (tcert_mono hf (by omega))
  have hc := tcert_slicePart (M := M) (ℓ := 3) ⟨2, by decide⟩ hf
  have h3abc : TCert M (3 * slicePart 3 ⟨0, by decide⟩ f * slicePart 3 ⟨1, by decide⟩ f *
      slicePart 3 ⟨2, by decide⟩ f)
      (scaleT 3 (M + 1) (mulT (M + 1)
        (mulT (M + 1) (slicePartT 3 0 (M + 1) l) (slicePartT 3 1 (M + 1) l))
        (slicePartT 3 2 (M + 1) l))) := by
    have heq : (3 : ℤ⟦X⟧) * slicePart 3 ⟨0, by decide⟩ f * slicePart 3 ⟨1, by decide⟩ f *
        slicePart 3 ⟨2, by decide⟩ f =
        C 3 * (slicePart 3 ⟨0, by decide⟩ f * slicePart 3 ⟨1, by decide⟩ f *
          slicePart 3 ⟨2, by decide⟩ f) := by
      rw [map_ofNat]; ring
    rw [heq]
    exact ((ha.mul hb).mul hc).C_mul 3
  exact hexp.mul ((ha.pow 3).add (tcert_X_mul (((hb.pow 3).sub h3abc).add (tcert_X_mul (hc.pow 3)))))

theorem tcert_heckeProd5 {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert (5 * M + 4) f l) :
    TCert M (TauTrack.PrimeLevel.heckeProd5Z f) (heckeProd5T (M + 1) l) := by
  have hexp := tcert_expand (M := M) (ℓ := 5) (by norm_num) (tcert_mono hf (by omega))
  have ha := tcert_slicePart (M := M) (ℓ := 5) ⟨0, by decide⟩ (tcert_mono hf (by omega))
  have hb := tcert_slicePart (M := M) (ℓ := 5) ⟨1, by decide⟩ (tcert_mono hf (by omega))
  have hc := tcert_slicePart (M := M) (ℓ := 5) ⟨2, by decide⟩ (tcert_mono hf (by omega))
  have hd := tcert_slicePart (M := M) (ℓ := 5) ⟨3, by decide⟩ (tcert_mono hf (by omega))
  have he := tcert_slicePart (M := M) (ℓ := 5) ⟨4, by decide⟩ hf
  have ha2 := ha.pow 2
  have hb2 := hb.pow 2
  have hc2 := hc.pow 2
  have hd2 := hd.pow 2
  have he2 := he.pow 2
  have hb3 := hb.pow 3
  have hc3 := hc.pow 3
  have hd3 := hd.pow 3
  have hd0 := ha.pow 5
  have h5a : TCert M (5 * slicePart 5 ⟨0, by decide⟩ f)
      (scaleT 5 (M + 1) (slicePartT 5 0 (M + 1) l)) := by
    simpa [map_ofNat] using ha.C_mul 5
  have h5e : TCert M (5 * slicePart 5 ⟨4, by decide⟩ f)
      (scaleT 5 (M + 1) (slicePartT 5 4 (M + 1) l)) := by
    simpa [map_ofNat] using he.C_mul 5
  have ht1a := tcert_neg (ha2.mul ((hb.mul he).add (hc.mul hd)))
  have ht1b := (ha.mul hb).mul ((hb.mul hd).add hc2)
  have ht1c := hb3.mul hc
  have hhd1 := (hb.pow 5).add (h5a.mul ((ht1a.add ht1b).sub ht1c))
  have ht2a := (ha2.mul he).mul ((hc.mul he).add hd2)
  have ht2b := ha.mul
    ((((((hb2.mul he2).sub (((hb.mul hc).mul hd).mul he)).sub (hb.mul hd3)).sub (hc3.mul he)).add
      (hc2.mul hd2)))
  have ht2c := hb.mul
    ((((((tcert_neg ((hb2.mul hd).mul he)).add ((hb.mul hc2).mul he)).add ((hb.mul hc).mul hd2)).sub
      (hc3.mul hd))))
  have h5t2 := ((ht2a.add ht2b).add ht2c).C_mul 5
  rw [map_ofNat] at h5t2
  have hhd2 := (hc.pow 5).add h5t2
  have ht3a := tcert_neg (he2.mul ((ha.mul hd).add (hb.mul hc)))
  have ht3b := (hd.mul he).mul ((hb.mul hd).add hc2)
  have ht3c := hc.mul hd3
  have hhd3 := (hd.pow 5).add (h5e.mul ((ht3a.add ht3b).sub ht3c))
  have hhd4 := he.pow 5
  exact hexp.mul (hd0.add (tcert_X_mul (hhd1.add (tcert_X_mul
    (hhd2.add (tcert_X_mul (hhd3.add (tcert_X_mul hhd4))))))))

theorem tcert_etaSym {M N : ℕ} [NeZero N] {lp lpN : List ℤ}
    (hp : TCert M (pentagonalSeries ℤ) lp)
    (hpN : TCert M (PowerSeries.expand N (NeZero.ne N) (pentagonalSeries ℤ)) lpN) :
    TCert M (etaSymZ N)
      (shiftT (M + 1) ((N + 1) / 2)
        (mulT (M + 1) (powT (M + 1) lp 12) (powT (M + 1) lpN 12))) :=
  ((hp.pow 12).mul (hpN.pow 12)).X_pow_mul

/-- **`heckeProdTwoZ A = heckeProdPrimeZ 2 A`**: unifies `tcert_heckeProd2` with
`FrickeDualMF.heckeProdPrime` at `ℓ = 2`. -/
theorem heckeProdTwoZ_eq (A : ℤ⟦X⟧) :
    heckeProdTwoZ A = TauTrack.PrimeLevel.heckeProdPrimeZ 2 A := by
  simp only [heckeProdTwoZ, TauTrack.PrimeLevel.heckeProdPrimeZ]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [TauTrack.PrimeLevel.twistedCirculant, Fin.val_zero, Fin.val_one, le_refl, ↓reduceDIte,
    Nat.zero_le, show ¬ (1 : ℕ) ≤ 0 by decide]
  have h0 : evenPart A = TauTrack.PrimeLevel.slicePart 2 ⟨0, by decide⟩ A := by
    ext n; simp [evenPart, TauTrack.PrimeLevel.coeff_slicePart]
  have h1 : oddPart A = TauTrack.PrimeLevel.slicePart 2 ⟨1, by decide⟩ A := by
    ext n; simp [oddPart, TauTrack.PrimeLevel.coeff_slicePart]
  rw [h0, h1]
  ring

/-- Weight cast on `FrickeDualMF N k` (`mcast h F` has `.form = ModularForm.mcast _ F.form`
and `.dual = ModularForm.mcast _ F.dual` definitionally). -/
noncomputable def _root_.TauTrack.HeegnerDenom.WeightTwelve.FrickeDualMF.mcast
    {N k₁ k₂ : ℕ} [NeZero N] (h : k₁ = k₂)
    (F : FrickeDualMF N k₁) : FrickeDualMF N k₂ where
  form := ModularForm.mcast (congrArg Nat.cast h) F.form
  dual := ModularForm.mcast (congrArg Nat.cast h) F.dual
  mer := F.mer
  qRat := F.qRat
  merDual := F.merDual
  qRatDual := F.qRatDual
  fricke_eq τ := by
    subst h
    exact F.fricke_eq τ

private noncomputable def quatThetaZ' {N : ℕ} (c : TauTrack.Siegel.EvenQuatGram N) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (c.lattice.representationNumber (2 * m) : ℤ)

private theorem map_quatThetaZ' {N : ℕ} [NeZero N] (c : TauTrack.Siegel.EvenQuatGram N) :
    PowerSeries.map (Int.castRingHom ℂ) (quatThetaZ' c) =
      UpperHalfPlane.qExpansion 1 c.thetaForm := by
  ext m
  rw [PowerSeries.coeff_map, quatThetaZ', PowerSeries.coeff_mk, c.qExpansion_thetaForm_coeff]
  simp

/-- `FrickeDualMF N 2` for an `EvenQuatGram N` whose Fricke dual is explicitly isometric to `g'`
via unimodular `U` (`Uᵀ * g'.G * U = g.A`), giving `.dual = (−N) • g'.thetaForm` definitionally! -/
noncomputable def _root_.TauTrack.HeegnerDenom.WeightTwelve.FrickeDualMF.ofThetaIsom
    {N : ℕ} [NeZero N]
    (g g' : TauTrack.Siegel.EvenQuatGram N)
    (U : Matrix (Fin 4) (Fin 4) ℤ)
    (hdet : U.det = 1 ∨ U.det = -1)
    (hG : U.transpose * g'.G * U = g.A) : FrickeDualMF N 2 :=
  FrickeDualMF.ofIntQExp g.thetaForm (((-(N : ℚ) : ℚ) : ℂ) • g'.thetaForm)
    (quatThetaZ' g) (C (-(N : ℤ)) * quatThetaZ' g')
    (map_quatThetaZ' g)
    (by
      have ha := ModularFormClass.analyticAt_cuspFunction_zero g'.thetaForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      rw [map_mul, map_C, map_quatThetaZ' g']
      change _ = UpperHalfPlane.qExpansion 1 (((-(N : ℚ) : ℚ) : ℂ) • ⇑g'.thetaForm)
      rw [UpperHalfPlane.qExpansion_smul ha]
      simp [PowerSeries.smul_eq_C_mul])
    (fun τ ↦ by
      have hdual : g'.thetaForm = g.dual.thetaForm :=
        g'.thetaForm_eq_of_isometry g.dual U hdet hG
      change g.thetaForm (TauTrack.HeegnerBridge.fricke N τ) =
        (τ : ℂ) ^ 2 * (((-(N : ℚ) : ℚ) : ℂ) * g'.thetaForm τ)
      rw [g.thetaForm_fricke τ, hdual]
      push_cast; ring)

/-! ## Zero-import `O(√n)` Eisenstein & Pentagonal `TCert` bridges -/

theorem agreeTo_zT_of_tcert {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (h : TCert M f l) :
    TauTrack.BSDLadder.X0ThreeEightyNine.AgreeTo M f (TauTrack.BSDLadder.X0ThirtySeven.zT l) :=
  fun n hn ↦ h n hn

theorem tcert_of_eqTruncT {M : ℕ} {f : ℤ⟦X⟧} {l₁ l₂ : List ℤ}
    (h1 : TCert M f l₁) (heq : eqTruncT (M + 1) l₂ l₁ = true) : TCert M f l₂ :=
  fun n hn ↦ by rw [h1 n hn, (eqTruncT_sound (M + 1) l₂ l₁ heq n (Nat.lt_succ_of_le hn)).symm]

theorem tcert_expand_of_eqTruncT {M N : ℕ} (hN : N ≠ 0) {f : ℤ⟦X⟧} {l lN : List ℤ}
    (hf : TCert M f l) (heq : eqTruncT (M + 1) lN (expandT N (M + 1) l) = true) :
    TCert M (PowerSeries.expand N hN f) lN :=
  tcert_of_eqTruncT (tcert_expand hN hf) heq

private theorem sigmaSqrtGoP_eq (k n m : ℕ) :
    sigmaSqrtGoP k n m =
      ∑ d ∈ Finset.Icc 1 m,
        if d ∣ n then (if d * d = n then d ^ k else d ^ k + (n / d) ^ k) else 0 := by
  induction m with
  | zero => simp [sigmaSqrtGoP]
  | succ m ih =>
    rw [sigmaSqrtGoP, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
    congr 1
    have hmod : (n % (m + 1) == 0) = true ↔ (m + 1) ∣ n := by
      rw [beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    by_cases hd : (m + 1) ∣ n
    · have h1 : (n % (m + 1) == 0) = true := hmod.mpr hd
      simp only [h1, ↓reduceIte, hd]
      by_cases hsq : (m + 1) * (m + 1) = n
      · simp [hsq]
      · have h2 : ((m + 1) * (m + 1) == n) = false := beq_false_of_ne hsq
        simp [hsq, h2]
    · have h1 : (n % (m + 1) == 0) = false := by
        cases hc : (n % (m + 1) == 0)
        · rfl
        · exact absurd (hmod.mp hc) hd
      simp [h1, hd]

theorem sigmaSqrtP_eq_sigma (k n : ℕ) : sigmaSqrtP k n = ArithmeticFunction.sigma k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sigmaSqrtP, sigmaSqrtGoP]
  · set s := Nat.sqrt n
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [ArithmeticFunction.sigma_apply]
    set A := n.divisors.filter (fun d ↦ d ≤ s)
    set B := n.divisors.filter (fun d ↦ ¬ d ≤ s)
    have hsplit : ∑ d ∈ n.divisors, d ^ k = (∑ d ∈ A, d ^ k) + ∑ d ∈ B, d ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ≤ s)]
    have hA : ∑ d ∈ A, d ^ k = ∑ d ∈ Finset.Icc 1 s, if d ∣ n then d ^ k else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d
      simp only [A, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hle⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn_pos, hle⟩, hd⟩
      · rintro ⟨⟨_, hle⟩, hd⟩
        exact ⟨⟨hd, hn⟩, hle⟩
    set A' := n.divisors.filter (fun d ↦ d ≤ s ∧ d * d ≠ n)
    have hB : ∑ d ∈ B, d ^ k = ∑ d ∈ A', (n / d) ^ k := by
      refine Finset.sum_nbij (fun d ↦ n / d) ?_ ?_ ?_ (fun d hd ↦ ?_)
      · intro d hd
        simp only [B, Finset.mem_filter, Nat.mem_divisors, not_le] at hd
        rcases hd with ⟨⟨hdvd, _⟩, hs_lt⟩
        have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
        have hprod : n / d * d = n := Nat.div_mul_cancel hdvd
        have hq_le : n / d ≤ s := by
          by_contra hgt
          have h1 : s + 1 ≤ n / d := Nat.lt_of_not_ge hgt
          have h2 : s + 1 ≤ d := hs_lt
          have h3 : (s + 1) * (s + 1) ≤ n / d * d := Nat.mul_le_mul h1 h2
          rw [hprod] at h3
          exact absurd (Nat.lt_succ_sqrt n) (not_lt.mpr h3)
        have hq_nsq : n / d * (n / d) ≠ n := by
          intro hsq
          have hq_eq_d : n / d = d := by
            have hq_pos : 0 < n / d := Nat.pos_of_dvd_of_pos hq_dvd hn_pos
            exact Nat.eq_of_mul_eq_mul_left hq_pos (hsq.trans hprod.symm)
          omega
        simp only [A', Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hq_dvd, hn⟩, hq_le, hq_nsq⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        simp only [B, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        have h1 : n / d₁ * d₁ = n := Nat.div_mul_cancel hd₁.1.1
        have h2 : n / d₂ * d₂ = n := Nat.div_mul_cancel hd₂.1.1
        have hq_pos : 0 < n / d₁ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd₁.1.1) hn_pos
        rw [heq] at h1 hq_pos
        exact Nat.eq_of_mul_eq_mul_left hq_pos (h1.trans h2.symm)
      · intro q hq
        simp only [A', Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨hqdvd, _⟩, hq_le, hq_nsq⟩
        refine ⟨n / q, ?_, Nat.div_div_self hqdvd hn⟩
        simp only [B, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, not_le]
        refine ⟨⟨Nat.div_dvd_of_dvd hqdvd, hn⟩, ?_⟩
        by_contra hle
        have hle' : n / q ≤ s := Nat.le_of_not_lt hle
        have hprod : n / q * q = n := Nat.div_mul_cancel hqdvd
        have hss : s * s ≤ n := Nat.sqrt_le n
        have hmul_le : n / q * q ≤ s * s := Nat.mul_le_mul hle' hq_le
        have hmul_eq : n / q * q = s * s := le_antisymm hmul_le (by omega)
        have hqs : q = s := by
          by_contra hne
          have hlt : q < s := lt_of_le_of_ne hq_le hne
          have hnq_pos : 0 < n / q := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hqdvd) hn_pos
          have : n / q * q < s * s := by nlinarith
          omega
        subst hqs
        have hnqs : n / s = s := by
          have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hqdvd hn_pos
          exact Nat.eq_of_mul_eq_mul_right hs_pos hmul_eq
        exact hq_nsq (by rw [← hprod, hnqs])
      · simp only [B, Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Nat.div_div_self hd.1.1 hn]
    have hA' : ∑ d ∈ A', (n / d) ^ k =
        ∑ d ∈ Finset.Icc 1 s, if d ∣ n then (if d * d = n then 0 else (n / d) ^ k) else 0 := by
      rw [show (∑ d ∈ Finset.Icc 1 s, if d ∣ n then (if d * d = n then 0 else (n / d) ^ k) else 0) =
          ∑ d ∈ (Finset.Icc 1 s).filter (fun d ↦ d ∣ n ∧ d * d ≠ n), (n / d) ^ k by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases h1 : d ∣ n <;> by_cases h2 : d * d = n <;> simp [h1, h2]]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d
      simp only [A', Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hle, hnsq⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn_pos, hle⟩, hd, hnsq⟩
      · rintro ⟨⟨_, hle⟩, hd, hnsq⟩
        exact ⟨⟨hd, hn⟩, hle, hnsq⟩
    rw [hsplit, hA, hB, hA', ← Finset.sum_add_distrib, sigmaSqrtP, sigmaSqrtGoP_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h1 : d ∣ n <;> by_cases h2 : d * d = n <;> simp [h1, h2]

theorem tcert_e4_of_checkEisP {M : ℕ} {l : List ℤ} (hchk : checkEisP 240 3 M l = true) :
    TCert M TauTrack.HeegnerBridge.Instances.e4Z l := fun n hn ↦ by
  rw [checkEisP_sound 240 3 M l hchk n hn, sigmaSqrtP_eq_sigma,
    TauTrack.HeegnerBridge.Instances.e4Z, map_add, coeff_one, coeff_ofNat_mul,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hbf : (n == 0) = false := beq_false_of_ne hn0
    simp [hn0, hbf]

theorem tcert_e6_of_checkEisP {M : ℕ} {l : List ℤ} (hchk : checkEisP (-504) 5 M l = true) :
    TCert M TauTrack.HeegnerBridge.Instances.e6Z l := fun n hn ↦ by
  rw [checkEisP_sound (-504) 5 M l hchk n hn, sigmaSqrtP_eq_sigma,
    TauTrack.HeegnerBridge.Instances.e6Z, map_sub, coeff_one, coeff_ofNat_mul,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hbf : (n == 0) = false := beq_false_of_ne hn0
    simp [hn0, hbf]

private theorem pentagonal_nat_pos (k : ℕ) :
    pentagonal (k : ℤ) = k * (3 * k - 1) / 2 := by
  rw [pentagonal_def]
  cases k with
  | zero => rfl
  | succ m =>
    have h1 : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) =
        (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
      push_cast
      have h3 : (3 * (m + 1) - 1 : ℕ) = 3 * m + 2 := by omega
      rw [h3]; push_cast; ring
    rw [h1]
    exact Int.toNat_natCast _

private theorem pentagonal_nat_neg (k : ℕ) :
    pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
  rw [pentagonal_def]
  have h1 : (-(k : ℤ)) * (3 * (-(k : ℤ)) - 1) = (((k * (3 * k + 1)) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1]
  exact Int.toNat_natCast _

private theorem pentagonal_inj_int {a b : ℤ} (h : pentagonal a = pentagonal b) : a = b := by
  rw [pentagonal_def, pentagonal_def] at h
  have hnn : ∀ k : ℤ, 0 ≤ k * (3 * k - 1) := fun k ↦ by
    rcases le_or_gt k 0 with hk | hk
    · nlinarith
    · nlinarith
  have hdiv : ∀ k : ℤ, 2 ∣ k * (3 * k - 1) := fun k ↦ by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (6 * m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
  have hqa : 0 ≤ a * (3 * a - 1) / 2 := Int.ediv_nonneg (hnn a) (by norm_num)
  have hqb : 0 ≤ b * (3 * b - 1) / 2 := Int.ediv_nonneg (hnn b) (by norm_num)
  have hq : a * (3 * a - 1) / 2 = b * (3 * b - 1) / 2 := by omega
  obtain ⟨qa, ha⟩ := hdiv a
  obtain ⟨qb, hb⟩ := hdiv b
  have heq : a * (3 * a - 1) = b * (3 * b - 1) := by omega
  have hfac : (a - b) * (3 * (a + b) - 1) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · omega
  · omega

private theorem pentCoeffGoP_eq_of_mem (kMax : ℕ) :
    ∀ (k : ℤ), k.natAbs ≤ kMax →
      pentCoeffGoP (pentagonal k) kMax = ((Int.negOnePow k : ℤˣ) : ℤ) := by
  induction kMax with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)
    subst hk0
    simp [pentCoeffGoP, pentagonal_def]
  | succ m ih =>
    intro k hk
    rw [pentCoeffGoP]
    have hp1 : (m + 1) * (3 * (m + 1) - 1) / 2 = pentagonal ((m + 1 : ℕ) : ℤ) :=
      (pentagonal_nat_pos (m + 1)).symm
    have hp2 : (m + 1) * (3 * (m + 1) + 1) / 2 = pentagonal (-((m + 1 : ℕ) : ℤ)) :=
      (pentagonal_nat_neg (m + 1)).symm
    by_cases hkn : k.natAbs = m + 1
    · rcases Int.natAbs_eq k with hpos | hneg
      · rw [hkn] at hpos
        have hit : ((pentagonal k == (m + 1) * (3 * (m + 1) - 1) / 2) ||
            (pentagonal k == (m + 1) * (3 * (m + 1) + 1) / 2)) = true := by
          rw [Bool.or_eq_true]; left; rw [beq_iff_eq, hp1, hpos]
        simp only [hit, ↓reduceIte]
        rw [hpos]
        rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hev : Even ((m + 1 : ℕ) : ℤ) := ⟨r, by omega⟩
          have hmod : (m + 1) % 2 = 0 := by omega
          rw [Int.negOnePow_even _ hev]
          simp [hmod]
        · have hodd : Odd ((m + 1 : ℕ) : ℤ) := ⟨r, by omega⟩
          have hmod : ¬ (m + 1) % 2 = 0 := by omega
          rw [Int.negOnePow_odd _ hodd]
          simp [hmod]
      · rw [hkn] at hneg
        have hit : ((pentagonal k == (m + 1) * (3 * (m + 1) - 1) / 2) ||
            (pentagonal k == (m + 1) * (3 * (m + 1) + 1) / 2)) = true := by
          rw [Bool.or_eq_true]; right; rw [beq_iff_eq, hp2, hneg]
        simp only [hit, ↓reduceIte]
        rw [hneg]
        rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hev : Even (-((m + 1 : ℕ) : ℤ)) := ⟨-r, by omega⟩
          have hmod : (m + 1) % 2 = 0 := by omega
          rw [Int.negOnePow_even _ hev]
          simp [hmod]
        · have hodd : Odd (-((m + 1 : ℕ) : ℤ)) := ⟨-(r + 1), by omega⟩
          have hmod : ¬ (m + 1) % 2 = 0 := by omega
          rw [Int.negOnePow_odd _ hodd]
          simp [hmod]
    · have hlt : k.natAbs ≤ m := by omega
      have hne1 : pentagonal k ≠ (m + 1) * (3 * (m + 1) - 1) / 2 := by
        rw [hp1]; intro heq
        have := pentagonal_inj_int heq
        omega
      have hne2 : pentagonal k ≠ (m + 1) * (3 * (m + 1) + 1) / 2 := by
        rw [hp2]; intro heq
        have := pentagonal_inj_int heq
        omega
      have hbf : ((pentagonal k == (m + 1) * (3 * (m + 1) - 1) / 2) ||
          (pentagonal k == (m + 1) * (3 * (m + 1) + 1) / 2)) = false := by
        simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih k hlt

private theorem pentCoeffGoP_eq_zero_of_not_mem (kMax n : ℕ)
    (h : n ∉ Set.range pentagonal) : pentCoeffGoP n kMax = 0 := by
  induction kMax with
  | zero =>
    have hn0 : n ≠ 0 := fun h0 ↦ h ⟨0, by rw [h0, pentagonal_def]; rfl⟩
    simp [pentCoeffGoP, beq_false_of_ne hn0]
  | succ m ih =>
    rw [pentCoeffGoP]
    have hne1 : n ≠ (m + 1) * (3 * (m + 1) - 1) / 2 := fun heq ↦
      h ⟨((m + 1 : ℕ) : ℤ), (pentagonal_nat_pos (m + 1)).trans heq.symm⟩
    have hne2 : n ≠ (m + 1) * (3 * (m + 1) + 1) / 2 := fun heq ↦
      h ⟨-((m + 1 : ℕ) : ℤ), (pentagonal_nat_neg (m + 1)).trans heq.symm⟩
    have hbf : ((n == (m + 1) * (3 * (m + 1) - 1) / 2) ||
        (n == (m + 1) * (3 * (m + 1) + 1) / 2)) = false := by
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem tcert_pent_of_checkPentP {M kMax : ℕ} {l : List ℤ}
    (hk : M < (kMax + 1) * (3 * (kMax + 1) - 1) / 2)
    (hchk : checkPentP kMax M l = true) :
    TCert M (pentagonalSeries ℤ) l := fun n hn ↦ by
  rw [checkPentP_sound kMax M l hchk n hn]
  by_cases hmem : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hmem
    rw [coeff_pentagonalSeries_pentagonal]
    have hk_le : k.natAbs ≤ kMax := by
      by_contra hgt
      have hge : kMax + 1 ≤ k.natAbs := Nat.lt_of_not_ge hgt
      have hp_ge : (kMax + 1) * (3 * (kMax + 1) - 1) / 2 ≤ pentagonal k := by
        rcases Int.natAbs_eq k with hpos | hneg
        · rw [hpos, pentagonal_nat_pos]
          exact Nat.div_le_div_right (Nat.mul_le_mul hge (by omega))
        · rw [hneg, pentagonal_nat_neg]
          exact Nat.div_le_div_right (Nat.mul_le_mul hge (by omega))
      omega
    exact (pentCoeffGoP_eq_of_mem kMax k hk_le).symm
  · rw [coeff_pentagonalSeries_eq_zero ℤ hmem, pentCoeffGoP_eq_zero_of_not_mem kMax n hmem]

end TauTrack.PrimeLevel.PolyTruncExtraBridge
