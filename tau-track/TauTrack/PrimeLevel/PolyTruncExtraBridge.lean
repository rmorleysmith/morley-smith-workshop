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

end TauTrack.PrimeLevel.PolyTruncExtraBridge
