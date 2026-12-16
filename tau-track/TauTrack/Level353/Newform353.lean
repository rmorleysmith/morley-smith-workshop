/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353
import TauTrack.Level353.Newform353_Blk_Raw
import TauTrack.Level353.Newform353_An_Raw
import TauTrack.PrimeLevel.BrandtFricke

/-!
# Weight-2 newform for `353a1` via `BrandtPlaneEigen 353` and `BrandtFricke`
-/

open UpperHalfPlane hiding I
open Matrix ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries TauCeti TauCeti.ModularForm
open TauTrack.Siegel TauTrack.BSDLadder.Newform389 TauTrack.PrimeLevel
open TauTrack.BSDLadder.X0ThirtySeven (zN)
open scoped MatrixGroups ModularForm

namespace TauTrack.Level353

private theorem fact_prime_353_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_353_353

private theorem r2_353_0 : (g353_0.lattice.representationNumber 2 : ℤ) = 6 := by
  have h := agree353_0 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_0.getD 1 0 = 6 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_1 : (g353_1.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_1 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_1.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_2 : (g353_2.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_2 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_2.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_3 : (g353_3.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_3 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_3.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_4 : (g353_4.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_4 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_4.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_5 : (g353_5.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_5 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_5.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_6 : (g353_6.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_6 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_6.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_7 : (g353_7.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_7 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_7.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_8 : (g353_8.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_8 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_8.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_9 : (g353_9.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_9 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_9.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_10 : (g353_10.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_10 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_10.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_11 : (g353_11.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_11 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_11.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_12 : (g353_12.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_12 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_12.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_13 : (g353_13.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_13 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_13.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_14 : (g353_14.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_14 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_14.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_15 : (g353_15.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_15 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_15.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_16 : (g353_16.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_16 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_16.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_17 : (g353_17.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_17 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_17.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h
private theorem r2_353_18 : (g353_18.lattice.representationNumber 2 : ℤ) = 0 := by
  have h := agree353_18 1 (by decide)
  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h
  have hs : sh353_18.getD 1 0 = 0 := by decide
  rw [hs] at h; simpa using h

private theorem sum_r2_353 :
    ∑ k : Fin 19, vFn353 k * ((genusLat353 k).lattice.representationNumber 2 : ℤ) = 2 * 3 := by
  have h : ∀ k : Fin 19, vFn353 k * ((genusLat353 k).lattice.representationNumber 2 : ℤ) =
      vFn353 k * ([6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD k.val 0 := by
    intro k; fin_cases k
    · change vFn353 ⟨0, _⟩ * (g353_0.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_0]; decide
    · change vFn353 ⟨1, _⟩ * (g353_1.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_1]; decide
    · change vFn353 ⟨2, _⟩ * (g353_2.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_2]; decide
    · change vFn353 ⟨3, _⟩ * (g353_3.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_3]; decide
    · change vFn353 ⟨4, _⟩ * (g353_4.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_4]; decide
    · change vFn353 ⟨5, _⟩ * (g353_5.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_5]; decide
    · change vFn353 ⟨6, _⟩ * (g353_6.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_6]; decide
    · change vFn353 ⟨7, _⟩ * (g353_7.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_7]; decide
    · change vFn353 ⟨8, _⟩ * (g353_8.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_8]; decide
    · change vFn353 ⟨9, _⟩ * (g353_9.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_9]; decide
    · change vFn353 ⟨10, _⟩ * (g353_10.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_10]; decide
    · change vFn353 ⟨11, _⟩ * (g353_11.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_11]; decide
    · change vFn353 ⟨12, _⟩ * (g353_12.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_12]; decide
    · change vFn353 ⟨13, _⟩ * (g353_13.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_13]; decide
    · change vFn353 ⟨14, _⟩ * (g353_14.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_14]; decide
    · change vFn353 ⟨15, _⟩ * (g353_15.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_15]; decide
    · change vFn353 ⟨16, _⟩ * (g353_16.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_16]; decide
    · change vFn353 ⟨17, _⟩ * (g353_17.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_17]; decide
    · change vFn353 ⟨18, _⟩ * (g353_18.lattice.representationNumber 2 : ℤ) = _; rw [r2_353_18]; decide
  simp_rw [h]
  decide

noncomputable section

/-- **`BrandtPlaneEigen 353` for `353a1`** (`r = 19`, `S = 60`, `d = 3`). -/
def brandt353 : BrandtPlaneEigen 353 where
  prime := prime_353
  r := 19
  hr := by decide
  L := genusLat353
  v := vFn353
  sum_v := sum_v_353
  d := 3
  hd := by norm_num
  sum_r2 := sum_r2_353
  S := 60
  sturm := by decide
  S_le := by decide
  two_lt := by decide
  lam := lam353
  blk := blk353
  hblk := by
    intro p hp hS i hi hvi
    have hGs : (fun j ↦ if hj : j < 19 then (genusLat353 ⟨j, hj⟩).G else 0) = Gs353 := funext genusLat353_G
    rw [hGs]
    have hi_eq : (genusLat353 ⟨i, hi⟩).G = Gs353 i := by
      have := genusLat353_G i; simpa [hi] using this
    rw [hi_eq]
    exact hblk_raw_353 p hp hS i hi hvi
  hcomb := by
    intro p hp hS
    exact checkComb_of_checkCombFastP 19 vList353 (lam353 p) _ (hcomb_raw_353 p hp hS)

/-- Weight-2 cusp form `f_353` on `Γ₀(353)`. -/
abbrev cusp353 : CuspForm ((Gamma0 353).map (mapGL ℝ)) 2 := brandt353.cusp

/-- `HeckeEigenCut 353` for `f_353`. -/
def cut353 : HeckeEigenCut 353 := brandt353.toHeckeEigenCut

theorem cut353_f : cut353.f = cusp353 := rfl

private theorem hv_dual_353 (k : Fin 19) : brandt353.v (dualIdx353 k) = brandt353.v k := by
  change vFn353 (dualIdx353 k) = vFn353 k
  fin_cases k <;> decide

/-- **`a_353(f_353) = 1`** via `BrandtFricke.coeff_level_eq_one_of_dual` (zero `q^353` shell counting!). -/
theorem coeff_cusp353_level : (qExpansion 1 cusp353).coeff 353 = 1 :=
  brandt353.coeff_level_eq_one_of_dual dualIdx353 dualIdx353_inv hv_dual_353 dualU353 dualU353_det dualU353_isom

/-- **`2 d ∣ R(353)`** via `BrandtFricke.two_mul_d_dvd_R_of_dual`. -/
theorem two_mul_d_dvd_R353 : 2 * brandt353.d ∣ brandt353.R 353 :=
  brandt353.two_mul_d_dvd_R_of_dual dualIdx353 dualIdx353_inv hv_dual_353 dualU353 dualU353_det dualU353_isom

/-- Integral power series `φ = 2 · f_353 ∈ ℤ⟦X⟧`. -/
def phiInt353 : ℤ⟦X⟧ := brandt353.phiInt

theorem coeff_phiInt353_eq (m : ℕ) :
    ((PowerSeries.coeff m phiInt353 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp353).coeff m :=
  brandt353.coeff_phiInt_eq two_mul_d_dvd_R353 m

end

theorem R353_eq_an (m : ℕ) (hm : m ≤ 591) :
    brandt353.R m = 6 * an353.getD m 0 := by
  have htab : ((1) * (sh353_0.getD m 0 : ℤ) + ((-1)) * (sh353_1.getD m 0 : ℤ) + ((-2)) * (sh353_2.getD m 0 : ℤ) + (2) * (sh353_3.getD m 0 : ℤ) + (2) * (sh353_4.getD m 0 : ℤ) + ((-2)) * (sh353_5.getD m 0 : ℤ) + ((-2)) * (sh353_6.getD m 0 : ℤ) + (2) * (sh353_7.getD m 0 : ℤ) + (2) * (sh353_8.getD m 0 : ℤ) + (2) * (sh353_9.getD m 0 : ℤ) + ((-3)) * (sh353_10.getD m 0 : ℤ) + (2) * (sh353_11.getD m 0 : ℤ) + ((-1)) * (sh353_12.getD m 0 : ℤ) + ((-2)) * (sh353_13.getD m 0 : ℤ) + (1) * (sh353_14.getD m 0 : ℤ) + ((-3)) * (sh353_15.getD m 0 : ℤ) + ((-1)) * (sh353_16.getD m 0 : ℤ) + (2) * (sh353_17.getD m 0 : ℤ) + (1) * (sh353_18.getD m 0 : ℤ)) = 6 * an353.getD m 0 := by
    have hlt : m < 592 := by omega
    have h1 := TauTrack.HeegnerDenom.PolyTruncPure.eqTruncT_sound 592 _ _ Rtab353_eq m hlt
    simp only [Rtab353,
      TauTrack.PrimeLevel.PolyTruncExtraPure.getZ_linCombNatT_cons _ _ _ _ m hlt,
      TauTrack.PrimeLevel.PolyTruncExtraPure.getZ_linCombNatT_nil, add_zero,
      TauTrack.HeegnerDenom.PolyTruncPure.getZ_scaleT _ _ _ m hlt] at h1
    simp only [TauTrack.HeegnerDenom.PolyTruncPure.getZ] at h1
    linarith
  have hR : brandt353.R m = (1) * (sh353_0.getD m 0 : ℤ) + ((-1)) * (sh353_1.getD m 0 : ℤ) + ((-2)) * (sh353_2.getD m 0 : ℤ) + (2) * (sh353_3.getD m 0 : ℤ) + (2) * (sh353_4.getD m 0 : ℤ) + ((-2)) * (sh353_5.getD m 0 : ℤ) + ((-2)) * (sh353_6.getD m 0 : ℤ) + (2) * (sh353_7.getD m 0 : ℤ) + (2) * (sh353_8.getD m 0 : ℤ) + (2) * (sh353_9.getD m 0 : ℤ) + ((-3)) * (sh353_10.getD m 0 : ℤ) + (2) * (sh353_11.getD m 0 : ℤ) + ((-1)) * (sh353_12.getD m 0 : ℤ) + ((-2)) * (sh353_13.getD m 0 : ℤ) + (1) * (sh353_14.getD m 0 : ℤ) + ((-3)) * (sh353_15.getD m 0 : ℤ) + ((-1)) * (sh353_16.getD m 0 : ℤ) + (2) * (sh353_17.getD m 0 : ℤ) + (1) * (sh353_18.getD m 0 : ℤ) := by
    rw [BrandtPlaneEigen.R]
    change ∑ k ∈ Finset.range 19, brandt353.vv k * (rep (brandt353.Gs k) (2 * m) : ℤ) = _
    have hterm : ∀ k ∈ Finset.range 19, brandt353.vv k * (rep (brandt353.Gs k) (2 * m) : ℤ) =
        if k ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ) then
          brandt353.vv k * (rep (brandt353.Gs k) (2 * m) : ℤ) else 0 := by
      intro k hk
      split_ifs with hmem
      · rfl
      · have hlt : k < 19 := Finset.mem_range.mp hk
        exfalso; interval_cases k <;> simp at hmem
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range 19).filter (fun k ↦ k ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by decide
    rw [hfilt]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hr0 : (rep (brandt353.Gs 0) (2 * m) : ℤ) = (sh353_0.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_0 (2 * m)
      have hag := agree353_0 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 0 = g353_0.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv0 : brandt353.vv 0 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr1 : (rep (brandt353.Gs 1) (2 * m) : ℤ) = (sh353_1.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_1 (2 * m)
      have hag := agree353_1 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 1 = g353_1.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv1 : brandt353.vv 1 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr2 : (rep (brandt353.Gs 2) (2 * m) : ℤ) = (sh353_2.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_2 (2 * m)
      have hag := agree353_2 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 2 = g353_2.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv2 : brandt353.vv 2 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr3 : (rep (brandt353.Gs 3) (2 * m) : ℤ) = (sh353_3.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_3 (2 * m)
      have hag := agree353_3 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 3 = g353_3.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv3 : brandt353.vv 3 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr4 : (rep (brandt353.Gs 4) (2 * m) : ℤ) = (sh353_4.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_4 (2 * m)
      have hag := agree353_4 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 4 = g353_4.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv4 : brandt353.vv 4 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr5 : (rep (brandt353.Gs 5) (2 * m) : ℤ) = (sh353_5.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_5 (2 * m)
      have hag := agree353_5 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 5 = g353_5.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv5 : brandt353.vv 5 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr6 : (rep (brandt353.Gs 6) (2 * m) : ℤ) = (sh353_6.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_6 (2 * m)
      have hag := agree353_6 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 6 = g353_6.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv6 : brandt353.vv 6 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr7 : (rep (brandt353.Gs 7) (2 * m) : ℤ) = (sh353_7.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_7 (2 * m)
      have hag := agree353_7 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 7 = g353_7.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv7 : brandt353.vv 7 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr8 : (rep (brandt353.Gs 8) (2 * m) : ℤ) = (sh353_8.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_8 (2 * m)
      have hag := agree353_8 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 8 = g353_8.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv8 : brandt353.vv 8 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr9 : (rep (brandt353.Gs 9) (2 * m) : ℤ) = (sh353_9.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_9 (2 * m)
      have hag := agree353_9 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 9 = g353_9.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv9 : brandt353.vv 9 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr10 : (rep (brandt353.Gs 10) (2 * m) : ℤ) = (sh353_10.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_10 (2 * m)
      have hag := agree353_10 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 10 = g353_10.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv10 : brandt353.vv 10 = (-3) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr11 : (rep (brandt353.Gs 11) (2 * m) : ℤ) = (sh353_11.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_11 (2 * m)
      have hag := agree353_11 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 11 = g353_11.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv11 : brandt353.vv 11 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr12 : (rep (brandt353.Gs 12) (2 * m) : ℤ) = (sh353_12.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_12 (2 * m)
      have hag := agree353_12 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 12 = g353_12.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv12 : brandt353.vv 12 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr13 : (rep (brandt353.Gs 13) (2 * m) : ℤ) = (sh353_13.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_13 (2 * m)
      have hag := agree353_13 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 13 = g353_13.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv13 : brandt353.vv 13 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr14 : (rep (brandt353.Gs 14) (2 * m) : ℤ) = (sh353_14.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_14 (2 * m)
      have hag := agree353_14 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 14 = g353_14.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv14 : brandt353.vv 14 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr15 : (rep (brandt353.Gs 15) (2 * m) : ℤ) = (sh353_15.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_15 (2 * m)
      have hag := agree353_15 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 15 = g353_15.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv15 : brandt353.vv 15 = (-3) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr16 : (rep (brandt353.Gs 16) (2 * m) : ℤ) = (sh353_16.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_16 (2 * m)
      have hag := agree353_16 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 16 = g353_16.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv16 : brandt353.vv 16 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr17 : (rep (brandt353.Gs 17) (2 * m) : ℤ) = (sh353_17.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_17 (2 * m)
      have hag := agree353_17 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 17 = g353_17.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv17 : brandt353.vv 17 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    have hr18 : (rep (brandt353.Gs 18) (2 * m) : ℤ) = (sh353_18.getD m 0 : ℤ) := by
      have hrep := EvenQuatGram.representationNumber_eq_rep g353_18 (2 * m)
      have hag := agree353_18 m (by omega)
      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag
      have hG : brandt353.Gs 18 = g353_18.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
      rw [hG, ← hrep]; simpa [zN] using hag
    have hv18 : brandt353.vv 18 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
    rw [hr0, hv0, hr1, hv1, hr2, hv2, hr3, hv3, hr4, hv4, hr5, hv5, hr6, hv6, hr7, hv7, hr8, hv8, hr9, hv9, hr10, hv10, hr11, hv11, hr12, hv12, hr13, hv13, hr14, hv14, hr15, hv15, hr16, hv16, hr17, hv17, hr18, hv18]
    ring
  rw [hR, htab]

theorem qExpansion_cusp353_coeff_eq (m : ℕ) (hm : m ≤ 591) :
    (qExpansion 1 cusp353).coeff m = (an353.getD m 0 : ℂ) := by
  rw [BrandtPlaneEigen.qExpansion_cusp_coeff, R353_eq_an m hm]
  have hd : (brandt353.d : ℂ) = (3 : ℂ) := by simp [brandt353]
  rw [hd]; push_cast; ring

end TauTrack.Level353
