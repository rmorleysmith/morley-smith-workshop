module

public import TauTrack.Corners.Embeddings.GrossLink
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hensel lifting of matrix units `O / ℓ^k O ≃+* M₂(ℤ/ℓ^k ℤ)` and `ℓ`-adic isotropy

Given an order `O ⊆ ℍ[ℚ, c₁, 0, c₃]` (`IntOrder O`) and `MatrixUnits O N` (elements `e, u, v ∈ O`
reducing to `E₁₁, E₁₂, E₂₁` modulo `N`, `MassFormula.Residue.MatrixUnits`), this module constructs:

1. `matrixUnits_dvd_nrdZ_and_trdZ` / `matrixUnits_dvd_uv`: `N ∣ nrdZ e`, `N ∣ trdZ e − 1`, and
   `N ∣ trdZ u, trdZ v, nrdZ u, nrdZ v`.
2. `liftMatrixUnitsSq`: **Newton–Hensel squaring** `MatrixUnits O N → MatrixUnits O (N²)` via
   `e' = 3 e² − 2 e³`, `u' = e' u (1 − e')`, `v' = (2 − trdZ(u' (1 − e') v e')) • (1 − e') v e'`,
   satisfying `e' ≡ e`, `u' ≡ u`, `v' ≡ v (mod N)` — valid for every `N ≥ 1`, including `N = 2^k`.
3. `matrixUnitsPow` / `exists_matrixUnitsPow_of_glue`: lifting `MatrixUnits O ℓ` to
   `MatrixUnits O (ℓ ^ k)` for every prime `ℓ ≠ q` and every `k`.
4. `matRepOfMatrixUnits`: **the surjective ring homomorphism `O →+* M₂(ZMod N)`** with kernel `N O`,
   preserving trace (`Matrix.trace = trdZ`), determinant (`Matrix.det = nrdZ`), and adjugate
   (`adjugate = star`).
5. `exists_pure_im_padic_isotropic_of_glue`: **at every prime `ℓ ≠ q` (including `ℓ = 2`), the
   pure-imaginary ternary form `−c₁ x² − c₃ y² + c₁ c₃ z²` is isotropic over `ℚ_[ℓ]`**, proved
   uniformly by taking the `ℓ`-adic limit of the lifted nilpotent elements `u_n ∈ O`.

Classical (recalled): idempotent lifting in noncommutative rings (`e ↦ 3e² − 2e³`), Wedderburn /
local matrix isomorphism `O ⊗ ℤ_ℓ ≅ M₂(ℤ_ℓ)` for `ℓ ∤ disc(B)` (Voight, *Quaternion Algebras*,
§10.4 and §23.2). No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix Filter Topology

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula TauTrack.MassFormula.Residue

variable {c₁ c₃ : ℚ}

/-! ## Residue arithmetic modulo arbitrary `N : ℕ` -/

section ResModN

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- Integer casts commute with all elements of `O`. -/
theorem intCast_mul_comm_order (a : ℤ) (x : O) : x * (a : O) = (a : O) * x := by
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_mul, MassFormula.Residue.coe_intCast]
  ext <;> (simp; ring)

/-- Natural casts commute with all elements of `O`. -/
theorem natCast_mul_comm_order (n : ℕ) (x : O) : x * (n : O) = (n : O) * x := by
  have := intCast_mul_comm_order (n : ℤ) x
  simpa using this

/-- An integer scalar vanishes in `Res O N` iff `N ∣ a` (using `O ∩ ℚ = ℤ`). -/
theorem intCast_res_eq_zero_iff (hO : IntOrder O) {N : ℕ} (hN : 0 < N) (a : ℤ) :
    (a : Res O N) = 0 ↔ (N : ℤ) ∣ a := by
  constructor
  · intro h
    have h0 : toRes O N (a : O) = 0 := by rwa [map_intCast]
    obtain ⟨y, hy⟩ := toRes_eq_zero_iff.mp h0
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hy_coe : (y : ℍ[ℚ, c₁, 0, c₃]) = (((a : ℚ) / (N : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hval := congrArg Subtype.val hy
      rw [Subring.coe_mul, MassFormula.Residue.coe_intCast, Subring.coe_natCast] at hval
      have hsmul : (N : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        have h1 : (N : ℍ[ℚ, c₁, 0, c₃]) * (y : ℍ[ℚ, c₁, 0, c₃]) =
            (N : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
          rw [← QuaternionAlgebra.coe_mul_eq_smul]; congr 1
        rw [← h1, ← hval]
      have h2 := congrArg ((N : ℚ)⁻¹ • ·) hsmul
      simp only [smul_smul, inv_mul_cancel₀ hNq, one_smul] at h2
      rw [h2]; ext <;> simp [div_eq_inv_mul]
    have hmem : (((a : ℚ) / (N : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := hy_coe ▸ y.2
    obtain ⟨k, hk⟩ := (rat_mem_intOrder_iff hO _).mp hmem
    refine ⟨k, ?_⟩
    have hq : (a : ℚ) = (N : ℚ) * (k : ℚ) := by rw [← hk]; field_simp [hNq]
    have hq' : (a : ℚ) = (((N : ℤ) * k : ℤ) : ℚ) := by push_cast; exact hq
    exact_mod_cast hq'
  · intro hdvd
    exact intCast_eq_zero hdvd

/-- Reduction projection `toRes O N₁ x = 0` from `toRes O N₂ x = 0` when `N₁ ∣ N₂`. -/
theorem toRes_eq_zero_of_dvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) {x : O}
    (hx : toRes O N₂ x = 0) : toRes O N₁ x = 0 := by
  obtain ⟨y, rfl⟩ := toRes_eq_zero_iff.mp hx
  obtain ⟨k, rfl⟩ := hdvd
  rw [toRes_eq_zero_iff]
  exact ⟨(k : O) * y, by push_cast; noncomm_ring⟩

theorem toRes_eq_of_dvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) {x y : O}
    (h : toRes O N₂ x = toRes O N₂ y) : toRes O N₁ x = toRes O N₁ y := by
  have hsub : toRes O N₂ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hsub' := toRes_eq_zero_of_dvd hdvd hsub
  rw [map_sub, sub_eq_zero] at hsub'
  exact hsub'

/-- Product of two elements vanishing mod `N` vanishes mod `N²`. -/
theorem toRes_mul_eq_zero_sq {N : ℕ} {x y : O}
    (hx : toRes O N x = 0) (hy : toRes O N y = 0) : toRes O (N ^ 2) (x * y) = 0 := by
  obtain ⟨a, rfl⟩ := toRes_eq_zero_iff.mp hx
  obtain ⟨b, rfl⟩ := toRes_eq_zero_iff.mp hy
  rw [toRes_eq_zero_iff]
  refine ⟨a * b, ?_⟩
  rw [Nat.cast_pow, pow_two]
  calc (N : O) * a * ((N : O) * b) = (N : O) * (a * (N : O)) * b := by noncomm_ring
    _ = (N : O) * ((N : O) * a) * b := by rw [natCast_mul_comm_order]
    _ = (N : O) * (N : O) * (a * b) := by noncomm_ring

theorem toRes_eq_of_sub_eq_zero {N : ℕ} {x y : O} (h : toRes O N (x - y) = 0) :
    toRes O N x = toRes O N y := by
  rw [map_sub, sub_eq_zero] at h; exact h

/-- `trdZ (x + y) = trdZ x + trdZ y`. -/
theorem trdZ_add_order (hO : IntOrder O) (x y : O) : trdZ (x + y) = trdZ x + trdZ y := by
  have : ((trdZ (x + y) : ℤ) : ℚ) = ((trdZ x + trdZ y : ℤ) : ℚ) := by
    push_cast
    rw [hO.trdZ_cast, hO.trdZ_cast, hO.trdZ_cast, Subring.coe_add, QuaternionAlgebra.re_add]
    ring
  exact_mod_cast this

theorem trdZ_zero_order (hO : IntOrder O) : trdZ (0 : O) = 0 := by
  have : ((trdZ (0 : O) : ℤ) : ℚ) = 0 := by rw [hO.trdZ_cast]; simp
  exact_mod_cast this

/-- For `M : MatrixUnits O N` (`N > 0`), `N ∣ nrdZ M.e` and `N ∣ trdZ M.e − 1`. -/
theorem matrixUnits_dvd_nrdZ_and_trdZ (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : (N : ℤ) ∣ nrdZ M.e ∧ (N : ℤ) ∣ trdZ M.e - 1 := by
  set π := toRes O N
  have hee : π M.e * π M.e = π M.e := by rw [← map_mul, M.ee]
  have heu : π M.e * π M.u = π M.u := by rw [← map_mul, M.eu]
  have hue : π M.u * π M.e = 0 := by rw [← map_mul, M.ue]
  have huv : π M.u * π M.v = π M.e := by rw [← map_mul, M.uv]
  have hvu : π M.v * π M.u = 1 - π M.e := by rw [← map_mul, M.vu]
  have hsq : π M.e = (trdZ M.e : Res O N) * π M.e - (nrdZ M.e : Res O N) :=
    hee.symm.trans (hO.toRes_sq M.e)
  have hnu : (nrdZ M.e : Res O N) * π M.u = 0 := by
    have h1 := congrArg (π M.u * ·) hsq
    rw [hue, mul_sub] at h1
    have h2 : π M.u * ((trdZ M.e : Res O N) * π M.e) = 0 := by
      rw [← mul_assoc, ← intCast_comm, mul_assoc, hue, mul_zero]
    rw [h2, zero_sub, ← intCast_comm] at h1
    exact neg_eq_zero.mp h1.symm
  have htu : ((trdZ M.e - 1 : ℤ) : Res O N) * π M.u = 0 := by
    have h1 := congrArg (· * π M.u) hsq
    rw [heu, sub_mul, mul_assoc, heu, hnu, sub_zero] at h1
    push_cast
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h1.symm
  have hkill : ∀ k : ℤ, (k : Res O N) * π M.u = 0 → (N : ℤ) ∣ k := fun k hk ↦ by
    have hsum : π M.u * π M.v + π M.v * π M.u = 1 := by rw [huv, hvu]; abel
    have h1 : (k : Res O N) * (π M.u * π M.v) = 0 := by rw [← mul_assoc, hk, zero_mul]
    have h2 : (k : Res O N) * (π M.v * π M.u) = 0 := by
      rw [← mul_assoc, intCast_comm, mul_assoc, hk, mul_zero]
    have h3 : (k : Res O N) = 0 := by
      calc (k : Res O N) = (k : Res O N) * 1 := (mul_one _).symm
        _ = (k : Res O N) * (π M.u * π M.v + π M.v * π M.u) := by rw [hsum]
        _ = (k : Res O N) * (π M.u * π M.v) + (k : Res O N) * (π M.v * π M.u) := mul_add _ _ _
        _ = 0 := by rw [h1, h2, add_zero]
    exact (intCast_res_eq_zero_iff hO hN k).mp h3
  exact ⟨hkill (nrdZ M.e) hnu, hkill (trdZ M.e - 1) htu⟩

/-- For `M : MatrixUnits O N` (`N > 0`), `u` and `v` have trace and norm divisible by `N`. -/
theorem matrixUnits_dvd_uv (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) :
    (N : ℤ) ∣ trdZ M.u ∧ (N : ℤ) ∣ trdZ M.v ∧ (N : ℤ) ∣ nrdZ M.u ∧ (N : ℤ) ∣ nrdZ M.v := by
  have heu : toRes O N M.e * toRes O N M.u = toRes O N M.u := by rw [← map_mul, M.eu]
  have hue : toRes O N M.u * toRes O N M.e = 0 := by rw [← map_mul, M.ue]
  have hev : toRes O N M.e * toRes O N M.v = 0 := by rw [← map_mul, M.ev]
  have hve : toRes O N M.v * toRes O N M.e = toRes O N M.v := by rw [← map_mul, M.ve]
  have htu : (N : ℤ) ∣ trdZ M.u := by
    have h1 : (N : ℤ) ∣ trdZ (M.e * M.u) - trdZ M.u := hO.dvd_trdZ_sub M.eu
    have h2 : trdZ (M.e * M.u) = trdZ (M.u * M.e) := hO.trdZ_mul_comm M.e M.u
    have h3 : (N : ℤ) ∣ trdZ (M.u * M.e) := hO.dvd_trdZ_of_toRes_eq_zero M.ue
    rw [h2] at h1
    have := dvd_sub h3 h1
    rwa [sub_sub_cancel] at this
  have htv : (N : ℤ) ∣ trdZ M.v := by
    have h1 : (N : ℤ) ∣ trdZ (M.v * M.e) - trdZ M.v := hO.dvd_trdZ_sub M.ve
    have h2 : trdZ (M.v * M.e) = trdZ (M.e * M.v) := hO.trdZ_mul_comm M.v M.e
    have h3 : (N : ℤ) ∣ trdZ (M.e * M.v) := hO.dvd_trdZ_of_toRes_eq_zero M.ev
    rw [h2] at h1
    have := dvd_sub h3 h1
    rwa [sub_sub_cancel] at this
  have hnu : (N : ℤ) ∣ nrdZ M.u := by
    have hu2 : toRes O N M.u * toRes O N M.u = 0 := by
      calc toRes O N M.u * toRes O N M.u
          = toRes O N M.u * (toRes O N M.e * toRes O N M.u) := by rw [heu]
        _ = (toRes O N M.u * toRes O N M.e) * toRes O N M.u := by noncomm_ring
        _ = 0 := by rw [hue, zero_mul]
    have hsq := hO.toRes_sq (ℓ := N) M.u
    rw [hu2, intCast_eq_zero htu, zero_mul, zero_sub] at hsq
    exact (intCast_res_eq_zero_iff hO hN _).mp (neg_eq_zero.mp hsq.symm)
  have hnv : (N : ℤ) ∣ nrdZ M.v := by
    have hv2 : toRes O N M.v * toRes O N M.v = 0 := by
      calc toRes O N M.v * toRes O N M.v
          = (toRes O N M.v * toRes O N M.e) * toRes O N M.v := by rw [hve]
        _ = toRes O N M.v * (toRes O N M.e * toRes O N M.v) := by noncomm_ring
        _ = 0 := by rw [hev, mul_zero]
    have hsq := hO.toRes_sq (ℓ := N) M.v
    rw [hv2, intCast_eq_zero htv, zero_mul, zero_sub] at hsq
    exact (intCast_res_eq_zero_iff hO hN _).mp (neg_eq_zero.mp hsq.symm)
  exact ⟨htu, htv, hnu, hnv⟩

/-- Explicit trace identity for `3 e² − 2 e³` in any `IntOrder`. -/
theorem trdZ_three_sq_sub_two_cube (hO : IntOrder O) (e : O) :
    trdZ ((3 : O) * (e * e) - (2 : O) * (e * e * e)) - 1 =
      -(trdZ e - 1) ^ 2 * (2 * trdZ e + 1) + 6 * nrdZ e * (trdZ e - 1) := by
  have heq_sq : e * e = (trdZ e : O) * e - (nrdZ e : O) := by
    have h1 : e + hO.sr e = (trdZ e : O) := hO.add_sr e
    have h2 : e * hO.sr e = (nrdZ e : O) := hO.mul_sr e
    have h3 : hO.sr e = (trdZ e : O) - e := by rw [← h1]; abel
    rw [h3, mul_sub, intCast_mul_comm_order] at h2
    rw [← h2]; abel
  have htr_int : ∀ a : ℤ, trdZ (a : O) = 2 * a := fun a ↦ by
    have h := hO.trdZ_intCast_mul a 1
    rw [mul_one, hO.trdZ_one] at h; linarith
  have htr2 : trdZ (e * e) = trdZ e ^ 2 - 2 * nrdZ e := by
    rw [heq_sq, hO.trdZ_sub, hO.trdZ_intCast_mul, htr_int]; ring
  have htr3 : trdZ (e * e * e) = trdZ e ^ 3 - 3 * trdZ e * nrdZ e := by
    have hcube : e * e * e = (trdZ e : O) * (e * e) - (nrdZ e : O) * e := by
      calc e * e * e = ((trdZ e : O) * e - (nrdZ e : O)) * e := by rw [heq_sq]
        _ = (trdZ e : O) * (e * e) - (nrdZ e : O) * e := by noncomm_ring
    rw [hcube, hO.trdZ_sub, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, htr2]; ring
  have htr32 : trdZ ((3 : O) * (e * e)) = 3 * trdZ (e * e) := by
    simpa using hO.trdZ_intCast_mul 3 (e * e)
  have htr23 : trdZ ((2 : O) * (e * e * e)) = 2 * trdZ (e * e * e) := by
    simpa using hO.trdZ_intCast_mul 2 (e * e * e)
  rw [hO.trdZ_sub, htr32, htr23, htr2, htr3]
  ring

/-- Helper: Newton–Hensel formulas for lifted matrix units. -/
noncomputable def liftE {N : ℕ} (M : MatrixUnits O N) : O :=
  (3 : O) * (M.e * M.e) - (2 : O) * (M.e * M.e * M.e)

noncomputable def liftU {N : ℕ} (M : MatrixUnits O N) : O :=
  liftE M * M.u * (1 - liftE M)

noncomputable def liftV {N : ℕ} (M : MatrixUnits O N) : O :=
  let e' := liftE M
  let u' := liftU M
  let v₀ := (1 - e') * M.v * e'
  (2 - trdZ (u' * v₀)) • v₀

/-- **Newton–Hensel squaring of matrix units**: lifts `MatrixUnits O N` to `MatrixUnits O (N²)`
with `e' ≡ e`, `u' ≡ u`, `v' ≡ v (mod N)`. Works for every `N ≥ 1` (including powers of `2`). -/
theorem liftMatrixUnitsSq_spec (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) :
    let e' := liftE M; let u' := liftU M; let v' := liftV M
    toRes O (N ^ 2) (e' * e') = toRes O (N ^ 2) e' ∧
    toRes O (N ^ 2) (e' * u') = toRes O (N ^ 2) u' ∧
    toRes O (N ^ 2) (u' * e') = 0 ∧
    toRes O (N ^ 2) (e' * v') = 0 ∧
    toRes O (N ^ 2) (v' * e') = toRes O (N ^ 2) v' ∧
    toRes O (N ^ 2) (u' * v') = toRes O (N ^ 2) e' ∧
    toRes O (N ^ 2) (v' * u') = 1 - toRes O (N ^ 2) e' ∧
    toRes O N e' = toRes O N M.e ∧
    toRes O N u' = toRes O N M.u ∧
    toRes O N v' = toRes O N M.v := by
  intro e' u' v'
  obtain ⟨hnrd, htrd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  set e := M.e; set u := M.u; set v := M.v
  set f' : O := 1 - e'
  have hd0 : toRes O N (e * e - e) = 0 := by rw [map_sub, M.ee, sub_self]
  have he'_mod : toRes O N e' = toRes O N e := by
    apply toRes_eq_of_sub_eq_zero
    have hfac : e' - e = (e * e - e) * ((1 : O) - (2 : O) * e) := by
      simp only [e', liftE, e]; noncomm_ring
    rw [hfac, map_mul, hd0, zero_mul]
  have he'e' : toRes O (N ^ 2) (e' * e') = toRes O (N ^ 2) e' := by
    apply toRes_eq_of_sub_eq_zero
    have hfac : e' * e' - e' = ((e * e - e) * (e * e - e)) * ((4 : O) * (e * e) - (4 : O) * e - 3) := by
      simp only [e', liftE, e]; noncomm_ring
    rw [hfac, map_mul, toRes_mul_eq_zero_sq hd0 hd0, zero_mul]
  have htrd' : ((N ^ 2 : ℕ) : ℤ) ∣ trdZ e' - 1 := by
    rw [Nat.cast_pow]
    have ht := trdZ_three_sq_sub_two_cube hO e
    change trdZ e' - 1 = _ at ht
    rw [ht]
    obtain ⟨a, ha⟩ := htrd
    obtain ⟨b, hb⟩ := hnrd
    refine ⟨-a ^ 2 * (2 * trdZ e + 1) + 6 * b * a, ?_⟩
    rw [ha, hb]; ring
  have hte' : (trdZ e' : Res O (N ^ 2)) = 1 := by
    have : ((trdZ e' - 1 : ℤ) : Res O (N ^ 2)) = 0 := intCast_eq_zero htrd'
    push_cast at this
    exact sub_eq_zero.mp this
  have he2 : toRes O (N ^ 2) e' * toRes O (N ^ 2) e' = toRes O (N ^ 2) e' := by
    rw [← map_mul, he'e']
  have hf'f' : toRes O (N ^ 2) f' * toRes O (N ^ 2) f' = toRes O (N ^ 2) f' := by
    simp only [f', map_sub, map_one]
    calc (1 - toRes O (N ^ 2) e') * (1 - toRes O (N ^ 2) e')
        = 1 - toRes O (N ^ 2) e' - toRes O (N ^ 2) e' + toRes O (N ^ 2) e' * toRes O (N ^ 2) e' := by
          noncomm_ring
      _ = 1 - toRes O (N ^ 2) e' := by rw [he2]; abel
  have htf' : (trdZ f' : Res O (N ^ 2)) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [hte']; norm_num
  have he'f' : toRes O (N ^ 2) e' * toRes O (N ^ 2) f' = 0 := by
    simp only [f', map_sub, map_one, mul_sub, mul_one, he2, sub_self]
  have hf'e' : toRes O (N ^ 2) f' * toRes O (N ^ 2) e' = 0 := by
    simp only [f', map_sub, map_one, sub_mul, one_mul, he2, sub_self]
  set v₀ : O := f' * v * e'
  have hu'_eq : u' = e' * u * f' := rfl
  have hu'_mod : toRes O N u' = toRes O N u := by
    rw [hu'_eq]; simp only [f', map_mul, map_sub, map_one, he'_mod]
    have heu : toRes O N e * toRes O N u = toRes O N u := by rw [← map_mul, M.eu]
    have hue : toRes O N u * toRes O N e = 0 := by rw [← map_mul, M.ue]
    rw [heu, mul_sub, mul_one, hue, sub_zero]
  have hv₀_mod : toRes O N v₀ = toRes O N v := by
    simp only [v₀, f', map_mul, map_sub, map_one, he'_mod]
    have hev : toRes O N e * toRes O N v = 0 := by rw [← map_mul, M.ev]
    have hve : toRes O N v * toRes O N e = toRes O N v := by rw [← map_mul, M.ve]
    rw [sub_mul, one_mul, hev, sub_zero, hve]
  set c : ℤ := trdZ (u' * v₀)
  have hc_mod : (N : ℤ) ∣ c - 1 := by
    have h1 : toRes O N (u' * v₀) = toRes O N e := by
      rw [map_mul, hu'_mod, hv₀_mod, ← map_mul, M.uv]
    have h2 : (N : ℤ) ∣ c - trdZ e := hO.dvd_trdZ_sub h1
    have h3 : c - 1 = (c - trdZ e) + (trdZ e - 1) := by ring
    rw [h3]; exact dvd_add h2 htrd
  set s : ℤ := 2 - c
  have hsc : ((s : Res O (N ^ 2)) * (c : Res O (N ^ 2))) = 1 := by
    have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣ s * c - 1 := by
      obtain ⟨r, hr⟩ := hc_mod
      refine ⟨-r ^ 2, ?_⟩
      have hc' : c = 1 + (N : ℤ) * r := by linarith
      rw [Nat.cast_pow, show s = 2 - c from rfl, hc']; ring
    have h0 : ((s * c - 1 : ℤ) : Res O (N ^ 2)) = 0 := intCast_eq_zero hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hs_mod : (s : Res O N) = 1 := by
    have hdvd : (N : ℤ) ∣ s - 1 := by
      obtain ⟨r, hr⟩ := hc_mod
      refine ⟨-r, ?_⟩
      simp only [s]; linarith
    have h0 : ((s - 1 : ℤ) : Res O N) = 0 := intCast_eq_zero hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hv'_eq : v' = (s : O) * v₀ := zsmul_eq_mul _ _
  have hv'_mod : toRes O N v' = toRes O N v := by
    rw [hv'_eq, map_mul, map_intCast, hs_mod, one_mul, hv₀_mod]
  have huv₀ : toRes O (N ^ 2) (u' * v₀) = (c : Res O (N ^ 2)) * toRes O (N ^ 2) e' := by
    have heq : u' * v₀ = e' * (u * f' * f' * v) * e' := by rw [hu'_eq]; simp only [v₀]; noncomm_ring
    rw [show c = trdZ (e' * (u * f' * f' * v) * e') by rw [← heq], heq]
    exact hO.peirce he2 hte' _
  have hu'v' : toRes O (N ^ 2) (u' * v') = toRes O (N ^ 2) e' := by
    have hmul : u' * v' = (s : O) * (u' * v₀) := by
      rw [hv'_eq, ← mul_assoc, intCast_mul_comm_order, mul_assoc]
    rw [hmul, map_mul, map_intCast, huv₀, ← mul_assoc, hsc, one_mul]
  have hv'u' : toRes O (N ^ 2) (v' * u') = 1 - toRes O (N ^ 2) e' := by
    set Z : O := (s : O) * (v * e' * e' * u)
    have hvu : v' * u' = f' * Z * f' := by
      rw [hv'_eq, hu'_eq]
      calc (s : O) * (f' * v * e') * (e' * u * f')
          = ((s : O) * f') * (v * e' * e' * u) * f' := by noncomm_ring
        _ = (f' * (s : O)) * (v * e' * e' * u) * f' := by rw [intCast_mul_comm_order]
        _ = f' * Z * f' := by simp only [Z]; noncomm_ring
    have htr : (trdZ (f' * Z * f') : Res O (N ^ 2)) = 1 := by
      rw [← hvu, hO.trdZ_mul_comm, hO.trdZ_congr hu'v', hte']
    rw [hvu, hO.peirce hf'f' htf', htr, one_mul]
    simp [f']
  refine ⟨he'e', ?_, ?_, ?_, ?_, hu'v', hv'u', he'_mod, hu'_mod, hv'_mod⟩
  · rw [hu'_eq]; simp only [map_mul]; rw [← mul_assoc, ← mul_assoc, he2]
  · rw [hu'_eq]; simp only [map_mul]; rw [mul_assoc, hf'e', mul_zero]
  · rw [hv'_eq]; simp only [v₀, map_mul, map_intCast]
    calc toRes O (N ^ 2) e' * ((s : Res O (N ^ 2)) * (toRes O (N ^ 2) f' * toRes O (N ^ 2) v *
          toRes O (N ^ 2) e'))
        = (s : Res O (N ^ 2)) * ((toRes O (N ^ 2) e' * toRes O (N ^ 2) f') *
            toRes O (N ^ 2) v * toRes O (N ^ 2) e') := by
          rw [← mul_assoc, ← intCast_comm]; noncomm_ring
      _ = 0 := by rw [he'f', zero_mul, zero_mul, mul_zero]
  · rw [hv'_eq]; simp only [v₀, map_mul, map_intCast]
    rw [mul_assoc, mul_assoc, he2]

/-- Newton–Hensel squaring constructor `MatrixUnits O N → MatrixUnits O (N²)`. -/
noncomputable def liftMatrixUnitsSq (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : MatrixUnits O (N ^ 2) where
  e := liftE M
  u := liftU M
  v := liftV M
  ee := (liftMatrixUnitsSq_spec hO hN M).1
  eu := (liftMatrixUnitsSq_spec hO hN M).2.1
  ue := (liftMatrixUnitsSq_spec hO hN M).2.2.1
  ev := (liftMatrixUnitsSq_spec hO hN M).2.2.2.1
  ve := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.1
  uv := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.2.1
  vu := (liftMatrixUnitsSq_spec hO hN M).2.2.2.2.2.2.1

/-- Transport `MatrixUnits O a` along an equality `a = b` keeping `e, u, v` definitionally unchanged. -/
def matrixUnitsCast {a b : ℕ} (h : a = b) (M : MatrixUnits O a) : MatrixUnits O b where
  e := M.e
  u := M.u
  v := M.v
  ee := h ▸ M.ee
  eu := h ▸ M.eu
  ue := h ▸ M.ue
  ev := h ▸ M.ev
  ve := h ▸ M.ve
  uv := h ▸ M.uv
  vu := h ▸ M.vu

/-- Iterative Hensel lift: produces a sequence `M n : MatrixUnits O (ℓ ^ (2 ^ n))` with
`M (n + 1) ≡ M n (mod ℓ ^ (2 ^ n))`. -/
noncomputable def matrixUnitsTower (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) : (n : ℕ) → MatrixUnits O (ℓ ^ (2 ^ n))
  | 0 => matrixUnitsCast (by simp) M₀
  | n + 1 =>
    matrixUnitsCast (by rw [← pow_mul, pow_succ])
      (liftMatrixUnitsSq hO (pow_pos hℓ _) (matrixUnitsTower hO hℓ M₀ n))

/-- Coherence of the Hensel tower: step `n + 1` agrees with step `n` modulo `ℓ ^ (2 ^ n)`. -/
theorem matrixUnitsTower_succ_mod (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) (n : ℕ) :
    toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).e =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).e ∧
      toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).u =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).u ∧
      toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ (n + 1)).v =
        toRes O (ℓ ^ (2 ^ n)) (matrixUnitsTower hO hℓ M₀ n).v :=
  (liftMatrixUnitsSq_spec hO (pow_pos hℓ _) (matrixUnitsTower hO hℓ M₀ n)).2.2.2.2.2.2.2

/-- Project `MatrixUnits O N₂` to `MatrixUnits O N₁` whenever `N₁ ∣ N₂`. -/
def matrixUnitsOfDvd {N₁ N₂ : ℕ} (hdvd : N₁ ∣ N₂) (M : MatrixUnits O N₂) :
    MatrixUnits O N₁ where
  e := M.e
  u := M.u
  v := M.v
  ee := toRes_eq_of_dvd hdvd M.ee
  eu := toRes_eq_of_dvd hdvd M.eu
  ue := toRes_eq_zero_of_dvd hdvd M.ue
  ev := toRes_eq_zero_of_dvd hdvd M.ev
  ve := toRes_eq_of_dvd hdvd M.ve
  uv := toRes_eq_of_dvd hdvd M.uv
  vu := by
    have h := toRes_eq_of_dvd hdvd (x := M.v * M.u) (y := 1 - M.e) (by
      rw [M.vu, map_sub, map_one])
    simpa [map_sub, map_one] using h

/-- **Matrix units modulo any prime power `ℓ^k`** from `MatrixUnits O ℓ`. -/
noncomputable def matrixUnitsPow (hO : IntOrder O) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M₀ : MatrixUnits O ℓ) (k : ℕ) : MatrixUnits O (ℓ ^ k) :=
  matrixUnitsOfDvd (Nat.pow_dvd_pow ℓ (Nat.lt_two_pow_self (n := k)).le)
    (matrixUnitsTower hO hℓ M₀ k)

/-- **Matrix units modulo `ℓ^k` exist for any `QuatGlue` of level `q` and any prime `ℓ ≠ q`.** -/
theorem exists_matrixUnitsPow_of_glue {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hstar : ∀ x ∈ O, star x ∈ O)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) (k : ℕ) :
    Nonempty (MatrixUnits O (ℓ ^ k)) := by
  obtain ⟨M₀⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  exact ⟨matrixUnitsPow (intOrder_of_glue Q hn hQ hstar) hℓ.pos M₀ k⟩

end ResModN

/-! ## Explicit ring homomorphism `O →+* M₂(ZMod N)` from `MatrixUnits O N` -/

section MatRep

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- Helper: `trdZ a ≡ trdZ b (mod N)` as integers when `toRes O N a = toRes O N b`. -/
theorem zmod_trdZ_eq_of_toRes_eq (hO : IntOrder O) {N : ℕ} {a b : O}
    (h : toRes O N a = toRes O N b) : (trdZ a : ZMod N) = (trdZ b : ZMod N) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hO.dvd_trdZ_sub h

/-- Peirce expansion of any `x : O` in the matrix-unit basis `(e, u, v, 1 − e)` modulo `N`. -/
theorem toRes_eq_matrixUnits_combo (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    let e := M.e; let u := M.u; let v := M.v; let f := (1 : O) - e
    toRes O N x =
      (trdZ (e * x) : Res O N) * toRes O N e +
      (trdZ (v * x) : Res O N) * toRes O N u +
      (trdZ (u * x) : Res O N) * toRes O N v +
      (trdZ (f * x) : Res O N) * toRes O N f := by
  intro e u v f
  set π := toRes O N
  obtain ⟨_, htrd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  have hte : (trdZ e : Res O N) = 1 := by
    have h0 : ((trdZ e - 1 : ℤ) : Res O N) = 0 := intCast_eq_zero htrd
    push_cast at h0; exact sub_eq_zero.mp h0
  have hee : π e * π e = π e := by rw [← map_mul, M.ee]
  have hff : π f * π f = π f := by
    simp only [f, map_sub, map_one]
    calc (1 - π e) * (1 - π e) = 1 - π e - π e + π e * π e := by noncomm_ring
      _ = 1 - π e := by rw [hee]; abel
  have htf : (trdZ f : Res O N) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [hte]; norm_num
  have heu : π e * π u = π u := by rw [← map_mul, M.eu]
  have hve : π v * π e = π v := by rw [← map_mul, M.ve]
  have hvu : π v * π u = π f := by
    calc π v * π u = toRes O N (M.v * M.u) := (map_mul _ _ _).symm
      _ = 1 - π e := M.vu
      _ = π f := by simp only [f, π, map_sub, map_one]
  have hsplit : x = e * x * e + e * x * f + f * x * e + f * x * f := by
    simp only [f]; noncomm_ring
  have h11 : π (e * x * e) = (trdZ (e * x) : Res O N) * π e := by
    rw [hO.peirce hee hte x]
    congr 1
    rw [hO.trdZ_mul_comm (e * x) e, ← mul_assoc]
    exact hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
  have h12 : π (e * x * f) = (trdZ (v * x) : Res O N) * π u := by
    have h1 : π (e * x * f) = π (e * (x * v) * e) * π u := by
      simp only [map_mul, ← hvu]
      calc π e * π x * (π v * π u) = π e * π x * (π v * π e) * π u := by rw [hve]; noncomm_ring
        _ = π e * (π x * π v) * π e * π u := by noncomm_ring
    rw [h1, hO.peirce hee hte (x * v), mul_assoc, heu]
    congr 1
    have htr1 : trdZ (e * (x * v) * e) = trdZ ((e * e) * (x * v)) := by
      rw [hO.trdZ_mul_comm (e * (x * v)) e, ← mul_assoc]
    have htr2 : trdZ (e * (x * v)) = trdZ ((v * e) * x) := by
      rw [← mul_assoc, hO.trdZ_mul_comm (e * x) v, mul_assoc]
    rw [htr1]
    calc (trdZ ((e * e) * (x * v)) : Res O N)
        = (trdZ (e * (x * v)) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
      _ = (trdZ ((v * e) * x) : Res O N) := by rw [htr2]
      _ = (trdZ (v * x) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ve, ← map_mul])
  have h21 : π (f * x * e) = (trdZ (u * x) : Res O N) * π v := by
    have h1 : π (f * x * e) = π v * π (e * (u * x) * e) := by
      simp only [map_mul, ← hvu]
      calc π v * π u * π x * π e = π v * (π e * π u) * π x * π e := by rw [heu]
        _ = π v * (π e * (π u * π x) * π e) := by noncomm_ring
    rw [h1, hO.peirce hee hte (u * x)]
    change π v * ((trdZ (e * (u * x) * e) : Res O N) * π e) = (trdZ (u * x) : Res O N) * π v
    rw [← mul_assoc, ← intCast_comm, mul_assoc, hve]
    congr 1
    have htr1 : trdZ (e * (u * x) * e) = trdZ ((e * e) * (u * x)) := by
      rw [hO.trdZ_mul_comm (e * (u * x)) e, ← mul_assoc]
    rw [htr1]
    calc (trdZ ((e * e) * (u * x)) : Res O N)
        = (trdZ (e * (u * x)) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.ee, ← map_mul])
      _ = (trdZ ((e * u) * x) : Res O N) := by rw [mul_assoc]
      _ = (trdZ (u * x) : Res O N) := hO.trdZ_congr (by rw [map_mul, M.eu, ← map_mul])
  have h22 : π (f * x * f) = (trdZ (f * x) : Res O N) * π f := by
    rw [hO.peirce hff htf x]
    congr 1
    rw [hO.trdZ_mul_comm (f * x) f, ← mul_assoc]
    exact hO.trdZ_congr (by rw [map_mul, map_mul, hff, ← map_mul])
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_add, h11, h12, h21, h22]

/-- **The explicit matrix representation `O →+* M₂(ZMod N)`** attached to `MatrixUnits O N`. -/
noncomputable def matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : O →+* Matrix (Fin 2) (Fin 2) (ZMod N) where
  toFun x := !![(trdZ (M.e * x) : ZMod N), (trdZ (M.v * x) : ZMod N);
                (trdZ (M.u * x) : ZMod N), (trdZ (((1 : O) - M.e) * x) : ZMod N)]
  map_one' := by
    obtain ⟨_, hte⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
    obtain ⟨htu, htv, _, _⟩ := matrixUnits_dvd_uv hO hN M
    have he1 : (trdZ M.e : ZMod N) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hte
    have hu0 : (trdZ M.u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu
    have hv0 : (trdZ M.v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv
    have hf1 : (trdZ ((1 : O) - M.e) : ZMod N) = 1 := by
      rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he1, hu0, hv0, hf1]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trdZ_zero_order hO]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add, trdZ_add_order hO]
  map_mul' x y := by
    set e := M.e; set u := M.u; set v := M.v; set f := (1 : O) - e
    set π := toRes O N
    obtain ⟨_, hte_dvd⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
    obtain ⟨htu_dvd, htv_dvd, _, _⟩ := matrixUnits_dvd_uv hO hN M
    have he1 : (trdZ e : ZMod N) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hte_dvd
    have hu0 : (trdZ u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu_dvd
    have hv0 : (trdZ v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv_dvd
    have hf1 : (trdZ f : ZMod N) = 1 := by
      rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
    have hee : π e * π e = π e := by rw [← map_mul, M.ee]
    have heu : π e * π u = π u := by rw [← map_mul, M.eu]
    have hue : π u * π e = 0 := by rw [← map_mul, M.ue]
    have hev : π e * π v = 0 := by rw [← map_mul, M.ev]
    have hve : π v * π e = π v := by rw [← map_mul, M.ve]
    have huv : π u * π v = π e := by rw [← map_mul, M.uv]
    have hvu : π v * π u = π f := by
      calc π v * π u = toRes O N (M.v * M.u) := (map_mul _ _ _).symm
        _ = 1 - π e := M.vu
        _ = π f := by simp only [f, π, map_sub, map_one]
    have hef : π e * π f = 0 := by simp only [f, map_sub, map_one, mul_sub, mul_one, hee, sub_self]
    have hfe : π f * π e = 0 := by simp only [f, map_sub, map_one, sub_mul, one_mul, hee, sub_self]
    have hff : π f * π f = π f := by
      simp only [f, map_sub, map_one]
      calc (1 - π e) * (1 - π e) = 1 - π e - π e + π e * π e := by noncomm_ring
        _ = 1 - π e := by rw [hee]; abel
    have hfu : π f * π u = 0 := by simp only [f, map_sub, map_one, sub_mul, one_mul, heu, sub_self]
    have huf : π u * π f = π u := by simp only [f, map_sub, map_one, mul_sub, mul_one, hue, sub_zero]
    have hfv : π f * π v = π v := by simp only [f, map_sub, map_one, sub_mul, one_mul, hev, sub_zero]
    have hvf : π v * π f = 0 := by simp only [f, map_sub, map_one, mul_sub, mul_one, hve, sub_self]
    have huu : π u * π u = 0 := by
      calc π u * π u = π u * (π e * π u) := by rw [heu]
        _ = (π u * π e) * π u := by noncomm_ring
        _ = 0 := by rw [hue, zero_mul]
    have hvv : π v * π v = 0 := by
      calc π v * π v = (π v * π e) * π v := by rw [hve]
        _ = π v * (π e * π v) := by noncomm_ring
        _ = 0 := by rw [hev, mul_zero]
    set a₁ := trdZ (e * x); set b₁ := trdZ (v * x); set c₁' := trdZ (u * x); set d₁ := trdZ (f * x)
    set a₂ := trdZ (e * y); set b₂ := trdZ (v * y); set c₂' := trdZ (u * y); set d₂ := trdZ (f * y)
    have hx : π x = (a₁ : Res O N) * π e + (b₁ : Res O N) * π u +
        (c₁' : Res O N) * π v + (d₁ : Res O N) * π f :=
      toRes_eq_matrixUnits_combo hO hN M x
    have hy : π y = (a₂ : Res O N) * π e + (b₂ : Res O N) * π u +
        (c₂' : Res O N) * π v + (d₂ : Res O N) * π f :=
      toRes_eq_matrixUnits_combo hO hN M y
    have term : ∀ (r₁ r₂ : ℤ) (g₁ g₂ : Res O N),
        ((r₁ : Res O N) * g₁) * ((r₂ : Res O N) * g₂) =
          ((r₁ * r₂ : ℤ) : Res O N) * (g₁ * g₂) := fun r₁ r₂ g₁ g₂ ↦ by
      rw [mul_assoc, ← mul_assoc g₁, ← intCast_comm, mul_assoc, ← mul_assoc (r₁ : Res O N),
        Int.cast_mul]
    have hxy : π (x * y) =
        ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π e +
        ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π u +
        ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π v +
        ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π f := by
      rw [map_mul, hx, hy]
      simp only [add_mul, mul_add, term, hee, heu, hev, hef, hue, huu, huv, huf,
        hve, hvu, hvv, hvf, hfe, hfu, hfv, hff, mul_zero, add_zero, zero_add, Int.cast_add]
      abel_nf
    have htr_combo : ∀ (w : O) (A B C D : ℤ),
        π w = (A : Res O N) * π e + (B : Res O N) * π u + (C : Res O N) * π v + (D : Res O N) * π f →
        (trdZ w : ZMod N) = (A : ZMod N) + (D : ZMod N) := fun w A B C D hw ↦ by
      have h1 : π w = π ((A : O) * e + (B : O) * u + (C : O) * v + (D : O) * f) := by
        simp only [map_add, map_mul, map_intCast, hw]
      rw [zmod_trdZ_eq_of_toRes_eq hO h1, trdZ_add_order hO, trdZ_add_order hO, trdZ_add_order hO,
        hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul, hO.trdZ_intCast_mul]
      push_cast
      rw [he1, hu0, hv0, hf1]
      ring
    have lmul : ∀ (g h : Res O N) (r : ℤ), g * ((r : Res O N) * h) = (r : Res O N) * (g * h) :=
      fun g h r ↦ by rw [← mul_assoc, ← intCast_comm, mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · have hw : π (e * (x * y)) =
          ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π e +
          ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π u +
          ((0 : ℤ) : Res O N) * π v + ((0 : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hee, heu, hev, hef, mul_zero, Int.cast_zero, zero_mul, add_zero]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (v * (x * y)) =
          ((0 : ℤ) : Res O N) * π e + ((0 : ℤ) : Res O N) * π u +
          ((a₁ * a₂ + b₁ * c₂' : ℤ) : Res O N) * π v +
          ((a₁ * b₂ + b₁ * d₂ : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hve, hvu, hvv, hvf, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (u * (x * y)) =
          ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π e +
          ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π u +
          ((0 : ℤ) : Res O N) * π v + ((0 : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hue, huu, huv, huf, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw
    · have hw : π (f * (x * y)) =
          ((0 : ℤ) : Res O N) * π e + ((0 : ℤ) : Res O N) * π u +
          ((c₁' * a₂ + d₁ * c₂' : ℤ) : Res O N) * π v +
          ((c₁' * b₂ + d₁ * d₂ : ℤ) : Res O N) * π f := by
        rw [map_mul, hxy]
        simp only [mul_add, lmul, hfe, hfu, hfv, hff, mul_zero, Int.cast_zero, zero_mul,
          add_zero, zero_add]
      simpa using htr_combo _ _ _ _ _ hw

/-- **Kernel of `matRepOfMatrixUnits` is `N • O`**: `matRep x = 0 ↔ toRes O N x = 0`. -/
theorem matRepOfMatrixUnits_eq_zero_iff (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    matRepOfMatrixUnits hO hN M x = 0 ↔ toRes O N x = 0 := by
  constructor
  · intro h
    have h00 : (N : ℤ) ∣ trdZ (M.e * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 0) 0)
    have h01 : (N : ℤ) ∣ trdZ (M.v * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 0) 1)
    have h10 : (N : ℤ) ∣ trdZ (M.u * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 1) 0)
    have h11 : (N : ℤ) ∣ trdZ (((1 : O) - M.e) * x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa [matRepOfMatrixUnits] using congrFun (congrFun h 1) 1)
    rw [toRes_eq_matrixUnits_combo hO hN M x,
      intCast_eq_zero h00, intCast_eq_zero h01, intCast_eq_zero h10, intCast_eq_zero h11]
    simp
  · intro hx
    have htr : ∀ g : O, (trdZ (g * x) : ZMod N) = 0 := fun g ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (hO.dvd_trdZ_of_toRes_eq_zero (by rw [map_mul, hx, mul_zero]))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, htr]

/-- **Surjectivity of `matRepOfMatrixUnits` onto `M₂(ZMod N)`.** -/
theorem matRepOfMatrixUnits_surjective (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) : Function.Surjective (matRepOfMatrixUnits hO hN M) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨_, hte⟩ := matrixUnits_dvd_nrdZ_and_trdZ hO hN M
  obtain ⟨htu, htv, _, _⟩ := matrixUnits_dvd_uv hO hN M
  have he1 : (trdZ M.e : ZMod N) = 1 := by
    rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hte
  have hu0 : (trdZ M.u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htu
  have hv0 : (trdZ M.v : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr htv
  have hf1 : (trdZ ((1 : O) - M.e) : ZMod N) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]; push_cast; rw [he1]; ring
  have hme : matRepOfMatrixUnits hO hN M M.e = !![1, 0; 0, 0] := by
    have h00 : (trdZ (M.e * M.e) : ZMod N) = 1 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.ee, he1]
    have h01 : (trdZ (M.v * M.e) : ZMod N) = 0 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.ve, hv0]
    have h10 : (trdZ (M.u * M.e) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.u * M.e) = toRes O N 0 by
        rw [M.ue, map_zero]), trdZ_zero_order hO, Int.cast_zero]
    have h11 : (trdZ (((1 : O) - M.e) * M.e) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.e) = toRes O N 0 by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, ← map_mul, M.ee, sub_self, map_zero]),
        trdZ_zero_order hO, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmu : matRepOfMatrixUnits hO hN M M.u = !![0, 1; 0, 0] := by
    have heu : toRes O N M.e * toRes O N M.u = toRes O N M.u := by rw [← map_mul, M.eu]
    have hue : toRes O N M.u * toRes O N M.e = 0 := by rw [← map_mul, M.ue]
    have h00 : (trdZ (M.e * M.u) : ZMod N) = 0 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.eu, hu0]
    have h01 : (trdZ (M.v * M.u) : ZMod N) = 1 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.v * M.u) = toRes O N (1 - M.e) by
        rw [M.vu, map_sub, map_one]), hf1]
    have h10 : (trdZ (M.u * M.u) : ZMod N) = 0 := by
      have huu : toRes O N (M.u * M.u) = toRes O N 0 := by
        rw [map_zero, map_mul]
        calc toRes O N M.u * toRes O N M.u
            = toRes O N M.u * (toRes O N M.e * toRes O N M.u) := by rw [heu]
          _ = (toRes O N M.u * toRes O N M.e) * toRes O N M.u := by noncomm_ring
          _ = 0 := by rw [hue, zero_mul]
      rw [zmod_trdZ_eq_of_toRes_eq hO huu, trdZ_zero_order hO, Int.cast_zero]
    have h11 : (trdZ (((1 : O) - M.e) * M.u) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.u) = toRes O N 0 by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, heu, sub_self, map_zero]),
        trdZ_zero_order hO, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmv : matRepOfMatrixUnits hO hN M M.v = !![0, 0; 1, 0] := by
    have hev : toRes O N M.e * toRes O N M.v = 0 := by rw [← map_mul, M.ev]
    have hve : toRes O N M.v * toRes O N M.e = toRes O N M.v := by rw [← map_mul, M.ve]
    have h00 : (trdZ (M.e * M.v) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (M.e * M.v) = toRes O N 0 by
        rw [M.ev, map_zero]), trdZ_zero_order hO, Int.cast_zero]
    have h01 : (trdZ (M.v * M.v) : ZMod N) = 0 := by
      have hvv : toRes O N (M.v * M.v) = toRes O N 0 := by
        rw [map_zero, map_mul]
        calc toRes O N M.v * toRes O N M.v
            = (toRes O N M.v * toRes O N M.e) * toRes O N M.v := by rw [hve]
          _ = toRes O N M.v * (toRes O N M.e * toRes O N M.v) := by noncomm_ring
          _ = 0 := by rw [hev, mul_zero]
      rw [zmod_trdZ_eq_of_toRes_eq hO hvv, trdZ_zero_order hO, Int.cast_zero]
    have h10 : (trdZ (M.u * M.v) : ZMod N) = 1 := by rw [zmod_trdZ_eq_of_toRes_eq hO M.uv, he1]
    have h11 : (trdZ (((1 : O) - M.e) * M.v) : ZMod N) = 0 := by
      rw [zmod_trdZ_eq_of_toRes_eq hO (show toRes O N (((1 : O) - M.e) * M.v) = toRes O N M.v by
        rw [map_mul, map_sub, map_one, sub_mul, one_mul, hev, sub_zero]), hv0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matRepOfMatrixUnits, h00, h01, h10, h11]
  have hmf : matRepOfMatrixUnits hO hN M ((1 : O) - M.e) = !![0, 0; 0, 1] := by
    rw [map_sub, map_one, hme]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  intro A
  refine ⟨((A 0 0).val : O) * M.e + ((A 0 1).val : O) * M.u +
      ((A 1 0).val : O) * M.v + ((A 1 1).val : O) * ((1 : O) - M.e), ?_⟩
  simp only [map_add, map_mul, map_natCast, hme, hmu, hmv, hmf]
  have hnc : ∀ (a : ZMod N) (i j : Fin 2),
      ((a.val : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) = if i = j then a else 0 := fun a i j ↦ by
    rw [← nsmul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hnc,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> simp

/-- **Trace compatibility**: `Matrix.trace (matRep x) = (trdZ x : ZMod N)`. -/
theorem trace_matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    (matRepOfMatrixUnits hO hN M x).trace = (trdZ x : ZMod N) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matRepOfMatrixUnits,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Int.cast_add, ← trdZ_add_order hO, ← add_mul, add_sub_cancel, one_mul]

/-- **Conjugation / adjugate compatibility**: `matRep (hO.sr x) = (matRep x).adjugate`. -/
theorem matRepOfMatrixUnits_sr (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    matRepOfMatrixUnits hO hN M (hO.sr x) = (matRepOfMatrixUnits hO hN M x).adjugate := by
  have h1 : hO.sr x = (trdZ x : O) - x := by
    have := hO.add_sr x; rw [← this]; abel
  have htr : (trdZ x : ZMod N) =
      matRepOfMatrixUnits hO hN M x 0 0 + matRepOfMatrixUnits hO hN M x 1 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
      (trace_matRepOfMatrixUnits hO hN M x).symm
  have hic : ∀ (k : ℤ) (i j : Fin 2),
      ((k : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) = if i = j then (k : ZMod N) else 0 := fun k i j ↦ by
    rw [← zsmul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, map_sub, map_intCast]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, hic, htr, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- **Determinant compatibility**: `Matrix.det (matRep x) = (nrdZ x : ZMod N)`. -/
theorem det_matRepOfMatrixUnits (hO : IntOrder O) {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits O N) (x : O) :
    (matRepOfMatrixUnits hO hN M x).det = (nrdZ x : ZMod N) := by
  have hmul : matRepOfMatrixUnits hO hN M (x * hO.sr x) =
      matRepOfMatrixUnits hO hN M (nrdZ x : O) := by rw [hO.mul_sr]
  rw [map_mul, matRepOfMatrixUnits_sr hO hN M x, Matrix.mul_adjugate, map_intCast] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  have hic : ((nrdZ x : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0) = (nrdZ x : ZMod N) := by
    rw [← zsmul_one, Matrix.smul_apply, Matrix.one_apply]; simp
  simpa [hic] using h00

end MatRep

/-! ## Uniform `ℓ`-adic isotropy of the pure-imaginary ternary form at every prime `ℓ ≠ q` -/

section PadicIsotropy

variable {q : ℕ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **At every prime `ℓ ≠ q` (including `ℓ = 2`), the pure-imaginary ternary form
`−c₁ x² − c₃ y² + c₁ c₃ z²` is isotropic over `ℚ_[ℓ]`** for any maximal order `O` given by a
`QuatGlue q c₁ c₃`. -/
theorem exists_pure_im_padic_isotropic_of_glue (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hstar : ∀ x ∈ O, star x ∈ O)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓq : ℓ ≠ q) :
    ∃ x y z : ℚ_[ℓ], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      -(c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 + (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z ^ 2 = 0 := by
  have hℓ : ℓ.Prime := Fact.out
  set hO : IntOrder O := intOrder_of_glue Q hn hQ hstar
  obtain ⟨M₀⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  let M : (n : ℕ) → MatrixUnits O (ℓ ^ (2 ^ n)) := matrixUnitsTower hO hℓ.pos M₀
  let u : ℕ → O := fun n ↦ (M n).u
  choose w hw using fun n ↦ exists_coord Q hQ (u n)
  -- Step 1: `ℓ ^ (2 ^ n) ∣ w (n + 1) i − w n i` for every `n` and `i : Fin 4`.
  have hw_step : ∀ n i, ((ℓ ^ (2 ^ n) : ℕ) : ℤ) ∣ w (n + 1) i - w n i := by
    intro n i
    have hmod := (matrixUnitsTower_succ_mod hO hℓ.pos M₀ n).2.1
    have hdiff : toRes O (ℓ ^ (2 ^ n)) (u (n + 1) - u n) = 0 := by
      rw [map_sub, hmod, sub_self]
    have hcoord : ofCoord Q.b (w (n + 1) - w n) = ((u (n + 1) - u n : O) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hsub : ofCoord Q.b (w (n + 1) - w n) = ofCoord Q.b (w (n + 1)) - ofCoord Q.b (w n) := by
        simp only [ofCoord, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
      rw [hsub, hw (n + 1), hw n, AddSubgroupClass.coe_sub]
    have hdvd := (toRes_eq_zero_iff_coord Q hQ hcoord).mp hdiff i
    simpa using hdvd
  -- Step 2: `(w n i : ℤ_[ℓ])` is Cauchy in `ℤ_[ℓ]` with geometric rate `(ℓ : ℝ)⁻¹ ^ n`.
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := Nat.one_lt_cast.mpr hℓ.one_lt
  have hρ_lt : ((ℓ : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hℓ_gt
  have hρ_nn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
  have hdist : ∀ i n, dist ((w n i : ℤ_[ℓ])) ((w (n + 1) i : ℤ_[ℓ])) ≤ ((ℓ : ℝ)⁻¹) ^ n := by
    intro i n
    rw [dist_comm, dist_eq_norm, ← Int.cast_sub]
    obtain ⟨k, hk⟩ := hw_step n i
    rw [hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow,
      PadicInt.norm_p]
    have h1 : (ℓ : ℝ)⁻¹ ^ (2 ^ n) * ‖(k : ℤ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ ^ (2 ^ n) :=
      mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have h2 : (ℓ : ℝ)⁻¹ ^ (2 ^ n) ≤ (ℓ : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le
    exact h1.trans h2
  have hcauchy : ∀ i, CauchySeq (fun n ↦ (w n i : ℤ_[ℓ])) := fun i ↦
    cauchySeq_of_le_geometric ((ℓ : ℝ)⁻¹) 1 hρ_lt (fun n ↦ by simpa using hdist i n)
  choose z hz using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  -- Step 3: `z i₀ ≠ 0` for some `i₀`, because `u 0 ∉ ℓ O` and `w n ≡ w 0 (mod ℓ)`.
  have hu0_ne : toRes O ℓ (u 0) ≠ 0 := by
    intro h0
    let M0' : MatrixUnits O ℓ := matrixUnitsOfDvd (by simp : ℓ ∣ ℓ ^ (2 ^ 0)) (M 0)
    have h1 : (1 : Res O ℓ) = 0 := by
      have huv : toRes O ℓ (M0'.u * M0'.v) = toRes O ℓ M0'.e := M0'.uv
      have hvu : toRes O ℓ (M0'.v * M0'.u) = 1 - toRes O ℓ M0'.e := M0'.vu
      have h0' : toRes O ℓ M0'.u = 0 := h0
      rw [map_mul, h0', zero_mul] at huv
      rw [map_mul, h0', mul_zero] at hvu
      rw [← huv] at hvu
      exact (sub_zero _).symm.trans hvu.symm
    have hdvd : (ℓ : ℤ) ∣ 1 := (intCast_res_eq_zero_iff hO hℓ.pos 1).mp (by simpa using h1)
    exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hex_i₀ : ∃ i₀ : Fin 4, ¬ (ℓ : ℤ) ∣ w 0 i₀ := by
    by_contra hall
    push Not at hall
    exact hu0_ne ((toRes_eq_zero_iff_coord Q hQ (hw 0)).mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hw_mod_l : ∀ n, (ℓ : ℤ) ∣ w n i₀ - w 0 i₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (ℓ : ℤ) ∣ w (n + 1) i₀ - w n i₀ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ (by positivity))) (hw_step n i₀)
      have := dvd_add h1 ih
      rwa [sub_add_sub_cancel] at this
  have hnorm_wn : ∀ n, ‖(w n i₀ : ℤ_[ℓ])‖ = 1 := fun n ↦ by
    rw [PadicInt.norm_intCast_eq_one_iff]
    have hndvd : ¬ (ℓ : ℤ) ∣ w n i₀ := fun h ↦ by
      have := dvd_sub h (hw_mod_l n)
      rw [sub_sub_cancel] at this
      exact hi₀ this
    exact ((Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr hndvd).symm
  have hz_i₀_ne : (z i₀ : ℚ_[ℓ]) ≠ 0 := by
    have hnt : Tendsto (fun n ↦ ‖(w n i₀ : ℤ_[ℓ])‖) atTop (nhds ‖z i₀‖) :=
      (continuous_norm.tendsto (z i₀)).comp (hz i₀)
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds ‖z i₀‖) := by
      simpa [hnorm_wn] using hnt
    have hnorm1 : ‖z i₀‖ = 1 := tendsto_nhds_unique hconst tendsto_const_nhds
    intro h0
    have hz0 : z i₀ = 0 := PadicInt.coe_eq_zero.mp h0
    rw [hz0, norm_zero] at hnorm1
    norm_num at hnorm1
  -- Step 4: Lift limits to `ℚ_[ℓ]` and define `(t, x, y, z') = ∑ (z i : ℚ_[ℓ]) • Q.b i`.
  have hcont_coe : Continuous ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) := continuous_subtypeVal
  have hzQ : ∀ i, Tendsto (fun n ↦ ((w n i : ℤ) : ℚ_[ℓ])) atTop (nhds (z i : ℚ_[ℓ])) := fun i ↦ by
    have h1 := (hcont_coe.tendsto (z i)).comp (hz i)
    have hfun : (((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ∘ fun n ↦ (w n i : ℤ_[ℓ])) =
        fun n ↦ ((w n i : ℤ) : ℚ_[ℓ]) := funext fun _ ↦ rfl
    rwa [hfun] at h1
  let t : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).re : ℚ_[ℓ])
  let x : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imI : ℚ_[ℓ])
  let y : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imJ : ℚ_[ℓ])
  let z' : ℚ_[ℓ] := ∑ i : Fin 4, (z i : ℚ_[ℓ]) * ((Q.b i).imK : ℚ_[ℓ])
  have htr_tendsto : Tendsto (fun n ↦ ((trdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt)
    obtain ⟨k, hk⟩ := (matrixUnits_dvd_uv hO (pow_pos hℓ.pos _) (M n)).1
    have hcast : ((trdZ (u n) : ℤ) : ℚ_[ℓ]) = (((trdZ (u n) : ℤ) : ℤ_[ℓ]) : ℚ_[ℓ]) := by simp
    rw [hcast, PadicInt.norm_coe, hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast,
      norm_mul, norm_pow, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans
      (pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le)
  have hnr_tendsto : Tendsto (fun n ↦ ((nrdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt)
    obtain ⟨k, hk⟩ := (matrixUnits_dvd_uv hO (pow_pos hℓ.pos _) (M n)).2.2.1
    have hcast : ((nrdZ (u n) : ℤ) : ℚ_[ℓ]) = (((nrdZ (u n) : ℤ) : ℤ_[ℓ]) : ℚ_[ℓ]) := by simp
    rw [hcast, PadicInt.norm_coe, hk, Int.cast_mul, Nat.cast_pow, Int.cast_pow, Int.cast_natCast,
      norm_mul, norm_pow, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans
      (pow_le_pow_of_le_one hρ_nn hρ_lt.le (Nat.lt_two_pow_self (n := n)).le)
  have hsum4 : ∀ (f : Fin 4 → ℚ_[ℓ]),
      Tendsto (fun n ↦ ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * f i) atTop
        (nhds (∑ i : Fin 4, (z i : ℚ_[ℓ]) * f i)) := fun f ↦ by
    simp only [Fin.sum_univ_four]
    exact ((((hzQ 0).mul_const _).add ((hzQ 1).mul_const _)).add
      ((hzQ 2).mul_const _)).add ((hzQ 3).mul_const _)
  have hre_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).re : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himI_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imI : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himJ_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imJ : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have himK_n : ∀ n, (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ]) =
      ∑ i : Fin 4, ((w n i : ℤ) : ℚ_[ℓ]) * ((Q.b i).imK : ℚ_[ℓ]) := fun n ↦ by
    rw [← hw n]; simp [ofCoord, Fin.sum_univ_four]
  have ht_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ])) atTop (nhds t) := by
    simp_rw [hre_n]; exact hsum4 _
  have hx_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ])) atTop (nhds x) := by
    simp_rw [himI_n]; exact hsum4 _
  have hy_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ])) atTop (nhds y) := by
    simp_rw [himJ_n]; exact hsum4 _
  have hz'_lim : Tendsto (fun n ↦ (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ])) atTop (nhds z') := by
    simp_rw [himK_n]; exact hsum4 _
  -- Step 5: `t = 0` from `2 * (u n).re = trdZ (u n) → 0`.
  have ht0 : t = 0 := by
    have h2t : Tendsto (fun n ↦ ((trdZ (u n) : ℤ) : ℚ_[ℓ])) atTop (nhds ((2 : ℚ_[ℓ]) * t)) := by
      have hcast : ∀ n, ((trdZ (u n) : ℤ) : ℚ_[ℓ]) =
          (2 : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) := fun n ↦ by
        have hq : ((trdZ (u n) : ℤ) : ℚ) = 2 * (u n : ℍ[ℚ, c₁, 0, c₃]).re := hO.trdZ_cast (u n)
        have := congrArg (Rat.cast (K := ℚ_[ℓ])) hq
        simpa using this
      simp_rw [hcast]
      exact ht_lim.const_mul 2
    have heq : (2 : ℚ_[ℓ]) * t = 0 := tendsto_nhds_unique h2t htr_tendsto
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  -- Step 6: `−c₁ x² − c₃ y² + c₁ c₃ z'² = 0` from `nrdZ (u n) → 0`.
  have hiso : -(c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 +
      (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z' ^ 2 = 0 := by
    have hqnrd_lim : Tendsto (fun n ↦ ((nrdZ (u n) : ℤ) : ℚ_[ℓ])) atTop
        (nhds (t ^ 2 - (c₁ : ℚ_[ℓ]) * x ^ 2 - (c₃ : ℚ_[ℓ]) * y ^ 2 +
          (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * z' ^ 2)) := by
      have hcast : ∀ n, ((nrdZ (u n) : ℤ) : ℚ_[ℓ]) =
          (((u n : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) : ℚ_[ℓ]) ^ 2 -
          (c₁ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imI : ℚ) : ℚ_[ℓ]) ^ 2 -
          (c₃ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imJ : ℚ) : ℚ_[ℓ]) ^ 2 +
          (c₁ : ℚ_[ℓ]) * (c₃ : ℚ_[ℓ]) * (((u n : ℍ[ℚ, c₁, 0, c₃]).imK : ℚ) : ℚ_[ℓ]) ^ 2 := fun n ↦ by
        have hq : ((nrdZ (u n) : ℤ) : ℚ) = qnrd (u n : ℍ[ℚ, c₁, 0, c₃]) := hO.nrdZ_cast (u n)
        have := congrArg (Rat.cast (K := ℚ_[ℓ])) hq
        simpa [qnrd] using this
      simp_rw [hcast]
      exact (((ht_lim.pow 2).sub ((hx_lim.pow 2).const_mul _)).sub
        ((hy_lim.pow 2).const_mul _)).add ((hz'_lim.pow 2).const_mul _)
    have heq := tendsto_nhds_unique hqnrd_lim hnr_tendsto
    rw [ht0, zero_pow two_ne_zero, zero_sub] at heq
    simpa [neg_mul] using heq
  -- Step 7: `(x, y, z') ≠ (0, 0, 0)` since `det (coordMat Q.b) ≠ 0` and `z i₀ ≠ 0`.
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z' ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hx0, hy0, hz'0⟩
    have hdet_q : (coordMat Q.b).det ≠ 0 := by
      intro hd0
      have hkq := Q.kappaQ_sq
      rw [QuatGlue.kappaQ, hd0, mul_zero, zero_div, zero_pow two_ne_zero] at hkq
      have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q.hq.ne_zero
      have : (0 : ℚ) < 16 * (q : ℚ) ^ 2 := by positivity
      linarith
    set Mq : Matrix (Fin 4) (Fin 4) ℚ_[ℓ] := (coordMat Q.b).map (Rat.cast : ℚ → ℚ_[ℓ])
    have hdet_p : Mq.det ≠ 0 := by
      have h := (Rat.castHom ℚ_[ℓ]).map_det (coordMat Q.b)
      rw [RingHom.mapMatrix_apply] at h
      have : Mq.det = ((coordMat Q.b).det : ℚ_[ℓ]) := by simpa [Mq] using h.symm
      rw [this]
      exact Rat.cast_ne_zero.mpr hdet_q
    have hmul : Mqᵀ *ᵥ (fun i ↦ (z i : ℚ_[ℓ])) = 0 := by
      ext j
      fin_cases j
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, t] using ht0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, x] using hx0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, y] using hy0
      · simpa [Mq, coordMat, Matrix.mulVec, dotProduct, mul_comm, z'] using hz'0
    have hdet_T : (Mqᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    have hinv := congrArg ((Mqᵀ)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_T),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hz_i₀_ne (congrFun hinv i₀)
  exact ⟨x, y, z', hne, hiso⟩

end PadicIsotropy

end TauTrack.Corners.Embeddings
