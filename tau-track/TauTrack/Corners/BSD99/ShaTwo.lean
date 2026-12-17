import TauTrack.S52.Selmer11
import TauTrack.S56.ShaTransfer
import TauTrack.Corners.Twists.Descent99

/-!
# `Ш(E₉₉)[2] = 0` for the twist `E₉₉ = 11a3 ⊗ χ₋₃`

`Descent99` shows that every class of the 2-descent of `E₉₉` that is unramified and of square norm is
`1` or `[η]`, with `η = 1 − θ` and `θ³ − 2θ² + 2 = 0`, and that `[η]` is not the class of a rational
point. The Selmer group asks for more: `[η]` must fail the local condition at some completion. It
fails at 2, as for 11a3 itself (`S52.Selmer11`).

* `no_point_six_of_valuationSubring`: over a field with a valuation ring `O` and a ring homomorphism
  `ρ : O → ℤ/4`, the system `i = 0`, `ii = −6D²` with `D ≠ 0` has no solution; modulo 4 it is the
  system `ii = 2D²` of 11a3 (`S52.even_of_point_mod_four`).
* `unitEta_notMem_localCondition`: over such a field `L ⊇ ℚ`, `[η]` is not the class of a point of
  `E₉₉(L)`: neither `x − T = η·s²` nor `1 = η·s²` has a solution, and `f` has no root in `L`.
* `selmerGroup₂_model99_eq_bot`: **`Sel₂(E₉₉/ℚ) = 1`**, with `L = ℚ₂` and
  `ρ : ℤ₂ → ℤ/4` (`S52.placeTwo`, `S52.reductionModFour`).
* `sha_torsionBy_two_E99`: **`Ш(E₉₉/ℚ)[2] = 0`** for TauCeti's `Ш`, on the integral model
  `y² − 3y = x³ + 3x² − 9` itself, through `S56.ShaTransfer` and `y ↦ y + 3/2`.

Classical source: J. W. S. Cassels, *Lectures on Elliptic Curves*, LMSST 24, §15 (the 2-descent by
the cubic algebra); J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §3.6.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open scoped NumberField

namespace TauTrack.Corners.BSD99

open TauTrack.S52 (exists_scaling even_of_point_mod_four no_one_of_valuationSubring
  cubic44_ne_zero_of_valuationSubring placeTwo reductionModFour)
open TauTrack.Corners.Twists.Twist99 TauTrack.Corners.Twists.Descent99

/-! ### The parity obstruction with `ii = −6D²` over a valuation ring -/

section ValuationSubring

variable {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- **No point with class `η` over a field whose valuation ring reduces modulo 4**, for the twist:
the system `i = 0`, `ii = −6D²` with `D ≠ 0` has no solution. Scale the unknowns to be integral with
one of them `1`, and reduce modulo 4, where `−6 ≡ 2`. -/
theorem no_point_six_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = -6 * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (V * t) ^ 2 + 2 * (U * t) * (V * t) + 2 * (U * t) * (W * t) + 4 * (V * t) * (W * t) +
      2 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = -6 * d ^ 2 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 - 2 * (U * t) * (V * t) - 4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 =
      -6 * (D * t) ^ 2
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg] at E1 E2
  have h4 : (4 : ZMod 4) = 0 := by decide
  have E2' : ρ a ^ 2 - 2 * ρ a * ρ b - 4 * ρ b * ρ c - 2 * ρ c ^ 2 = 2 * ρ d ^ 2 := by
    linear_combination E2 + (-2 * ρ d ^ 2) * h4
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point_mod_four _ _ _ _ E1 E2'
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

end ValuationSubring

/-! ### The cubic relation over any field of characteristic 0 -/

/-- **`θ = (−2/3)·T` is a root of `X³ − 2X² + 2`** in any algebra over a field `F` of characteristic
0 where `T³ + 3T² − 27/4 = 0`. -/
theorem theta_rel_field {F R : Type*} [Field F] [CharZero F] [CommRing R] [Algebra F R] {T : R}
    (hT : T ^ 3 + 3 * T ^ 2 + algebraMap F R (-27 / 4) = 0) :
    (algebraMap F R (-2 / 3) * T) ^ 3 - 2 * (algebraMap F R (-2 / 3) * T) ^ 2 + 2 = 0 := by
  have e1 : algebraMap F R (-2 / 3) ^ 3 = algebraMap F R (-8 / 27) := by
    rw [← map_pow]; norm_num
  have e2 : algebraMap F R (-2 / 3) ^ 2 = algebraMap F R (4 / 9) := by
    rw [← map_pow]; norm_num
  have e3 : algebraMap F R (-8 / 27) * 3 = -2 * algebraMap F R (4 / 9) := by
    rw [← map_ofNat (algebraMap F R) 3, ← map_mul, ← map_ofNat (algebraMap F R) 2, ← map_neg,
      ← map_mul]
    norm_num
  have e4 : algebraMap F R (-8 / 27) * algebraMap F R (-27 / 4) = 2 := by
    rw [← map_mul, ← map_ofNat (algebraMap F R) 2]
    norm_num
  linear_combination algebraMap F R (-8 / 27) * hT + T ^ 3 * e1 - 2 * T ^ 2 * e2 - T ^ 2 * e3 - e4

/-- **`(1 − θ)·s²` in coordinates**, in any commutative ring with `θ³ − 2θ² + 2 = 0`: with
`4s = u + vθ + wθ²`, `16·(1 − θ)·s² = iii − ii·θ − i·θ²`. -/
theorem eta_mul_sq_coords_ring {R : Type*} [CommRing R] {θ : R} (hθ : θ ^ 3 - 2 * θ ^ 2 + 2 = 0)
    (u v w s : R) (hs : 4 * s = u + v * θ + w * θ ^ 2) :
    16 * ((1 - θ) * s ^ 2) =
      (u ^ 2 + 2 * v ^ 2 + 4 * w ^ 2 + 4 * u * w + 4 * v * w) +
      (-(u ^ 2 - 2 * u * v - 4 * v * w - 2 * w ^ 2)) * θ +
      (-(v ^ 2 + 2 * u * v + 2 * u * w + 4 * v * w + 2 * w ^ 2)) * θ ^ 2 := by
  have h16 : 16 * ((1 - θ) * s ^ 2) = (1 - θ) * (4 * s) ^ 2 := by ring
  rw [h16, hs]
  linear_combination ((-2 * w ^ 2 - 2 * v * w - v ^ 2 - 2 * u * w) +
    (-w ^ 2 - 2 * v * w) * θ + (-w ^ 2) * θ ^ 2) * hθ

/-! ### The local condition at a field `L ⊇ ℚ` whose valuation ring reduces modulo 4 -/

section Local

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (model99.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (model99.baseChange L).toAffine.f

theorem f_model99_baseChange :
    (model99.baseChange L).toAffine.f = X ^ 3 + C 3 * X ^ 2 + C (algebraMap ℚ L (-27 / 4)) := by
  rw [baseChange_f, f_model99]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_ofNat, Polynomial.map_ofNat]

theorem algebraMap_rat_neg_27_div_4 : algebraMap ℚ L (-27 / 4) = -27 / 4 := by
  rw [map_div₀, map_neg, map_ofNat, map_ofNat]

theorem root_A_model99_baseChange : 𝐓 ^ 3 + 3 * 𝐓 ^ 2 + algebraMap L 𝐀 (-27 / 4) = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C 3 * X ^ 2 + C (algebraMap ℚ L (-27 / 4)) : L[X]) = 0 := by
    rw [← f_model99_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  rwa [map_ofNat, algebraMap_rat_neg_27_div_4] at h

/-- `θ = −2T/3` in the étale algebra over `L`. -/
noncomputable def thetaL : 𝐀 := algebraMap L 𝐀 (-2 / 3) * 𝐓

theorem thetaL_rel : thetaL L ^ 3 - 2 * thetaL L ^ 2 + 2 = 0 :=
  have : CharZero L := algebraRat.charZero L
  theta_rel_field (root_A_model99_baseChange L)

theorem T_eq_thetaL : 𝐓 = algebraMap L 𝐀 (-3 / 2) * thetaL L := by
  have : CharZero L := algebraRat.charZero L
  rw [thetaL, ← mul_assoc, ← map_mul]
  norm_num

theorem two_mul_algebraMap_L : 2 * algebraMap L 𝐀 (-3 / 2) = -3 := by
  have : CharZero L := algebraRat.charZero L
  rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul, ← map_ofNat (algebraMap L 𝐀) 3, ← map_neg]
  norm_num

/-- Coordinates over `L`: `4s = U + Vθ + Wθ²`. -/
theorem exists_coords_baseChange (s : 𝐀) : ∃ U V W : L,
    4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * thetaL L + algebraMap L 𝐀 W * thetaL L ^ 2 := by
  have hmonic := (model99.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (model99.baseChange L).toAffine.f
        (p %ₘ (model99.baseChange L).toAffine.f) =
      AdjoinRoot.mk (model99.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (model99.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (model99.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (model99.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (model99.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (model99.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (model99.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  have hmk : AdjoinRoot.mk (model99.baseChange L).toAffine.f (C c2 * X ^ 2 + C c1 * X + C c0) =
      algebraMap L 𝐀 c2 * 𝐓 ^ 2 + algebraMap L 𝐀 c1 * 𝐓 + algebraMap L 𝐀 c0 := by
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
  refine ⟨4 * c0, -6 * c1, 9 * c2, ?_⟩
  rw [← hs, hq, hmk, T_eq_thetaL]
  have h := two_mul_algebraMap_L L
  simp only [map_mul, map_neg, map_ofNat]
  linear_combination (2 * algebraMap L 𝐀 c1 * thetaL L +
    (2 * algebraMap L 𝐀 (-3 / 2) - 3) * algebraMap L 𝐀 c2 * thetaL L ^ 2) * h

/-- `1`, `θ`, `θ²` are linearly independent over `L`. -/
theorem coords_eq_zero_baseChange (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * thetaL L + algebraMap L 𝐀 c2 * thetaL L ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hpoly : AdjoinRoot.mk (model99.baseChange L).toAffine.f
      (C (4 / 9 * c2) * X ^ 2 + C (-2 / 3 * c1) * X + C c0) = 0 := by
    rw [← h, thetaL]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
    rw [show AdjoinRoot.of (model99.baseChange L).toAffine.f (4 / 9) =
      AdjoinRoot.of (model99.baseChange L).toAffine.f (-2 / 3) ^ 2 by rw [← map_pow]; norm_num]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem eta_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * thetaL L +
      algebraMap L 𝐀 W * thetaL L ^ 2) :
    16 * ((1 - thetaL L) * s ^ 2) =
      algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * thetaL L +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) *
        thetaL L ^ 2 := by
  rw [eta_mul_sq_coords_ring (thetaL_rel L) _ _ _ s hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over `L`, no `x` has `x − T = η·s²`. -/
theorem eta_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (1 - thetaL L) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h, T_eq_thetaL] at hk
  have h32 := two_mul_algebraMap_L L
  have hz : algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16 * x) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2) - 24) * thetaL L +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * thetaL L ^ 2 =
        0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk - 8 * thetaL L * h32
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_point_six_of_valuationSubring O ρ (U / 2) (V / 2) (W / 2) 1 one_ne_zero
    (by linear_combination (-1 / 4) * h2) (by linear_combination (-1 / 4) * h1)

/-- Over `L`, `η` is not a square. -/
theorem eta_mul_sq_ne_one_baseChange (s : 𝐀) : (1 - thetaL L) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * thetaL L +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * thetaL L ^ 2 =
        0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_one_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (-1 / 16) * h2) (by linear_combination (-1 / 16) * h1)
    (by linear_combination (1 / 16) * h0)

/-- Over `L`, `f = X³ + 3X² − 27/4` has no root: a root `x` gives the root `−2x/3` of
`X³ − 2X² + 2`. -/
theorem eval_f_model99_baseChange_ne_zero (x : L) :
    (model99.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_model99_baseChange, algebraMap_rat_neg_27_div_4]
  intro hx
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  refine cubic44_ne_zero_of_valuationSubring O ρ two_ne_zero (-2 / 3 * x) ?_
  linear_combination (-8 / 27) * hx

open scoped Classical in
/-- **The class of `η` fails the local condition at `L`.** -/
theorem unitEta_notMem_localCondition :
    ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) ∉
      model99.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : model99.toAffine.mapA L (AdjoinRoot.root model99.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hc : model99.toAffine.mapA L (algebraMap ℚ model99.toAffine.A (-2 / 3)) =
      algebraMap L 𝐀 (-2 / 3) := by
    have : CharZero L := algebraRat.charZero L
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq]
    congr 1
    rw [map_div₀, map_neg, map_ofNat, map_ofNat]
  have hval : ((Units.map (model99.toAffine.mapA L).toMonoidHom unitEta : 𝐀ˣ) : 𝐀) =
      1 - thetaL L := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Twists.Descent99.val_unitEta]
    rw [thetaA, map_sub, map_mul, map_one, hroot, hc, thetaL]
  set uL : 𝐀ˣ := Units.map (model99.toAffine.mapA L).toMonoidHom unitEta with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (model99.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (model99.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (model99.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact eta_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_model99_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero
          (eval_f_model99_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero
            (eval_f_model99_baseChange_ne_zero O ρ x)).unit)⁻¹ * uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine eta_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end Local

/-! ### The 2-Selmer group and `Ш[2]` -/

open scoped Classical in
/-- **The 2-Selmer group of `E₉₉` is trivial**, for every family `Loc` of auxiliary local
conditions: a Selmer class is unramified and of square norm (`Descent99`), so it is `1` or `[η]`,
and `[η]` fails the local condition at 2. -/
theorem selmerGroup₂_model99_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    model99.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (model99.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  rcases eq_one_or_eq_unitEta (selmerGroup₂_model99_le_selmerGroupA_empty Loc hm) hm'.1
    with h | h
  · exact h
  · exact absurd (h ▸ hm'.2.1 placeTwo)
      (@unitEta_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
        (placeTwo.adicCompletionIntegers ℚ) reductionModFour)

/-- `E₉₉(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_model99 [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := model99.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG model99.toAffine.Point :=
    fg_point_of_numberField (W := model99.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := model99.toAffine.card_range_μ
  rw [@range_μ_model99_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

/-- **`Ш[2] = 0` for the model `y² = x³ + 3x² − 27/4` of `E₉₉`**: `#Sel₂ = 1`. -/
theorem sha_torsionBy_two_model99 : AddSubgroup.torsionBy model99.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_model99_eq_bot, Subgroup.card_bot, finrank_point_model99,
    card_ker_nsmul_two_model99]
  norm_num

/-- **`Ш(E₉₉/ℚ)[2] = 0`** for `E₉₉ = 11a3 ⊗ χ₋₃ : y² − 3y = x³ + 3x² − 9`. -/
theorem sha_torsionBy_two_E99 : AddSubgroup.torsionBy E99.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange99
    variableChange99_smul 2 sha_torsionBy_two_model99

end TauTrack.Corners.BSD99
