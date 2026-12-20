module

public import TauTrack.Index11.HeightBoundTwists

/-!
# Height bounds on the minimal models of the twists `E^{(−19)}`, `E^{(−43)}` of 11a1

For `D = −19, −43` the twist `twistModel D` has the minimal model
`M_D : y² + y = x³ − Dx² − 10D²x − (79D³ + 1)/4` (`U = 4x`, `V = 8y + 4`), with good reduction
at `2`. The three inputs of `DupBounds` (`HeightBound.lean`) for `M_D`:

| `D` | `M_D` | `ε` | `n` | `K` |
|---|---|---|---|---|
| `−19` | `y² + y = x³ + 19x² − 3610x + 135465` | `11⁵·19⁶ = 7576786180931` | `22` | `3827684` |
| `−43` | `y² + y = x³ + 43x² − 18490x +
    1570263` | `11⁵·43⁶ = 1018061840404499` | `48` | `84393908` |

* `DupBounds.ptHeight_pow_le_of_nsmul_eq`: for any integral model with duplication bounds, if
  `n • R = T` with `n ≥ N ≥ 1`, then `H(R)^(12N²) ≤ H(2T)³ · K · (n₀ε)^(4N²)` for the
  multiplicative naive heights (`DupBounds.pow_le_of_nsmul_eq` is the case `N = 3` for integral
  `R` and `2T`).
* `modelEquiv`: the group isomorphism on points given by a change of variables between two
  Weierstrass curves; `minimalEquivNeg19`, `minimalEquivNeg43` identify the points of `M_D` and
  of `twistModel D`.
* `nsmul_ne_two_nsmul_of`, `false_of_nsmul_eq_of_eq_or_neg`: two divisibility lemmas in a
  torsion-free group.

The cofactors and the forms are produced by `scripts/numerics/height_bound_11a1_fields.py`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-! ### The height of a divisor of a point -/

/-- **The height bound for a divisor of a point**, for rational points. If `n • R = T` with
`n ≥ N ≥ 1`, then `H(R)^(12N²) ≤ H(2T)³ · K · (n₀ε)^(4N²)`: from
`h(R) ≤ ĥ(R) + log(n₀ε)/3`, `ĥ(R) = ĥ(2T)/(4n²) ≤ ĥ(2T)/(4N²)` and `ĥ(2T) ≤ h(2T) + log(K)/3`. -/
theorem DupBounds.ptHeight_pow_le_of_nsmul_eq {W : WeierstrassCurve ℤ} {ε n₀ K : ℕ}
    (hW : DupBounds W ε n₀ K) [(W.baseChange ℚ).IsElliptic]
    {T R : (W.baseChange ℚ).toAffine.Point} {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    (hR : n • R = T) :
    ptHeight R ^ (12 * N ^ 2) ≤ ptHeight (2 • T) ^ 3 * K * (n₀ * ε) ^ (4 * N ^ 2) := by
  have hlo := hW.naiveHeight_sub_le_canonicalHeight R
  have hup := hW.canonicalHeight_le_naiveHeight_add (2 • T)
  have h1 : T.canonicalHeight = (n : ℝ) ^ 2 * R.canonicalHeight := by
    rw [← hR, Point.canonicalHeight_nsmul]
  have h2 : (2 • T).canonicalHeight = 4 * T.canonicalHeight := Point.canonicalHeight_two_nsmul T
  have h0 : 0 ≤ R.canonicalHeight := Point.canonicalHeight_nonneg R
  have hn' : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact pow_le_pow_left₀ (by positivity) this 2
  rw [naiveHeight_eq_log_ptHeight] at hlo
  rw [naiveHeight_eq_log_ptHeight, h2, h1] at hup
  set m : ℕ := ptHeight R
  set M : ℕ := ptHeight (2 • T)
  have hm : (0 : ℝ) < m := by exact_mod_cast ptHeight_pos R
  have hM : (0 : ℝ) < M := by exact_mod_cast ptHeight_pos ((2 : ℕ) • T)
  have hK : (0 : ℝ) < K := by exact_mod_cast hW.K_pos
  have hne : (0 : ℝ) < (n₀ : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n_pos hW.ε_pos
  have h3 : (N : ℝ) ^ 2 * R.canonicalHeight ≤ (n : ℝ) ^ 2 * R.canonicalHeight :=
    mul_le_mul_of_nonneg_right hn' h0
  have h4 : (N : ℝ) ^ 2 * (Real.log m - Real.log (n₀ * ε) / 3) ≤
      (N : ℝ) ^ 2 * R.canonicalHeight := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
  have key : 12 * (N : ℝ) ^ 2 * Real.log m ≤
      3 * Real.log M + Real.log K + 4 * (N : ℝ) ^ 2 * Real.log (n₀ * ε) := by
    nlinarith
  have hlog : Real.log ((m : ℝ) ^ (12 * N ^ 2)) ≤
      Real.log ((M : ℝ) ^ 3 * K * ((n₀ : ℝ) * ε) ^ (4 * N ^ 2)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hK.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

/-- `|u| ≤ H(u/v) · gcd(u, v)` for integers `u` and `v ≠ 0`. -/
theorem natAbs_le_ratHeight_mul_gcd (u v : ℤ) (hv : v ≠ 0) :
    u.natAbs ≤ ratHeight ((u : ℚ) / v) * Int.gcd u v := by
  rw [ratHeight_intCast_div u v hv]
  exact le_max_left _ _

/-- An odd integer is coprime to a power of `2`. -/
theorem gcd_two_pow_eq_one_of_odd {a : ℤ} (ha : a % 2 = 1) (k : ℕ) : Int.gcd a (2 ^ k) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact IsCoprime.pow_right ⟨1, -(a / 2), by omega⟩

/-- `|a| ≤ H(a/2ᵏ)` for an odd integer `a`. -/
theorem natAbs_le_ratHeight_of_odd {a : ℤ} (ha : a % 2 = 1) (k : ℕ) :
    a.natAbs ≤ ratHeight ((a : ℚ) / ((2 ^ k : ℤ) : ℚ)) := by
  have h := natAbs_le_ratHeight_mul_gcd a (2 ^ k) (by positivity)
  rwa [gcd_two_pow_eq_one_of_odd ha, mul_one] at h

/-! ### Divisibility in a torsion-free group -/

/-- In a torsion-free abelian group, if `n • R = T ≠ 0` with `n ≥ 2`, then `R ≠ ±T`. -/
theorem false_of_nsmul_eq_of_eq_or_neg {A : Type*} [AddCommGroup A]
    (htors : AddCommGroup.torsion A = ⊥) {T R : A} (hT : T ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hR : n • R = T) (h : R = T ∨ R = -T) : False := by
  have hfin : ∀ k : ℤ, k ≠ 0 → k • T = 0 → False := fun k hk h0 ↦ by
    have hmem : T ∈ AddCommGroup.torsion A :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
    rw [htors, AddSubgroup.mem_bot] at hmem
    exact hT hmem
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hR' : (n : ℤ) • R = T := by rw [natCast_zsmul, hR]
  rcases h with h | h
  · rw [h] at hR'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_smul, one_smul, hR', sub_self])
  · rw [h, smul_neg] at hR'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_smul, one_smul, neg_eq_iff_eq_neg.mp hR', neg_add_cancel])

/-- In a torsion-free abelian group, if `G` is divisible by no `n ≥ 2`, then `2G` is divisible by
no `n ≥ 3`: from `n • R = 2G`, `G = n • (G − kR)` for `n = 2k + 1`, and `k • R = G` for
`n = 2k`. -/
theorem nsmul_ne_two_nsmul_of {A : Type*} [AddCommGroup A] (htors : AddCommGroup.torsion A = ⊥)
    {G : A} (hG : ∀ n : ℕ, 2 ≤ n → ∀ R : A, n • R ≠ G) {n : ℕ} (hn : 3 ≤ n) (R : A) :
    n • R ≠ 2 • G := by
  intro h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine hG k (by omega) R ?_
    have h2 : 2 • (k • R - G) = 0 := by rw [nsmul_sub, smul_smul, h, sub_self]
    have hmem : k • R - G ∈ AddCommGroup.torsion A :=
      (AddCommGroup.mem_torsion _).mpr
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2⟩)
    rw [htors, AddSubgroup.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  · refine hG (2 * k + 1) (by omega) (G - k • R) ?_
    rw [nsmul_sub, smul_comm, h, smul_smul, add_nsmul, one_nsmul, mul_comm]
    abel

/-! ### Changes of variables on points -/

section Model

variable {F : Type*} [Field F] [DecidableEq F] {W M : WeierstrassCurve F}
  (C : VariableChange F) (hC : C • W = M)

/-- The group isomorphism `M(F) ≃+ W(F)`, `(x, y) ↦ (u²x + r, u³y + u²sx + t)`, of a change of
variables `C` carrying `W` to `M`. -/
noncomputable def modelEquiv : M.toAffine.Point ≃+ W.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hC.symm).trans
    (Affine.Point.addEquivVariableChange W C)

/-- `modelEquiv` on an affine point: `(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
theorem exists_modelEquiv_some {x y : F} (h : M.toAffine.Nonsingular x y) :
    ∃ h' : W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t),
      modelEquiv C hC (.some x y h) = .some _ _ h' := by
  rw [modelEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.cast_some hC.symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  exact ⟨_, rfl⟩

/-- A point whose image under `modelEquiv` is affine is affine, with the coordinates given by the
change of variables. -/
theorem exists_of_modelEquiv_eq_some {P : M.toAffine.Point} {X Y : F}
    {h : W.toAffine.Nonsingular X Y} (hP : modelEquiv C hC P = .some X Y h) :
    ∃ (x y : F) (h' : M.toAffine.Nonsingular x y), P = .some x y h' ∧
      (C.u : F) ^ 2 * x + C.r = X ∧ (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t = Y := by
  rcases P with _ | ⟨x, y, h'⟩
  · rw [show (Point.zero : M.toAffine.Point) = 0 from rfl, map_zero] at hP
    exact absurd hP.symm (Point.some_ne_zero _)
  · rw [modelEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.cast_some hC.symm,
      Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      Point.some.injEq] at hP
    exact ⟨x, y, h', rfl, hP.1, hP.2⟩

end Model

/-! ### `D = −19` -/

/-- The minimal model `y² + y = x³ + 19x² − 3610x + 135465` of the twist of 11a1 by `−19`. -/
abbrev minimalTwistNeg19 : WeierstrassCurve ℤ := ⟨0, 19, 1, -3610, 135465⟩

theorem Δ_minimalTwistNeg19 : minimalTwistNeg19.Δ = -11 ^ 5 * 19 ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  norm_num

instance isElliptic_minimalTwistNeg19 : (minimalTwistNeg19.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_minimalTwistNeg19]
  exact IsUnit.mk0 _ (by norm_num)

instance isElliptic_twistModel_neg19 : ((twistModel (-19)).baseChange ℚ).IsElliptic :=
  isElliptic_twistModel (by norm_num)

theorem dupNum_minimalTwist_neg19 (a b : ℤ) : dupNum minimalTwistNeg19 a b =
    a ^ 4 + 7220 * a ^ 2 * b ^ 2 - 1083722 * a * b ^ 3 + 2736741 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_minimalTwist_neg19 (a b : ℤ) : dupDen minimalTwistNeg19 a b =
    4 * a ^ 3 * b + 76 * a ^ 2 * b ^ 2 - 14440 * a * b ^ 3 + 541861 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication bounds for the minimal model of `E^{(−19)}`**: `ε = 11⁵·19⁶`, `n = 22`,
`K = 3827684`. -/
theorem dupBounds_minimalTwist_neg19 :
    DupBounds minimalTwistNeg19 7576786180931 22 3827684 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨7576786180931 * a ^ 3 + 77319905423500 * a ^ 2 * b - 21719531496361096 * a * b ^ 2 +
          890345052077718966 * b ^ 3,
        -19329976355875 * a ^ 3 - 7878946631728556 * a ^ 2 * b + 1770552547442012868 * a * b ^ 2 -
            4496806022519112246 * b ^ 3, ?_⟩
      ⟨48 * a ^ 2 * b + 608 * a * b ^ 2 - 236816 * b ^ 3,
        -12 * a ^ 3 + 76 * a ^ 2 * b - 72200 * a * b ^ 2 + 15178967 * b ^ 3, ?_⟩
    · rw [dupNum_minimalTwist_neg19, dupDen_minimalTwist_neg19]; push_cast; ring
    · rw [dupNum_minimalTwist_neg19, dupDen_minimalTwist_neg19]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_minimalTwist_neg19, dupDen_minimalTwist_neg19]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: the form `22F − a⁴ − b⁴` in `s = −a ≥ 0`, `b`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 21 * s ^ 4 + 158840 * s ^ 2 * b ^ 2 + 23841884 * s * b ^ 3 +
          60208301 * b ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (80 * b) with hab | hab
      · -- `0 ≤ a ≤ 80b`: the form `80⁴(22G − a⁴ − b⁴)` in `s = a`, `t = 80b − a`
        obtain ⟨t, ht⟩ : ∃ t, 80 * b = a + t := ⟨80 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 1303341 * a ^ 4 + 37898164 * a ^ 3 * t + 5983246 * a ^ 2 * t ^ 2 +
            22269364 * a * t ^ 3 + 11920941 * t ^ 4 := by positivity
        have hid : 80 ^ 4 * (22 * (4 * a ^ 3 * b + 76 * a ^ 2 * b ^ 2 - 14440 * a * b ^ 3 +
            541861 * b ^ 4) - a ^ 4 - b ^ 4) = 1303341 * a ^ 4 + 37898164 * a ^ 3 * t +
            5983246 * a ^ 2 * t ^ 2 + 22269364 * a * t ^ 3 + 11920941 * t ^ 4 := by
          obtain rfl : t = 80 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 80b`: the form `22F − a⁴ − b⁴` in `s = a − 80b ≥ 0`, `b`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 80 * b := ⟨a - 80 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 21 * s ^ 4 + 6720 * s ^ 3 * b + 965240 * s ^ 2 * b ^ 2 +
            44580516 * s * b ^ 3 + 29593581 * b ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_minimalTwist_neg19, dupDen_minimalTwist_neg19]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-- The change of variables `(x, y) ↦ (4x, 8y + 4)` carries the minimal model to
`twistModel (-19)`. -/
theorem minimalChange_smul_neg19 :
    (⟨Units.mk0 2 two_ne_zero, 0, 0, 4⟩ : VariableChange ℚ) • (twistModel (-19)).baseChange ℚ =
      minimalTwistNeg19.baseChange ℚ := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of the minimal model and of `twistModel (-19)`: `(x, y) ↦ (4x, 8y + 4)`. -/
noncomputable def minimalEquivNeg19 :
    (minimalTwistNeg19.baseChange ℚ).toAffine.Point ≃+
      ((twistModel (-19)).baseChange ℚ).toAffine.Point :=
  modelEquiv _ minimalChange_smul_neg19

theorem xCoord_of_minimalEquivNeg19_eq_some
    {P : (minimalTwistNeg19.baseChange ℚ).toAffine.Point} {X Y : ℚ}
    {h : ((twistModel (-19)).baseChange ℚ).toAffine.Nonsingular X Y}
    (hP : minimalEquivNeg19 P = .some X Y h) :
    ∃ (y : ℚ) (h' : (minimalTwistNeg19.baseChange ℚ).toAffine.Nonsingular (X / 4) y),
      P = .some (X / 4) y h' := by
  obtain ⟨x, y, h', rfl, hx, -⟩ := exists_of_modelEquiv_eq_some _ _ hP
  obtain rfl : x = X / 4 := by
    simp only [Units.val_mk0] at hx
    linarith
  exact ⟨y, h', rfl⟩

/-! ### `D = −43` -/

/-- The minimal model `y² + y = x³ + 43x² − 18490x + 1570263` of the twist of 11a1 by `−43`. -/
abbrev minimalTwistNeg43 : WeierstrassCurve ℤ := ⟨0, 43, 1, -18490, 1570263⟩

theorem Δ_minimalTwistNeg43 : minimalTwistNeg43.Δ = -11 ^ 5 * 43 ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  norm_num

instance isElliptic_minimalTwistNeg43 : (minimalTwistNeg43.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_minimalTwistNeg43]
  exact IsUnit.mk0 _ (by norm_num)

instance isElliptic_twistModel_neg43 : ((twistModel (-43)).baseChange ℚ).IsElliptic :=
  isElliptic_twistModel (by norm_num)

theorem dupNum_minimalTwist_neg43 (a b : ℤ) : dupNum minimalTwistNeg43 a b =
    a ^ 4 + 36980 * a ^ 2 * b ^ 2 - 12562106 * a * b ^ 3 + 71794821 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_minimalTwist_neg43 (a b : ℤ) : dupDen minimalTwistNeg43 a b =
    4 * a ^ 3 * b + 172 * a ^ 2 * b ^ 2 - 73960 * a * b ^ 3 + 6281053 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication bounds for the minimal model of `E^{(−43)}`**: `ε = 11⁵·43⁶`, `n = 48`,
`K = 84393908`. -/
theorem dupBounds_minimalTwist_neg43 :
    DupBounds minimalTwistNeg43 1018061840404499 48 84393908 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨1018061840404499 * a ^ 3 + 23512309860755500 * a ^ 2 * b - 14947525054211704456 * a * b ^ 2 +
          1386730415595988110822 * b ^ 3,
        -5878077465188875 * a ^ 3 - 5422343119983545516 * a ^ 2 * b +
            2757671381695368361956 * a * b ^ 2 - 15850855256749079292054 * b ^ 3, ?_⟩
      ⟨48 * a ^ 2 * b + 1376 * a * b ^ 2 - 1212944 * b ^ 3,
        -12 * a ^ 3 + 172 * a ^ 2 * b - 369800 * a * b ^ 2 + 175948991 * b ^ 3, ?_⟩
    · rw [dupNum_minimalTwist_neg43, dupDen_minimalTwist_neg43]; push_cast; ring
    · rw [dupNum_minimalTwist_neg43, dupDen_minimalTwist_neg43]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_minimalTwist_neg43, dupDen_minimalTwist_neg43]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: the form `48F − a⁴ − b⁴` in `s = −a ≥ 0`, `b`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 47 * s ^ 4 + 1775040 * s ^ 2 * b ^ 2 + 602981088 * s * b ^ 3 +
          3446151407 * b ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (179 * b) with hab | hab
      · -- `0 ≤ a ≤ 179b`: the form `179⁴(48G − a⁴ − b⁴)` in `s = a`, `t = 179b − a`
        obtain ⟨t, ht⟩ : ∃ t, 179 * b = a + t := ⟨179 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 5116126 * a ^ 4 + 929815292 * a ^ 3 * t + 167080794 * a ^ 2 * t ^ 2 +
            570497852 * a * t ^ 3 + 301490543 * t ^ 4 := by positivity
        have hid : 179 ^ 4 * (48 * (4 * a ^ 3 * b + 172 * a ^ 2 * b ^ 2 - 73960 * a * b ^ 3 +
            6281053 * b ^ 4) - a ^ 4 - b ^ 4) = 5116126 * a ^ 4 + 929815292 * a ^ 3 * t +
            167080794 * a ^ 2 * t ^ 2 + 570497852 * a * t ^ 3 + 301490543 * t ^ 4 := by
          obtain rfl : t = 179 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 179b`: the form `48F − a⁴ − b⁴` in `s = a − 179b ≥ 0`, `b`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 179 * b := ⟨a - 179 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 47 * s ^ 4 + 33652 * s ^ 3 * b + 10810602 * s ^ 2 * b ^ 2 +
            1110726964 * s * b ^ 3 + 638000302 * b ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_minimalTwist_neg43, dupDen_minimalTwist_neg43]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-- The change of variables `(x, y) ↦ (4x, 8y + 4)` carries the minimal model to
`twistModel (-43)`. -/
theorem minimalChange_smul_neg43 :
    (⟨Units.mk0 2 two_ne_zero, 0, 0, 4⟩ : VariableChange ℚ) • (twistModel (-43)).baseChange ℚ =
      minimalTwistNeg43.baseChange ℚ := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of the minimal model and of `twistModel (-43)`: `(x, y) ↦ (4x, 8y + 4)`. -/
noncomputable def minimalEquivNeg43 :
    (minimalTwistNeg43.baseChange ℚ).toAffine.Point ≃+
      ((twistModel (-43)).baseChange ℚ).toAffine.Point :=
  modelEquiv _ minimalChange_smul_neg43

theorem xCoord_of_minimalEquivNeg43_eq_some
    {P : (minimalTwistNeg43.baseChange ℚ).toAffine.Point} {X Y : ℚ}
    {h : ((twistModel (-43)).baseChange ℚ).toAffine.Nonsingular X Y}
    (hP : minimalEquivNeg43 P = .some X Y h) :
    ∃ (y : ℚ) (h' : (minimalTwistNeg43.baseChange ℚ).toAffine.Nonsingular (X / 4) y),
      P = .some (X / 4) y h' := by
  obtain ⟨x, y, h', rfl, hx, -⟩ := exists_of_modelEquiv_eq_some _ _ hP
  obtain rfl : x = X / 4 := by
    simp only [Units.val_mk0] at hx
    linarith
  exact ⟨y, h', rfl⟩

end TauTrack.Index11
