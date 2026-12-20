module

public import TauTrack.Index11.HeightBoundTwists
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.Index11.Saturation

/-!
# The minus parts of the Heegner points of 11a1 are divisible by no `n ≥ 3`

On `E^{(−7)} : y² = x³ + 28x² − 7840x + 433552` and `E^{(−8)} : y² = x³ + 32x² − 10240x + 647168`
(`twistModel D`), the points `twistPointNeg7 = (36, −484)` and `twistPointNeg8 = (−28, 968)` are
the minus parts of the Heegner points of 11a1 over `ℚ(√−7)` and `ℚ(√−2)`.

* `nsmul_ne_twistPointNeg7`: **`n • R ≠ (36, −484)` for every `n ≥ 3` and `R ∈ E^{(−7)}(ℚ)`**;
  `prime_nsmul_ne_twistPointNeg7`: in particular for every odd prime.
* `nsmul_ne_twistPointNeg8`, `prime_nsmul_ne_twistPointNeg8`: the same for `(−28, 968)` on
  `E^{(−8)}(ℚ)`.

The proof, for `T` one of the two points and `n • R = T` with `n ≥ 3`:

1. `2T` is integral (`x(2T) = −96`, resp. `49`), so `R` and `2R` are integral points
   (`IntegralDescent.lean`: `n • R = T` and `n • (2R) = 2T`).
2. `h(R) ≤ ĥ(R) + log(n₀ε)/3` and `ĥ(R) = ĥ(2T)/(4n²) ≤ (h(2T) + log(K)/3)/36`, with the explicit
   constants of `HeightBoundTwists.lean`. So `|x(R)|¹⁰⁸ ≤ |x(2T)|³·K·(n₀ε)³⁶`, which gives
   `|x(R)| ≤ 112944`, resp. `151295`.
3. The integral points in this range have `x ∈ {−96, 21, 36, 168}`, resp. `{−28, 16, 49, 1424}`
   (`IntegralPoints.lean`).
4. The duplication formula excludes two of the four: `x(2R) = 74292/289`, `−21999/484` for
   `x(R) = −96, 21`, resp. `−1460599/11236`, `17284/49` for `x(R) = 49, 1424`. For the other two,
   `x(R) = x(T)` or `x(2R) = x(T)`, so `R = ±T` or `2R = ±T`.
5. `E^{(D)}(ℚ)` is torsion-free and `T ≠ 0`, so `(n ∓ 1)T = 0` and `(n ∓ 2)T = 0` are impossible.

This is item 3 of `docs/CS-K3-INDEX-11.md` §4 (all primes at once).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-- Two affine points with the same `x`-coordinate are equal or opposite. -/
private theorem eq_or_eq_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F] {E : Affine F}
    {x y y' : F} (h : E.Nonsingular x y) (h' : E.Nonsingular x y') :
    Point.some x y h = Point.some x y' h' ∨ Point.some x y h = -Point.some x y' h' :=
  Point.eq_or_eq_neg_of_xRep_eq_xRep rfl

/-! ### `D = −7` -/

/-- The duplication formula on `E^{(−7)}`. -/
theorem xCoord_two_nsmul_neg7 {x y x' y' : ℚ}
    (h : ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular x y)
    (h' : ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular x' y')
    (h2 : 2 • Point.some x y h = Point.some x' y' h') :
    x' = (x ^ 4 + 15680 * x ^ 2 - 3468416 * x + 12907776) /
      (4 * x ^ 3 + 112 * x ^ 2 - 31360 * x + 1734208) := by
  rw [xCoord_two_nsmul_some h h' h2]
  simp only [WeierstrassCurve.baseChange, twistModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num
  ring

/-- `2 · (36, −484) = (-96, ·)` on `E^{(−7)}`. -/
theorem exists_two_nsmul_twistPointNeg7 :
    ∃ (Y : ℚ) (h : ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular ((-96 : ℤ) : ℚ) Y),
      2 • twistPointNeg7 = Point.some _ Y h := by
  refine exists_two_nsmul_some_of_eq nonsingular_twistPoint_neg7'
    (by simp only [negY, WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₃]; norm_num) ?_
  simp only [WeierstrassCurve.baseChange, twistModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **`(36, −484)` is not divisible by any `n ≥ 3` in `E^{(−7)}(ℚ)`.** -/
theorem nsmul_ne_twistPointNeg7 {n : ℕ} (hn : 3 ≤ n)
    (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) : n • R ≠ twistPointNeg7 := by
  intro hR
  obtain ⟨Y₂, h₂, h2T⟩ := exists_two_nsmul_twistPointNeg7
  -- `R` and `2R` are integral
  obtain ⟨X, y, h, rfl⟩ :=
    exists_intCast_eq_of_nsmul_eq_some (twistModel (-7)) R nonsingular_twistPoint_neg7' hR
  have hR2 : n • (2 • Point.some (X : ℚ) y h) = Point.some ((-96 : ℤ) : ℚ) Y₂ h₂ := by
    rw [smul_comm, hR, h2T]
  obtain ⟨X', y', h', e2⟩ := exists_intCast_eq_of_nsmul_eq_some (twistModel (-7)) _ h₂ hR2
  -- the height bound
  have hB : |X| ≤ 112944 := by
    by_contra hlt
    have h0 : (112944 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 112945 ≤ X.natAbs := by omega
    have hpow := dupBounds_twistModel_neg7.pow_le_of_nsmul_eq h₂ h2T h rfl hn hR
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) 108) hpow
    norm_num at h3
  -- the four integral points
  have hmem := intCast_mem_of_nonsingular_neg7 h hB
  have hx2 := xCoord_two_nsmul_neg7 h h' e2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hT0 : twistPointNeg7 ≠ 0 := Point.some_ne_zero _
  rcases hmem with rfl | rfl | rfl | rfl
  · -- `x(R) = -96`: `x(2R) = 74292/289` is not integral
    have h4 : (289 : ℚ) * X' = 74292 := by rw [hx2]; norm_num
    have h5 : 289 * X' = 74292 := by exact_mod_cast h4
    omega
  · -- `x(R) = 21`: `x(2R) = -21999/484` is not integral
    have h4 : (484 : ℚ) * X' = -21999 := by rw [hx2]; norm_num
    have h5 : 484 * X' = -21999 := by exact_mod_cast h4
    omega
  · -- `x(R) = 36`: `R = ±T`
    refine false_of_nsmul_eq_of_eq_or torsion_twistModel_neg7_eq_bot hT0 hn hR ?_
    rcases eq_or_eq_neg_of_x_eq h nonsingular_twistPoint_neg7' with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · -- `x(R) = 168`: `x(2R) = 36`, so `2R = ±T`
    have h4 : (X' : ℚ) = ((36 : ℤ) : ℚ) := by rw [hx2]; norm_num
    obtain rfl : X' = 36 := by exact_mod_cast h4
    refine false_of_nsmul_eq_of_eq_or torsion_twistModel_neg7_eq_bot hT0 hn hR ?_
    rcases eq_or_eq_neg_of_x_eq h' nonsingular_twistPoint_neg7' with e | e
    · exact Or.inr (Or.inr (Or.inl (e2.trans e)))
    · exact Or.inr (Or.inr (Or.inr (e2.trans e)))

/-- **`(36, −484) ∉ p E^{(−7)}(ℚ)` for every odd prime `p`.** -/
theorem prime_nsmul_ne_twistPointNeg7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) : p • R ≠ twistPointNeg7 :=
  nsmul_ne_twistPointNeg7 (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) R

/-! ### `D = −8` -/

/-- The duplication formula on `E^{(−8)}`. -/
theorem xCoord_two_nsmul_neg8 {x y x' y' : ℚ}
    (h : ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular x y)
    (h' : ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular x' y')
    (h2 : 2 • Point.some x y h = Point.some x' y' h') :
    x' = (x ^ 4 + 20480 * x ^ 2 - 5177344 * x + 22020096) /
      (4 * x ^ 3 + 128 * x ^ 2 - 40960 * x + 2588672) := by
  rw [xCoord_two_nsmul_some h h' h2]
  simp only [WeierstrassCurve.baseChange, twistModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num
  ring

/-- `2 · (-28, 968) = (49, ·)` on `E^{(−8)}`. -/
theorem exists_two_nsmul_twistPointNeg8 :
    ∃ (Y : ℚ) (h : ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular ((49 : ℤ) : ℚ) Y),
      2 • twistPointNeg8 = Point.some _ Y h := by
  refine exists_two_nsmul_some_of_eq nonsingular_twistPoint_neg8'
    (by simp only [negY, WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₃]; norm_num) ?_
  simp only [WeierstrassCurve.baseChange, twistModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- **`(-28, 968)` is not divisible by any `n ≥ 3` in `E^{(−8)}(ℚ)`.** -/
theorem nsmul_ne_twistPointNeg8 {n : ℕ} (hn : 3 ≤ n)
    (R : ((twistModel (-8)).baseChange ℚ).toAffine.Point) : n • R ≠ twistPointNeg8 := by
  intro hR
  obtain ⟨Y₂, h₂, h2T⟩ := exists_two_nsmul_twistPointNeg8
  -- `R` and `2R` are integral
  obtain ⟨X, y, h, rfl⟩ :=
    exists_intCast_eq_of_nsmul_eq_some (twistModel (-8)) R nonsingular_twistPoint_neg8' hR
  have hR2 : n • (2 • Point.some (X : ℚ) y h) = Point.some ((49 : ℤ) : ℚ) Y₂ h₂ := by
    rw [smul_comm, hR, h2T]
  obtain ⟨X', y', h', e2⟩ := exists_intCast_eq_of_nsmul_eq_some (twistModel (-8)) _ h₂ hR2
  -- the height bound
  have hB : |X| ≤ 151295 := by
    by_contra hlt
    have h0 : (151295 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 151296 ≤ X.natAbs := by omega
    have hpow := dupBounds_twistModel_neg8.pow_le_of_nsmul_eq h₂ h2T h rfl hn hR
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) 108) hpow
    norm_num at h3
  -- the four integral points
  have hmem := intCast_mem_of_nonsingular_neg8 h hB
  have hx2 := xCoord_two_nsmul_neg8 h h' e2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hT0 : twistPointNeg8 ≠ 0 := Point.some_ne_zero _
  rcases hmem with rfl | rfl | rfl | rfl
  · -- `x(R) = -28`: `R = ±T`
    refine false_of_nsmul_eq_of_eq_or torsion_twistModel_neg8_eq_bot hT0 hn hR ?_
    rcases eq_or_eq_neg_of_x_eq h nonsingular_twistPoint_neg8' with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · -- `x(R) = 16`: `x(2R) = -28`, so `2R = ±T`
    have h4 : (X' : ℚ) = ((-28 : ℤ) : ℚ) := by rw [hx2]; norm_num
    obtain rfl : X' = -28 := by exact_mod_cast h4
    refine false_of_nsmul_eq_of_eq_or torsion_twistModel_neg8_eq_bot hT0 hn hR ?_
    rcases eq_or_eq_neg_of_x_eq h' nonsingular_twistPoint_neg8' with e | e
    · exact Or.inr (Or.inr (Or.inl (e2.trans e)))
    · exact Or.inr (Or.inr (Or.inr (e2.trans e)))
  · -- `x(R) = 49`: `x(2R) = -1460599/11236` is not integral
    have h4 : (11236 : ℚ) * X' = -1460599 := by rw [hx2]; norm_num
    have h5 : 11236 * X' = -1460599 := by exact_mod_cast h4
    omega
  · -- `x(R) = 1424`: `x(2R) = 17284/49` is not integral
    have h4 : (49 : ℚ) * X' = 17284 := by rw [hx2]; norm_num
    have h5 : 49 * X' = 17284 := by exact_mod_cast h4
    omega

/-- **`(-28, 968) ∉ p E^{(−8)}(ℚ)` for every odd prime `p`.** -/
theorem prime_nsmul_ne_twistPointNeg8 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ((twistModel (-8)).baseChange ℚ).toAffine.Point) : p • R ≠ twistPointNeg8 :=
  nsmul_ne_twistPointNeg8 (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) R

end TauTrack.Index11
