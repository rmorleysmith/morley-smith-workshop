module

public import TauTrack.S48.HeegnerInfiniteOrder
public import Mathlib.Tactic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.ShimuraKohnen.TwistLocal

/-!
# Integral points of bounded height on the twists `E^{(−7)}`, `E^{(−8)}` of 11a1

* `intCast_mem_of_nonsingular_neg7`: an integral point `(X, y)` of
  `E^{(−7)} : y² = x³ + 28x² − 7840x + 433552` with `|X| ≤ 112944` has
  `X ∈ {−96, 21, 36, 168}`.
* `intCast_mem_of_nonsingular_neg8`: an integral point `(X, y)` of
  `E^{(−8)} : y² = x³ + 32x² − 10240x + 647168` with `|X| ≤ 151295` has
  `X ∈ {−28, 16, 49, 1424}`.

The proof is a sieve checked in the kernel. For each integer `x` of the range outside the list,
the value of the cubic is a non-residue modulo one of twenty moduli
(`64, 63, 65, 11, 17, …, 79`; `sqMasks` holds the bit mask of the squares for each modulus, and
`sqMasks_spec` checks the masks). `sieve` runs over an interval and `sieve_sound` is its
soundness. The intervals are cut into blocks of `20000` integers, one `decide +kernel` each. Below
the range the cubic is negative.

The bounds `112944` and `151295` are those of `AllPrimes.lean`; the moduli and the lists were found
by `scripts/numerics/height_bound_11a1_twists.py` and `scripts/numerics/integral_points_sieve.py`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-! ### The sieve -/

/-- Moduli `q` with the bit mask of the squares modulo `q`. -/
def sqMasks : List (ℕ × ℕ) :=
  [(64, 144680414395695635), (63, 288872697407275667), (65, 20863489977805260307), (11, 571),
    (17, 107287), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
    (37, 96068509339), (41, 1870503675703), (43, 3678700564051), (47, 4626135339999),
    (53, 5310023542746835), (59, 156326468341437115), (61, 1662926210933060155),
    (67, 61808106872519771731), (71, 20052041432995567487), (73, 9059857384996697084767),
    (79, 89932533647391829339959)]

theorem sqMasks_spec : ∀ e ∈ sqMasks, 0 < e.1 ∧ ∀ r < e.1, e.2.testBit (r * r % e.1) = true := by
  decide +kernel

/-- `nonSq v` holds when `v` is a non-residue modulo one of the moduli of `sqMasks`. -/
def nonSq (v : ℤ) : Bool := sqMasks.any fun e ↦ !(e.2.testBit (v % (e.1 : ℤ)).toNat)

theorem not_isSquare_of_nonSq {v : ℤ} (h : nonSq v = true) : ¬IsSquare v := by
  rintro ⟨w, rfl⟩
  obtain ⟨e, he, hbit⟩ := List.any_eq_true.mp h
  obtain ⟨hq, hspec⟩ := sqMasks_spec e he
  have hq' : (0 : ℤ) < (e.1 : ℤ) := by exact_mod_cast hq
  have hr0 : 0 ≤ w % (e.1 : ℤ) := Int.emod_nonneg _ hq'.ne'
  have hrlt : (w % (e.1 : ℤ)).toNat < e.1 := by
    have := Int.emod_lt_of_pos w hq'
    omega
  have key : (w * w % (e.1 : ℤ)).toNat = (w % (e.1 : ℤ)).toNat * (w % (e.1 : ℤ)).toNat % e.1 := by
    rw [Int.mul_emod]
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne'), Int.natCast_mod, Int.natCast_mul,
      Int.toNat_of_nonneg hr0]
  rw [key, hspec _ hrlt] at hbit
  simp at hbit

/-- The cubic `x³ + a₂x² + a₄x + a₆`, in Horner form. -/
def cubic (a₂ a₄ a₆ x : ℤ) : ℤ := ((x + a₂) * x + a₄) * x + a₆

/-- The sieve on `lo ≤ x < lo + n`: every `x` outside `exc` has `cubic x` a non-residue modulo one
of the moduli. -/
def sieve (a₂ a₄ a₆ : ℤ) (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => (nonSq (cubic a₂ a₄ a₆ lo) || exc.contains lo) && sieve a₂ a₄ a₆ exc (lo + 1) n

theorem sieve_sound {a₂ a₄ a₆ : ℤ} {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieve a₂ a₄ a₆ exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n →
      IsSquare (cubic a₂ a₄ a₆ x) → x ∈ exc
  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieve, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieve_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

/-! ### `D = −7` -/

theorem sieve_neg7_0 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] (-122) 20000 = true := by
  decide +kernel

theorem sieve_neg7_1 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] 19878 20000 = true := by
  decide +kernel

theorem sieve_neg7_2 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] 39878 20000 = true := by
  decide +kernel

theorem sieve_neg7_3 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] 59878 20000 = true := by
  decide +kernel

theorem sieve_neg7_4 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] 79878 20000 = true := by
  decide +kernel

theorem sieve_neg7_5 : sieve 28 (-7840) 433552 [-96, 21, 36, 168] 99878 13067 = true := by
  decide +kernel

/-- Below `-122` the cubic of `E^{(−7)}` is negative. -/
theorem cubic_neg7_neg {x : ℤ} (hx : x < -122) : cubic 28 (-7840) 433552 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -123 - t := ⟨-123 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 28 (-7840) 433552 (-123 - t) = -(t ^ 3 + 341 * t ^ 2 + 30659 * t + 39383) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **The integers `x` with `|x| ≤ 112944` at which the cubic of `E^{(−7)}` is a
square.** -/
theorem mem_of_isSquare_cubic_neg7 {x : ℤ} (hB : |x| ≤ 112944)
    (hsq : IsSquare (cubic 28 (-7840) 433552 x)) : x ∈ ([-96, 21, 36, 168] : List ℤ) := by
  have hhi : x ≤ 112944 := (le_abs_self x).trans hB
  have hlo : -122 ≤ x := by
    by_contra h
    exact absurd hsq.nonneg (not_le.mpr (cubic_neg7_neg (not_le.mp h)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve 28 (-7840) 433552 [-96, 21, 36, 168] lo n = true → lo ≤ x →
      x < lo + n → x ∈ ([-96, 21, 36, 168] : List ℤ) := fun hb h1 h2 ↦ sieve_sound hb x h1 h2 hsq
  rcases lt_or_ge x 19878 with h0 | h0
  · exact H sieve_neg7_0 (by omega) (by omega)
  rcases lt_or_ge x 39878 with h1 | h1
  · exact H sieve_neg7_1 (by omega) (by omega)
  rcases lt_or_ge x 59878 with h2 | h2
  · exact H sieve_neg7_2 (by omega) (by omega)
  rcases lt_or_ge x 79878 with h3 | h3
  · exact H sieve_neg7_3 (by omega) (by omega)
  rcases lt_or_ge x 99878 with h4 | h4
  · exact H sieve_neg7_4 (by omega) (by omega)
  exact H sieve_neg7_5 (by omega) (by omega)

/-- **Integral points of `E^{(−7)}` with `|X| ≤ 112944`**: `X ∈ {−96, 21, 36, 168}`. -/
theorem intCast_mem_of_nonsingular_neg7 {X : ℤ} {y : ℚ}
    (h : ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 112944) :
    X ∈ ([-96, 21, 36, 168] : List ℤ) := by
  refine mem_of_isSquare_cubic_neg7 hB (Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩)
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  rw [cubic]
  push_cast at heq ⊢
  linear_combination -heq

/-! ### `D = −8` -/

theorem sieve_neg8_0 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] (-140) 20000 = true := by
  decide +kernel

theorem sieve_neg8_1 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 19860 20000 = true := by
  decide +kernel

theorem sieve_neg8_2 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 39860 20000 = true := by
  decide +kernel

theorem sieve_neg8_3 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 59860 20000 = true := by
  decide +kernel

theorem sieve_neg8_4 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 79860 20000 = true := by
  decide +kernel

theorem sieve_neg8_5 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 99860 20000 = true := by
  decide +kernel

theorem sieve_neg8_6 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 119860 20000 = true := by
  decide +kernel

theorem sieve_neg8_7 : sieve 32 (-10240) 647168 [-28, 16, 49, 1424] 139860 11436 = true := by
  decide +kernel

/-- Below `-140` the cubic of `E^{(−8)}` is negative. -/
theorem cubic_neg8_neg {x : ℤ} (hx : x < -140) : cubic 32 (-10240) 647168 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -141 - t := ⟨-141 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 32 (-10240) 647168 (-141 - t) = -(t ^ 3 + 391 * t ^ 2 + 40379 * t + 76021) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **The integers `x` with `|x| ≤ 151295` at which the cubic of `E^{(−8)}` is a
square.** -/
theorem mem_of_isSquare_cubic_neg8 {x : ℤ} (hB : |x| ≤ 151295)
    (hsq : IsSquare (cubic 32 (-10240) 647168 x)) : x ∈ ([-28, 16, 49, 1424] : List ℤ) := by
  have hhi : x ≤ 151295 := (le_abs_self x).trans hB
  have hlo : -140 ≤ x := by
    by_contra h
    exact absurd hsq.nonneg (not_le.mpr (cubic_neg8_neg (not_le.mp h)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve 32 (-10240) 647168 [-28, 16, 49, 1424] lo n = true → lo ≤ x →
      x < lo + n → x ∈ ([-28, 16, 49, 1424] : List ℤ) := fun hb h1 h2 ↦ sieve_sound hb x h1 h2 hsq
  rcases lt_or_ge x 19860 with h0 | h0
  · exact H sieve_neg8_0 (by omega) (by omega)
  rcases lt_or_ge x 39860 with h1 | h1
  · exact H sieve_neg8_1 (by omega) (by omega)
  rcases lt_or_ge x 59860 with h2 | h2
  · exact H sieve_neg8_2 (by omega) (by omega)
  rcases lt_or_ge x 79860 with h3 | h3
  · exact H sieve_neg8_3 (by omega) (by omega)
  rcases lt_or_ge x 99860 with h4 | h4
  · exact H sieve_neg8_4 (by omega) (by omega)
  rcases lt_or_ge x 119860 with h5 | h5
  · exact H sieve_neg8_5 (by omega) (by omega)
  rcases lt_or_ge x 139860 with h6 | h6
  · exact H sieve_neg8_6 (by omega) (by omega)
  exact H sieve_neg8_7 (by omega) (by omega)

/-- **Integral points of `E^{(−8)}` with `|X| ≤ 151295`**: `X ∈ {−28, 16, 49, 1424}`. -/
theorem intCast_mem_of_nonsingular_neg8 {X : ℤ} {y : ℚ}
    (h : ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 151295) :
    X ∈ ([-28, 16, 49, 1424] : List ℤ) := by
  refine mem_of_isSquare_cubic_neg8 hB (Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩)
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  rw [cubic]
  push_cast at heq ⊢
  linear_combination -heq

end TauTrack.Index11
