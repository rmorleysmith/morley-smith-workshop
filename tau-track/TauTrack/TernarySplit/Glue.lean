module

public import TauTrack.TernarySplit.Count

/-!
# Building ternary gluings, their index, and the bilinear form of the count

Criteria used to build the explicit gluings (`TernarySplit/Glue37.lean`), and two general
consequences of `TernarySplit/Count.lean`.

* `two_dvd_tf_sub_diag`: a symmetric ternary form is `≡ ∑ Sᵢᵢ yᵢ mod 2` (so `λ = diag` is the
  parity functional of a gluing).
* `injective_of_mulVec_left_inv`, `range_iff_of_decomp`: injectivity and the description of the
  image from an explicit `K` with `K ι = n` and `ι K = n` and a splitting
  `K = q·a λᵀ + 2·b μᵀ + 2q·C`.
* `TernaryGlue.range_eq_ker`, `TernaryGlue.index_range`: **the image of `ι` is the kernel of
  `v ↦ (λ·v mod 2, μ·v mod q)`, and has index `2q`** once the reduction map is onto.
* `TernaryGlue.sum_sum_orbitalSum_eq`: **the bilinear form of the count**: for gluings `L_{ij}`
  whose ternary factors have counts `Rᵢ` and `R′ⱼ`,
  `∑ᵢⱼ aᵢ bⱼ S_{L_{ij}}(−m) = ∑_{h² ∣ m} h·ε(m/h²)·(∑ᵢ aᵢ Rᵢ)(m/h²)·(∑ⱼ bⱼ R′ⱼ)(m/h²)`,
  and `TernaryGlue.sum_sum_orbitalSum_eq_zero`: the genus-2 combination vanishes for every `D`
  when one ternary combination vanishes. This is the shape of Böcherer–Schulze-Pillot's formula
  for the Fourier coefficients of Yoshida lifts; here it is an identity of lattice counts.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-- A symmetric ternary form is congruent mod `2` to `∑ Sᵢᵢ yᵢ`. -/
theorem two_dvd_tf_sub_diag (S : Matrix (Fin 3) (Fin 3) ℤ) (h01 : S 0 1 = S 1 0)
    (h02 : S 0 2 = S 2 0) (h12 : S 1 2 = S 2 1) (a b e : ℤ) :
    2 ∣ tf S a b e - (S 0 0 * a + S 1 1 * b + S 2 2 * e) := by
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self a
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self b
  obtain ⟨z, hz⟩ := Int.even_mul_pred_self e
  refine ⟨S 0 0 * x + S 1 1 * y + S 2 2 * z + S 1 0 * a * b + S 2 0 * a * e + S 2 1 * b * e, ?_⟩
  simp only [TauTrack.Siegel.LatticeCholesky.tf]
  rw [h01, h02, h12]
  linear_combination S 0 0 * hx + S 1 1 * hy + S 2 2 * hz

/-- A ternary form of the shape `4Z − x²` takes values `≡ 0, 3 mod 4`. -/
theorem emod_four_of_eq_four_mul_sub_sq {t Z x : ℤ} (h : t = 4 * Z - x ^ 2) :
    t % 4 = 0 ∨ t % 4 = 3 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' x
  · left
    rw [h, show 4 * Z - (2 * k) ^ 2 = 4 * (Z - k ^ 2) by ring]
    exact Int.mul_emod_right _ _
  · right
    rw [h, show 4 * Z - (2 * k + 1) ^ 2 = 3 + 4 * (Z - k ^ 2 - k - 1) by ring,
      Int.add_mul_emod_self_left]
    rfl

/-- Injectivity of `ι` from a left inverse up to a nonzero scalar. -/
theorem injective_of_mulVec_left_inv {ι K : Matrix (Fin 6) (Fin 6) ℤ} {n : ℤ}
    (h : ∀ w, K *ᵥ (ι *ᵥ w) = n • w) (hn : n ≠ 0) : Function.Injective (ι *ᵥ ·) := by
  intro w w' hw
  have := congrArg (K *ᵥ ·) hw
  simp only [h] at this
  exact smul_right_injective _ hn this

/-- **The image of `ι`** from an explicit `K` with `ι K = 2q` and a splitting
`K = q·a λᵀ + 2·b μᵀ + 2q·C`. -/
theorem range_iff_of_decomp {ι K C : Matrix (Fin 6) (Fin 6) ℤ} {lam mu a b : Fin 6 → ℤ}
    {q : ℕ} {Q n : ℤ} (hQ : (q : ℤ) = Q) (hn : n = 2 * Q) (hn0 : n ≠ 0)
    (hιK : ∀ w, ι *ᵥ (K *ᵥ w) = n • w)
    (hK : ∀ w, K *ᵥ w = (Q * (lam ⬝ᵥ w)) • a + (2 * (mu ⬝ᵥ w)) • b + n • (C *ᵥ w))
    (hlam : ∀ w, 2 ∣ lam ⬝ᵥ (ι *ᵥ w)) (hmu : ∀ w, Q ∣ mu ⬝ᵥ (ι *ᵥ w)) (v : Fin 6 → ℤ) :
    (∃ p, ι *ᵥ p = v) ↔ (2 ∣ lam ⬝ᵥ v ∧ (q : ℤ) ∣ mu ⬝ᵥ v) := by
  rw [hQ]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨hlam p, hmu p⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨s • a + t • b + C *ᵥ v, ?_⟩
    have hKv : K *ᵥ v = n • (s • a + t • b + C *ᵥ v) := by
      rw [hK, hs, ht, smul_add, smul_add, smul_smul, smul_smul, hn]
      congr 2 <;> ring
    have := hιK v
    rw [hKv, Matrix.mulVec_smul] at this
    exact smul_right_injective _ hn0 this

/-- The reduction map `v ↦ (λ·v mod 2, μ·v mod q)`. -/
def redMap (lam mu : Fin 6 → ℤ) (q : ℕ) : (Fin 6 → ℤ) →+ ZMod 2 × ZMod q where
  toFun v := (((lam ⬝ᵥ v : ℤ) : ZMod 2), ((mu ⬝ᵥ v : ℤ) : ZMod q))
  map_zero' := by simp
  map_add' v w := by simp [dotProduct_add]

/-- `ι` as an additive map. -/
def mulVecHom (ι : Matrix (Fin 6) (Fin 6) ℤ) : (Fin 6 → ℤ) →+ (Fin 6 → ℤ) :=
  ι.mulVecLin.toAddMonoidHom

namespace TernaryGlue

variable {N : ℕ} (g : TernaryGlue N)

/-- **The image of `ι` is the kernel of the reduction map.** -/
theorem range_eq_ker : (mulVecHom g.ι).range = (redMap g.lam g.mu g.q).ker := by
  ext v
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  simp only [mulVecHom, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, redMap,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_ofNat]
  exact g.range_iff v

/-- **The image of `ι` has index `2q`** once the reduction map is onto, which two vectors with
reductions `(1, 0)` and `(0, 1)` witness. -/
theorem index_range (e f : Fin 6 → ℤ) (he : redMap g.lam g.mu g.q e = (1, 0))
    (hf : redMap g.lam g.mu g.q f = (0, 1)) :
    (mulVecHom g.ι).range.index = 2 * g.q := by
  have : NeZero g.q := ⟨g.hq.ne_zero⟩
  have hsurj : Function.Surjective (redMap g.lam g.mu g.q) := by
    rintro ⟨x, y⟩
    refine ⟨(x.val : ℤ) • e + (y.val : ℤ) • f, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, he, hf]
    ext
    · simp
    · simp
  rw [g.range_eq_ker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-! ## The bilinear form of the count -/

/-- **The bilinear form of the count**: for gluings `G i j` sharing the prime `q`, whose first
factors have counts `R₁ i` and second factors counts `R₂ j`,
`∑ᵢⱼ aᵢ bⱼ S_{G i j}(−m) = ∑_{h² ∣ m} h·ε·(∑ᵢ aᵢ R₁ᵢ)·(∑ⱼ bⱼ R₂ⱼ)` at `m/h²`. -/
theorem sum_sum_orbitalSum_eq [NeZero N] {I J : Type*} [Fintype I] [Fintype J]
    (G : I → J → TernaryGlue N) {q : ℕ} (hq : ∀ i j, (G i j).q = q)
    (R₁ : I → ℕ → ℕ) (R₂ : J → ℕ → ℕ) (h₁ : ∀ i j n, R (G i j).S₁ n = R₁ i n)
    (h₂ : ∀ i j n, R (G i j).S₂ n = R₂ j n) (a : I → ℚ) (b : J → ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ i, ∑ j, a i * b j * orbitalSum (G i j).L.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * eps q (m / h ^ 2) * (∑ i, a i * R₁ i (m / h ^ 2)) *
          (∑ j, b j * R₂ j (m / h ^ 2)) := by
  set H := (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m)
  have key : ∀ i j, a i * b j * orbitalSum (G i j).L.G (-(m : ℤ)) =
      ∑ h ∈ H, (h : ℚ) * eps q (m / h ^ 2) * (a i * R₁ i (m / h ^ 2)) *
        (b j * R₂ j (m / h ^ 2)) := by
    intro i j
    rw [(G i j).orbitalSum_eq hm, Finset.mul_sum, hq]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [h₁, h₂]
    ring
  simp only [key]
  have hin : ∀ i, ∑ j, ∑ h ∈ H, (h : ℚ) * eps q (m / h ^ 2) * (a i * R₁ i (m / h ^ 2)) *
      (b j * R₂ j (m / h ^ 2)) = ∑ h ∈ H, ∑ j, (h : ℚ) * eps q (m / h ^ 2) *
        (a i * R₁ i (m / h ^ 2)) * (b j * R₂ j (m / h ^ 2)) := fun i ↦ Finset.sum_comm
  simp only [hin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The vanishing principle, bilinear form**: if the ternary combination `∑ᵢ aᵢ R₁ᵢ` vanishes,
then `∑ᵢⱼ aᵢ bⱼ S_{G i j}(D) = 0` for every `D < 0`. -/
theorem sum_sum_orbitalSum_eq_zero [NeZero N] {I J : Type*} [Fintype I] [Fintype J]
    (G : I → J → TernaryGlue N) {q : ℕ} (hq : ∀ i j, (G i j).q = q)
    (R₁ : I → ℕ → ℕ) (R₂ : J → ℕ → ℕ) (h₁ : ∀ i j n, R (G i j).S₁ n = R₁ i n)
    (h₂ : ∀ i j n, R (G i j).S₂ n = R₂ j n) (a : I → ℚ) (b : J → ℚ)
    (hzero : ∀ n, ∑ i, a i * R₁ i n = 0) {m : ℕ} (hm : 0 < m) :
    ∑ i, ∑ j, a i * b j * orbitalSum (G i j).L.G (-(m : ℤ)) = 0 := by
  rw [sum_sum_orbitalSum_eq G hq R₁ R₂ h₁ h₂ a b hm]
  exact Finset.sum_eq_zero fun h _ ↦ by rw [hzero, mul_zero, zero_mul]

end TernaryGlue

end TauTrack.TernarySplit
