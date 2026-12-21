module

public import TauTrack.GrossZagier.Orders11
public import TauTrack.GrossZagier.HasseMinkowskiQuat
public import TauTrack.GrossZagier.QuadFieldConj
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Basic
import all TauTrack.GrossZagier.Embeddings
import all TauTrack.GrossZagier.Orders11
import Aesop.Search.Queue
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeightTunnell

/-!
# Maximal Orders, Mod-`p` Matrix Representations, and `h(B₁₁) = 2`

Part 1 of the level-11 Gross Proposition 6.4 proof (`GrossHeightPrime`):
re-exports the Hasse–Minkowski embeddings `exists_pure_im_nrd_eq_B11` and
`exists_pure_im_nrd_eq_B37`, specializes definite quaternion arithmetic and `Orders11`
connecting ideal `I₁₂` to `B₁₁ = (-1, -11)`, proves Minkowski's covolume bound and
classifies all left `O₁`-ideals into the two classes `O₁, I₁₂`
(`leftIdeal_O1_two_classes`, i.e., `h(B₁₁) = 2`), and constructs the matrix
representations `O₁ / p O₁ ≃ M₂(ZMod p)` for all primes `p ≠ 11`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeightPrime

open TauCeti
open TauTrack.GrossZagier (B11 B37 nrd ofCoord basisO1 basisO2 O1 O2 gram1 gram12)
open TauTrack.GrossZagier.QuadFieldConj (fundamentalDomain_sublattice_measure
  card_left_ideal_mat2_ne)

/-! ## Section 1: Embedding `ℚ(√D)` into `B₁₁` and `B₃₇` via Hasse–Minkowski -/

/-- For any `D < 0` fundamental with `χ_D(11) = -1`, there exists pure imaginary `δ : B11`
with `δ.re = 0` and `nrd δ = -D`. -/
theorem exists_pure_im_nrd_eq_B11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 11 = -1) :
    ∃ δ : B11, δ.re = 0 ∧ nrd δ = -D :=
  HasseMinkowskiQuat.exists_pure_im_nrd_eq_B11 hD_neg hD_fund hchi

/-- For any `D < 0` fundamental with `χ_D(37) = -1`, there exists pure imaginary `δ : B37`
with `δ.re = 0` and `nrd δ = -D`. -/
theorem exists_pure_im_nrd_eq_B37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 37 = -1) :
    ∃ δ : B37, δ.re = 0 ∧ nrd δ = -D :=
  HasseMinkowskiQuat.exists_pure_im_nrd_eq_B37 hD_neg hD_fund hchi

/-! ## Section 2: `B₁₁` Arithmetic, Connecting Ideal `I₁₂`, and `h(B₁₁) = 2` -/

export TauTrack.GrossZagier.Orders11 (basisI12_11 ofCoord_I12_11 ofCoord_I12_11_injective
  I12_11 I12_11_le_O1 O1_mul_mem_I12_11 I12_11_mul_mem_O2 mul_mem_I12_11_iff_mem_O2
  left_mul_mem_I12_11_iff_mem_O1 nrd_I12_11 ofCoord_O1_injective ofCoord_O2_injective
  star_mem_O1 star_mem_O2)

section IdealClass11

lemma mem_I12_11 {q : B11} : q ∈ I12_11 ↔ ∃ x, ofCoord basisI12_11 x = q := Iff.rfl

lemma I12_11_mul_O2 {a y : B11} (ha : a ∈ I12_11) (hy : y ∈ O2) : a * y ∈ I12_11 :=
  I12_11_mul_mem_O2 ha hy

lemma nrd_pos_B11 {x : B11} (hx : x ≠ 0) : 0 < nrd x :=
  QuadFieldConj.nrd_pos (by norm_num) (by norm_num) hx

lemma nrd_mul_B11 (a b : B11) : nrd (a * b) = nrd a * nrd b :=
  QuadFieldConj.nrd_mul a b

lemma nrd_star_B11 (x : B11) : nrd (star x) = nrd x := by simp [nrd]

abbrev invB11 (x : B11) : B11 := QuadFieldConj.invQuat x

lemma mul_invB11 {x : B11} (hx : x ≠ 0) : x * invB11 x = 1 :=
  QuadFieldConj.mul_invQuat (by norm_num) (by norm_num) hx

lemma invB11_mul {x : B11} (hx : x ≠ 0) : invB11 x * x = 1 :=
  QuadFieldConj.invQuat_mul (by norm_num) (by norm_num) hx

lemma nrd_invB11 {x : B11} (hx : x ≠ 0) : nrd (invB11 x) = (nrd x)⁻¹ :=
  QuadFieldConj.nrd_invQuat (by norm_num) (by norm_num) hx

abbrev conjB11 {x : B11} (hx : x ≠ 0) : B11 ≃ₐ[ℚ] B11 :=
  QuadFieldConj.conjQuat (by norm_num) (by norm_num) hx

lemma nrd_ofCoord_I12_11 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_11 x) =
      ((fun i ↦ (x i : ℚ)) ⬝ᵥ
        Matrix.mulVec (gram12.G.map (Int.cast : ℤ → ℚ)) (fun i ↦ (x i : ℚ))) := by
  simp [nrd, ofCoord_I12_11, gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma nrd_I12_11_even {x : B11} (hx : x ∈ I12_11) :
    ∃ k : ℤ, nrd x = 2 * k := by
  rcases hx with ⟨v, rfl⟩
  rw [nrd_ofCoord_I12_11]
  refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
    v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
  simp [gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma nrd_I12_11_ne_two {x : B11} (hx : x ∈ I12_11) : nrd x ≠ 2 := by
  rcases hx with ⟨v, rfl⟩
  rw [nrd_ofCoord_I12_11]
  have hpos : ((fun i ↦ (v i : ℚ)) ⬝ᵥ
        Matrix.mulVec (gram12.G.map (Int.cast : ℤ → ℚ)) (fun i ↦ (v i : ℚ))) =
      (4 * (v 0 + v 1 / 4 + v 2 / 2 : ℚ) ^ 2 +
      (15 / 4) * (v 1 + 2 / 15 * v 2 + 8 / 15 * v 3 : ℚ) ^ 2 +
      (44 / 15) * (v 2 + v 3 / 4 : ℚ) ^ 2 + (11 / 4) * (v 3 : ℚ) ^ 2) := by
    simp [gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hpos]
  intro heq
  have hv3 : v 3 = 0 := by
    have : (11 / 4 : ℚ) * (v 3 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + v 2 / 2 : ℚ),
        sq_nonneg (v 1 + 2 / 15 * v 2 + 8 / 15 * v 3 : ℚ),
        sq_nonneg (v 2 + v 3 / 4 : ℚ)]
    have hsq : v 3 ^ 2 ≤ 0 := by
      have : (v 3 : ℚ) ^ 2 < 1 := by linarith
      have : v 3 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv2 : v 2 = 0 := by
    rw [hv3] at heq
    have : (44 / 15 : ℚ) * (v 2 + 0 / 4 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + v 2 / 2 : ℚ),
        sq_nonneg (v 1 + 2 / 15 * v 2 + 8 / 15 * 0 : ℚ)]
    have hsq : v 2 ^ 2 ≤ 0 := by
      have : (v 2 : ℚ) ^ 2 < 1 := by linarith
      have : v 2 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv1 : v 1 = 0 := by
    rw [hv3, hv2] at heq
    have : (15 / 4 : ℚ) * (v 1 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + 0 : ℚ)]
    have hsq : v 1 ^ 2 ≤ 0 := by
      have : (v 1 : ℚ) ^ 2 < 1 := by linarith
      have : v 1 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv0 : v 0 = 0 := by
    rw [hv3, hv2, hv1] at heq
    have : (4 : ℚ) * (v 0 : ℚ) ^ 2 = 2 := by simpa using heq
    have hsq : v 0 ^ 2 ≤ 0 := by
      have : (v 0 : ℚ) ^ 2 < 1 := by linarith
      have : v 0 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  rw [hv0, hv1, hv2, hv3] at heq
  norm_num at heq

/-! ### Minkowski's bound for left `O₁`-ideals -/

private noncomputable def T11 (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 + v 2 / 2, v 1 + v 3 / 2, (Real.sqrt 11 / 2) * v 2, (Real.sqrt 11 / 2) * v 3]

private noncomputable def T11Lin : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := T11
  map_add' u v := by
    ext i; fin_cases i <;> simp [T11] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp [T11] <;> ring
  invFun w := ![w 0 - w 2 / Real.sqrt 11, w 1 - w 3 / Real.sqrt 11,
    (2 / Real.sqrt 11) * w 2, (2 / Real.sqrt 11) * w 3]
  left_inv v := by
    have hs : Real.sqrt 11 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i; fin_cases i <;> simp [T11] <;> field_simp [hs] <;> ring
  right_inv w := by
    have hs : Real.sqrt 11 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i; fin_cases i <;> simp [T11] <;> field_simp [hs] <;> ring

private lemma sum_sq_T11 (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, T11 (fun j ↦ (v j : ℝ)) i ^ 2 = (nrd (ofCoord basisO1 v) : ℝ) := by
  simp only [Fin.sum_univ_four, T11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    nrd, TauTrack.GrossZagier.ofCoord_O1]
  push_cast
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  nlinarith [h11]

private lemma det_T11_basis :
    |(Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1))).det| = 11 / 4 := by
  have hmat : Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 1/2, 0, Real.sqrt 11 / 2, 0; 0, 1/2, 0, Real.sqrt 11 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T11]
  have hdet : (Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1))).det = (11 / 4 : ℝ) := by
    rw [hmat, ← Matrix.det_transpose]
    have htri : (Matrix.transpose (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0;
        1 / 2, 0, Real.sqrt 11 / 2, 0; 0, 1 / 2, 0, Real.sqrt 11 / 2] :
        Matrix (Fin 4) (Fin 4) ℝ)).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [Fin.prod_univ_four, Fin.isValue, Matrix.transpose_apply]
    have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    calc (1 : ℝ) * 1 * (Real.sqrt 11 / 2) * (Real.sqrt 11 / 2)
        = (Real.sqrt 11 * Real.sqrt 11) / 4 := by ring
      _ = 11 / 4 := by rw [h11]
  rw [hdet, abs_of_nonneg (by norm_num)]


private def mulO1Mod (p : ℕ) (x y : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
  fun i ↦ (TauTrack.GrossZagier.mulO1 (fun j ↦ (x j).val) (fun j ↦ (y j).val) i : ZMod p)

private lemma mulO1Mod_cast (p : ℕ) [NeZero p] (x y : Fin 4 → ℤ) (i : Fin 4) :
    (TauTrack.GrossZagier.mulO1 x y i : ZMod p) =
      mulO1Mod p (fun j ↦ (x j : ZMod p)) (fun j ↦ (y j : ZMod p)) i := by
  simp only [mulO1Mod, TauTrack.GrossZagier.mulO1]
  fin_cases i <;> simp

private def mat2BasisOfO1 (p : ℕ) (inv2 a b : ZMod p) :
    Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let M0 : Matrix (Fin 2) (Fin 2) (ZMod p) := 1
  let Mi : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a, b; 11 * b, -a]
  let Mj : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; -11, 0]
  ![M0, Mi, inv2 • (M0 + Mj), inv2 • (Mi + Mi * Mj)]

private def o1ModToMat2 (p : ℕ) (inv2 a b : ZMod p) :
    (Fin 4 → ZMod p) →+ Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := ∑ i : Fin 4, x i • mat2BasisOfO1 p inv2 a b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

private lemma mulO1Mod_add_right (p : ℕ) [NeZero p] (x y₁ y₂ : Fin 4 → ZMod p) :
    mulO1Mod p x (y₁ + y₂) = mulO1Mod p x y₁ + mulO1Mod p x y₂ := by
  ext i
  simp only [Pi.add_apply, mulO1Mod, TauTrack.GrossZagier.mulO1]
  fin_cases i <;> dsimp <;> push_cast <;> simp only [ZMod.natCast_zmod_val] <;> ring

private lemma mulO1Mod_nsmul_right (p : ℕ) [NeZero p] (c : ℕ) (x y : Fin 4 → ZMod p) :
    mulO1Mod p x (c • y) = c • mulO1Mod p x y := by
  induction c with
  | zero => ext i; fin_cases i <;> simp [mulO1Mod, TauTrack.GrossZagier.mulO1]
  | succ c ih => rw [succ_nsmul, mulO1Mod_add_right, ih, succ_nsmul]

private lemma o1Mod_card_ne_of_mat2 (p : ℕ) [Fact p.Prime] (inv2 a b : ZMod p)
    (hinj : Function.Injective (o1ModToMat2 p inv2 a b))
    (hmul : ∀ i j : Fin 4, o1ModToMat2 p inv2 a b (mulO1Mod p (Pi.single i 1) (Pi.single j 1)) =
      mat2BasisOfO1 p inv2 a b i * mat2BasisOfO1 p inv2 a b j)
    (S : AddSubgroup (Fin 4 → ZMod p))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod p (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ p := by
  have hsurj : Function.Surjective (o1ModToMat2 p inv2 a b) := by
    refine (Fintype.bijective_iff_injective_and_card (o1ModToMat2 p inv2 a b)).mpr ⟨hinj, ?_⟩ |>.2
    have h1 : Fintype.card (Fin 4 → ZMod p) = p ^ 4 := by simp [ZMod.card]
    have h2 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      have : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) =
          Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
        Fintype.card_congr (Equiv.refl _)
      rw [this]; simp [ZMod.card]; ring
    rw [h1, h2]
  have hbasis : ∀ i : Fin 4, o1ModToMat2 p inv2 a b (Pi.single i 1) = mat2BasisOfO1 p inv2 a b i := by
    intro i; simp [o1ModToMat2, Pi.single_apply]
  have hmul_basis_right : ∀ i : Fin 4, ∀ y : Fin 4 → ZMod p,
      o1ModToMat2 p inv2 a b (mulO1Mod p (Pi.single i 1) y) =
        mat2BasisOfO1 p inv2 a b i * o1ModToMat2 p inv2 a b y := by
    intro i y
    have hy : y = ∑ j : Fin 4, (y j).val • Pi.single j (1 : ZMod p) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
      simp [nsmul_eq_mul]
    conv_lhs => rw [hy]
    have hsum : mulO1Mod p (Pi.single i 1) (∑ j : Fin 4, (y j).val • Pi.single j 1) =
        ∑ j : Fin 4, (y j).val • mulO1Mod p (Pi.single i 1) (Pi.single j 1) := by
      simp only [Fin.sum_univ_four, mulO1Mod_add_right, mulO1Mod_nsmul_right]
    rw [hsum, map_sum]
    conv_rhs => rw [hy, map_sum, Finset.mul_sum]
    congr 1; ext j
    simp only [map_nsmul, hmul, hbasis, mul_smul_comm]
  let J : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) := S.map (o1ModToMat2 p inv2 a b)
  have hJ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ B ∈ J, A * B ∈ J := by
    rintro A _ ⟨x, hxS, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj A
    have hg : g = ∑ i : Fin 4, (g i).val • Pi.single i (1 : ZMod p) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
      simp [nsmul_eq_mul]
    rw [hg, map_sum]
    simp only [map_nsmul, hbasis, Finset.sum_mul, smul_mul_assoc]
    refine J.sum_mem fun i _ ↦ J.nsmul_mem ?_ _
    rw [← hmul_basis_right i x]
    exact ⟨mulO1Mod p (Pi.single i 1) x, hS i x hxS, rfl⟩
  have hne := card_left_ideal_mat2_ne p J hJ
  have heq : Nat.card J = Nat.card S :=
    Nat.card_congr (AddSubgroup.equivMapOfInjective S (o1ModToMat2 p inv2 a b) hinj).symm.toEquiv
  rwa [← heq]

private lemma mulO1Mod_single (p : ℕ) [NeZero p] (hp1 : 1 < p) (i j : Fin 4) :
    mulO1Mod p (Pi.single i 1) (Pi.single j 1) =
      fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod p) := by
  have : Fact (1 < p) := ⟨hp1⟩
  ext k
  simp only [mulO1Mod]
  have hval : ∀ t s : Fin 4,
      (ZMod.val ((Pi.single t (1 : ZMod p) : Fin 4 → ZMod p) s) : ℤ) =
        (Pi.single t (1 : ℤ) : Fin 4 → ℤ) s := by
    intro t s; by_cases hs : s = t
    · subst hs
      have h1 : ZMod.val (1 : ZMod p) = 1 := by
        rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt hp1]
      simp [h1]
    · simp [hs]
  simp only [hval]

private lemma o1Mod3_hmul (i j : Fin 4) :
    o1ModToMat2 3 2 0 1
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 3)) =
      mat2BasisOfO1 3 2 0 1 i * mat2BasisOfO1 3 2 0 1 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod5_hmul (i j : Fin 4) :
    o1ModToMat2 5 3 0 2
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 5)) =
      mat2BasisOfO1 5 3 0 2 i * mat2BasisOfO1 5 3 0 2 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod7_hmul (i j : Fin 4) :
    o1ModToMat2 7 4 2 2
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 7)) =
      mat2BasisOfO1 7 4 2 2 i * mat2BasisOfO1 7 4 2 2 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod_card_ne_357 (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (S : AddSubgroup (Fin 4 → ZMod p))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod p (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ p := by
  rcases hp with rfl | rfl | rfl
  · refine o1Mod_card_ne_of_mat2 3 2 0 1 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i
      · exact (by grind : x 0 = y 0)
      · exact (by grind : x 1 = y 1)
      · exact (by grind : x 2 = y 2)
      · exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 3 (by norm_num)]
      exact o1Mod3_hmul i j
  · refine o1Mod_card_ne_of_mat2 5 3 0 2 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i <;> first | exact (by grind : x 0 = y 0) | exact (by grind : x 1 = y 1) | exact (by grind : x 2 = y 2) | exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 5 (by norm_num)]
      exact o1Mod5_hmul i j
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine o1Mod_card_ne_of_mat2 7 4 2 2 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i <;> first | exact (by grind : x 0 = y 0) | exact (by grind : x 1 = y 1) | exact (by grind : x 2 = y 2) | exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 7 (by norm_num)]
      exact o1Mod7_hmul i j

private def L0_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]}

def L1_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]}

private def L2_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]}

private def mulO1ZMod2 (x y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 1 + x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2,
    x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

private lemma mulO1Mod_two_eq (x y : Fin 4 → ZMod 2) : mulO1Mod 2 x y = mulO1ZMod2 x y := by
  revert x y; decide

private lemma o1Mod2_dec_two (v : Fin 4 → ZMod 2) (hv : v ≠ 0) :
    ¬ ∀ g : Fin 4, mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v := by
  revert v hv; decide

private lemma o1Mod2_dec_eight_ker (c' : Fin 4 → ZMod 2) (hc' : c' ≠ 0) :
    (Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ ∑ i : Fin 4, c' i * x i = 0)).card = 8 := by
  revert c' hc'; decide

private lemma o1Mod2_dec_eight_not_closed (c' : Fin 4 → ZMod 2) (hc' : c' ≠ 0) :
    ¬ ∀ x : Fin 4 → ZMod 2, (∑ i : Fin 4, c' i * x i = 0) →
      ∀ g : Fin 4, ∑ i : Fin 4, c' i * mulO1ZMod2 (Pi.single g 1) x i = 0 := by
  revert c' hc'; decide

private def inL0b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 1 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 0 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 0 && x 3 == 0)

private def inL1b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 0 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 0 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 1 && x 3 == 0)

private def inL2b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 1 && x 2 == 1 && x 3 == 0) ||
  (x 0 == 1 && x 1 == 0 && x 2 == 0 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 1 && x 3 == 1)

private def isClosed4b (v' w' : Fin 4 → ZMod 2) : Bool :=
  (List.finRange 4).all fun g ↦
    let mv := mulO1ZMod2 (Pi.single g 1) v'
    let mw := mulO1ZMod2 (Pi.single g 1) w'
    (mv == 0 || mv == v' || mv == w' || mv == v' + w') &&
    (mw == 0 || mw == v' || mw == w' || mw == v' + w')

private lemma o1Mod2_dec_four_cases_bool :
    ∀ v' w' : Fin 4 → ZMod 2,
      (v' != 0 && w' != 0 && w' != v' && isClosed4b v' w') = true →
      ((inL0b v' && inL0b w') || (inL1b v' && inL1b w') || (inL2b v' && inL2b w')) = true := by
  decide

private lemma o1Mod2_dec_four_cases (v' w' : Fin 4 → ZMod 2)
    (hv : v' ≠ 0) (hw : w' ≠ 0) (hwv : w' ≠ v')
    (hc : ∀ g : Fin 4,
      (mulO1ZMod2 (Pi.single g 1) v' = 0 ∨ mulO1ZMod2 (Pi.single g 1) v' = v' ∨
        mulO1ZMod2 (Pi.single g 1) v' = w' ∨ mulO1ZMod2 (Pi.single g 1) v' = v' + w') ∧
      (mulO1ZMod2 (Pi.single g 1) w' = 0 ∨ mulO1ZMod2 (Pi.single g 1) w' = v' ∨
        mulO1ZMod2 (Pi.single g 1) w' = w' ∨ mulO1ZMod2 (Pi.single g 1) w' = v' + w')) :
    (inL0b v' = true ∧ inL0b w' = true) ∨ (inL1b v' = true ∧ inL1b w' = true) ∨
      (inL2b v' = true ∧ inL2b w' = true) := by
  have h1 : (v' != 0 && w' != 0 && w' != v' && isClosed4b v' w') = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne]
    refine ⟨⟨⟨hv, hw⟩, hwv⟩, ?_⟩
    unfold isClosed4b
    simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, true_implies]
    intro g
    rcases hc g with ⟨h1, h2⟩
    exact ⟨by simpa [or_assoc] using h1, by simpa [or_assoc] using h2⟩
  simpa only [Bool.or_eq_true, Bool.and_eq_true, or_assoc] using o1Mod2_dec_four_cases_bool v' w' h1

private lemma o1Mod2_card_ne_two_eight (S : AddSubgroup (Fin 4 → ZMod 2))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod 2 (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ 2 ∧ Nat.card S ≠ 8 := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hcard
    have hne : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h
      have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        simp only [Subtype.ext_iff]; rw [h a ha, h b hb]
      omega
    obtain ⟨v, hvS, hv0⟩ := hne
    have hsub : ∀ g : Fin 4, mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v := by
      intro g
      have hm := hS g v hvS
      rw [mulO1Mod_two_eq] at hm
      have hcard2 : ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S).card = 2 := by
        rw [Finset.card_pair]; intro heq; exact hv0 (congrArg Subtype.val heq).symm
      have huniv : ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard2, hcard])
      have hmem : (⟨mulO1ZMod2 (Pi.single g 1) v, hm⟩ : S) ∈ ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) := by
        rw [huniv]; exact Finset.mem_univ _
      simpa [Subtype.ext_iff] using hmem
    exact o1Mod2_dec_two v hv0 hsub
  · intro hcard
    have hq_card : Fintype.card ((Fin 4 → ZMod 2) ⧸ S) = 2 := by
      have h1 : Nat.card S * S.index = Nat.card (Fin 4 → ZMod 2) :=
        AddSubgroup.card_mul_index S
      have h2 : Fintype.card ((Fin 4 → ZMod 2) ⧸ S) = S.index := by
        rw [← Nat.card_eq_fintype_card]; rfl
      have h3 : Nat.card (Fin 4 → ZMod 2) = 16 := by simp [ZMod.card]
      rw [Nat.card_eq_fintype_card, hcard] at h1
      omega
    have hq_hom : ∃ f : (Fin 4 → ZMod 2) →+ ZMod 2, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
      obtain ⟨e, he0⟩ := Fintype.exists_ne_of_one_lt_card
        (by omega : 1 < Fintype.card ((Fin 4 → ZMod 2) ⧸ S)) (0 : (Fin 4 → ZMod 2) ⧸ S)
      let g : ((Fin 4 → ZMod 2) ⧸ S) →+ ZMod 2 :=
        { toFun := fun q ↦ if q = 0 then 0 else 1
          map_zero' := by simp
          map_add' := fun a b ↦ by
            have hmem : ∀ q : (Fin 4 → ZMod 2) ⧸ S, q = 0 ∨ q = e := fun q ↦ by
              have hfin : ({0, e} : Finset _).card = 2 := Finset.card_pair he0.symm
              have hu : ({0, e} : Finset _) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hfin, hq_card])
              have : q ∈ ({0, e} : Finset _) := hu ▸ Finset.mem_univ q
              simpa using this
            rcases hmem a with rfl | ha <;> rcases hmem b with rfl | hb
            · simp
            · simp [hb, he0]
            · simp [ha, he0]
            · have hee : e + e = 0 := by
                rcases hmem (e + e) with h0 | h1
                · exact h0
                · exfalso; apply he0
                  have hsub := congrArg (· - e) h1
                  rw [add_sub_cancel_right, sub_self] at hsub
                  exact hsub
              simp [ha, hb, he0, hee]; decide }
      refine ⟨g.comp (QuotientAddGroup.mk' S), ?_, fun x hx ↦ ?_⟩
      · intro h0
        obtain ⟨x, hx_eq⟩ := QuotientAddGroup.mk'_surjective S e
        have := congrArg (fun φ ↦ φ x) h0
        simp only [AddMonoidHom.comp_apply, hx_eq,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, he0, ↓reduceIte, AddMonoidHom.zero_apply, g] at this
        exact one_ne_zero this
      · change g (QuotientAddGroup.mk x) = 0
        rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]
        exact g.map_zero
    obtain ⟨f, hf0, hfS⟩ := hq_hom
    let c : Fin 4 → ZMod 2 := fun i ↦ f (Pi.single i 1)
    have hvec : ∀ x : Fin 4 → ZMod 2,
        x = ∑ i : Fin 4, (x i).val • Pi.single i (1 : ZMod 2) := by
      intro x; ext k
      rw [Finset.sum_apply, Fin.sum_univ_four]
      fin_cases k <;> simp [nsmul_eq_mul]
    have hc0 : c ≠ 0 := by
      intro hc
      apply hf0
      refine DFunLike.ext f 0 fun x ↦ ?_
      rw [hvec x, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_nsmul, show f (Pi.single i 1) = 0 from congrFun hc i, smul_zero]
    have hfx : ∀ x : Fin 4 → ZMod 2, f x = ∑ i : Fin 4, c i * x i := by
      intro x
      conv_lhs => rw [hvec x, map_sum]
      simp only [Fin.sum_univ_four, map_nsmul]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, c]
      ring
    have hker : ∀ x : Fin 4 → ZMod 2, (∑ i : Fin 4, c i * x i = 0) → x ∈ S := by
      let K : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (fun x ↦ ∑ i : Fin 4, c i * x i = 0)
      have hK_card : K.card = 8 := o1Mod2_dec_eight_ker c hc0
      have hSK : (Finset.univ.filter (fun x ↦ x ∈ S)) ⊆ K := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, K] at hx ⊢
        rw [← hfx x]; exact hfS x hx
      have hS_card : (Finset.univ.filter (fun x ↦ x ∈ S)).card = 8 := by
        rw [← Fintype.card_subtype (fun x ↦ x ∈ S), hcard]
      have heq := Finset.eq_of_subset_of_card_le hSK (by omega)
      intro x hx
      have : x ∈ Finset.univ.filter (fun x ↦ x ∈ S) := by
        rw [heq]; simp [K, hx]
      simpa using this
    apply o1Mod2_dec_eight_not_closed c hc0
    intro x hx g
    have hxS := hker x hx
    have hgxS := hS g x hxS
    rw [← mulO1Mod_two_eq, ← hfx _]
    exact hfS _ hgxS

private lemma o1Mod2_card_four (S : AddSubgroup (Fin 4 → ZMod 2))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod 2 (Pi.single g 1) x ∈ S)
    (hcard : Nat.card S = 4) :
    (∀ x, x ∈ S ↔ x ∈ L0_mod2) ∨ (∀ x, x ∈ S ↔ x ∈ L1_mod2) ∨
      (∀ x, x ∈ S ↔ x ∈ L2_mod2) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at hcard
  have hv_ex : ∃ v ∈ S, v ≠ 0 := by
    by_contra h; push Not at h
    have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Subtype.ext_iff]; rw [h a ha, h b hb]
    omega
  obtain ⟨v, hvS, hv0⟩ := hv_ex
  have hw_ex : ∃ w ∈ S, w ≠ 0 ∧ w ≠ v := by
    by_contra h; push Not at h
    have hsub : Finset.univ ⊆ ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) := by
      rintro ⟨x, hx⟩ _
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [h x hx hx0]
    have : Fintype.card S ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega
  obtain ⟨w, hwS, hw0, hwv⟩ := hw_ex
  let T : Finset (Fin 4 → ZMod 2) := {0, v, w, v + w}
  have hT_sub : ∀ x ∈ T, x ∈ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact S.zero_mem
    · exact hvS
    · exact hwS
    · exact S.add_mem hvS hwS
  have hT_card : T.card = 4 := by
    have hvw0 : v + w ≠ 0 := by
      intro h; apply hwv
      have hvv : v + v = 0 := by ext i; exact CharTwo.add_self_eq_zero (v i)
      calc w = (v + v) + w := by rw [hvv, zero_add]
        _ = v + (v + w) := add_assoc _ _ _
        _ = v := by rw [h, add_zero]
    have hvwv : v + w ≠ v := fun h ↦ hw0 (by simpa using congrArg (· - v) h)
    have hvww : v + w ≠ w := fun h ↦ hv0 (by simpa using congrArg (· - w) h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvww.symm]
    · simp [hwv.symm, hvwv.symm]
    · simp [hv0.symm, hw0.symm, hvw0.symm]
  have hS_eq_T : ∀ x, x ∈ S ↔ x ∈ T := by
    have hS_fin : (Finset.univ.filter (fun x ↦ x ∈ S)).card = 4 := by
      rw [← Fintype.card_subtype (fun x ↦ x ∈ S), hcard]
    have hTS : T ⊆ Finset.univ.filter (fun x ↦ x ∈ S) := fun x hx ↦ by
      simp [hT_sub x hx]
    have heq := Finset.eq_of_subset_of_card_le hTS (by omega)
    intro x
    calc x ∈ S ↔ x ∈ Finset.univ.filter (fun x ↦ x ∈ S) := by simp
      _ ↔ x ∈ T := by rw [heq]
  have hclosed : ∀ g : Fin 4,
      (mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v ∨
        mulO1ZMod2 (Pi.single g 1) v = w ∨ mulO1ZMod2 (Pi.single g 1) v = v + w) ∧
      (mulO1ZMod2 (Pi.single g 1) w = 0 ∨ mulO1ZMod2 (Pi.single g 1) w = v ∨
        mulO1ZMod2 (Pi.single g 1) w = w ∨ mulO1ZMod2 (Pi.single g 1) w = v + w) := by
    intro g
    have hv' := (hS_eq_T _).mp (mulO1Mod_two_eq _ _ ▸ hS g v hvS)
    have hw' := (hS_eq_T _).mp (mulO1Mod_two_eq _ _ ▸ hS g w hwS)
    simpa [T, or_assoc] using And.intro hv' hw'
  rcases o1Mod2_dec_four_cases v w hv0 hw0 hwv hclosed with ⟨hvL, hwL⟩ | ⟨hvL, hwL⟩ | ⟨hvL, hwL⟩
  · left
    have hTL : T ⊆ L0_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL0b x = true → inL0b y = true →
          x ∈ L0_mod2 ∧ y ∈ L0_mod2 ∧ x + y ∈ L0_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L0_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L0_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]
  · right; left
    have hTL : T ⊆ L1_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL1b x = true → inL1b y = true →
          x ∈ L1_mod2 ∧ y ∈ L1_mod2 ∧ x + y ∈ L1_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L1_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L1_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]
  · right; right
    have hTL : T ⊆ L2_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL2b x = true → inL2b y = true →
          x ∈ L2_mod2 ∧ y ∈ L2_mod2 ∧ x + y ∈ L2_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L2_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L2_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]



/-! ### Minkowski's theorem and `h(B₁₁) = 2` -/

private lemma det_mulO1_left (v : Fin 4 → ℤ) :
    (Matrix.of (fun i j : Fin 4 ↦
      ((TauTrack.GrossZagier.mulO1 (Pi.single i 1) v j : ℤ) : ℝ))).det =
      (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.submatrix,
    Fin.succAbove, Matrix.det_succ_row_zero, TauTrack.GrossZagier.mulO1, nrd,
    TauTrack.GrossZagier.ofCoord_O1, Pi.single_apply]
  ring


noncomputable def coordO1Hom : (Fin 4 → ℤ) →+ O1.toAddSubgroup where
  toFun v := ⟨ofCoord basisO1 v, ⟨v, rfl⟩⟩
  map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
  map_add' a b := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring)

noncomputable def coordO1Equiv : (Fin 4 → ℤ) ≃+ O1.toAddSubgroup :=
  AddEquiv.ofBijective coordO1Hom
    ⟨fun _ _ h ↦ ofCoord_O1_injective (congrArg Subtype.val h),
     fun ⟨_, ⟨v, rfl⟩⟩ ↦ ⟨v, rfl⟩⟩

private def leftMulO1Hom (v : Fin 4 → ℤ) : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun u := TauTrack.GrossZagier.mulO1 u v
  map_zero' := by ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1]
  map_add' u₁ u₂ := by ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1] <;> ring

private lemma leftMulO1Hom_eq (u v : Fin 4 → ℤ) :
    ofCoord basisO1 (leftMulO1Hom v u) = ofCoord basisO1 u * ofCoord basisO1 v :=
  (TauTrack.GrossZagier.ofCoord_mul_O1 u v).symm

private lemma leftMulO1Hom_injective {v : Fin 4 → ℤ} (hv : v ≠ 0) :
    Function.Injective (leftMulO1Hom v) := by
  intro u₁ u₂ h
  have hx : ofCoord basisO1 v ≠ 0 := fun h0 ↦
    hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
  have h1 : ofCoord basisO1 u₁ * ofCoord basisO1 v = ofCoord basisO1 u₂ * ofCoord basisO1 v := by
    rw [← leftMulO1Hom_eq, ← leftMulO1Hom_eq, h]
  have h2 : (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) * ofCoord basisO1 v = 0 := by
    rw [sub_mul, h1, sub_self]
  have h3 : nrd (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) * nrd (ofCoord basisO1 v) = 0 := by
    rw [← nrd_mul_B11, h2]; simp [nrd]
  have hn : nrd (ofCoord basisO1 v) ≠ 0 := ne_of_gt (nrd_pos_B11 hx)
  have hnu : nrd (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) = 0 := by
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact h0
    · exact absurd h0 hn
  have hdiff : ofCoord basisO1 u₁ - ofCoord basisO1 u₂ = 0 := by
    by_contra hne
    exact absurd hnu (ne_of_gt (nrd_pos_B11 hne))
  exact ofCoord_O1_injective (sub_eq_zero.mp hdiff)

private lemma minkowski_O1 (I : AddSubgroup B11) (hI_le : I ≤ O1.toAddSubgroup)
    (hI_mul : ∀ r ∈ O1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    let I_coord : AddSubgroup (Fin 4 → ℤ) :=
      (I.addSubgroupOf O1.toAddSubgroup).map coordO1Equiv.symm.toAddMonoidHom
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧ ofCoord basisO1 v ∈ I ∧
      (leftMulO1Hom v).range.relIndex I_coord < 9 := by
  intro I_coord
  have hI_ne' : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    apply hI_ne; ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ h x hx, fun h0 ↦ h0 ▸ I.zero_mem⟩
  obtain ⟨x₀, hx₀I, hx₀0⟩ := hI_ne'
  obtain ⟨v₀, hv₀_eq⟩ := (show x₀ ∈ O1 from hI_le hx₀I)
  have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hx₀0 (by
    rw [← hv₀_eq, h0]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
  have hv₀_mem : v₀ ∈ I_coord := by
    refine ⟨⟨x₀, hI_le hx₀I⟩, hx₀I, ?_⟩
    apply coordO1Equiv.injective
    simp [coordO1Equiv, coordO1Hom, hv₀_eq]
  let intToReal : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) :=
    { toFun := fun v i ↦ (v i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let embed : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) := T11Lin.toAddMonoidHom.comp intToReal
  have hembed_inj : Function.Injective embed := by
    intro a b h
    have h1 : intToReal a = intToReal b := T11Lin.injective h
    ext i
    have hi : (a i : ℝ) = (b i : ℝ) := congrFun h1 i
    exact_mod_cast hi
  let L₀ : AddSubgroup (Fin 4 → ℝ) := AddSubgroup.map embed ⊤
  let b₀ : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    (Pi.basisFun ℝ (Fin 4)).map T11Lin
  have hb₀_apply : ∀ i, b₀ i = T11 (Pi.single i 1) := fun i ↦ by
    simp [b₀, T11Lin]
  have hL₀_span : L₀ = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b₀)) := by
    ext y
    simp only [L₀, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
      Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hb₀_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      have hv : intToReal v = ∑ i : Fin 4, v i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hv, map_sum, map_zsmul]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hc : intToReal c = ∑ i : Fin 4, c i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hc, map_sum, map_zsmul]
      rfl
  let F₀ := ZSpan.fundamentalDomain b₀
  have : Countable L₀ := by
    have : Countable (⊤ : AddSubgroup (Fin 4 → ℤ)) := inferInstance
    exact Function.Surjective.countable (f := fun u : (⊤ : AddSubgroup (Fin 4 → ℤ)) ↦
      (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : L₀)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hF₀ : MeasureTheory.IsAddFundamentalDomain L₀ F₀ := by
    rw [hL₀_span]; exact ZSpan.isAddFundamentalDomain b₀ MeasureTheory.volume
  have hvol₀ : MeasureTheory.volume F₀ = ENNReal.ofReal (11 / 4) := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b₀ = Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) := by
      ext i j; simp [hb₀_apply]
    rw [hmat, det_T11_basis]
  have hsub_le : ∀ v ∈ I_coord, (leftMulO1Hom v).range ≤ I_coord := by
    intro v hv y hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨⟨x, hxO1⟩, hxI, hxv⟩ := hv
    have hxv' : ofCoord basisO1 v = x := by
      have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxv
      simpa [coordO1Equiv, coordO1Hom] using this.symm
    refine ⟨⟨ofCoord basisO1 (leftMulO1Hom v u), ⟨leftMulO1Hom v u, rfl⟩⟩, ?_, ?_⟩
    · change ofCoord basisO1 (leftMulO1Hom v u) ∈ I
      rw [leftMulO1Hom_eq, hxv']
      exact hI_mul (ofCoord basisO1 u) ⟨u, rfl⟩ x hxI
    · exact coordO1Equiv.symm_apply_eq.mpr rfl
  have hfinite_of_le_nsmul : ∀ (L : AddSubgroup (Fin 4 → ℤ)) (d : ℕ), 0 < d →
      (∀ u : Fin 4 → ℤ, d • u ∈ L) → L.FiniteIndex := by
    intro L d hd hdu
    have : NeZero d := ⟨hd.ne'⟩
    let f : (Fin 4 → ZMod d) → ((Fin 4 → ℤ) ⧸ L) := fun r ↦
      QuotientAddGroup.mk' L (fun i ↦ (r i).val)
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L q
      refine ⟨fun i ↦ (u i : ZMod d), ?_⟩
      dsimp only [f]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hdiff : (-(fun i ↦ ((u i : ZMod d).val : ℤ)) + u) =
          d • (fun i ↦ (u i - ((u i : ZMod d).val : ℤ)) / (d : ℤ)) := by
        ext i
        have hdvd : (d : ℤ) ∣ u i - ((u i : ZMod d).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
        rw [Int.mul_ediv_cancel' hdvd]
        ring
      rw [hdiff]
      exact hdu _
    have : Finite ((Fin 4 → ℤ) ⧸ L) := Finite.of_surjective f hsurj
    exact ⟨Nat.card_pos.ne'⟩
  have hstar_O1 : ∀ u : Fin 4 → ℤ, ∃ u' : Fin 4 → ℤ,
      ofCoord basisO1 u' = star (ofCoord basisO1 u) := by
    intro u
    refine ⟨![u 0 + u 2, -u 1, -u 2, -u 3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hrange_fin : ∀ v : Fin 4 → ℤ, v ≠ 0 → (leftMulO1Hom v).range.FiniteIndex := by
    intro v hv
    have hx0 : ofCoord basisO1 v ≠ 0 := fun h0 ↦
      hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
    have hn_pos : 0 < nrd (ofCoord basisO1 v) := nrd_pos_B11 hx0
    have hn_int : ∃ d : ℕ, 0 < d ∧ (nrd (ofCoord basisO1 v) : ℚ) = d := by
      have heven : ∃ m : ℤ, 2 * nrd (ofCoord basisO1 v) = 2 * m := by
        refine ⟨v 0 ^ 2 + v 1 ^ 2 + 3 * v 2 ^ 2 + 3 * v 3 ^ 2 + v 0 * v 2 + v 1 * v 3, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      obtain ⟨m, hm⟩ := heven
      have hnm : nrd (ofCoord basisO1 v) = m := by linarith
      have hm_pos : 0 < m := by exact_mod_cast hnm ▸ hn_pos
      refine ⟨m.toNat, Int.lt_toNat.mpr hm_pos, ?_⟩
      rw [hnm]; exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
    obtain ⟨d, hd, hnd⟩ := hn_int
    refine hfinite_of_le_nsmul _ d hd fun u ↦ ?_
    obtain ⟨vs, hvs⟩ := hstar_O1 v
    refine ⟨TauTrack.GrossZagier.mulO1 u vs, ?_⟩
    apply ofCoord_O1_injective
    have hsq : star (ofCoord basisO1 v) * ofCoord basisO1 v =
        ⟨nrd (ofCoord basisO1 v), 0, 0, 0⟩ := by
      ext <;> simp [nrd] <;> ring
    rw [leftMulO1Hom_eq, ← TauTrack.GrossZagier.ofCoord_mul_O1, hvs, mul_assoc, hsq]
    have hnd' : (nrd (ofCoord basisO1 v) : ℚ) = (d : ℚ) := hnd
    rw [hnd']
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hcard_map_embed : ∀ K : AddSubgroup (Fin 4 → ℤ),
      let K_real : AddSubgroup (Fin 4 → ℝ) := K.map embed
      Nat.card (L₀ ⧸ K_real.addSubgroupOf L₀) = Nat.card ((Fin 4 → ℤ) ⧸ K) := by
    intro K K_real
    let φ : (Fin 4 → ℤ) →+ (L₀ ⧸ K_real.addSubgroupOf L₀) :=
      (QuotientAddGroup.mk' (K_real.addSubgroupOf L₀)).comp
        ({ toFun := fun u ↦ ⟨embed u, ⟨u, AddSubgroup.mem_top _, rfl⟩⟩
           map_zero' := Subtype.ext embed.map_zero
           map_add' := fun a b ↦ Subtype.ext (embed.map_add a b) } : (Fin 4 → ℤ) →+ L₀)
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, ⟨u, _, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (K_real.addSubgroupOf L₀) q
      exact ⟨u, rfl⟩
    have hφ_ker : φ.ker = K := by
      ext u
      simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, K_real, AddSubgroup.mem_map]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ hembed_inj hwe ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rw [← hφ_ker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).symm
  have hrange_index : ∀ v : Fin 4 → ℤ, v ≠ 0 →
      (leftMulO1Hom v).range.FiniteIndex ∧
      ((leftMulO1Hom v).range.index : ℝ) = (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
    intro v hv
    have hfin := hrange_fin v hv
    refine ⟨hfin, ?_⟩
    let Mv : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of (fun i j : Fin 4 ↦ ((TauTrack.GrossZagier.mulO1 (Pi.single i 1) v j : ℤ) : ℝ))
    have hdet_Mv : Mv.det = (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := det_mulO1_left v
    have hdet_ne : Mv.det ≠ 0 := by
      rw [hdet_Mv]
      have hx : ofCoord basisO1 v ≠ 0 := fun h0 ↦
        hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
      exact pow_ne_zero 2 (by exact_mod_cast ne_of_gt (nrd_pos_B11 hx))
    let Mv_equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      (Matrix.toLin' (Matrix.transpose Mv)).equivOfDetNeZero
        (by rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hdet_ne)
    let bv : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map (Mv_equiv.trans T11Lin)
    have hbv_apply : ∀ i : Fin 4, bv i = embed (leftMulO1Hom v (Pi.single i 1)) := fun i ↦ by
      simp only [bv, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply, Mv_equiv,
        embed, AddMonoidHom.coe_comp, Function.comp_apply, leftMulO1Hom]
      change T11Lin (Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1)) =
        T11Lin (intToReal (TauTrack.GrossZagier.mulO1 (Pi.single i 1) v))
      congr 1; ext j
      simp [Mv, Matrix.mulVec_single, intToReal]
    let Lv_real : AddSubgroup (Fin 4 → ℝ) := (leftMulO1Hom v).range.map embed
    have : Countable Lv_real :=
      Function.Surjective.countable (f := fun u : (leftMulO1Hom v).range ↦
        (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : Lv_real)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hLv_span : Lv_real = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range bv)) := by
      ext y
      simp only [Lv_real, AddSubgroup.mem_map, AddMonoidHom.mem_range,
        Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hbv_apply]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨u, ?_⟩
        have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        have hsum_eq : ∑ x : Fin 4, u x • embed ((leftMulO1Hom v) (Pi.single x 1)) =
            embed (∑ x : Fin 4, u x • (leftMulO1Hom v) (Pi.single x 1)) := by
          rw [map_sum]; simp only [map_zsmul]
        rw [hsum_eq]
        congr 1
        conv_rhs => rw [hu, map_sum]
        simp only [map_zsmul]
      · rintro ⟨c, rfl⟩
        refine ⟨leftMulO1Hom v c, ⟨c, rfl⟩, ?_⟩
        have hc : c = ∑ i : Fin 4, c i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        conv_lhs => rw [hc, map_sum, map_sum]
        simp only [map_zsmul]
    let Fv := ZSpan.fundamentalDomain bv
    have hFv : MeasureTheory.IsAddFundamentalDomain Lv_real Fv := by
      rw [hLv_span]; exact ZSpan.isAddFundamentalDomain bv MeasureTheory.volume
    have hvol_v : MeasureTheory.volume Fv = ENNReal.ofReal ((nrd (ofCoord basisO1 v) : ℝ) ^ 2 * (11 / 4)) := by
      rw [ZSpan.volume_fundamentalDomain]
      have hmat_bv : Matrix.of bv = Mv * Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) := by
        ext i j
        simp only [Matrix.of_apply, bv, Module.Basis.map_apply, Pi.basisFun_apply,
          LinearEquiv.trans_apply, Mv_equiv, T11Lin, LinearEquiv.coe_mk, Matrix.mul_apply]
        change T11 (Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1)) j = _
        have hcol : Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1) = fun k ↦ Mv i k := by
          ext k; simp [Matrix.mulVec_single]
        rw [hcol]
        fin_cases j <;> simp [T11, Fin.sum_univ_four] <;> ring
      rw [hmat_bv, Matrix.det_mul, abs_mul, hdet_Mv, det_T11_basis,
        abs_of_nonneg (sq_nonneg _)]
    have hLv_le : Lv_real ≤ L₀ := by
      rintro _ ⟨u, _, rfl⟩; exact ⟨u, AddSubgroup.mem_top _, rfl⟩
    have hcard_eq : Nat.card (L₀ ⧸ Lv_real.addSubgroupOf L₀) = (leftMulO1Hom v).range.index :=
      hcard_map_embed (leftMulO1Hom v).range
    have : Finite (L₀ ⧸ Lv_real.addSubgroupOf L₀) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact Nat.card_pos.ne')
    have hsub := fundamentalDomain_sublattice_measure hFv hF₀ hLv_le
    rw [hvol_v, hvol₀, hcard_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsub
    have hreal := ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity) |>.mp hsub
    linarith
  have : (leftMulO1Hom v₀).range.FiniteIndex := (hrange_index v₀ hv₀0).1
  have hLv₀_le : (leftMulO1Hom v₀).range ≤ I_coord := hsub_le v₀ hv₀_mem
  have : I_coord.FiniteIndex := AddSubgroup.finiteIndex_of_le hLv₀_le
  let k : ℕ := I_coord.index
  have hk_pos : 0 < k := Nat.card_pos
  have hfinrank : Module.finrank ℤ I_coord.toIntSubmodule = 4 := by
    have hle : Module.finrank ℤ I_coord.toIntSubmodule ≤ 4 := by
      simpa using Submodule.finrank_le I_coord.toIntSubmodule
    have hge : 4 ≤ Module.finrank ℤ I_coord.toIntSubmodule := by
      let f : (Fin 4 → ℤ) →ₗ[ℤ] I_coord.toIntSubmodule :=
        { toFun := fun u ↦ ⟨leftMulO1Hom v₀ u, hLv₀_le ⟨u, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext ((leftMulO1Hom v₀).map_add a b)
          map_smul' := fun c a ↦ Subtype.ext (by
            change leftMulO1Hom v₀ (c • a) = c • leftMulO1Hom v₀ a
            ext i; fin_cases i <;> simp [leftMulO1Hom, TauTrack.GrossZagier.mulO1] <;> ring) }
      have hfinj : Function.Injective f := fun a b h ↦
        leftMulO1Hom_injective hv₀0 (congrArg Subtype.val h)
      simpa using LinearMap.finrank_le_finrank_of_injective hfinj
    omega
  let bI : Module.Basis (Fin 4) ℤ I_coord.toIntSubmodule :=
    (Module.Free.chooseBasis ℤ I_coord.toIntSubmodule).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]))
  let bI_real : Fin 4 → (Fin 4 → ℝ) := fun i ↦ embed (bI i : Fin 4 → ℤ)
  have hbI_top : ⊤ ≤ Submodule.span ℝ (Set.range bI_real) := by
    intro y _
    have hy_span : y ∈ Submodule.span ℝ (Set.range b₀) := by simp [b₀.span_eq]
    refine Submodule.span_le.mpr ?_ hy_span
    rintro _ ⟨i, rfl⟩
    have hki : k • (Pi.single i 1 : Fin 4 → ℤ) ∈ I_coord :=
      I_coord.nsmul_index_mem (Pi.single i 1)
    have hki_sub : (⟨k • (Pi.single i 1 : Fin 4 → ℤ), hki⟩ : I_coord.toIntSubmodule) ∈
        Submodule.span ℤ (Set.range bI) := bI.mem_span _
    rw [Submodule.mem_span_range_iff_exists_fun] at hki_sub
    obtain ⟨c, hc⟩ := hki_sub
    have hc_val : k • (Pi.single i 1 : Fin 4 → ℤ) = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
      have := congrArg Subtype.val hc
      simpa using this.symm
    have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
      have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
        ext t; simp [intToReal]
      change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
      rw [h1, map_smul]
    have hem_val : (k : ℝ) • b₀ i = ∑ j : Fin 4, (c j : ℝ) • bI_real j := by
      have h1 := congrArg embed hc_val
      have h2 : embed (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • b₀ i := by
        have h3 : intToReal (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • (Pi.single i 1 : Fin 4 → ℝ) := by
          ext t; by_cases ht : t = i <;> simp [intToReal, ht]
        change T11Lin (intToReal (k • (Pi.single i 1 : Fin 4 → ℤ))) = (k : ℝ) • b₀ i
        rw [h3, map_smul, hb₀_apply]; rfl
      rw [h2, map_sum] at h1
      simp_rw [hlin] at h1
      exact h1
    have hmem_sum : ∑ j : Fin 4, (c j : ℝ) • bI_real j ∈ Submodule.span ℝ (Set.range bI_real) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hem_val] at hmem_sum
    exact (Submodule.smul_mem_iff _ (by positivity : (k : ℝ) ≠ 0)).mp hmem_sum
  let b_real : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hbI_top (by simp)) hbI_top
  let LI_real : AddSubgroup (Fin 4 → ℝ) := I_coord.map embed
  have : Countable LI_real :=
    Function.Surjective.countable (f := fun u : I_coord ↦
      (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : LI_real)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hLI_span : LI_real = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b_real)) := by
    ext y
    simp only [LI_real, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨u, huI, rfl⟩
      have hu_span : (⟨u, huI⟩ : I_coord.toIntSubmodule) ∈ Submodule.span ℤ (Set.range bI) :=
        bI.mem_span _
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
      obtain ⟨c, hc⟩ := hu_span
      have hc_val : u = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
        simpa using (congrArg Subtype.val hc).symm
      refine ⟨c, ?_⟩
      have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
        have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
          ext i; simp [intToReal]
        change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
        rw [h1, map_smul]
      rw [hc_val, map_sum]
      simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (c j) _).symm
    · rintro ⟨c, rfl⟩
      have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
        have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
          ext i; simp [intToReal]
        change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
        rw [h1, map_smul]
      refine ⟨∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ),
        I_coord.sum_mem fun j _ ↦ I_coord.zsmul_mem (bI j).2 _, ?_⟩
      rw [map_sum]
      simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ Int.cast_smul_eq_zsmul ℝ (c j) _
  let FI := ZSpan.fundamentalDomain b_real
  have hFI : MeasureTheory.IsAddFundamentalDomain LI_real FI := by
    rw [hLI_span]; exact ZSpan.isAddFundamentalDomain b_real MeasureTheory.volume
  have hLI_le : LI_real ≤ L₀ := by
    rintro _ ⟨u, _, rfl⟩; exact ⟨u, AddSubgroup.mem_top _, rfl⟩
  have hvol_I : MeasureTheory.volume FI = ENNReal.ofReal ((k : ℝ) * (11 / 4)) := by
    have hcard_eq : Nat.card (L₀ ⧸ LI_real.addSubgroupOf L₀) = k :=
      hcard_map_embed I_coord
    have : Finite (L₀ ⧸ LI_real.addSubgroupOf L₀) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact hk_pos.ne')
    have hsub := fundamentalDomain_sublattice_measure hFI hF₀ hLI_le
    rw [hsub, hcard_eq, hvol₀, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Apply Minkowski's theorem to the Euclidean ball of radius R
  let R : ℝ := Real.sqrt (Real.sqrt (88.5 * (k : ℝ) / Real.pi ^ 2))
  have hR_pos : 0 < R := by positivity
  let s : Set (Fin 4 → ℝ) := (WithLp.equiv 2 (Fin 4 → ℝ)) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨-y, ?_, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hy
  have hs_conv : Convex ℝ s :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) R).linear_image
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  have hs_vol : MeasureTheory.volume s = ENNReal.ofReal (R ^ 4 * Real.pi ^ 2 / 2) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hs_eq : s = (WithLp.toLp 2 (V := Fin 4 → ℝ)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R := by
      ext x
      simp only [s, Set.mem_image, Metric.mem_ball, dist_zero_right, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
    rw [hs_eq, hmp.measure_preimage (measurableSet_ball.nullMeasurableSet)]
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
      norm_num [Real.Gamma_nat_eq_factorial]
    rw [hG, ← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi]; ring
  have hR4 : R ^ 4 = 88.5 * (k : ℝ) / Real.pi ^ 2 := by
    have h1 : R ^ 2 = Real.sqrt (88.5 * (k : ℝ) / Real.pi ^ 2) :=
      Real.sq_sqrt (by positivity)
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = 88.5 * (k : ℝ) / Real.pi ^ 2 := by rw [h1, Real.sq_sqrt (by positivity)]
  have hmink_ineq : MeasureTheory.volume FI * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < MeasureTheory.volume s := by
    rw [hvol_I, hs_vol, hR4, Module.finrank_fin_fun]
    have h1 : (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    calc (k : ℝ) * (11 / 4) * 16 = 44 * k := by ring
      _ < 44.25 * k := by nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
      _ = 88.5 * k / Real.pi ^ 2 * Real.pi ^ 2 / 2 := by field_simp [hpi0]; ring
  obtain ⟨y, hy0, hys⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hFI hs_symm hs_conv hmink_ineq
  obtain ⟨v, hvI, hvy⟩ := y.2
  have hv0 : v ≠ 0 := by
    intro h0; apply hy0; ext1
    rw [← hvy, h0, map_zero]; rfl
  obtain ⟨z, hz_ball, hz_eq⟩ := hys
  have hz_norm : ∑ i : Fin 4, (z i) ^ 2 < R ^ 2 := by
    have hlt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    have hsq : ‖z‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hlt
    simpa [EuclideanSpace.norm_sq_eq] using hsq
  have hvy_eq : embed v = WithLp.equiv 2 (Fin 4 → ℝ) z := hvy.trans hz_eq.symm
  have hnrd_lt : (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < 9 * (k : ℝ) := by
    have hsum_eq : (nrd (ofCoord basisO1 v) : ℝ) = ∑ i : Fin 4, (z i) ^ 2 := by
      rw [← sum_sq_T11 v]
      congr 1; ext i
      have hi : T11 (fun j ↦ (v j : ℝ)) i = z.ofLp i := congrFun hvy_eq i
      rw [hi]
    have hnrd_lt_R2 : (nrd (ofCoord basisO1 v) : ℝ) < R ^ 2 := hsum_eq ▸ hz_norm
    have hnrd_nonneg : 0 ≤ (nrd (ofCoord basisO1 v) : ℝ) := by
      exact_mod_cast (nrd_pos_B11 fun h0 ↦ hv0 (ofCoord_O1_injective
        (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))).le
    have hsq : (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < R ^ 4 := by
      calc (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < (R ^ 2) ^ 2 :=
            sq_lt_sq' (by linarith) hnrd_lt_R2
        _ = R ^ 4 := by ring
    rw [hR4] at hsq
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_sq : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h88 : 88.5 * (k : ℝ) / Real.pi ^ 2 < 9 * (k : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
    exact lt_trans hsq h88
  have hrel : (leftMulO1Hom v).range.relIndex I_coord < 9 := by
    have hmul : (leftMulO1Hom v).range.relIndex I_coord * k = (leftMulO1Hom v).range.index :=
      AddSubgroup.relIndex_mul_index (hsub_le v hvI)
    have hmul_real : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) * k =
        (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
      rw [← (hrange_index v hv0).2, ← hmul, Nat.cast_mul]
    have hlt_real : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) * k < 9 * k :=
      hmul_real.symm ▸ hnrd_lt
    have hlt_rel : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) < 9 :=
      lt_of_mul_lt_mul_right hlt_real (Nat.cast_nonneg k)
    exact_mod_cast hlt_rel
  obtain ⟨⟨x, hxO1⟩, hxI, hxv⟩ := hvI
  have hxv' : ofCoord basisO1 v = x := by
    have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxv
    simpa [coordO1Equiv, coordO1Hom] using this.symm
  exact ⟨v, hv0, hxv' ▸ hxI, hrel⟩

private lemma mulO1_mod_two (a b : Fin 4 → ℤ) (i : Fin 4) :
    ((TauTrack.GrossZagier.mulO1 a b i : ℤ) : ZMod 2) =
      mulO1ZMod2 (fun j ↦ (a j : ZMod 2)) (fun j ↦ (b j : ZMod 2)) i := by
  have h3 : (3 : ZMod 2) = 1 := by decide
  fin_cases i <;>
    simp [TauTrack.GrossZagier.mulO1, mulO1ZMod2, h3, sub_eq_add_neg, CharTwo.neg_eq]

lemma mem_I12_11_iff_mod2 (u : Fin 4 → ℤ) :
    ofCoord basisO1 u ∈ I12_11 ↔ (fun i ↦ (u i : ZMod 2)) ∈ L1_mod2 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ofCoord basisO1 ![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2] =
        ofCoord basisO1 u := by
      rw [← hx]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, ofCoord_I12_11] <;> ring
    have hu := ofCoord_O1_injective hx'
    rw [← hu]
    have hvec : (fun i ↦ ((![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2] i : ℤ) : ZMod 2)) =
        ![(x 1 : ZMod 2) + (x 2 : ZMod 2), (x 1 : ZMod 2) + (x 2 : ZMod 2),
          -(x 1 : ZMod 2), -(x 2 : ZMod 2)] := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      ext i; fin_cases i <;> simp [h2]
    rw [hvec]
    have hdec : ∀ a b : ZMod 2, ![a + b, a + b, -a, -b] ∈ L1_mod2 := by decide
    exact hdec (x 1 : ZMod 2) (x 2 : ZMod 2)
  · intro hu
    have hdec : ∀ w ∈ L1_mod2, w 0 + w 2 + w 3 = 0 ∧ w 1 + w 2 + w 3 = 0 := by decide
    obtain ⟨h0, h1⟩ := hdec _ hu
    have hd0 : (2 : ℤ) ∣ u 0 + u 2 + u 3 := by
      change ((2 : ℕ) : ℤ) ∣ u 0 + u 2 + u 3
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_add]; exact h0
    have hd1 : (2 : ℤ) ∣ u 1 + u 2 + u 3 := by
      change ((2 : ℕ) : ℤ) ∣ u 1 + u 2 + u 3
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_add]; exact h1
    refine ⟨![(u 0 + u 2 + u 3) / 2, -u 2, -u 3, (u 1 + u 2 + u 3) / 2], ?_⟩
    have hx0 : 2 * ((u 0 + u 2 + u 3) / 2) = u 0 + u 2 + u 3 := Int.mul_ediv_cancel' hd0
    have hx3 : 2 * ((u 1 + u 2 + u 3) / 2) = u 1 + u 2 + u 3 := Int.mul_ediv_cancel' hd1
    have hx0q : (2 : ℚ) * (((u 0 + u 2 + u 3) / 2 : ℤ) : ℚ) = u 0 + u 2 + u 3 := by
      exact_mod_cast hx0
    have hx3q : (2 : ℚ) * (((u 1 + u 2 + u 3) / 2 : ℤ) : ℚ) = u 1 + u 2 + u 3 := by
      exact_mod_cast hx3
    ext <;> simp only [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Int.cast_neg] <;> linarith

private lemma mem_O1_mul_g0_iff_mod2 (u : Fin 4 → ℤ) :
    (∃ r ∈ O1, r * ofCoord basisO1 ![1, 1, 0, 0] = ofCoord basisO1 u) ↔
      (fun i ↦ (u i : ZMod 2)) ∈ L0_mod2 := by
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, hr⟩
    rw [TauTrack.GrossZagier.ofCoord_mul_O1] at hr
    have hu := ofCoord_O1_injective hr
    rw [← hu]
    have hvec : (fun i ↦ ((TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i : ℤ) : ZMod 2)) =
        mulO1ZMod2 (fun j ↦ (r j : ZMod 2)) ![1, 1, 0, 0] := by
      ext i; exact mulO1_mod_two r ![1, 1, 0, 0] i
    rw [hvec]
    have hdec : ∀ x : Fin 4 → ZMod 2, mulO1ZMod2 x ![1, 1, 0, 0] ∈ L0_mod2 := by decide
    exact hdec _
  · intro hu
    have hdec : ∀ w ∈ L0_mod2, ∃ x : Fin 4 → ZMod 2, mulO1ZMod2 x ![1, 1, 0, 0] = w := by decide
    obtain ⟨x, hx⟩ := hdec _ hu
    let r : Fin 4 → ℤ := fun i ↦ ((x i).val : ℤ)
    have hdiff : ∀ i : Fin 4, (2 : ℤ) ∣ u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i := by
      intro i
      change ((2 : ℕ) : ℤ) ∣ u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      rw [mulO1_mod_two]
      have hrx : (fun j ↦ ((r j : ℤ) : ZMod 2)) = x := by
        ext j; simp [r]
      have h10 : (fun j ↦ ((![1, 1, 0, 0] j : ℤ) : ZMod 2)) = ![1, 1, 0, 0] := by decide
      rw [hrx, h10, hx, sub_self]
    let d : Fin 4 → ℤ := fun i ↦ (u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i) / 2
    let r' : Fin 4 → ℤ := r + TauTrack.GrossZagier.mulO1 d ![1, -1, 0, 0]
    refine ⟨ofCoord basisO1 r', ⟨r', rfl⟩, ?_⟩
    rw [TauTrack.GrossZagier.ofCoord_mul_O1]
    congr 1
    ext i
    have hd2 : 2 * d i = u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i :=
      Int.mul_ediv_cancel' (hdiff i)
    have hmul_eq : TauTrack.GrossZagier.mulO1 r' ![1, 1, 0, 0] i =
        TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i + 2 * d i := by
      fin_cases i <;>
        dsimp [r', TauTrack.GrossZagier.mulO1] <;> ring
    rw [hmul_eq, hd2]; ring

private lemma mem_I12_11_mul_i_iff_mod2 (u : Fin 4 → ℤ) :
    (∃ y ∈ I12_11, y * ofCoord basisO1 ![0, 1, 0, 0] = ofCoord basisO1 u) ↔
      (fun i ↦ (u i : ZMod 2)) ∈ L2_mod2 := by
  have hi2 : ofCoord basisO1 ![0, 1, 0, 0] * ofCoord basisO1 ![0, 1, 0, 0] = -1 := by
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
  have hiff : (∃ y ∈ I12_11, y * ofCoord basisO1 ![0, 1, 0, 0] = ofCoord basisO1 u) ↔
      ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) ∈ I12_11 := by
    constructor
    · rintro ⟨y, hy, hyu⟩
      have hy_eq : y = -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by
        calc y = y * (ofCoord basisO1 ![0, 1, 0, 0] * ofCoord basisO1 ![0, 1, 0, 0]) * (-1) := by
                rw [hi2, mul_neg_one, mul_neg_one, neg_neg]
          _ = -((y * ofCoord basisO1 ![0, 1, 0, 0]) * ofCoord basisO1 ![0, 1, 0, 0]) := by
                rw [mul_neg_one, ← mul_assoc]
          _ = -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by rw [hyu]
      rw [TauTrack.GrossZagier.ofCoord_mul_O1] at hy_eq
      have hneg : ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) =
          -ofCoord basisO1 (TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) := by
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      rw [hneg, ← hy_eq]; exact hy
    · intro hmem
      refine ⟨ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]), hmem, ?_⟩
      have hneg : ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) =
          -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by
        rw [TauTrack.GrossZagier.ofCoord_mul_O1]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      rw [hneg, neg_mul, mul_assoc, hi2, mul_neg_one, neg_neg]
  rw [hiff, mem_I12_11_iff_mod2]
  have hvec : (fun i ↦ (((-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) i : ℤ) : ZMod 2)) =
      mulO1ZMod2 (fun j ↦ (u j : ZMod 2)) ![0, 1, 0, 0] := by
    ext i
    change ((-(TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0] i) : ℤ) : ZMod 2) = _
    rw [Int.cast_neg, CharTwo.neg_eq, mulO1_mod_two]; rfl
  rw [hvec]
  have hdec : ∀ x : Fin 4 → ZMod 2, (mulO1ZMod2 x ![0, 1, 0, 0] ∈ L1_mod2 ↔ x ∈ L2_mod2) := by
    decide
  exact hdec _

private def modP (p : ℕ) : (Fin 4 → ℤ) →+ (Fin 4 → ZMod p) where
  toFun u i := (u i : ZMod p)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

private lemma ker_modP (p : ℕ) (_hp : 0 < p) :
    (modP p).ker = (nsmulAddMonoidHom p).range := by
  ext u
  simp only [AddMonoidHom.mem_ker, modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · intro hu
    have hdvd : ∀ i : Fin 4, (p : ℤ) ∣ u i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hu i
    refine ⟨fun i ↦ u i / (p : ℤ), ?_⟩
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [mul_comm, Int.ediv_mul_cancel (hdvd i)]
  · rintro ⟨w, rfl⟩
    ext i
    simp

private lemma map_modP_submodule (p : ℕ) [NeZero p] (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J) :
    ∀ g : Fin 4, ∀ x ∈ J.map (modP p), mulO1Mod p (Pi.single g 1) x ∈ J.map (modP p) := by
  intro g x hx
  obtain ⟨u, huJ, rfl⟩ := hx
  refine ⟨TauTrack.GrossZagier.mulO1 (Pi.single g 1) u, hJ_mul _ _ huJ, ?_⟩
  have hv1 : (((1 : ZMod p).val : ℤ) : ZMod p) = 1 := by simp
  have hvu : ∀ j, (((u j : ZMod p).val : ℤ) : ZMod p) = (u j : ZMod p) :=
    fun j ↦ by simp
  ext i
  fin_cases g <;> fin_cases i <;>
    simp [modP, mulO1Mod, TauTrack.GrossZagier.mulO1]

private lemma card_map_modP (p : ℕ) (J : AddSubgroup (Fin 4 → ℤ)) :
    Nat.card (J.map (modP p)) = ((modP p).ker.addSubgroupOf J).index := by
  let f : J →+ (Fin 4 → ZMod p) := (modP p).comp J.subtype
  have hrange : f.range = J.map (modP p) := by
    ext x; simp [f, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have hker : f.ker = (modP p).ker.addSubgroupOf J := by
    ext ⟨u, hu⟩; simp [f, AddSubgroup.mem_addSubgroupOf]
  rw [← hrange, ← hker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv).symm

private lemma comap_two_mulO1 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J) :
    ∀ s u : Fin 4 → ℤ, u ∈ J.comap (nsmulAddMonoidHom 2) →
      TauTrack.GrossZagier.mulO1 s u ∈ J.comap (nsmulAddMonoidHom 2) := by
  intro s u hu
  change 2 • TauTrack.GrossZagier.mulO1 s u ∈ J
  rw [show 2 • TauTrack.GrossZagier.mulO1 s u = TauTrack.GrossZagier.mulO1 s (2 • u) from by
    ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1] <;> ring]
  exact hJ_mul s (2 • u) hu

private lemma index_comap_two (J : AddSubgroup (Fin 4 → ℤ)) (k : ℕ) :
    ((nsmulAddMonoidHom k).range.addSubgroupOf (J.comap (nsmulAddMonoidHom 2))).index =
      ((nsmulAddMonoidHom (2 * k)).range.addSubgroupOf ((modP 2).ker ⊓ J)).index := by
  let K := (nsmulAddMonoidHom (2 * k)).range.addSubgroupOf ((modP 2).ker ⊓ J)
  let f : (J.comap (nsmulAddMonoidHom 2)) →+ (↥((modP 2).ker ⊓ J) ⧸ K) :=
    (QuotientAddGroup.mk' K).comp
      { toFun := fun ⟨u, hu⟩ ↦ ⟨2 • u, by
          refine ⟨?_, hu⟩
          rw [ker_modP 2 (by norm_num)]
          exact ⟨u, rfl⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨w, hw3, hwJ⟩, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    rw [ker_modP 2 (by norm_num)] at hw3
    obtain ⟨u, rfl⟩ := hw3
    exact ⟨⟨u, hwJ⟩, rfl⟩
  have hker : f.ker = (nsmulAddMonoidHom k).range.addSubgroupOf (J.comap (nsmulAddMonoidHom 2)) := by
    ext ⟨u, hu⟩
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, K,
      AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      ext i
      have h1 := congrFun hz i
      have h1' : (2 : ℤ) * ((k : ℤ) * z i) = 2 * u i := by
        simp only [Pi.smul_apply, nsmul_eq_mul] at h1
        push_cast at h1
        linarith
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h1'
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i; simp [nsmul_eq_mul]; ring
  rw [← hker]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv

private lemma relIndex_ker_inf_mul (J : AddSubgroup (Fin 4 → ℤ)) (p m : ℕ) (hp : 0 < p)
    (hpm_le : (nsmulAddMonoidHom (p * m)).range ≤ J) :
    ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J)).index *
        Nat.card (J.map (modP p)) =
      ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).index := by
  have hle_ker : (nsmulAddMonoidHom (p * m)).range ≤ (modP p).ker ⊓ J := by
    refine le_inf ?_ hpm_le
    rw [ker_modP p hp]
    rintro _ ⟨w, rfl⟩; refine ⟨m • w, ?_⟩; ext i; simp [nsmul_eq_mul]; ring
  let K := ((modP p).ker ⊓ J).addSubgroupOf J
  have hmul := AddSubgroup.relIndex_mul_index (show (nsmulAddMonoidHom (p * m)).range.addSubgroupOf J ≤ K
    from fun ⟨u, hu⟩ h ↦ ⟨(hle_ker h).1, hu⟩)
  have hK_idx : K.index = Nat.card (J.map (modP p)) := by
    rw [card_map_modP p J]
    congr 1
    ext ⟨u, hu⟩
    simp [K, AddSubgroup.mem_addSubgroupOf]
  have hrel_eq : ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).relIndex K =
      ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J)).index := by
    let e : ↥((modP p).ker ⊓ J) ≃+ ↥K :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨u, hu.2⟩, hu⟩
        invFun := fun ⟨⟨u, huJ⟩, hu⟩ ↦ ⟨u, hu⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let f : ↥((modP p).ker ⊓ J) →+
        (↥K ⧸ ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).addSubgroupOf K) :=
      (QuotientAddGroup.mk' _).comp e.toAddMonoidHom
    have hsurj : Function.Surjective f := fun q ↦ by
      obtain ⟨k, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨e.symm k, by simp [f]⟩
    have hker : f.ker = (nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J) := by
      ext ⟨u, hu⟩
      simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      rfl
    rw [← hker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv).symm
  rw [← hrel_eq, ← hK_idx]; exact hmul

private lemma no_leftO1_index_two_2 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (_h2_le : (nsmulAddMonoidHom 2).range ≤ J) :
    ((nsmulAddMonoidHom 2).range.addSubgroupOf J).index ≠ 2 := by
  intro hidx
  have hcard : Nat.card (J.map (modP 2)) = 2 := by
    rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hidx
  exact (o1Mod2_card_ne_two_eight (J.map (modP 2)) (map_modP_submodule 2 J hJ_mul)).1 hcard

private lemma no_leftO1_index_two_4 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h4_le : (nsmulAddMonoidHom 4).range ≤ J) :
    ((nsmulAddMonoidHom 4).range.addSubgroupOf J).index ≠ 2 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 2 2 (by norm_num) h4_le
  rw [hidx] at hmul
  have hne2 : Nat.card (J.map (modP 2)) ≠ 2 :=
    (o1Mod2_card_ne_two_eight _ (map_modP_submodule 2 J hJ_mul)).1
  have hdvd2 : Nat.card (J.map (modP 2)) ∣ 2 := ⟨_, by rw [mul_comm, hmul]⟩
  have hpos : 0 < Nat.card (J.map (modP 2)) := Nat.card_pos
  have hle2 : Nat.card (J.map (modP 2)) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have h1 : Nat.card (J.map (modP 2)) = 1 := by interval_cases h : Nat.card (J.map (modP 2)) <;> simp_all
  rw [h1, mul_one, ← index_comap_two J 2] at hmul
  have h2_le' : (nsmulAddMonoidHom 2).range ≤ J.comap (nsmulAddMonoidHom 2) := by
    rintro _ ⟨w, rfl⟩; change 2 • (2 • w) ∈ J
    exact h4_le ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
  exact no_leftO1_index_two_2 _ (comap_two_mulO1 J hJ_mul) h2_le' hmul

private lemma no_leftO1_index_six (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h6_le : (nsmulAddMonoidHom 6).range ≤ J) :
    ((nsmulAddMonoidHom 6).range.addSubgroupOf J).index ≠ 6 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 3 2 (by norm_num) h6_le
  rw [hidx] at hmul
  let S₃ := J.map (modP 3)
  let A := ((nsmulAddMonoidHom 6).range.addSubgroupOf ((modP 3).ker ⊓ J)).index
  change A * Nat.card S₃ = 6 at hmul
  have hA_dvd16 : A ∣ 16 := by
    let g : ↥((modP 3).ker ⊓ J) →+ (Fin 4 → ZMod 2) :=
      (modP 2).comp ((modP 3).ker ⊓ J).subtype
    have hg_ker : g.ker = (nsmulAddMonoidHom 6).range.addSubgroupOf ((modP 3).ker ⊓ J) := by
      ext ⟨u, hu3, huJ⟩
      simp only [AddMonoidHom.mem_ker, g, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      rw [ker_modP 3 (by norm_num)] at hu3
      obtain ⟨w, hw⟩ := hu3
      simp only [nsmulAddMonoidHom_apply] at hw
      subst hw
      constructor
      · intro hw2
        have hdvd2 : ∀ i : Fin 4, (2 : ℤ) ∣ w i := fun i ↦ by
          change ((2 : ℕ) : ℤ) ∣ w i
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 := congrFun hw2 i
          simp only [modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul,
            Pi.zero_apply] at h1
          have h31 : (3 : ZMod 2) = 1 := by decide
          simpa [h31] using h1
        refine ⟨fun i ↦ w i / 2, ?_⟩
        ext i; simp only [Pi.smul_apply, nsmul_eq_mul]
        have h := Int.mul_ediv_cancel' (hdvd2 i)
        push_cast
        rw [show (6 : ℤ) * (w i / 2) = 3 * (2 * (w i / 2)) from by ring, h]
      · rintro ⟨z, hz⟩
        ext i
        have h1 := congrFun hz i
        have h1' : (3 : ℤ) * (2 * z i) = 3 * w i := by
          simp only [Pi.smul_apply, nsmul_eq_mul] at h1
          push_cast at h1
          linarith
        have hw2 : (2 : ℤ) ∣ w i := ⟨z i, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h1'.symm⟩
        simp only [modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul,
          Pi.zero_apply]
        change ((2 : ℕ) : ℤ) ∣ w i at hw2
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hw2
        simp [hw2]
    have hcard_dvd : Nat.card (↥((modP 3).ker ⊓ J) ⧸ g.ker) ∣ 16 := by
      have h1 : Nat.card (↥((modP 3).ker ⊓ J) ⧸ g.ker) = Nat.card g.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
      rw [h1]
      have h2 : Nat.card g.range ∣ Nat.card (Fin 4 → ZMod 2) :=
        Subgroup.card_subgroup_dvd_card g.range.toSubgroup
      simpa [ZMod.card] using h2
    rwa [hg_ker] at hcard_dvd
  have hA_dvd6 : A ∣ 6 := ⟨Nat.card S₃, hmul.symm⟩
  have hA_dvd2 : A ∣ 2 := by
    have := Nat.dvd_gcd hA_dvd6 hA_dvd16
    rwa [show Nat.gcd 6 16 = 2 from by decide] at this
  have hS₃_dvd81 : Nat.card S₃ ∣ 81 := by
    have h2 : Nat.card S₃ ∣ Nat.card (Fin 4 → ZMod 3) :=
      Subgroup.card_subgroup_dvd_card S₃.toSubgroup
    simpa [ZMod.card] using h2
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hmul
    exact absurd hmul (by norm_num)
  have hA_le2 : A ≤ 2 := Nat.le_of_dvd (by norm_num) hA_dvd2
  have hS₃_3 : Nat.card S₃ = 3 := by
    interval_cases hA : A
    · rw [one_mul] at hmul; rw [hmul] at hS₃_dvd81; omega
    · omega
  exact o1Mod_card_ne_357 3 (by simp) S₃ (map_modP_submodule 3 J hJ_mul) hS₃_3

private lemma no_leftO1_index_eight (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h8_le : (nsmulAddMonoidHom 8).range ≤ J) :
    ((nsmulAddMonoidHom 8).range.addSubgroupOf J).index ≠ 8 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 2 4 (by norm_num) h8_le
  rw [hidx] at hmul
  have hne28 := o1Mod2_card_ne_two_eight (J.map (modP 2)) (map_modP_submodule 2 J hJ_mul)
  have hdvd8 : Nat.card (J.map (modP 2)) ∣ 8 := ⟨_, by rw [mul_comm, hmul]⟩
  have hpos : 0 < Nat.card (J.map (modP 2)) := Nat.card_pos
  have hle8 : Nat.card (J.map (modP 2)) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8
  have h14 : Nat.card (J.map (modP 2)) = 1 ∨ Nat.card (J.map (modP 2)) = 4 := by
    interval_cases h : Nat.card (J.map (modP 2)) <;> simp_all
  let J₄' := J.comap (nsmulAddMonoidHom 2)
  have hJ₄'_mul := comap_two_mulO1 J hJ_mul
  have h4_le_J₄' : (nsmulAddMonoidHom 4).range ≤ J₄' := by
    rintro _ ⟨w, rfl⟩; change 2 • (4 • w) ∈ J
    exact h8_le ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
  rcases h14 with h1 | h4
  · rw [h1, mul_one, ← index_comap_two J 4] at hmul
    have hmul' := relIndex_ker_inf_mul J₄' 2 2 (by norm_num) h4_le_J₄'
    rw [hmul] at hmul'
    have hne28' := o1Mod2_card_ne_two_eight (J₄'.map (modP 2)) (map_modP_submodule 2 J₄' hJ₄'_mul)
    have hdvd8' : Nat.card (J₄'.map (modP 2)) ∣ 8 := ⟨_, by rw [mul_comm, hmul']⟩
    have hpos' : 0 < Nat.card (J₄'.map (modP 2)) := Nat.card_pos
    have hle8' : Nat.card (J₄'.map (modP 2)) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8'
    have h14' : Nat.card (J₄'.map (modP 2)) = 1 ∨ Nat.card (J₄'.map (modP 2)) = 4 := by
      interval_cases h : Nat.card (J₄'.map (modP 2)) <;> simp_all
    let J₂' := J₄'.comap (nsmulAddMonoidHom 2)
    have hJ₂'_mul := comap_two_mulO1 J₄' hJ₄'_mul
    rcases h14' with h1' | h4'
    · rw [h1', mul_one, ← index_comap_two J₄' 2] at hmul'
      have hcard8 : Nat.card (J₂'.map (modP 2)) = 8 := by
        rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hmul'
      exact (o1Mod2_card_ne_two_eight _ (map_modP_submodule 2 J₂' hJ₂'_mul)).2 hcard8
    · rw [h4'] at hmul'
      have h2_eq : ((nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J₄')).index = 2 :=
        Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul'.trans (by norm_num))
      rw [← index_comap_two J₄' 2] at h2_eq
      have h2_le' : (nsmulAddMonoidHom 2).range ≤ J₂' := by
        rintro _ ⟨w, rfl⟩; change 2 • (2 • w) ∈ J₄'
        exact h4_le_J₄' ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
      exact no_leftO1_index_two_2 J₂' hJ₂'_mul h2_le' h2_eq
  · rw [h4] at hmul
    have h2_eq : ((nsmulAddMonoidHom 8).range.addSubgroupOf ((modP 2).ker ⊓ J)).index = 2 :=
      Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul.trans (by norm_num))
    rw [← index_comap_two J 4] at h2_eq
    exact no_leftO1_index_two_4 J₄' hJ₄'_mul h4_le_J₄' h2_eq

private lemma leftO1_index_four_le_ker (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h4_le : (nsmulAddMonoidHom 4).range ≤ J)
    (hidx : ((nsmulAddMonoidHom 4).range.addSubgroupOf J).index = 4) :
    J ≤ (modP 2).ker := by
  have hmul := relIndex_ker_inf_mul J 2 2 (by norm_num) h4_le
  rw [hidx] at hmul
  let S₂ := J.map (modP 2)
  have hne2 : Nat.card S₂ ≠ 2 :=
    (o1Mod2_card_ne_two_eight S₂ (map_modP_submodule 2 J hJ_mul)).1
  have hdvd4 : Nat.card S₂ ∣ 4 := ⟨_, by rw [mul_comm, hmul]⟩
  have hne4 : Nat.card S₂ ≠ 4 := by
    intro h4
    rw [h4] at hmul
    have hidx1 : ((nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J)).index = 1 :=
      Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul.trans (by norm_num))
    have hsub_eq : (nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J) = ⊤ :=
      AddSubgroup.index_eq_one.mp hidx1
    have hS₂_ne1 : Nat.card S₂ ≠ 1 := by omega
    have hS₂_nontriv : ¬ ∀ y ∈ S₂, y = 0 := by
      intro hall; apply hS₂_ne1
      have hbot : S₂ = ⊥ := by
        ext y; simp only [AddSubgroup.mem_bot]
        exact ⟨hall y, fun h0 ↦ h0 ▸ S₂.zero_mem⟩
      rw [hbot]; exact Nat.card_unique
    push Not at hS₂_nontriv
    obtain ⟨y, hyS, hy0⟩ := hS₂_nontriv
    obtain ⟨w, hwJ, rfl⟩ := hyS
    have h2w_mem : (⟨2 • w, by rw [ker_modP 2 (by norm_num)]; exact ⟨w, rfl⟩,
        J.nsmul_mem hwJ 2⟩ : ↥((modP 2).ker ⊓ J)) ∈
        (nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J) := by
      rw [hsub_eq]; trivial
    obtain ⟨z, hz⟩ := h2w_mem
    have hw2z : w = 2 • z := by
      ext i
      have h1 : (4 : ℤ) * z i = 2 * w i := by
        have := congrFun hz i
        change (4 : ℤ) * z i = 2 * w i at this
        exact this
      have h2 : (2 : ℤ) * (2 * z i) = 2 * w i := by linarith
      exact (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2).symm
    apply hy0
    rw [hw2z, map_nsmul]
    ext i
    simp [modP, nsmul_eq_mul, show (2 : ZMod 2) = 0 from by decide]
  have hpos : 0 < Nat.card S₂ := Nat.card_pos
  have hle4 : Nat.card S₂ ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
  have hS₂_one : Nat.card S₂ = 1 := by interval_cases h : Nat.card S₂ <;> simp_all
  have hS₂_bot : S₂ = ⊥ := by
    have := (Nat.card_eq_one_iff_unique.mp hS₂_one).1
    ext x; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 0), fun h0 ↦ h0 ▸ S₂.zero_mem⟩
  intro w hw
  have hmem : modP 2 w ∈ S₂ := ⟨w, hw, rfl⟩
  rwa [hS₂_bot, AddSubgroup.mem_bot] at hmem

/-- Every nonzero left `O₁`-ideal in `O₁` is right-equivalent to `O₁` or `I₁₂`. -/
theorem leftIdeal_O1_two_classes (I : AddSubgroup B11) (hI_le : I ≤ O1.toAddSubgroup)
    (hI_mul : ∀ r ∈ O1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    (∃ x : B11, x ≠ 0 ∧ I = O1.toAddSubgroup.map (AddMonoidHom.mulRight x)) ∨
    (∃ x : B11, x ≠ 0 ∧ I = I12_11.map (AddMonoidHom.mulRight x)) := by
  let I_coord : AddSubgroup (Fin 4 → ℤ) :=
    (I.addSubgroupOf O1.toAddSubgroup).map coordO1Equiv.symm.toAddMonoidHom
  obtain ⟨v, hv0, hvI, hrel⟩ := minkowski_O1 I hI_le hI_mul hI_ne
  let x₀ : B11 := ofCoord basisO1 v
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦
    hv0 (ofCoord_O1_injective (by simpa [x₀, TauTrack.GrossZagier.ofCoord_O1] using h0))
  have hx₀I : x₀ ∈ I := hvI
  have hI_coord_eq : ∀ u : Fin 4 → ℤ, u ∈ I_coord ↔ ofCoord basisO1 u ∈ I := by
    intro u
    constructor
    · rintro ⟨⟨x, hxO1⟩, hxI, hxu⟩
      have hxu' : ofCoord basisO1 u = x := by
        have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxu
        simpa [coordO1Equiv, coordO1Hom] using this.symm
      exact hxu' ▸ hxI
    · intro huI
      refine ⟨⟨ofCoord basisO1 u, ⟨u, rfl⟩⟩, huI, coordO1Equiv.symm_apply_eq.mpr rfl⟩
  have hsub_le : (leftMulO1Hom v).range ≤ I_coord := by
    rintro _ ⟨u, rfl⟩
    rw [hI_coord_eq, leftMulO1Hom_eq]
    exact hI_mul _ ⟨u, rfl⟩ x₀ hx₀I
  let d : ℕ := (leftMulO1Hom v).range.relIndex I_coord
  have hd_lt : d < 9 := hrel
  have hd_pos : 0 < d := by
    have hmul := AddSubgroup.relIndex_mul_index hsub_le
    have hx0_nrd : 0 < nrd x₀ := nrd_pos_B11 hx₀0
    by_contra h0
    have hd0 : (leftMulO1Hom v).range.relIndex I_coord = 0 := by omega
    rw [hd0, zero_mul] at hmul
    have hev : ∃ m : ℤ, 2 * nrd x₀ = 2 * m := by
      refine ⟨v 0 ^ 2 + v 1 ^ 2 + 3 * v 2 ^ 2 + 3 * v 3 ^ 2 + v 0 * v 2 + v 1 * v 3, ?_⟩
      simp [x₀, nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    obtain ⟨m, hm⟩ := hev
    have hnm : nrd x₀ = m := by linarith
    have hm_pos : 0 < m := by exact_mod_cast hnm ▸ hx0_nrd
    let q : ℕ := m.toNat
    have hq_pos : 0 < q := Int.lt_toNat.mpr hm_pos
    have hns : ∀ u : Fin 4 → ℤ, q • u ∈ (leftMulO1Hom v).range := by
      intro u
      refine ⟨TauTrack.GrossZagier.mulO1 u ![v 0 + v 2, -v 1, -v 2, -v 3], ?_⟩
      apply ofCoord_O1_injective
      have hvs : ofCoord basisO1 ![v 0 + v 2, -v 1, -v 2, -v 3] = star x₀ := by
        ext <;> simp [x₀, TauTrack.GrossZagier.ofCoord_O1] <;> ring
      have hsq : star x₀ * x₀ = ⟨nrd x₀, 0, 0, 0⟩ := by
        ext <;> simp [nrd] <;> ring
      rw [leftMulO1Hom_eq, ← TauTrack.GrossZagier.ofCoord_mul_O1, hvs, mul_assoc, hsq, hnm]
      have hm_nat : (m : ℚ) = (q : ℚ) := by
        exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
      rw [hm_nat]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    have hfin : (leftMulO1Hom v).range.FiniteIndex := by
      let f : (Fin 4 → ZMod q) → ((Fin 4 → ℤ) ⧸ (leftMulO1Hom v).range) :=
        fun r ↦ QuotientAddGroup.mk' _ (fun i ↦ (r i).val)
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hsurj : Function.Surjective f := by
        intro z
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
        refine ⟨fun i ↦ (u i : ZMod q), ?_⟩
        dsimp only [f]
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        have hdiff : (-(fun i ↦ ((u i : ZMod q).val : ℤ)) + u) =
            q • (fun i ↦ (u i - ((u i : ZMod q).val : ℤ)) / (q : ℤ)) := by
          ext i
          have hdvd : (q : ℤ) ∣ u i - ((u i : ZMod q).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, sub_self]
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
          rw [Int.mul_ediv_cancel' hdvd]; ring
        rw [hdiff]
        exact hns _
      have : Finite ((Fin 4 → ℤ) ⧸ (leftMulO1Hom v).range) := Finite.of_surjective f hsurj
      exact ⟨Nat.card_pos.ne'⟩
    exact hfin.index_ne_zero hmul.symm
  let φ (k : ℕ) : (Fin 4 → ℤ) →+ B11 :=
    { toFun := fun u ↦ (k : ℚ)⁻¹ • (ofCoord basisO1 u * x₀)
      map_zero' := by simp [TauTrack.GrossZagier.ofCoord_O1]
      map_add' := fun a b ↦ by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring }
  have hφ_inj : ∀ k : ℕ, 0 < k → Function.Injective (φ k) := by
    intro k hk
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hk0 : (k : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
    have h1 : ofCoord basisO1 u * x₀ = 0 := (smul_eq_zero.mp hu).resolve_left hk0
    have h2 : ofCoord basisO1 u * (x₀ * star x₀) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have hsq : x₀ * star x₀ = ⟨nrd x₀, 0, 0, 0⟩ := by ext <;> simp [nrd] <;> ring
    rw [hsq] at h2
    have hn0 : nrd x₀ ≠ 0 := (nrd_pos_B11 hx₀0).ne'
    have hu0 : ofCoord basisO1 u = 0 := by
      have hre := congrArg QuaternionAlgebra.re h2
      have himI := congrArg QuaternionAlgebra.imI h2
      have himJ := congrArg QuaternionAlgebra.imJ h2
      have himK := congrArg QuaternionAlgebra.imK h2
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_zero,
        QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
        QuaternionAlgebra.imK_zero, mul_zero, add_zero, zero_add, sub_zero] at hre himI himJ himK
      ext
      · exact (mul_eq_zero.mp hre).resolve_right hn0
      · exact (mul_eq_zero.mp himI).resolve_right hn0
      · exact (mul_eq_zero.mp himJ).resolve_right hn0
      · exact (mul_eq_zero.mp himK).resolve_right hn0
    exact ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using hu0)
  let J_d : AddSubgroup (Fin 4 → ℤ) := I.comap (φ d)
  have hJ_mul : ∀ (k : ℕ) (s u : Fin 4 → ℤ),
      u ∈ I.comap (φ k) → TauTrack.GrossZagier.mulO1 s u ∈ I.comap (φ k) := by
    intro k s u hu
    change φ k (TauTrack.GrossZagier.mulO1 s u) ∈ I
    have hmul_eq : φ k (TauTrack.GrossZagier.mulO1 s u) = ofCoord basisO1 s * φ k u := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← TauTrack.GrossZagier.ofCoord_mul_O1,
        mul_assoc, Algebra.mul_smul_comm]
    rw [hmul_eq]
    exact hI_mul _ ⟨s, rfl⟩ _ hu
  have hJ_nsmul : ∀ k : ℕ, 0 < k → ∀ u : Fin 4 → ℤ, k • u ∈ I.comap (φ k) := by
    intro k hk u
    change φ k (k • u) ∈ I
    have h1 : φ k (k • u) = ofCoord basisO1 u * x₀ := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hk0, one_smul]
    rw [h1]
    exact hI_mul _ ⟨u, rfl⟩ _ hx₀I
  have hd_mul : ∀ w ∈ I_coord, d • w ∈ (leftMulO1Hom v).range :=
    fun w hw ↦ AddSubgroup.nsmul_index_mem (H := (leftMulO1Hom v).range.addSubgroupOf I_coord) ⟨w, hw⟩
  have hJ_map : J_d.map (φ d) = I := by
    ext y
    simp only [AddSubgroup.mem_map, J_d, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hyI
      obtain ⟨w, hw⟩ := hI_le hyI
      have hwI : w ∈ I_coord := (hI_coord_eq w).mpr (hw ▸ hyI)
      obtain ⟨u, hu⟩ := hd_mul w hwI
      have hφu : φ d u = y := by
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h1 : ofCoord basisO1 u * x₀ = (d : ℚ) • y := by
          rw [← leftMulO1Hom_eq, hu, ← hw]
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, nsmul_eq_mul] <;> ring
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [h1, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      exact ⟨u, hφu ▸ hyI, hφu⟩
  have hJ_idx : ((nsmulAddMonoidHom d).range.addSubgroupOf J_d).index = d := by
    let Q := I_coord ⧸ (leftMulO1Hom v).range.addSubgroupOf I_coord
    let f : J_d →+ Q :=
      (QuotientAddGroup.mk' _).comp
        { toFun := fun ⟨u, hu⟩ ↦ ⟨coordO1Equiv.symm ⟨φ d u, hI_le hu⟩, by
            rw [hI_coord_eq]
            have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
            change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
            rw [hmem]; exact hu⟩
          map_zero' := Subtype.ext (by simp [φ, TauTrack.GrossZagier.ofCoord_O1])
          map_add' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
            have h1 : (⟨φ d (a + b), hI_le (J_d.add_mem ha hb)⟩ : O1.toAddSubgroup) =
                ⟨φ d a, hI_le ha⟩ + ⟨φ d b, hI_le hb⟩ := Subtype.ext (map_add (φ d) a b)
            dsimp only
            rw [h1, map_add]; rfl) }
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨w, hw⟩, hq⟩ := QuotientAddGroup.mk'_surjective _ q
      rw [← hq]
      have hyI : ofCoord basisO1 w ∈ I := (hI_coord_eq w).mp hw
      obtain ⟨u, hu, huw⟩ := hJ_map.symm ▸ hyI
      refine ⟨⟨u, hu⟩, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ?_)⟩
      apply coordO1Equiv.injective
      ext1
      have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
      change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
      exact hmem.trans huw
    have hker : f.ker = (nsmulAddMonoidHom d).range.addSubgroupOf J_d := by
      ext ⟨u, hu⟩
      rw [AddMonoidHom.mem_ker]
      dsimp only [f]
      rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      simp only [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      change (∃ z, leftMulO1Hom v z = coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) ↔ ∃ z, d • z = u
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, hφ_inj d hd_pos ?_⟩
        have h1 : ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) =
            ofCoord basisO1 (TauTrack.GrossZagier.mulO1 z v) := by
          rw [← hz]; rfl
        have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
        change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
        have hmul : ofCoord basisO1 (TauTrack.GrossZagier.mulO1 z v) = ofCoord basisO1 z * x₀ :=
          (TauTrack.GrossZagier.ofCoord_mul_O1 z v).symm
        have h1' : φ d u = ofCoord basisO1 z * x₀ := by rw [← hmem, h1, hmul]
        have h2 : φ d (d • z) = ofCoord basisO1 z * x₀ := by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
        exact h2.trans h1'.symm
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply ofCoord_O1_injective
        have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
        change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
        rw [hmem, leftMulO1Hom_eq]
        have h2 : φ d (d • z) = ofCoord basisO1 z * x₀ := by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
        rw [← hz, h2, TauTrack.GrossZagier.ofCoord_mul_O1 z v]
    rw [← hker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd_cases with hd1 | hd2 | hd3 | hd4 | hd5 | hd6 | hd7 | hd8
  · left
    refine ⟨x₀, hx₀0, ?_⟩
    have htop : (leftMulO1Hom v).range.addSubgroupOf I_coord = ⊤ :=
      AddSubgroup.index_eq_one.mp hd1
    have hI_eq : (leftMulO1Hom v).range = I_coord := by
      refine le_antisymm hsub_le fun w hw ↦ ?_
      have : (⟨w, hw⟩ : I_coord) ∈ (⊤ : AddSubgroup I_coord) := trivial
      rw [← htop] at this; exact this
    ext y
    simp only [AddSubgroup.mem_map, Subring.mem_toAddSubgroup, AddMonoidHom.coe_mulRight]
    constructor
    · intro hyI
      obtain ⟨w, hw⟩ := hI_le hyI
      have hwI : w ∈ I_coord := (hI_coord_eq w).mpr (hw ▸ hyI)
      obtain ⟨u, hu⟩ := hI_eq ▸ hwI
      refine ⟨ofCoord basisO1 u, ⟨u, rfl⟩, ?_⟩
      rw [← leftMulO1Hom_eq, hu, hw]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hI_mul _ ⟨u, rfl⟩ _ hx₀I
  · exfalso
    have h2_le : (nsmulAddMonoidHom 2).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd2]; exact hJ_nsmul d hd_pos u
    have hJ_idx2 : ((nsmulAddMonoidHom 2).range.addSubgroupOf J_d).index = 2 := by
      conv_lhs => rw [← hd2]
      rw [hJ_idx, hd2]
    exact no_leftO1_index_two_2 J_d (hJ_mul d) h2_le hJ_idx2
  · exfalso
    have hJ_idx3 : ((nsmulAddMonoidHom 3).range.addSubgroupOf J_d).index = 3 := by
      conv_lhs => rw [← hd3]
      rw [hJ_idx, hd3]
    have hcard : Nat.card (J_d.map (modP 3)) = 3 := by
      rw [card_map_modP, ker_modP 3 (by norm_num)]; exact hJ_idx3
    exact o1Mod_card_ne_357 3 (by simp) (J_d.map (modP 3)) (map_modP_submodule 3 J_d (hJ_mul d)) hcard
  · have hd4' : (nsmulAddMonoidHom (α := Fin 4 → ℤ) 4) = nsmulAddMonoidHom d :=
      congrArg (nsmulAddMonoidHom (α := Fin 4 → ℤ)) hd4.symm
    have h4_le : (nsmulAddMonoidHom 4).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [hd4']; exact hJ_nsmul d hd_pos u
    have hJ_idx4 : ((nsmulAddMonoidHom 4).range.addSubgroupOf J_d).index = 4 := by
      rw [hd4', hJ_idx, hd4]
    have hJ_le_ker : J_d ≤ (modP 2).ker :=
      leftO1_index_four_le_ker J_d (hJ_mul d) h4_le hJ_idx4
    let J₂ := I.comap (φ 2)
    have hJ₂_eq : J₂ = J_d.comap (nsmulAddMonoidHom 2) := by
      ext u
      simp only [J₂, J_d, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply]
      have hφ_eq : φ d (2 • u) = φ 2 u := by
        have hd4q : (d : ℚ) = 4 := by exact_mod_cast hd4
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hd4q]
        congr 1; norm_num
      rw [hφ_eq]
    have h2_le_J₂ : (nsmulAddMonoidHom 2).range ≤ J₂ := by
      rintro _ ⟨u, hu⟩; rw [← hu]; exact hJ_nsmul 2 (by norm_num) u
    have hJ₂_idx : ((nsmulAddMonoidHom 2).range.addSubgroupOf J₂).index = 4 := by
      rw [hJ₂_eq, index_comap_two]
      have hmul := relIndex_ker_inf_mul J_d 2 2 (by norm_num) h4_le
      have hbot : J_d.map (modP 2) = ⊥ := by
        ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
        exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hJ_le_ker hw, fun h0 ↦ ⟨0, J_d.zero_mem, h0 ▸ map_zero _⟩⟩
      rw [hbot, Nat.card_unique, mul_one] at hmul
      rw [hmul, show 2 * 2 = 4 from rfl, hJ_idx4]
    have hJ₂_map : J₂.map (φ 2) = I := by
      ext y
      simp only [AddSubgroup.mem_map, J₂, AddSubgroup.mem_comap]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hyI
        obtain ⟨w, hwJ, rfl⟩ := hJ_map ▸ hyI
        have hw_ker : w ∈ (nsmulAddMonoidHom 2).range := by
          rw [← ker_modP 2 (by norm_num)]; exact hJ_le_ker hwJ
        obtain ⟨u, rfl⟩ := hw_ker
        refine ⟨u, ?_, ?_⟩
        · change u ∈ J₂; rw [hJ₂_eq]; exact hwJ
        · have h2u : ofCoord basisO1 (2 • u) = (2 : ℚ) • ofCoord basisO1 u := by
            ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmulAddMonoidHom_apply]
          rw [h2u, smul_mul_assoc, smul_smul, hd4]
          norm_num
    let S₂' := J₂.map (modP 2)
    have hS₂'_card : Nat.card S₂' = 4 := by
      rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hJ₂_idx
    have hJ₂_iff_mod2 : ∀ u : Fin 4 → ℤ, u ∈ J₂ ↔ modP 2 u ∈ S₂' := by
      intro u
      refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
      have hdiff : u - w ∈ (modP 2).ker := by simp [hwu]
      rw [ker_modP 2 (by norm_num)] at hdiff
      rw [show u = w + (u - w) from by abel]
      exact J₂.add_mem hw (h2_le_J₂ hdiff)
    rcases o1Mod2_card_four S₂' (map_modP_submodule 2 J₂ (hJ_mul 2)) hS₂'_card with hL0 | hL1 | hL2
    · left
      let g₀ : B11 := ofCoord basisO1 ![1, 1, 0, 0]
      let x₁ : B11 := (2 : ℚ)⁻¹ • (g₀ * x₀)
      have hg₀0 : g₀ ≠ 0 := fun h0 ↦ by
        have := congrArg QuaternionAlgebra.re h0
        simp [g₀, TauTrack.GrossZagier.ofCoord_O1] at this
      have hx₁0 : x₁ ≠ 0 := by
        intro h0
        have h1 : g₀ * x₀ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
        have h2 : nrd (g₀ * x₀) = 0 := by rw [h1]; simp [nrd]
        rw [nrd_mul_B11] at h2
        rcases mul_eq_zero.mp h2 with h | h
        · exact (nrd_pos_B11 hg₀0).ne' h
        · exact (nrd_pos_B11 hx₀0).ne' h
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, Subring.mem_toAddSubgroup, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L0_mod2 := (hL0 _).mp ((hJ₂_iff_mod2 u).mp hu)
        obtain ⟨r, hrO1, hrg⟩ := (mem_O1_mul_g0_iff_mod2 u).mpr hu'
        exact ⟨r, hrO1, by
          simp [x₁, g₀, φ, ← hrg, Algebra.mul_smul_comm, mul_assoc]⟩
      · rintro ⟨r, hrO1, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := O1.mul_mem hrO1 ⟨![1, 1, 0, 0], rfl⟩
        refine ⟨u, (hJ₂_iff_mod2 u).mpr ((hL0 _).mpr ((mem_O1_mul_g0_iff_mod2 u).mp ⟨r, hrO1, hu.symm⟩)), ?_⟩
        simp only [x₁, g₀, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hu, mul_assoc, Algebra.mul_smul_comm]
        norm_num
    · right
      let x₁ : B11 := (2 : ℚ)⁻¹ • x₀
      have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hx₀0 ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L1_mod2 := (hL1 _).mp ((hJ₂_iff_mod2 u).mp hu)
        exact ⟨ofCoord basisO1 u, (mem_I12_11_iff_mod2 u).mpr hu', by
          simp [x₁, φ, Algebra.mul_smul_comm]⟩
      · rintro ⟨b, hbI, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := I12_11_le_O1 hbI
        exact ⟨u, (hJ₂_iff_mod2 u).mpr ((hL1 _).mpr ((mem_I12_11_iff_mod2 u).mp (hu ▸ hbI))), by
          simp [x₁, φ, hu, Algebra.mul_smul_comm]⟩
    · right
      let i_q : B11 := ofCoord basisO1 ![0, 1, 0, 0]
      let x₁ : B11 := (2 : ℚ)⁻¹ • (i_q * x₀)
      have hiq0 : i_q ≠ 0 := fun h0 ↦ by
        have := congrArg QuaternionAlgebra.imI h0
        simp [i_q, TauTrack.GrossZagier.ofCoord_O1] at this
      have hx₁0 : x₁ ≠ 0 := by
        intro h0
        have h1 : i_q * x₀ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
        have h2 : nrd (i_q * x₀) = 0 := by rw [h1]; simp [nrd]
        rw [nrd_mul_B11] at h2
        rcases mul_eq_zero.mp h2 with h | h
        · exact (nrd_pos_B11 hiq0).ne' h
        · exact (nrd_pos_B11 hx₀0).ne' h
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L2_mod2 := (hL2 _).mp ((hJ₂_iff_mod2 u).mp hu)
        obtain ⟨b, hbI, hbi⟩ := (mem_I12_11_mul_i_iff_mod2 u).mpr hu'
        exact ⟨b, hbI, by
          simp [x₁, i_q, φ, ← hbi, Algebra.mul_smul_comm, mul_assoc]⟩
      · rintro ⟨b, hbI, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := O1.mul_mem (I12_11_le_O1 hbI) ⟨![0, 1, 0, 0], rfl⟩
        exact ⟨u, (hJ₂_iff_mod2 u).mpr ((hL2 _).mpr ((mem_I12_11_mul_i_iff_mod2 u).mp ⟨b, hbI, hu.symm⟩)), by
          simp [x₁, i_q, φ, hu, Algebra.mul_smul_comm, mul_assoc]⟩
  · exfalso
    have hJ_idx5 : ((nsmulAddMonoidHom 5).range.addSubgroupOf J_d).index = 5 := by
      conv_lhs => rw [← hd5]
      rw [hJ_idx, hd5]
    have hcard : Nat.card (J_d.map (modP 5)) = 5 := by
      rw [card_map_modP, ker_modP 5 (by norm_num)]; exact hJ_idx5
    exact o1Mod_card_ne_357 5 (by simp) (J_d.map (modP 5)) (map_modP_submodule 5 J_d (hJ_mul d)) hcard
  · exfalso
    have h6_le : (nsmulAddMonoidHom 6).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd6]; exact hJ_nsmul d hd_pos u
    have hJ_idx6 : ((nsmulAddMonoidHom 6).range.addSubgroupOf J_d).index = 6 := by
      conv_lhs => rw [← hd6]
      rw [hJ_idx, hd6]
    exact no_leftO1_index_six J_d (hJ_mul d) h6_le hJ_idx6
  · exfalso
    have hJ_idx7 : ((nsmulAddMonoidHom 7).range.addSubgroupOf J_d).index = 7 := by
      conv_lhs => rw [← hd7]
      rw [hJ_idx, hd7]
    have hcard : Nat.card (J_d.map (modP 7)) = 7 := by
      rw [card_map_modP, ker_modP 7 (by norm_num)]; exact hJ_idx7
    exact o1Mod_card_ne_357 7 (by simp) (J_d.map (modP 7)) (map_modP_submodule 7 J_d (hJ_mul d)) hcard
  · exfalso
    have h8_le : (nsmulAddMonoidHom 8).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd8]; exact hJ_nsmul d hd_pos u
    have hJ_idx8 : ((nsmulAddMonoidHom 8).range.addSubgroupOf J_d).index = 8 := by
      conv_lhs => rw [← hd8]
      rw [hJ_idx, hd8]
    exact no_leftO1_index_eight J_d (hJ_mul d) h8_le hJ_idx8

end IdealClass11

/-! ### Matrix representation `O₁ / p O₁ ≃ M₂(ZMod p)` for all primes `p ≠ 11` -/

private lemma exists_sq_add_sq_eq_neg_eleven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -11 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  let f : ZMod p → ZMod p := fun x ↦ x ^ 2
  let g : ZMod p → ZMod p := fun y ↦ -11 - y ^ 2
  let S₁ : Finset (ZMod p) := Finset.univ.image f
  let S₂ : Finset (ZMod p) := Finset.univ.image g
  have hS₁ : p ≤ 2 * S₁.card := by
    have hfib : ∀ z ∈ S₁, (Finset.univ.filter fun x : ZMod p ↦ f x = z).card ≤ 2 := by
      intro z _
      by_cases hne : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
        have hle2 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z) ⊆ {x₀, -x₀} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hdiff : (x - x₀) * (x + x₀) = 0 := by linear_combination hx - hx₀
          rcases mul_eq_zero.mp hdiff with h | h
          · simp [sub_eq_zero.mp h]
          · simp [eq_neg_of_add_eq_zero_left h]
        exact (Finset.card_le_card hle2).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S₁)
      (fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [Finset.card_univ, ZMod.card] at hsum
    have hle : p ≤ ∑ _ ∈ S₁, 2 := le_trans (le_of_eq hsum) (Finset.sum_le_sum hfib)
    simpa [mul_comm] using hle
  have hS₂ : p ≤ 2 * S₂.card := by
    have hfib : ∀ z ∈ S₂, (Finset.univ.filter fun y : ZMod p ↦ g y = z).card ≤ 2 := by
      intro z _
      by_cases hne : (Finset.univ.filter fun y : ZMod p ↦ g y = z).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
        have hsub : (Finset.univ.filter fun y : ZMod p ↦ g y = z) ⊆ {y₀, -y₀} := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hsq : (y - y₀) * (y + y₀) = 0 := by
            dsimp [g] at hy hy₀
            linear_combination -(hy - hy₀)
          rcases mul_eq_zero.mp hsq with h | h
          · simp [sub_eq_zero.mp h]
          · simp [eq_neg_of_add_eq_zero_left h]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := S₂)
      (fun y _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ y))
    rw [Finset.card_univ, ZMod.card] at hsum
    have hle : p ≤ ∑ _ ∈ S₂, 2 := le_trans (le_of_eq hsum) (Finset.sum_le_sum hfib)
    simpa [mul_comm] using hle
  have hS₁_lt : (p + 1) / 2 ≤ S₁.card := by omega
  have hS₂_lt : (p + 1) / 2 ≤ S₂.card := by omega
  have hinter : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨z, hz1, hz2⟩ := hinter
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz2
  refine ⟨a, b, ?_⟩
  dsimp [f, g] at ha hb
  linear_combination ha - hb

private lemma exists_mat2_rep_O1_mod_2 :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (2 : ℤ) • y := by
    let m0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
    let m1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
    let m2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
    let m3 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]
    let toMat : O1 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun x ↦
      let c := coordO1Equiv.symm x
      (c 0 : ZMod 2) • m0 + (c 1 : ZMod 2) • m1 + (c 2 : ZMod 2) • m2 + (c 3 : ZMod 2) • m3
    have h_mul : ∀ x y : O1, toMat (x * y) = toMat x * toMat y := by
      intro x y
      set cx := coordO1Equiv.symm x
      set cy := coordO1Equiv.symm y
      have hx : x.1 = ofCoord basisO1 cx := congrArg Subtype.val (coordO1Equiv.apply_symm_apply x).symm
      have hy : y.1 = ofCoord basisO1 cy := congrArg Subtype.val (coordO1Equiv.apply_symm_apply y).symm
      have hxy : (x * y).1 = ofCoord basisO1 (mulO1 cx cy) := by
        change x.1 * y.1 = ofCoord basisO1 (mulO1 cx cy)
        rw [hx, hy, TauTrack.GrossZagier.ofCoord_mul_O1]
      have hcxy : coordO1Equiv.symm (x * y) = mulO1 cx cy := by
        apply coordO1Equiv.injective
        apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (x * y)), hxy]
        rfl
      dsimp only [toMat]
      rw [hcxy]
      simp only [mulO1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      generalize (cx 0 : ZMod 2) = x0
      generalize (cx 1 : ZMod 2) = x1
      generalize (cx 2 : ZMod 2) = x2
      generalize (cx 3 : ZMod 2) = x3
      generalize (cy 0 : ZMod 2) = y0
      generalize (cy 1 : ZMod 2) = y1
      generalize (cy 2 : ZMod 2) = y2
      generalize (cy 3 : ZMod 2) = y3
      revert x0 x1 x2 x3 y0 y1 y2 y3
      decide
    have h_one : toMat 1 = 1 := by
      have hc1 : coordO1Equiv.symm (⟨(1 : B11), O1.one_mem⟩ : O1) = ![1, 0, 0, 0] := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (⟨(1 : B11), O1.one_mem⟩ : O1))]
        change (1 : B11) = ofCoord basisO1 ![1, 0, 0, 0]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
      have h1_eq : (1 : O1) = ⟨(1 : B11), O1.one_mem⟩ := rfl
      rw [h1_eq]
      dsimp only [toMat]; rw [hc1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, m2, m3]
    have h_add : ∀ x y : O1, toMat (x + y) = toMat x + toMat y := by
      intro x y; dsimp only [toMat]; rw [map_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, m2, m3] <;> ring
    let ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      { toFun := toMat
        map_one' := h_one
        map_mul' := h_mul
        map_zero' := by dsimp only [toMat]; rw [map_zero]; simp
        map_add' := h_add }
    refine ⟨ρ, ?_, ?_⟩
    · intro M
      let c0 : ℤ := (M 1 1 + M 0 1 + M 1 0).val
      let c1 : ℤ := (M 0 1 + M 0 0 + M 1 1).val
      let c2 : ℤ := (M 0 0 + M 1 1).val
      let c3 : ℤ := (M 0 1 + M 1 0).val
      refine ⟨coordO1Equiv ![c0, c1, c2, c3], ?_⟩
      change toMat (coordO1Equiv ![c0, c1, c2, c3]) = M
      dsimp only [toMat]
      rw [coordO1Equiv.symm_apply_apply]
      have hc0 : (c0 : ZMod 2) = M 1 1 + M 0 1 + M 1 0 := by
        dsimp only [c0]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc1 : (c1 : ZMod 2) = M 0 1 + M 0 0 + M 1 1 := by
        dsimp only [c1]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc2 : (c2 : ZMod 2) = M 0 0 + M 1 1 := by
        dsimp only [c2]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc3 : (c3 : ZMod 2) = M 0 1 + M 1 0 := by
        dsimp only [c3]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc0, hc1, hc2, hc3]
      exact (by decide : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (N 1 1 + N 0 1 + N 1 0) • m0 + (N 0 1 + N 0 0 + N 1 1) • m1 +
          (N 0 0 + N 1 1) • m2 + (N 0 1 + N 1 0) • m3 = N) M
    · intro x
      set cx := coordO1Equiv.symm x
      have hker : toMat x = 0 ↔ ∀ k : Fin 4, (cx k : ZMod 2) = 0 := by
        dsimp only [toMat]
        constructor
        · intro h k
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) h
          have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) h
          have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 1 0) h
          have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 1 1) h
          simp [m0, m1, m2, m3] at h00 h01 h10 h11
          have h2z : (2 : ZMod 2) = 0 := by decide
          have hc2 : (cx 2 : ZMod 2) = 0 := by
            have : (cx 2 : ZMod 2) = (cx 0 + cx 2 + cx 3) + (cx 0 + cx 3) := by
              linear_combination -(cx 0 : ZMod 2) * h2z - (cx 3 : ZMod 2) * h2z
            rw [this, h00, h11, add_zero]
          have hc1 : (cx 1 : ZMod 2) = 0 := by
            have : (cx 1 : ZMod 2) = (cx 1 + cx 2) + cx 2 := by
              linear_combination -(cx 2 : ZMod 2) * h2z
            rw [this, h01, hc2, add_zero]
          have hc3 : (cx 3 : ZMod 2) = 0 := by
            have : (cx 3 : ZMod 2) = (cx 1 + cx 2 + cx 3) + (cx 1 + cx 2) := by
              linear_combination -(cx 1 : ZMod 2) * h2z - (cx 2 : ZMod 2) * h2z
            rw [this, h10, h01, add_zero]
          have hc0 : (cx 0 : ZMod 2) = 0 := by
            have : (cx 0 : ZMod 2) = (cx 0 + cx 3) + cx 3 := by
              linear_combination -(cx 3 : ZMod 2) * h2z
            rw [this, h11, hc3, add_zero]
          fin_cases k <;> assumption
        · intro h
          change (cx 0 : ZMod 2) • m0 + (cx 1 : ZMod 2) • m1 +
            (cx 2 : ZMod 2) • m2 + (cx 3 : ZMod 2) • m3 = 0
          simp only [h 0, h 1, h 2, h 3, zero_smul, add_zero]
      change toMat x = 0 ↔ ∃ y : O1, x = (2 : ℤ) • y
      rw [hker]
      constructor
      · intro h
        have hdvd : ∀ k, (2 : ℤ) ∣ cx k := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (cx k) 2).mp (h k)
        refine ⟨coordO1Equiv (fun k ↦ cx k / 2), ?_⟩
        apply coordO1Equiv.symm.injective
        rw [map_zsmul, coordO1Equiv.symm_apply_apply]
        ext k
        exact (Int.mul_ediv_cancel' (hdvd k)).symm
      · rintro ⟨y, rfl⟩ k
        dsimp only [cx]
        rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]

private lemma exists_mat2_rep_O1_mod_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y := by
    obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_eleven hp2
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hp_prime : Nat.Prime p := Fact.out
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h1 | h2
      · exact hp_prime.ne_one h1
      · exact hp2 h2
    have h11_ne : (11 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h
      have hp_prime : Nat.Prime p := Fact.out
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd with h1 | h11
      · exact hp_prime.ne_one h1
      · exact hp11 h11
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    let m0 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 1]
    let m1 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]
    let mj : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a, b; b, -a]
    let mk : Matrix (Fin 2) (Fin 2) (ZMod p) := !![-b, a; a, b]
    let m2 : Matrix (Fin 2) (Fin 2) (ZMod p) := inv2 • (m0 + mj)
    let m3 : Matrix (Fin 2) (Fin 2) (ZMod p) := inv2 • (m1 + mk)
    let toMat : O1 → Matrix (Fin 2) (Fin 2) (ZMod p) := fun x ↦
      let c := coordO1Equiv.symm x
      ((c 0 : ZMod p) + inv2 * (c 2 : ZMod p)) • m0 +
        ((c 1 : ZMod p) + inv2 * (c 3 : ZMod p)) • m1 +
        (inv2 * (c 2 : ZMod p)) • mj + (inv2 * (c 3 : ZMod p)) • mk
    have h2_inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2_ne
    have hinv2_2 : inv2 * (2 : ZMod p) = 1 := mul_comm (2 : ZMod p) inv2 ▸ h2_inv
    have h11_inv : (11 : ZMod p) * (11 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h11_ne
    have hm_11 : m1 * m1 = -m0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_jj : mj * mj = (-11 : ZMod p) • m0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m0, mj, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hab
      · ring
      · ring
      · linear_combination hab
    have hm_kk : mk * mk = (-11 : ZMod p) • m0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m0, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hab
      · ring
      · ring
      · linear_combination hab
    have hm_1j : m1 * mj = mk := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_j1 : mj * m1 = -mk := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_1k : m1 * mk = -mj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_k1 : mk * m1 = mj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_jk : mj * mk = (11 : ZMod p) • m1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hab
      · linear_combination -hab
      · ring
    have hm_kj : mk * mj = (-11 : ZMod p) • m1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination -hab
      · linear_combination hab
      · ring
    have hm_0l : ∀ A, m0 * A = A := fun A ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_0r : ∀ A, A * m0 = A := fun A ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
    have h_mul : ∀ x y : O1, toMat (x * y) = toMat x * toMat y := by
      intro x y
      set cx := coordO1Equiv.symm x
      set cy := coordO1Equiv.symm y
      have hx : x.1 = ofCoord basisO1 cx := congrArg Subtype.val (coordO1Equiv.apply_symm_apply x).symm
      have hy : y.1 = ofCoord basisO1 cy := congrArg Subtype.val (coordO1Equiv.apply_symm_apply y).symm
      have hxy : (x * y).1 = ofCoord basisO1 (mulO1 cx cy) := by
        change x.1 * y.1 = ofCoord basisO1 (mulO1 cx cy)
        rw [hx, hy, TauTrack.GrossZagier.ofCoord_mul_O1]
      have hcxy : coordO1Equiv.symm (x * y) = mulO1 cx cy := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (x * y)), hxy]; rfl
      dsimp only [toMat]
      rw [hcxy]
      have h_quat : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ZMod p,
          (x0 • m0 + x1 • m1 + x2 • mj + x3 • mk) * (y0 • m0 + y1 • m1 + y2 • mj + y3 • mk) =
            (x0 * y0 - x1 * y1 - 11 * x2 * y2 - 11 * x3 * y3) • m0 +
            (x0 * y1 + x1 * y0 + 11 * x2 * y3 - 11 * x3 * y2) • m1 +
            (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) • mj +
            (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) • mk := by
        intro x0 x1 x2 x3 y0 y1 y2 y3
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          hm_0l, hm_0r, hm_11, hm_jj, hm_kk, hm_1j, hm_j1, hm_1k, hm_k1, hm_jk, hm_kj]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [h_quat]
      have h_eq : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod p,
          a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
          a0 • m0 + a1 • m1 + a2 • mj + a3 • mk =
            b0 • m0 + b1 • m1 + b2 • mj + b3 • mk := by
        rintro a0 a1 a2 a3 b0 b1 b2 b3 rfl rfl rfl rfl; rfl
      apply h_eq <;>
        (simp only [mulO1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat];
         dsimp only [inv2]; field_simp [h2_ne]; ring)
    have h_one : toMat 1 = 1 := by
      have hc1 : coordO1Equiv.symm (⟨(1 : B11), O1.one_mem⟩ : O1) = ![1, 0, 0, 0] := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (⟨(1 : B11), O1.one_mem⟩ : O1))]
        change (1 : B11) = ofCoord basisO1 ![1, 0, 0, 0]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
      have h1_eq : (1 : O1) = ⟨(1 : B11), O1.one_mem⟩ := rfl
      rw [h1_eq]
      dsimp only [toMat]
      rw [hc1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_one, Int.cast_zero, mul_zero, add_zero, zero_smul, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0]
    have h_add : ∀ x y : O1, toMat (x + y) = toMat x + toMat y := by
      intro x y
      simp only [toMat, map_add, Pi.add_apply, Int.cast_add, mul_add, add_smul]
      abel
    let ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
      { toFun := toMat
        map_one' := h_one
        map_mul' := h_mul
        map_zero' := by dsimp only [toMat]; rw [map_zero]; simp
        map_add' := h_add }
    refine ⟨ρ, ?_, ?_⟩
    · intro M
      let x : ZMod p := inv2 * (M 0 0 + M 1 1)
      let y : ZMod p := inv2 * (M 1 0 - M 0 1)
      let s : ZMod p := inv2 * (M 0 0 - M 1 1)
      let t : ZMod p := inv2 * (M 0 1 + M 1 0)
      let u : ZMod p := -(11 : ZMod p)⁻¹ * (a * s + b * t)
      let v : ZMod p := -(11 : ZMod p)⁻¹ * (-b * s + a * t)
      let c0 : ℤ := (x - u).val
      let c1 : ℤ := (y - v).val
      let c2 : ℤ := (2 * u).val
      let c3 : ℤ := (2 * v).val
      refine ⟨coordO1Equiv ![c0, c1, c2, c3], ?_⟩
      change toMat (coordO1Equiv ![c0, c1, c2, c3]) = M
      dsimp only [toMat]
      rw [coordO1Equiv.symm_apply_apply]
      have hc0 : (c0 : ZMod p) = x - u := by
        dsimp only [c0]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc1 : (c1 : ZMod p) = y - v := by
        dsimp only [c1]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc2 : (c2 : ZMod p) = 2 * u := by
        dsimp only [c2]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc3 : (c3 : ZMod p) = 2 * v := by
        dsimp only [c3]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc0, hc1, hc2, hc3]
      have hu1 : inv2 * (2 * u) = u := by linear_combination u * hinv2_2
      have hv1 : inv2 * (2 * v) = v := by linear_combination v * hinv2_2
      rw [hu1, hv1]
      have h_ua : a * u - b * v = s := by
        dsimp only [u, v]
        calc a * (-(11 : ZMod p)⁻¹ * (a * s + b * t)) - b * (-(11 : ZMod p)⁻¹ * (-b * s + a * t))
            = -(11 : ZMod p)⁻¹ * (a ^ 2 + b ^ 2) * s := by ring
          _ = -(11 : ZMod p)⁻¹ * (-11) * s := by rw [hab]
          _ = ((11 : ZMod p) * (11 : ZMod p)⁻¹) * s := by ring
          _ = s := by rw [h11_inv, one_mul]
      have h_ub : a * v + b * u = t := by
        dsimp only [u, v]
        calc a * (-(11 : ZMod p)⁻¹ * (-b * s + a * t)) + b * (-(11 : ZMod p)⁻¹ * (a * s + b * t))
            = -(11 : ZMod p)⁻¹ * (a ^ 2 + b ^ 2) * t := by ring
          _ = -(11 : ZMod p)⁻¹ * (-11) * t := by rw [hab]
          _ = ((11 : ZMod p) * (11 : ZMod p)⁻¹) * t := by ring
          _ = t := by rw [h11_inv, one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, m0, m1, mj, mk,
          Matrix.of_apply]
      · calc (x - u + u) * 1 + (y - v + v) * 0 + u * a + v * (-b)
            = x + (a * u - b * v) := by ring
          _ = x + s := by rw [h_ua]
          _ = (inv2 * 2) * M 0 0 := by dsimp only [x, s]; ring
          _ = M 0 0 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 0 + (y - v + v) * (-1) + u * b + v * a
            = -y + (a * v + b * u) := by ring
          _ = -y + t := by rw [h_ub]
          _ = (inv2 * 2) * M 0 1 := by dsimp only [y, t]; ring
          _ = M 0 1 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 0 + (y - v + v) * 1 + u * b + v * a
            = y + (a * v + b * u) := by ring
          _ = y + t := by rw [h_ub]
          _ = (inv2 * 2) * M 1 0 := by dsimp only [y, t]; ring
          _ = M 1 0 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 1 + (y - v + v) * 0 + u * (-a) + v * b
            = x - (a * u - b * v) := by ring
          _ = x - s := by rw [h_ua]
          _ = (inv2 * 2) * M 1 1 := by dsimp only [x, s]; ring
          _ = M 1 1 := by rw [hinv2_2, one_mul]
    · intro x
      set cx := coordO1Equiv.symm x
      have hker : toMat x = 0 ↔ ∀ k : Fin 4, (cx k : ZMod p) = 0 := by
        constructor
        · intro h k
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 0) h
          have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 1) h
          have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 0) h
          have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 1) h
          dsimp only [toMat] at h00 h01 h10 h11
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
            m0, m1, mj, mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
          let x0 := (cx 0 : ZMod p) + inv2 * (cx 2 : ZMod p)
          let x1 := (cx 1 : ZMod p) + inv2 * (cx 3 : ZMod p)
          let x2 := inv2 * (cx 2 : ZMod p)
          let x3 := inv2 * (cx 3 : ZMod p)
          have hx0 : x0 = 0 := by
            have hsum : (2 : ZMod p) * x0 = 0 := by linear_combination h00 + h11
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hx1 : x1 = 0 := by
            have hsum : (2 : ZMod p) * x1 = 0 := by linear_combination h10 - h01
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hax : a * x2 - b * x3 = 0 := by
            have hsum : (2 : ZMod p) * (a * x2 - b * x3) = 0 := by
              linear_combination h00 - h11
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hbx : b * x2 + a * x3 = 0 := by
            have hsum : (2 : ZMod p) * (b * x2 + a * x3) = 0 := by
              linear_combination h01 + h10
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hx2 : x2 = 0 := by
            have h11x2 : (-11 : ZMod p) * x2 = 0 := by
              calc (-11 : ZMod p) * x2 = (a ^ 2 + b ^ 2) * x2 := by rw [hab]
                _ = a * (a * x2 - b * x3) + b * (b * x2 + a * x3) := by ring
                _ = 0 := by rw [hax, hbx]; ring
            exact (mul_eq_zero.mp h11x2).resolve_left (neg_ne_zero.mpr h11_ne)
          have hx3 : x3 = 0 := by
            have h11x3 : (-11 : ZMod p) * x3 = 0 := by
              calc (-11 : ZMod p) * x3 = (a ^ 2 + b ^ 2) * x3 := by rw [hab]
                _ = -b * (a * x2 - b * x3) + a * (b * x2 + a * x3) := by ring
                _ = 0 := by rw [hax, hbx]; ring
            exact (mul_eq_zero.mp h11x3).resolve_left (neg_ne_zero.mpr h11_ne)
          have hc2 : (cx 2 : ZMod p) = 0 := by
            calc (cx 2 : ZMod p) = (2 * inv2) * (cx 2 : ZMod p) := by rw [h2_inv, one_mul]
              _ = 2 * x2 := by dsimp only [x2]; ring
              _ = 0 := by rw [hx2, mul_zero]
          have hc3 : (cx 3 : ZMod p) = 0 := by
            calc (cx 3 : ZMod p) = (2 * inv2) * (cx 3 : ZMod p) := by rw [h2_inv, one_mul]
              _ = 2 * x3 := by dsimp only [x3]; ring
              _ = 0 := by rw [hx3, mul_zero]
          have hc0 : (cx 0 : ZMod p) = 0 := by
            have : (cx 0 : ZMod p) = x0 - x2 := by dsimp only [x0, x2]; ring
            rw [this, hx0, hx2, sub_zero]
          have hc1 : (cx 1 : ZMod p) = 0 := by
            have : (cx 1 : ZMod p) = x1 - x3 := by dsimp only [x1, x3]; ring
            rw [this, hx1, hx3, sub_zero]
          fin_cases k <;> assumption
        · intro h
          change ((cx 0 : ZMod p) + inv2 * (cx 2 : ZMod p)) • m0 +
            ((cx 1 : ZMod p) + inv2 * (cx 3 : ZMod p)) • m1 +
            (inv2 * (cx 2 : ZMod p)) • mj + (inv2 * (cx 3 : ZMod p)) • mk = 0
          simp only [h 0, h 1, h 2, h 3, mul_zero, add_zero, zero_smul]
      change toMat x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y
      rw [hker]
      constructor
      · intro h
        have hdvd : ∀ k, (p : ℤ) ∣ cx k := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (cx k) p).mp (h k)
        refine ⟨coordO1Equiv (fun k ↦ cx k / p), ?_⟩
        apply coordO1Equiv.symm.injective
        rw [map_zsmul, coordO1Equiv.symm_apply_apply]
        ext k
        exact (Int.mul_ediv_cancel' (hdvd k)).symm
      · rintro ⟨y, rfl⟩ k
        dsimp only [cx]
        rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        have hpz : ((p : ℤ) : ZMod p) = 0 := by simp
        rw [hpz, zero_mul]

lemma exists_mat2_rep_O1_mod_p {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_mat2_rep_O1_mod_2
  · exact exists_mat2_rep_O1_mod_odd hp2 hp11


end TauTrack.GrossZagier.GrossHeightPrime
