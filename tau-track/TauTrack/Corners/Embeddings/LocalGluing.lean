module

public import TauTrack.Corners.Embeddings.BimoduleSplit
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.BSDLadder.Theta53

/-!
# Coordinate-free local gluing and ramified-prime sign-flip for Gross's Proposition 6.4

For any `C : MassFormula.ClassList p q₁ q₃ h` (`p` odd prime) and any negative fundamental
discriminant `D < 0` with `jacobiSym D p = -1`, this module proves all local gluing lemmas
needed for Gross's Proposition 6.4 completely coordinate-free via `MatrixLift.matRepOfMatrixUnits`,
with no dependency on `GrossGenusTheory` or `RankinSelbergOne`:

1. **CRT divisibility and algebraic helpers**:
   * `mem_rmul_nat_iff_exists_zsmul`, `exists_zsmul_bimodN_of_coprime`,
     `exists_zsmul_bimodN_finset_prod`.
   * `comm_all_of_comm_delta`, `anticomm_all_of_anticomm_delta`, `re_zero_of_anticomm_delta`,
     `matRep_mod_eq_zero_iff`.
2. **Matrix lemmas over `ZMod 2`, `ZMod 4`, and odd `ZMod q`**:
   * `zmod2_mat_comm_sq_one`, `zmod2_mat_nilp_comm`, `zmod4_mat_det2_det3_mod2`,
     `zmod4_mat_det2_det3_exists_sign` (all proved algebraically without large `decide` checks).
   * `odd_prime_gluing_dichotomy`: coordinate-free proof at any odd prime `q ≠ p` dividing `D`.
3. **Ramified prime representatives and intertwiner divisibility**:
   * `conjIdeal_eq_of_ramified`, `ramified_rep`, `intertwiner_ramified_props`,
     `antiIntertwiner_ramified_props`.
4. **Local gluing when `q ∣ n₁` (`interior_gluing_q_dvd_n1`)**:
   * Uniformly handles odd `q ≠ p`, `P = -4`, and `P = ±8`.
5. **Ramified-prime transport and sign-flip when `¬ q₀ ∣ n₁`**:
   * `ramifiedTransport_props` (well-definedness, injectivity, coprime gluing preservation).
   * `interior_gluing_not_dvd_flip` (exact negation of gluing modulo `|P₀|` under ramified-prime
     transport at odd `q₀`, `P₀ = -4`, and `P₀ = ±8`).

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987), §6.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier TauTrack.GrossZagier.QuadFieldConj
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula
open TauTrack.MassFormula.Residue (IntOrder MatrixUnits nrdZ trdZ toRes toRes_eq_zero_iff)
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

variable {q₁ q₃ : ℚ}

/-! ## Section 1: CRT divisibility in `bimodN` and algebraic helpers -/

section CRTHelpers

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)

theorem mem_rmul_nat_iff_exists_zsmul {i j : Fin h} {x : ℍ[ℚ, q₁, 0, q₃]} {k : ℕ} :
    x ∈ rmul (bimodN C i j) ((k : ℚ) : ℍ[ℚ, q₁, 0, q₃]) ↔
      ∃ b ∈ bimodN C i j, x = (k : ℤ) • b := by
  rw [mem_rmul]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b, hb, ?_⟩
    rw [QuaternionAlgebra.mul_coe_eq_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b, hb, ?_⟩
    rw [QuaternionAlgebra.mul_coe_eq_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

theorem exists_zsmul_bimodN_of_coprime {i j : Fin h} {x : ℍ[ℚ, q₁, 0, q₃]} {a b : ℕ}
    (hcop : Nat.Coprime a b)
    (ha : ∃ z ∈ bimodN C i j, x = (a : ℤ) • z)
    (hb : ∃ z ∈ bimodN C i j, x = (b : ℤ) • z) :
    ∃ z ∈ bimodN C i j, x = ((a * b : ℕ) : ℤ) • z := by
  obtain ⟨za, hza, hxa⟩ := ha
  obtain ⟨zb, hzb, hxb⟩ := hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast, Int.natAbs_natCast])
  obtain ⟨u, v, huv⟩ := hcopZ
  refine ⟨u • zb + v • za, (bimodN C i j).add_mem ((bimodN C i j).zsmul_mem hzb u)
    ((bimodN C i j).zsmul_mem hza v), ?_⟩
  rw [Nat.cast_mul, smul_add]
  have h1 : ((a : ℤ) * (b : ℤ)) • (u • zb) = (u * (a : ℤ)) • x := by
    rw [hxb, smul_smul, smul_smul]; congr 1; ring
  have h2 : ((a : ℤ) * (b : ℤ)) • (v • za) = (v * (b : ℤ)) • x := by
    rw [hxa, smul_smul, smul_smul]; congr 1; ring
  rw [h1, h2, ← add_zsmul, huv, one_zsmul]

theorem exists_zsmul_bimodN_finset_prod {i j : Fin h} {x : ℍ[ℚ, q₁, 0, q₃]}
    (hx : x ∈ bimodN C i j) (S : Finset ℤ)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Nat.Coprime P.natAbs Q.natAbs)
    (hdiv : ∀ P ∈ S, ∃ z ∈ bimodN C i j, x = (P.natAbs : ℤ) • z) :
    ∃ z ∈ bimodN C i j, x = ((∏ P ∈ S, P).natAbs : ℤ) • z := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨x, hx, by simp⟩
  | @insert a s ha ih =>
    have hcop_s : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Nat.Coprime P.natAbs Q.natAbs :=
      fun P hP Q hQ hne ↦ hcop P (Finset.mem_insert_of_mem hP) Q (Finset.mem_insert_of_mem hQ) hne
    have hdiv_s : ∀ P ∈ s, ∃ z ∈ bimodN C i j, x = (P.natAbs : ℤ) • z :=
      fun P hP ↦ hdiv P (Finset.mem_insert_of_mem hP)
    have ha_div := hdiv a (Finset.mem_insert_self a s)
    have hs_div := ih hcop_s hdiv_s
    have hcop_as : Nat.Coprime a.natAbs (∏ P ∈ s, P).natAbs := by
      rw [Int.natAbs_prod]
      exact Nat.Coprime.prod_right fun P hP ↦
        hcop a (Finset.mem_insert_self a s) P (Finset.mem_insert_of_mem hP) (fun h ↦ ha (h ▸ hP))
    obtain ⟨z, hz, hxz⟩ := exists_zsmul_bimodN_of_coprime C hcop_as ha_div hs_div
    refine ⟨z, hz, ?_⟩
    rw [Finset.prod_insert ha, Int.natAbs_mul]
    exact hxz

theorem comm_all_of_comm_delta {D : ℤ}
    {φ₁ φ₂ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, q₁, 0, q₃]}
    {c : ℍ[ℚ, q₁, 0, q₃]} (hc : φ₁ ⟨0, 1⟩ * c = c * φ₂ ⟨0, 1⟩)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    φ₁ α * c = c * φ₂ α := by
  have hα : α = algebraMap ℚ _ α.re + α.im • (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    ext <;> simp
  conv_lhs => rw [hα]
  conv_rhs => rw [hα]
  rw [map_add, map_add, map_smul, map_smul, φ₁.commutes, φ₂.commutes,
    add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc]
  congr 1
  simp only [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one]

theorem anticomm_all_of_anticomm_delta {D : ℤ}
    {φ₁ φ₂ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, q₁, 0, q₃]}
    {d : ℍ[ℚ, q₁, 0, q₃]} (hd : φ₁ ⟨0, 1⟩ * d = -d * φ₂ ⟨0, 1⟩)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    φ₁ α * d = d * φ₂ (conjK D α) := by
  have hα : α = algebraMap ℚ _ α.re + α.im • (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    ext <;> simp
  have hαc : conjK D α = algebraMap ℚ _ α.re - α.im • (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    ext <;> simp [conjK]
  conv_lhs => rw [hα]
  conv_rhs => rw [hαc]
  rw [map_add, map_sub, map_smul, map_smul, φ₁.commutes, φ₂.commutes,
    add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hd, neg_mul, smul_neg,
    sub_eq_add_neg]
  congr 1
  simp only [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one]

theorem re_zero_of_anticomm_delta {δ r : ℍ[ℚ, q₁, 0, q₃]}
    (hδ_re : δ.re = 0) (hδ_qn : qnrd δ ≠ 0) (hanti : δ * r = -r * δ) :
    r.re = 0 := by
  have hsum0 : δ * r + r * δ = 0 := by rw [hanti, neg_mul, neg_add_cancel]
  have hI := congrArg QuaternionAlgebra.imI hsum0
  have hJ := congrArg QuaternionAlgebra.imJ hsum0
  have hK := congrArg QuaternionAlgebra.imK hsum0
  simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero,
    hδ_re, zero_mul, mul_zero, zero_add, add_zero] at hI hJ hK
  have hI' : (2 * r.re) * δ.imI = 0 := by linarith
  have hJ' : (2 * r.re) * δ.imJ = 0 := by linarith
  have hK' : (2 * r.re) * δ.imK = 0 := by linarith
  have him_ne : δ.imI ≠ 0 ∨ δ.imJ ≠ 0 ∨ δ.imK ≠ 0 := by
    by_contra hall; push Not at hall
    have hδ0 : δ = 0 := by ext <;> simp [hδ_re, hall.1, hall.2.1, hall.2.2]
    exact hδ_qn (by rw [hδ0]; simp [qnrd])
  have h2re : 2 * r.re = 0 := by
    rcases him_ne with h | h | h
    · exact (mul_eq_zero.mp hI').resolve_right h
    · exact (mul_eq_zero.mp hJ').resolve_right h
    · exact (mul_eq_zero.mp hK').resolve_right h
  linarith

theorem matRep_mod_eq_zero_iff {i : Fin h} {N : ℕ} (hN : 0 < N)
    (M : MatrixUnits (C.O i) N) (x : C.O i) :
    matRepOfMatrixUnits (classList_intOrder C i) hN M x = 0 ↔
      ∃ y ∈ C.O i, (x : ℍ[ℚ, q₁, 0, q₃]) = (N : ℤ) • y := by
  rw [matRepOfMatrixUnits_eq_zero_iff (classList_intOrder C i) hN M x, toRes_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y.1, y.2, ?_⟩
    have h1 := congrArg (Subtype.val : C.O i → ℍ[ℚ, q₁, 0, q₃]) hy
    rw [Subring.coe_mul, Subring.coe_natCast] at h1
    rw [h1, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, ← QuaternionAlgebra.coe_mul_eq_smul]; norm_cast
  · rintro ⟨y, hyO, hxy⟩
    refine ⟨⟨y, hyO⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_natCast, hxy, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
      ← QuaternionAlgebra.coe_mul_eq_smul]; norm_cast

theorem nrdZ_eq_of_qnrd {i : Fin h} (x : C.O i) (m : ℤ)
    (hq : qnrd (x : ℍ[ℚ, q₁, 0, q₃]) = (m : ℚ)) : nrdZ x = m := by
  have h1 : ((nrdZ x : ℤ) : ℚ) = (m : ℚ) := by
    rw [(classList_intOrder C i).nrdZ_cast]; exact hq
  exact_mod_cast h1

theorem trdZ_eq_zero_of_re {i : Fin h} (x : C.O i)
    (hre : (x : ℍ[ℚ, q₁, 0, q₃]).re = 0) : trdZ x = 0 := by
  have h1 : ((trdZ x : ℤ) : ℚ) = 0 := by
    rw [(classList_intOrder C i).trdZ_cast, hre]; ring
  exact_mod_cast h1

theorem qnrd_zsmul_quat (n : ℤ) (x : ℍ[ℚ, q₁, 0, q₃]) :
    qnrd (n • x) = (n : ℚ) ^ 2 * qnrd x := by
  rw [← Int.cast_smul_eq_zsmul ℚ, qnrd_smul]

end CRTHelpers

/-! ## Section 2: Lightweight matrix lemmas (`ZMod 2`, `ZMod 4`, and odd `ZMod q`) -/

section MatrixLemmas

theorem zmod2_odd_nat (n : ℕ) (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  simp [show (2 : ZMod 2) = 0 by decide]

theorem zmod2_mat_comm_sq_one (W R : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hW2 : W * W = 1) (hWne : W ≠ 1) (hcomm : W * R = R * W) (hdet : R.det = 1) :
    R = 1 ∨ R = W := by
  have h2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hW_cases : (W 0 0 = 1 ∧ W 0 1 = 1 ∧ W 1 0 = 0 ∧ W 1 1 = 1) ∨
      (W 0 0 = 1 ∧ W 0 1 = 0 ∧ W 1 0 = 1 ∧ W 1 1 = 1) ∨
      (W 0 0 = 0 ∧ W 0 1 = 1 ∧ W 1 0 = 1 ∧ W 1 1 = 0) := by
    have h00 : W 0 0 * W 0 0 + W 0 1 * W 1 0 = 1 := by
      have := congrFun (congrFun hW2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : W 0 0 * W 0 1 + W 0 1 * W 1 1 = 0 := by
      have := congrFun (congrFun hW2 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : W 1 0 * W 0 0 + W 1 1 * W 1 0 = 0 := by
      have := congrFun (congrFun hW2 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : W 1 0 * W 0 1 + W 1 1 * W 1 1 = 1 := by
      have := congrFun (congrFun hW2 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hne : ¬ (W 0 0 = 1 ∧ W 0 1 = 0 ∧ W 1 0 = 0 ∧ W 1 1 = 1) := by
      rintro ⟨e00, e01, e10, e11⟩
      apply hWne; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
    generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d at h00 h01 h10 h11 hne ⊢
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
      rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩) |
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩) |
        (exfalso; first | exact absurd h00 (by decide) | exact absurd h01 (by decide) |
          exact absurd h10 (by decide) | exact absurd h11 (by decide) | exact hne ⟨rfl, rfl, rfl, rfl⟩)
  have hc00 : W 0 0 * R 0 0 + W 0 1 * R 1 0 = R 0 0 * W 0 0 + R 0 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc01 : W 0 0 * R 0 1 + W 0 1 * R 1 1 = R 0 0 * W 0 1 + R 0 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc10 : W 1 0 * R 0 0 + W 1 1 * R 1 0 = R 1 0 * W 0 0 + R 1 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
  have hstep : ∀ a b c d : ZMod 2, W 0 0 = a → W 0 1 = b → W 1 0 = c → W 1 1 = d →
      (R 0 0 = 1 ∧ R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 1 1 = 1) ∨
        (R 0 0 = a ∧ R 0 1 = b ∧ R 1 0 = c ∧ R 1 1 = d) →
      R = 1 ∨ R = W := by
    rintro a b c d e00 e01 e10 e11 (⟨r00, r01, r10, r11⟩ | ⟨r00, r01, r10, r11⟩)
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [r00, r01, r10, r11]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11, r00, r01, r10, r11]
  rcases hW_cases with ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩
  · apply hstep _ _ _ _ e00 e01 e10 e11
    simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
      rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ |
        (exfalso; first | exact absurd hc00 (by decide) | exact absurd hc01 (by decide) |
          exact absurd hdet' (by decide))
  · apply hstep _ _ _ _ e00 e01 e10 e11
    simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
      rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ |
        (exfalso; first | exact absurd hc00 (by decide) |
          exact absurd hc10 (by decide) | exact absurd hdet' (by decide))
  · apply hstep _ _ _ _ e00 e01 e10 e11
    simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
      rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ |
        (exfalso; first | exact absurd hc00 (by decide) | exact absurd hc01 (by decide) |
          exact absurd hdet' (by decide))

theorem zmod2_mat_nilp_comm (W R : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hW2 : W * W = 0) (hcomm : W * R = R * W) (hdet : R.det = 1) :
    W * (1 + R) = 0 := by
  have h2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hW_cases : (W 0 0 = 0 ∧ W 0 1 = 0 ∧ W 1 0 = 0 ∧ W 1 1 = 0) ∨
      (W 0 0 = 0 ∧ W 0 1 = 1 ∧ W 1 0 = 0 ∧ W 1 1 = 0) ∨
      (W 0 0 = 0 ∧ W 0 1 = 0 ∧ W 1 0 = 1 ∧ W 1 1 = 0) ∨
      (W 0 0 = 1 ∧ W 0 1 = 1 ∧ W 1 0 = 1 ∧ W 1 1 = 1) := by
    have h00 : W 0 0 * W 0 0 + W 0 1 * W 1 0 = 0 := by
      have := congrFun (congrFun hW2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : W 0 0 * W 0 1 + W 0 1 * W 1 1 = 0 := by
      have := congrFun (congrFun hW2 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : W 1 0 * W 0 0 + W 1 1 * W 1 0 = 0 := by
      have := congrFun (congrFun hW2 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : W 1 0 * W 0 1 + W 1 1 * W 1 1 = 0 := by
      have := congrFun (congrFun hW2 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    generalize W 0 0 = a, W 0 1 = b, W 1 0 = c, W 1 1 = d at h00 h01 h10 h11 ⊢
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
      rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩) |
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) |
        (exfalso; first | exact absurd h00 (by decide) | exact absurd h01 (by decide) |
          exact absurd h10 (by decide) | exact absurd h11 (by decide))
  have hc00 : W 0 0 * R 0 0 + W 0 1 * R 1 0 = R 0 0 * W 0 0 + R 0 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc01 : W 0 0 * R 0 1 + W 0 1 * R 1 1 = R 0 0 * W 0 1 + R 0 1 * W 1 1 := by
    have := congrFun (congrFun hcomm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc10 : W 1 0 * R 0 0 + W 1 1 * R 1 0 = R 1 0 * W 0 0 + R 1 1 * W 1 0 := by
    have := congrFun (congrFun hcomm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
  rcases hW_cases with ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩ | ⟨e00, e01, e10, e11⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]
  · simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    have hR : R 1 0 = 0 ∧ R 1 1 = 1 := by
      generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
      rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
        rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ |
          (exfalso; first | exact absurd hc00 (by decide) | exact absurd hc01 (by decide) |
            exact absurd hdet' (by decide))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hR.1, hR.2,
        show (1 : ZMod 2) + 1 = 0 by decide]
  · simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    have hR : R 0 0 = 1 ∧ R 0 1 = 0 := by
      generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
      rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
        rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ |
          (exfalso; first | exact absurd hc00 (by decide) |
            exact absurd hc10 (by decide) | exact absurd hdet' (by decide))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hR.1, hR.2,
        show (1 : ZMod 2) + 1 = 0 by decide]
  · simp only [e00, e01, e10, e11] at hc00 hc01 hc10
    have hR : 1 + R 0 0 + R 1 0 = 0 ∧ R 0 1 + (1 + R 1 1) = 0 := by
      generalize R 0 0 = x, R 0 1 = y, R 1 0 = z, R 1 1 = w at hc00 hc01 hc10 hdet' ⊢
      rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
        rcases h2 z with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
        first | exact ⟨by decide, by decide⟩ |
          (exfalso; first | exact absurd hc00 (by decide) | exact absurd hc01 (by decide) |
            exact absurd hdet' (by decide))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hR.1, hR.2]

theorem zmod4_mat_det2_det3_mod2 (a b c x y z : ZMod 4)
    (hWdet : -(a * a) - b * c = 2) (hRdet : -(x * x) - y * z = 3)
    (hanti : 2 * a * x + b * z + c * y = 0) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 1) ∧
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y = 0) ∧
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0) := by
  have h4 : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  have hsq4 : ∀ u : ZMod 4, u ^ 2 = 0 ∨ u ^ 2 = 1 := by decide
  obtain ⟨hid_b, hid_c⟩ := traceless_anticomm_det_identity a b c x y z hanti
  have hW' : -a ^ 2 - b * c = 2 := by linear_combination hWdet
  have hR' : x ^ 2 + y * z = 1 := by
    have h3 : (3 : ZMod 4) = -1 := by decide
    rw [h3] at hRdet; linear_combination -hRdet
  rw [hW', hR'] at hid_b hid_c
  have hbc_odd : b ^ 2 = 1 ∨ c ^ 2 = 1 := by
    rcases h4 b with rfl | rfl | rfl | rfl <;> rcases h4 c with rfl | rfl | rfl | rfl
    all_goals first | left; decide | right; decide |
      (exfalso; rcases h4 a with rfl | rfl | rfl | rfl <;> exact absurd hWdet (by decide))
  have hfrom : ∀ (s t : ZMod 4), 1 = s ^ 2 + 2 * t ^ 2 →
      (t = 0 ∨ t = 2) ∧ (s = 1 ∨ s = 3) := by
    intro s t hst
    rcases h4 t with rfl | rfl | rfl | rfl <;> rcases h4 s with rfl | rfl | rfl | rfl <;>
      first | exact ⟨Or.inl rfl, Or.inl rfl⟩ | exact ⟨Or.inl rfl, Or.inr rfl⟩ |
        exact ⟨Or.inr rfl, Or.inl rfl⟩ | exact ⟨Or.inr rfl, Or.inr rfl⟩ |
        exact absurd hst (by decide)
  have hxyz : (x = 1 ∨ x = 3) ∧ (y = 0 ∨ y = 2) ∧ (z = 0 ∨ z = 2) := by
    rcases hbc_odd with hb1 | hc1
    · rw [hb1, one_mul] at hid_b
      obtain ⟨hy, hbx⟩ := hfrom _ _ hid_b
      have hbx_x : x = 1 ∨ x = 3 := by
        rcases h4 b with rfl | rfl | rfl | rfl
        · exact absurd hb1 (by decide)
        · rcases hy with rfl | rfl <;> rcases h4 x with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rcases h4 a with rfl | rfl | rfl | rfl <;>
                rcases hbx with h | h <;> exact absurd h (by decide))
        · exact absurd hb1 (by decide)
        · rcases hy with rfl | rfl <;> rcases h4 x with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rcases h4 a with rfl | rfl | rfl | rfl <;>
                rcases hbx with h | h <;> exact absurd h (by decide))
      have hz : z = 0 ∨ z = 2 := by
        have hanti2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 * a * x + b * z + c * y) = 0 := by
          rw [hanti, map_zero]
        have hy2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y = 0 := by
          rcases hy with rfl | rfl <;> decide
        have hb2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = 1 := by
          rcases h4 b with rfl | rfl | rfl | rfl <;>
            first | exact absurd hb1 (by decide) | decide
        simp only [map_add, map_mul, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 by decide,
          zero_mul, zero_add, hy2, mul_zero, add_zero, hb2, one_mul] at hanti2
        rcases h4 z with rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hanti2 (by decide)
      exact ⟨hbx_x, hy, hz⟩
    · rw [hc1, one_mul] at hid_c
      obtain ⟨hz, hcx⟩ := hfrom _ _ hid_c
      have hcx_x : x = 1 ∨ x = 3 := by
        rcases h4 c with rfl | rfl | rfl | rfl
        · exact absurd hc1 (by decide)
        · rcases hz with rfl | rfl <;> rcases h4 x with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rcases h4 a with rfl | rfl | rfl | rfl <;>
                rcases hcx with h | h <;> exact absurd h (by decide))
        · exact absurd hc1 (by decide)
        · rcases hz with rfl | rfl <;> rcases h4 x with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rcases h4 a with rfl | rfl | rfl | rfl <;>
                rcases hcx with h | h <;> exact absurd h (by decide))
      have hy : y = 0 ∨ y = 2 := by
        have hanti2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 * a * x + b * z + c * y) = 0 := by
          rw [hanti, map_zero]
        have hz2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0 := by
          rcases hz with rfl | rfl <;> decide
        have hc2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c = 1 := by
          rcases h4 c with rfl | rfl | rfl | rfl <;>
            first | exact absurd hc1 (by decide) | decide
        simp only [map_add, map_mul, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 by decide,
          zero_mul, zero_add, hz2, mul_zero, hc2, one_mul] at hanti2
        rcases h4 y with rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hanti2 (by decide)
      exact ⟨hcx_x, hy, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hxyz.1 with rfl | rfl <;> decide
  · rcases hxyz.2.1 with rfl | rfl <;> decide
  · rcases hxyz.2.2 with rfl | rfl <;> decide

theorem zmod4_mat_det2_det3_exists_sign (a b c x y z : ZMod 4)
    (hWdet : -(a * a) - b * c = 2) (hRdet : -(x * x) - y * z = 3)
    (hanti : 2 * a * x + b * z + c * y = 0) :
    let W : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![a, b; c, -a]
    let R : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![x, y; z, -x]
    W * (1 + R) = 0 ∨ W * (1 - R) = 0 := by
  have h4 : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  obtain ⟨hx2, hy2, hz2⟩ := zmod4_mat_det2_det3_mod2 a b c x y z hWdet hRdet hanti
  have hx : x = 1 ∨ x = 3 := by
    rcases h4 x with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx2 (by decide)
  have hy : y = 0 ∨ y = 2 := by
    rcases h4 y with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hy2 (by decide)
  have hz : z = 0 ∨ z = 2 := by
    rcases h4 z with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hz2 (by decide)
  -- Helper when `x = 1` (by negating `R` when `x = 3`).
  have hx1_lemma : ∀ (y' z' : ZMod 4), (y' = 0 ∨ y' = 2) → (z' = 0 ∨ z' = 2) →
      2 * a + b * z' + c * y' = 0 →
      (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (1 + !![1, y'; z', -1]) = 0 ∨
      (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (1 - !![1, y'; z', -1]) = 0 := by
    intro y' z' hy' hz' hanti1
    have hplus_iff : (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (1 + !![1, y'; z', -1]) = 0 ↔
        (2 * a + b * z' = 0 ∧ a * y' = 0 ∧ 2 * c - a * z' = 0 ∧ c * y' = 0) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := congrFun (congrFun h 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
      · rintro ⟨h00, h01, h10, h11⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination h00
        · linear_combination h01
        · linear_combination h10
        · linear_combination h11
    have hminus_iff : (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (1 - !![1, y'; z', -1]) = 0 ↔
        (b * z' = 0 ∧ -a * y' + 2 * b = 0 ∧ a * z' = 0 ∧ -c * y' - 2 * a = 0) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := congrFun (congrFun h 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun (congrFun h 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
      · rintro ⟨h00, h01, h10, h11⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination h00
        · linear_combination h01
        · linear_combination h10
        · linear_combination h11
    rw [hplus_iff, hminus_iff]
    rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl <;>
      rcases h4 c with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide) |
        exact absurd hWdet (by decide) | exact absurd hanti1 (by decide)
  rcases hx with rfl | rfl
  · exact hx1_lemma y z hy hz (by linear_combination hanti)
  · have hy_neg : -y = 0 ∨ -y = 2 := by rcases hy with rfl | rfl <;> [left; right] <;> decide
    have hz_neg : -z = 0 ∨ -z = 2 := by rcases hz with rfl | rfl <;> [left; right] <;> decide
    have hanti_neg : 2 * a + b * (-z) + c * (-y) = 0 := by
      have h3 : (3 : ZMod 4) = -1 := by decide
      rw [h3] at hanti
      linear_combination -hanti
    have hres := hx1_lemma (-y) (-z) hy_neg hz_neg hanti_neg
    have hReq : (!![(3 : ZMod 4), y; z, -(3 : ZMod 4)] : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
        -(!![(1 : ZMod 4), -y; -z, -1]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> decide
    dsimp only
    rw [hReq, ← sub_eq_add_neg, sub_neg_eq_add]
    exact hres.symm

/-- **Coordinate-free odd-prime gluing dichotomy**: for an odd prime `q ≠ p` with `q ∣ D.natAbs`,
`¬ q² ∣ D.natAbs`, `¬ q ∣ n₁`, and `n₁ + p * n₂ = m * D.natAbs`, any traceless anticommuting
`δ, r ∈ C.O i` of norms `D.natAbs` and `p * n₁ * n₂` satisfy
`(n₁ • δ + δ * r) ∈ q • C.O i` or `(n₁ • δ - δ * r) ∈ q • C.O i`. -/
theorem odd_prime_gluing_dichotomy {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)
    {D : ℤ} (_hD_neg : D < 0)
    {q : ℕ} (hq : q.Prime) (_hq2 : q ≠ 2) (hqp : q ≠ p)
    (hqD : q ∣ D.natAbs) (hq2D : ¬ q ^ 2 ∣ D.natAbs)
    {i : Fin h} {δ r : ℍ[ℚ, q₁, 0, q₃]}
    (hδ_O : δ ∈ C.O i) (hr_O : r ∈ C.O i)
    (hδ_re : δ.re = 0) (hr_re : r.re = 0)
    (hδ_nrd : qnrd δ = (D.natAbs : ℚ))
    (hδr_anti : δ * r = -r * δ)
    {m n₁ n₂ : ℕ}
    (hr_nrd : qnrd r = ((p * n₁ * n₂ : ℕ) : ℚ))
    (hsum : n₁ + p * n₂ = m * D.natAbs)
    (_hq_ndvd : ¬ q ∣ n₁) :
    (∃ u ∈ C.O i, (n₁ : ℤ) • δ + δ * r = (q : ℤ) • u) ∨
    (∃ u ∈ C.O i, (n₁ : ℤ) • δ - δ * r = (q : ℤ) • u) := by
  have : Fact q.Prime := ⟨hq⟩
  have hO := classList_intOrder C i
  let δO : C.O i := ⟨δ, hδ_O⟩
  let rO : C.O i := ⟨r, hr_O⟩
  obtain ⟨Mq⟩ := exists_matrixUnitsPow_of_glue (C.glue i i) (C.n_glue_diag i)
    (C.latt_glue_diag i) (C.star_mem i) hq hqp 1
  rw [pow_one] at Mq
  let ρ := matRepOfMatrixUnits hO hq.pos Mq
  set W := ρ δO
  set R := ρ rO
  have hWtr : W.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C δO hδ_re, Int.cast_zero]
  have hRtr : R.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C rO hr_re, Int.cast_zero]
  have hWZ : W * R + R * W = 0 := by
    rw [← map_mul, ← map_mul, ← map_add]
    have h0 : δO * rO + rO * δO = 0 := Subtype.ext <| by
      change δ * r + r * δ = 0; rw [hδr_anti, neg_mul, neg_add_cancel]
    rw [h0, map_zero]
  have hWdet : W.det = 0 := by
    rw [det_matRepOfMatrixUnits, nrdZ_eq_of_qnrd C δO (D.natAbs : ℤ) (by simpa using hδ_nrd)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd_natCast.mpr hqD)
  have hRdet : R.det = -((n₁ : ZMod q) ^ 2) := by
    rw [det_matRepOfMatrixUnits, nrdZ_eq_of_qnrd C rO ((p * n₁ * n₂ : ℕ) : ℤ) (by simpa using hr_nrd)]
    have hsum_q : (n₁ : ZMod q) + (p : ZMod q) * (n₂ : ZMod q) = 0 := by
      have h1 : ((n₁ + p * n₂ : ℕ) : ZMod q) = ((m * D.natAbs : ℕ) : ZMod q) := by rw [hsum]
      have h0 : (D.natAbs : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqD
      simpa [h0] using h1
    have hpn2 : (p : ZMod q) * (n₂ : ZMod q) = -(n₁ : ZMod q) := eq_neg_of_add_eq_zero_right hsum_q
    push_cast
    calc (p : ZMod q) * (n₁ : ZMod q) * (n₂ : ZMod q)
        = (n₁ : ZMod q) * ((p : ZMod q) * (n₂ : ZMod q)) := by ring
      _ = -(n₁ : ZMod q) ^ 2 := by rw [hpn2]; ring
  obtain ⟨hWd, hRd, hanti_e⟩ := traceless_anticomm_entries W R hWtr hRtr hWZ
  obtain ⟨hid_b, hid_c⟩ := traceless_anticomm_det_identity
    (W 0 0) (W 0 1) (W 1 0) (R 0 0) (R 0 1) (R 1 0) hanti_e
  have hW11 : W 1 1 = -W 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hWtr)
  have hR11 : R 1 1 = -R 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hRtr)
  have hWdet' : -(W 0 0) ^ 2 - W 0 1 * W 1 0 = 0 := hWd.symm.trans hWdet
  have hRneg : R 0 0 ^ 2 + R 0 1 * R 1 0 = (n₁ : ZMod q) ^ 2 := by
    have : -(R 0 0 ^ 2 + R 0 1 * R 1 0) = -(n₁ : ZMod q) ^ 2 := by linear_combination hRd.symm.trans hRdet
    exact neg_inj.mp this
  rw [hRneg, hWdet', zero_mul, add_zero] at hid_b hid_c
  -- `W 0 1 ≠ 0 ∨ W 1 0 ≠ 0`, since otherwise `W = 0`, contradicting `¬ q² ∣ D.natAbs`.
  have hne : W 0 1 ≠ 0 ∨ W 1 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have ha0 : W 0 0 = 0 := by
      rw [hall.1, zero_mul, sub_zero, neg_eq_zero] at hWdet'
      exact sq_eq_zero_iff.mp hWdet'
    have hW0 : W = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [ha0, hall.1, hall.2, hW11]
    obtain ⟨w, hwO, hδw⟩ := (matRep_mod_eq_zero_iff C hq.pos Mq δO).mp hW0
    have hqn_w := congrArg qnrd hδw
    rw [hδ_nrd, qnrd_zsmul_quat] at hqn_w
    have hnw : ((nrdZ (⟨w, hwO⟩ : C.O i) : ℤ) : ℚ) = qnrd w := hO.nrdZ_cast ⟨w, hwO⟩
    have hq2_z : (D.natAbs : ℤ) = (q : ℤ) ^ 2 * nrdZ (⟨w, hwO⟩ : C.O i) := by
      have h1 : ((D.natAbs : ℤ) : ℚ) = (((q : ℤ) ^ 2 * nrdZ (⟨w, hwO⟩ : C.O i) : ℤ) : ℚ) := by
        rw [Int.cast_natCast, hqn_w, ← hnw]; push_cast; ring
      exact_mod_cast h1
    have hq2_nat : q ^ 2 ∣ D.natAbs :=
      Int.natCast_dvd_natCast.mp (by rw [Nat.cast_pow]; exact ⟨nrdZ ⟨w, hwO⟩, hq2_z⟩)
    exact hq2D hq2_nat
  -- Explicit scalar proportionality `W * R = lam • W` with `lam^2 = n₁^2` in the field `ZMod q`!
  have hWR_b : W 0 1 • (W * R) = (W 0 0 * R 0 1 - W 0 1 * R 0 0) • W := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hW11, hR11]
    · linear_combination W 0 1 * hanti_e + R 0 1 * hWdet'
    · ring
    · linear_combination -W 0 0 * hanti_e - 2 * R 0 0 * hWdet'
    · linear_combination -R 0 1 * hWdet'
  have hWR_c : W 1 0 • (W * R) = (W 1 0 * R 0 0 - W 0 0 * R 1 0) • W := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hW11, hR11]
    · linear_combination -R 1 0 * hWdet'
    · linear_combination W 0 0 * hanti_e + 2 * R 0 0 * hWdet'
    · ring
    · linear_combination W 1 0 * hanti_e + R 1 0 * hWdet'
  have hex_lam : ∃ lam : ZMod q, W * R = lam • W ∧ lam ^ 2 = (n₁ : ZMod q) ^ 2 := by
    rcases hne with hb | hc
    · refine ⟨(W 0 0 * R 0 1 - W 0 1 * R 0 0) * (W 0 1)⁻¹, ?_, ?_⟩
      · calc W * R = ((W 0 1)⁻¹ * W 0 1) • (W * R) := by rw [inv_mul_cancel₀ hb, one_smul]
          _ = (W 0 1)⁻¹ • (W 0 1 • (W * R)) := (smul_smul _ _ _).symm
          _ = (W 0 1)⁻¹ • ((W 0 0 * R 0 1 - W 0 1 * R 0 0) • W) := by rw [hWR_b]
          _ = _ := by rw [smul_smul, mul_comm]
      · have hneg : (W 0 0 * R 0 1 - W 0 1 * R 0 0) ^ 2 = (W 0 1 * R 0 0 - W 0 0 * R 0 1) ^ 2 := by ring
        rw [mul_pow, inv_pow, hneg, ← hid_b]
        field_simp [hb]
    · refine ⟨(W 1 0 * R 0 0 - W 0 0 * R 1 0) * (W 1 0)⁻¹, ?_, ?_⟩
      · calc W * R = ((W 1 0)⁻¹ * W 1 0) • (W * R) := by rw [inv_mul_cancel₀ hc, one_smul]
          _ = (W 1 0)⁻¹ • (W 1 0 • (W * R)) := (smul_smul _ _ _).symm
          _ = (W 1 0)⁻¹ • ((W 1 0 * R 0 0 - W 0 0 * R 1 0) • W) := by rw [hWR_c]
          _ = _ := by rw [smul_smul, mul_comm]
      · rw [mul_pow, inv_pow, ← hid_c]
        field_simp [hc]
  obtain ⟨lam, hWR_eq, hlam_sq⟩ := hex_lam
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · right
    have h0 : ρ ((n₁ : ℤ) • δO - δO * rO) = 0 := by
      rw [map_sub, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast,
        show ρ δO = W from rfl, show ρ rO = R from rfl, hWR_eq, hpos, sub_self]
    obtain ⟨u, huO, hu⟩ := (matRep_mod_eq_zero_iff C hq.pos Mq ((n₁ : ℤ) • δO - δO * rO)).mp h0
    exact ⟨u, huO, by simpa using hu⟩
  · left
    have h0 : ρ ((n₁ : ℤ) • δO + δO * rO) = 0 := by
      rw [map_add, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast,
        show ρ δO = W from rfl, show ρ rO = R from rfl, hWR_eq, hneg, neg_smul, add_neg_cancel]
    obtain ⟨u, huO, hu⟩ := (matRep_mod_eq_zero_iff C hq.pos Mq ((n₁ : ℤ) • δO + δO * rO)).mp h0
    exact ⟨u, huO, by simpa using hu⟩

end MatrixLemmas

/-! ## Section 3: Ramified prime representatives and intertwiner divisibility -/

section RamifiedIntertwiners

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)
variable {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
variable [Fact (¬ IsSquare (D : ℚ))]

/-- Any ramified prime `𝔭` with `𝔭² = (q)` is fixed by complex conjugation: `conjIdeal 𝔭 = 𝔭`. -/
theorem conjIdeal_eq_of_ramified {q : ℕ}
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :
    conjIdeal 𝔭.1 = 𝔭.1 := by
  have hle : 𝔭.1 * 𝔭.1 ≤ conjIdeal 𝔭.1 := by
    rw [h𝔭_sq]
    have hq_le : Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭.1 := by
      rw [← h𝔭_sq]; exact Ideal.mul_le_left
    have hqc : conjIdeal (Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) ≤ conjIdeal 𝔭.1 :=
      Ideal.map_mono (f := (conjOK (D := D)).toRingHom) hq_le
    have hq_eq : conjIdeal (Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
        Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
      simpa using conjIdeal_span_int (D := D) (q : ℤ)
    rwa [hq_eq] at hqc
  have hcp : (conjIdeal 𝔭.1).IsPrime := Ideal.map_isPrime_of_equiv conjOK
  have hle' : 𝔭.1 ≤ conjIdeal 𝔭.1 := by rcases hcp.mul_le.mp hle with h | h <;> exact h
  exact ((h𝔭_prime.isMaximal (nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le hcp.ne_top hle').symm

/-- **Ramified prime transition element** `z ∈ bimodN C e.1 e'.1` for `e' = clKAct [𝔭] e`. -/
theorem ramified_rep {q : ℕ} (hq : q.Prime)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = q)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    let e' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭) e
    ∃ z ∈ bimodN C e.1 e'.1,
      qnrd z = nrdScaleN C e.1 e'.1 * (q : ℚ) ∧
      (∀ α : QuadraticAlgebra ℚ (D : ℚ) 0,
        (embRep C hd e).1 α * z = z * (embRep C hd e').1 α) ∧
      (∀ πK ∈ 𝔭.1, ∃ t ∈ bimodN C e'.1 e.1,
        (embRep C hd e).1 (algebraMap (𝓞 _) _ πK) = z * t) ∧
      (∀ (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
        (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C e.1 (embRep C hd e).1 𝔭.1) →
        ∃ c' ∈ bimodN C i₀ e'.1, c * z = (q : ℤ) • c') ∧
      (∀ w ∈ C.I e'.1, w * adjN C e.1 e'.1 z ∈ embIdealMulOK C e.1 (embRep C hd e).1 𝔭.1) := by
  intro hd e'
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨g, hg_bim, hg_norm0, hg_qnrd, hL, hg_comm⟩ :=
    exists_embIdealMulOK_rep_eq_rmul C hD_neg hD_fund e 𝔭
  have hg_norm : qnrd g = nrdScaleN C e'.1 e.1 * (q : ℚ) := h𝔭_norm ▸ hg_norm0
  set z : ℍ[ℚ, q₁, 0, q₃] := adjN C e'.1 e.1 g
  have hz_bim : z ∈ bimodN C e.1 e'.1 := adjN_mem_bimodN C hg_bim
  have hz_norm : qnrd z = nrdScaleN C e.1 e'.1 * (q : ℚ) := by
    rw [qnrd_adjN, hg_norm, nrdScaleN_inv]
    calc nrdScaleN C e.1 e'.1 ^ 2 * (nrdScaleN C e'.1 e.1 * (q : ℚ))
        = nrdScaleN C e.1 e'.1 * (nrdScaleN C e.1 e'.1 * nrdScaleN C e'.1 e.1) * (q : ℚ) := by ring
      _ = nrdScaleN C e.1 e'.1 * (q : ℚ) := by rw [nrdScaleN_mul_symm, mul_one]
  have hzg : z * g = (q : ℚ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := adjN_mul_self_of_qnrd C hg_norm
  have hgz : g * z = (q : ℚ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := self_mul_adjN_of_qnrd C hg_norm
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hz_comm : ∀ α : K, (embRep C hd e).1 α * z = z * (embRep C hd e').1 α := fun α ↦ by
    have h2 : (q : ℚ) • ((embRep C hd e).1 α * z) = (q : ℚ) • (z * (embRep C hd e').1 α) := by
      calc (q : ℚ) • ((embRep C hd e).1 α * z)
          = ((q : ℚ) • (1 : ℍ[ℚ, q₁, 0, q₃])) * ((embRep C hd e).1 α * z) := by
              rw [Algebra.smul_mul_assoc, one_mul]
        _ = z * (g * (embRep C hd e).1 α) * z := by rw [← hzg]; simp only [mul_assoc]
        _ = z * ((embRep C hd e').1 α * g) * z := by rw [← hg_comm α]
        _ = z * (embRep C hd e').1 α * (g * z) := by simp only [mul_assoc]
        _ = (q : ℚ) • (z * (embRep C hd e').1 α) := by rw [hgz, Algebra.mul_smul_comm, mul_one]
    have h3 := congrArg ((q : ℚ)⁻¹ • ·) h2
    simpa [smul_smul, hq_ne] using h3
  have hz_t : ∀ πK ∈ 𝔭.1, ∃ t ∈ bimodN C e'.1 e.1,
      (embRep C hd e).1 (algebraMap (𝓞 K) K πK) = z * t := by
    intro πK hπK
    refine ⟨(q : ℚ)⁻¹ • (g * (embRep C hd e).1 (algebraMap (𝓞 K) K πK)), ?_, ?_⟩
    · rw [mem_bimodN_iff]
      intro w hw
      have hwg : w * g ∈ embIdealMulOK C e.1 (embRep C hd e).1 𝔭.1 :=
        hL.symm ▸ mul_mem_rmul hw g
      have hprod : w * g * (embRep C hd e).1 (algebraMap (𝓞 K) K πK) ∈
          embIdealMulOK C e.1 (embRep C hd e).1 (𝔭.1 * 𝔭.1) := by
        refine AddSubgroup.closure_induction
          (p := fun y _ ↦ y * (embRep C hd e).1 (algebraMap (𝓞 K) K πK) ∈
            embIdealMulOK C e.1 (embRep C hd e).1 (𝔭.1 * 𝔭.1)) ?_ ?_ ?_ ?_ hwg
        · rintro _ ⟨u, hu, α, hα, rfl⟩
          rw [mul_assoc, ← map_mul, ← map_mul]
          exact AddSubgroup.subset_closure ⟨u, hu, α * πK, Ideal.mul_mem_mul hα hπK, rfl⟩
        · rw [zero_mul]; exact (embIdealMulOK C _ _ _).zero_mem
        · intro a b _ _ ha hb; rw [add_mul]; exact (embIdealMulOK C _ _ _).add_mem ha hb
        · intro a _ ha; rw [neg_mul]; exact (embIdealMulOK C _ _ _).neg_mem ha
      rw [h𝔭_sq, embIdealMulOK_span_singleton C hD_neg hD_fund (embRep C hd e)] at hprod
      obtain ⟨u, hu, hu_eq⟩ := mem_rmul.mp hprod
      have hq_map : (embRep C hd e).1 (algebraMap (𝓞 K) K ((q : ℕ) : 𝓞 K)) =
          ((q : ℚ) : ℍ[ℚ, q₁, 0, q₃]) := by
        rw [map_natCast, map_natCast]; ext <;> simp
      rw [hq_map, QuaternionAlgebra.mul_coe_eq_smul] at hu_eq
      have heq : w * ((q : ℚ)⁻¹ • (g * (embRep C hd e).1 (algebraMap (𝓞 K) K πK))) = u := by
        rw [Algebra.mul_smul_comm, ← mul_assoc, ← hu_eq, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
      rwa [heq]
    · rw [Algebra.mul_smul_comm, ← mul_assoc, hzg, Algebra.smul_mul_assoc, one_mul,
        smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
  have hz_div : ∀ (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
      (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C e.1 (embRep C hd e).1 𝔭.1) →
      ∃ c' ∈ bimodN C i₀ e'.1, c * z = (q : ℤ) • c' := by
    intro i₀ c hc
    refine ⟨(q : ℚ)⁻¹ • (c * z), ?_, ?_⟩
    · rw [mem_bimodN_iff]
      intro w hw
      have hwc : w * c ∈ rmul (C.I e'.1) g := hL ▸ hc w hw
      obtain ⟨u, hu, hug⟩ := mem_rmul.mp hwc
      have heq : w * ((q : ℚ)⁻¹ • (c * z)) = u := by
        rw [Algebra.mul_smul_comm, ← mul_assoc, ← hug, mul_assoc, hgz,
          Algebra.mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
      rwa [heq]
    · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
  refine ⟨z, hz_bim, hz_norm, hz_comm, hz_t, hz_div, ?_⟩
  intro w hw
  rw [adjN_invol C e'.1 e.1 g, hL]
  exact mul_mem_rmul hw g

/-- Helper: if `L ≠ ⊥` is an ideal of `𝓞 K` with `q ∣ Ideal.absNorm L` and `𝔭` is a ramified prime
with `𝔭² = (q)`, then `𝔭 ∣ L`. -/
theorem ramified_prime_dvd_of_absNorm {q : ℕ} (hq : q.Prime)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (L : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (hL_ne : L ≠ ⊥) (hqL : q ∣ Ideal.absNorm L) :
    𝔭.1 ∣ L := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
    have hu1 : u = 1 := Subsingleton.elim u 1
    simpa [hu1] using hu
  have hnp : Ideal.absNorm L =
      ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
    conv_lhs => rw [← hprod, map_multiset_prod]
  rw [hnp] at hqL
  have hmult : ∀ M : Multiset (Ideal (𝓞 K)), q ∣ (M.map Ideal.absNorm).prod →
      ∃ 𝔮 ∈ M, q ∣ Ideal.absNorm 𝔮 := by
    intro M hM
    induction M using Multiset.induction with
    | empty => simp at hM; exact absurd hM hq.ne_one
    | @cons a M ihM =>
      rw [Multiset.map_cons, Multiset.prod_cons] at hM
      rcases hq.dvd_mul.mp hM with ha | hM'
      · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
      · obtain ⟨𝔮, h𝔮, hqq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hqq⟩
  obtain ⟨𝔮, h𝔮_mem, hqq⟩ := hmult _ hqL
  have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
  have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
  have hq_mem_𝔮 : ((q : ℕ) : 𝓞 K) ∈ 𝔮 := by
    have : Fact q.Prime := ⟨hq⟩
    have hcard : q ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hqq
    have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
    have : Finite (𝓞 K ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
    have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) q hcard
    have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hq.ne_one hx.symm
    have hqx : ((q : ℕ) : 𝓞 K ⧸ 𝔮) * x = 0 := by
      rw [show ((q : ℕ) : 𝓞 K ⧸ 𝔮) * x = q • x by rw [nsmul_eq_mul],
        ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
    rcases mul_eq_zero.mp hqx with hq0 | hx0'
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hq0)
    · exact absurd hx0' hx0
  have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by
    rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem_𝔮)
  have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
  have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h𝔭_le
  rw [h𝔭_eq]
  exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem

/-- **Divisibility of intertwiners by a ramified prime `𝔭` (`𝔭² = (q)`)**. -/
theorem intertwiner_ramified_props (hjac : jacobiSym D p = -1)
    {q : ℕ} (hq : q.Prime)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = q)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {c : ℍ[ℚ, q₁, 0, q₃]} {n : ℕ} (hn_pos : 0 < n)
    (hc : c ∈ IntertwineSet C hD_fund e₁ e₂ n) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    (q ∣ n → ∀ πK ∈ 𝔭.1, ∃ z ∈ bimodN C e₁.1 e₂.1,
      (embRep C hd e₁).1 (algebraMap (𝓞 _) _ πK) * c = (q : ℤ) • z) ∧
    (q ∣ n → ∀ w ∈ C.I e₁.1, w * c ∈ embIdealMulOK C e₂.1 (embRep C hd e₂).1 𝔭.1) ∧
    (q * q ∣ n → ∃ z ∈ bimodN C e₁.1 e₂.1, c = (q : ℤ) • z) := by
  intro hd
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  obtain ⟨hc_bim, hc_comm, hc_nrd⟩ := hc
  -- Pick `𝔞` with `clKAct [𝔞] e₁ = e₂` and exact transition element `g ∈ bimodN e₂.1 e₁.1`.
  obtain ⟨A₁, hA₁⟩ := he₁
  obtain ⟨A₂, hA₂⟩ := he₂
  obtain ⟨𝔞, h𝔞_cls⟩ := ClassGroup.mk0_surjective (A₂ * A₁⁻¹)
  have hact : clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e₂ := by
    rw [h𝔞_cls, ← hA₁, ← hA₂, ← clKAct_mul, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨g, hg_bim0, hg_norm0, hg_qnrd, hL0, hg_comm0⟩ :=
    exists_embIdealMulOK_rep_eq_rmul C hD_neg hD_fund e₁ 𝔞
  have hg_bim : g ∈ bimodN C e₂.1 e₁.1 := hact ▸ hg_bim0
  have hg_norm : qnrd g = nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ) := hact ▸ hg_norm0
  have hL : embIdealMulOK C e₁.1 φ₁.1 𝔞.1 = rmul (C.I e₂.1) g := hact ▸ hL0
  have hg_comm : ∀ z : K, φ₂.1 z * g = g * φ₁.1 z := fun z ↦ by
    have h := hg_comm0 z
    revert h; generalize clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e' at hact ⊢
    subst hact; exact id
  have hconj_eq : conjAlgHom g hg_qnrd φ₁.1 = φ₂.1 := AlgHom.ext fun z ↦ by
    simp only [conjAlgHom_apply, ← hg_comm z, mul_assoc, mul_qinv hg_qnrd, mul_one]
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔞.2
  -- `c * g = φ₁ α` for `α ∈ 𝔞.1`, `(α) = 𝔞 * I` with `absNorm I = n`.
  have hcg_comm : (c * g) * φ₁.1 ⟨0, 1⟩ = φ₁.1 ⟨0, 1⟩ * (c * g) := by
    calc (c * g) * φ₁.1 ⟨0, 1⟩ = c * (g * φ₁.1 ⟨0, 1⟩) := by rw [mul_assoc]
      _ = c * (φ₂.1 ⟨0, 1⟩ * g) := by rw [← hg_comm ⟨0, 1⟩]
      _ = (c * φ₂.1 ⟨0, 1⟩) * g := by rw [← mul_assoc]
      _ = (φ₁.1 ⟨0, 1⟩ * c) * g := by rw [← hc_comm]
      _ = φ₁.1 ⟨0, 1⟩ * (c * g) := by rw [mul_assoc]
  obtain ⟨αK, hαK⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hD_neg φ₁.1 hcg_comm
  have hcg_O : c * g ∈ C.O e₁.1 := by
    change c * g ∈ (C.O e₁.1).toAddSubgroup
    rw [← bimodN_self C e₁.1]
    exact bimodN_mul C hc_bim hg_bim
  have hα_int : IsIntegral ℤ αK :=
    (mem_toSubalgebra_iff_isIntegral hD_neg hD_fund αK).mp ((φ₁.2 αK).mp (hαK.symm ▸ hcg_O))
  let α : 𝓞 K := ⟨αK, hα_int⟩
  have hα_eq : φ₁.1 (algebraMap (𝓞 K) K α) = c * g := hαK
  have hα_mem_𝔞 : α ∈ 𝔞.1 := by
    have hspan_le : embIdealMulOK C e₁.1 φ₁.1 (Ideal.span {α}) ≤ embIdealMulOK C e₁.1 φ₁.1 𝔞.1 := by
      rw [embIdealMulOK_span_singleton C hD_neg hD_fund φ₁ α, hα_eq, hL]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
      rw [← mul_assoc]
      exact mul_mem_rmul ((mem_bimodN_iff C e₁.1 e₂.1 c).mp hc_bim y hy) g
    set 𝔧 : Ideal (𝓞 K) := 𝔞.1 ⊔ Ideal.span {α}
    have h𝔞_le_𝔧 : 𝔞.1 ≤ 𝔧 := le_sup_left
    have h𝔧_eq : embIdealMulOK C e₁.1 φ₁.1 𝔧 = embIdealMulOK C e₁.1 φ₁.1 𝔞.1 := by
      apply le_antisymm
      · refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨y, hy, x, hx, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add, map_add, mul_add]
        exact (embIdealMulOK C e₁.1 φ₁.1 𝔞.1).add_mem
          (AddSubgroup.subset_closure ⟨y, hy, a, ha, rfl⟩)
          (hspan_le (AddSubgroup.subset_closure ⟨y, hy, b, hb, rfl⟩))
      · refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨y, hy, a, ha, rfl⟩
        exact AddSubgroup.subset_closure ⟨y, hy, a, h𝔞_le_𝔧 ha, rfl⟩
    obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔧
    have h𝔠_ne : 𝔠 ≠ ⊥ := fun h0 ↦ h𝔞_ne (by rw [h𝔠, h0, Ideal.mul_bot])
    have h𝔠_top : 𝔠 = ⊤ := by
      have hrmul : rmul (embIdealMulOK C e₂.1 φ₂.1 𝔠) g = rmul (C.I e₂.1) g := by
        rw [← hconj_eq, ← embIdealMulOK_mul C hg_qnrd (h𝔧_eq.trans hL), ← h𝔠, hL]
      have hself : embIdealMulOK C e₂.1 φ₂.1 𝔠 = C.I e₂.1 := by
        ext w
        constructor
        · intro hw; exact embIdealMulOK_le C hD_neg hD_fund φ₂ 𝔠 hw
        · intro hw
          have hwg : w * g ∈ rmul (embIdealMulOK C e₂.1 φ₂.1 𝔠) g :=
            hrmul.symm ▸ mul_mem_rmul hw g
          obtain ⟨u, hu, hug⟩ := mem_rmul.mp hwg
          rwa [← mulRight_injective hg_qnrd hug]
      exact ideal_eq_top_of_embIdealMulOK_eq_self C hD_neg hD_fund φ₂ h𝔠_ne hself
    have h𝔧_eq_𝔞 : 𝔧 = 𝔞.1 := by rw [h𝔠, h𝔠_top, Ideal.mul_top]
    exact h𝔧_eq_𝔞 ▸ (le_sup_right (a := 𝔞.1) (Ideal.subset_span (Set.mem_singleton α)))
  obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem_𝔞))
  have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞.1 * n := by
    have hq' : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞.1 * n : ℕ) : ℚ) := by
      rw [← qnrd_optEmb_OK C hD_neg hD_fund φ₁ α, hα_eq, qnrd_mul, hc_nrd, hg_norm]
      calc nrdScaleN C e₁.1 e₂.1 * (n : ℚ) * (nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ))
          = (nrdScaleN C e₁.1 e₂.1 * nrdScaleN C e₂.1 e₁.1) * ((Ideal.absNorm 𝔞.1 : ℚ) * (n : ℚ)) := by ring
        _ = ((Ideal.absNorm 𝔞.1 * n : ℕ) : ℚ) := by rw [nrdScaleN_mul_symm, one_mul, Nat.cast_mul]
    exact_mod_cast hq'
  have hI_norm : Ideal.absNorm I = n := by
    have h1 := congrArg Ideal.absNorm hI_eq
    rw [map_mul, hα_norm] at h1
    have h𝔞_pos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞_ne)
    exact mul_left_cancel₀ h𝔞_pos.ne' h1.symm
  have hI_ne : I ≠ ⊥ := fun hb ↦ by rw [hb, Ideal.absNorm_bot] at hI_norm; omega
  have hβ_mem_bim : ∀ β ∈ 𝔞.1, φ₁.1 (algebraMap (𝓞 K) K β) * qinv g ∈ bimodN C e₁.1 e₂.1 := by
    intro β hβ
    rw [mem_bimodN_iff]
    intro w hw
    have h1 : w * φ₁.1 (algebraMap (𝓞 K) K β) ∈ rmul (C.I e₂.1) g :=
      hL ▸ AddSubgroup.subset_closure ⟨w, hw, β, hβ, rfl⟩
    obtain ⟨u, hu, hug⟩ := mem_rmul.mp h1
    rw [← mul_assoc, ← hug, mul_assoc, mul_qinv hg_qnrd, mul_one]; exact hu
  have hspan_q_mul : ∀ x ∈ Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1, ∃ β ∈ 𝔞.1, x = ((q : ℕ) : 𝓞 K) * β := by
    intro x hx
    have hsub : Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1 ≤
        Submodule.map (LinearMap.mulLeft (𝓞 K) ((q : ℕ) : 𝓞 K)) 𝔞.1 := by
      rw [Ideal.mul_le]; intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r * b, 𝔞.1.mul_mem_left r hb, by change ((q : ℕ) : 𝓞 K) * (r * b) = ((q : ℕ) : 𝓞 K) * r * b; ring⟩
    obtain ⟨β, hβ, hβ_eq⟩ := hsub hx
    exact ⟨β, hβ, hβ_eq.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hqn πK hπK
    obtain ⟨I', hI'⟩ := ramified_prime_dvd_of_absNorm hq 𝔭 h𝔭_prime h𝔭_sq I hI_ne (hI_norm ▸ hqn)
    have hmem : πK * α ∈ Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1 := by
      have hle : Ideal.span {πK * α} ≤ Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1 := by
        rw [← Ideal.span_singleton_mul_span_singleton, hI_eq, hI', ← h𝔭_sq]
        calc Ideal.span {πK} * (𝔞.1 * (𝔭.1 * I'))
            = (Ideal.span {πK} * 𝔭.1) * 𝔞.1 * I' := by ring
          _ ≤ (𝔭.1 * 𝔭.1) * 𝔞.1 * ⊤ :=
              Ideal.mul_mono (Ideal.mul_mono_left (Ideal.mul_mono_left
                (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπK)))) le_top
          _ = (𝔭.1 * 𝔭.1) * 𝔞.1 := Ideal.mul_top _
      exact hle (Ideal.subset_span rfl)
    obtain ⟨β, hβ_𝔞, hβ_eq⟩ := hspan_q_mul _ hmem
    refine ⟨φ₁.1 (algebraMap (𝓞 K) K β) * qinv g, hβ_mem_bim β hβ_𝔞, ?_⟩
    have h1 : φ₁.1 (algebraMap (𝓞 K) K πK) * (c * g) =
        ((q : ℚ) : ℍ[ℚ, q₁, 0, q₃]) * φ₁.1 (algebraMap (𝓞 K) K β) := by
      have h2 := congrArg (fun z : 𝓞 K ↦ φ₁.1 (algebraMap (𝓞 K) K z)) hβ_eq
      rw [map_mul, map_mul, map_mul, map_mul, hα_eq, map_natCast, map_natCast] at h2
      simpa [← QuaternionAlgebra.coe_natCast] using h2
    have h2 := congrArg (· * qinv g) h1
    rw [mul_assoc, mul_assoc c, mul_qinv hg_qnrd, mul_one, mul_assoc,
      QuaternionAlgebra.coe_mul_eq_smul] at h2
    simpa [← Int.cast_smul_eq_zsmul ℚ] using h2
  · intro hqn w hw
    obtain ⟨I', hI'⟩ := ramified_prime_dvd_of_absNorm hq 𝔭 h𝔭_prime h𝔭_sq I hI_ne (hI_norm ▸ hqn)
    have hα_in : α ∈ 𝔞.1 * 𝔭.1 := by
      have hle : Ideal.span {α} ≤ 𝔞.1 * 𝔭.1 := by
        rw [hI_eq, hI', ← mul_assoc]; exact Ideal.mul_le_left
      exact hle (Ideal.subset_span rfl)
    have hwc_g : w * c * g ∈ embIdealMulOK C e₁.1 φ₁.1 (𝔞.1 * 𝔭.1) := by
      rw [mul_assoc, ← hα_eq]
      exact AddSubgroup.subset_closure ⟨w, hw, α, hα_in, rfl⟩
    rw [embIdealMulOK_mul C hg_qnrd hL, hconj_eq] at hwc_g
    obtain ⟨y, hy, hyg⟩ := mem_rmul.mp hwc_g
    rwa [← mulRight_injective hg_qnrd hyg]
  · intro hq2n
    obtain ⟨I', hI'⟩ := ramified_prime_dvd_of_absNorm hq 𝔭 h𝔭_prime h𝔭_sq I hI_ne
      (hI_norm ▸ dvd_trans (dvd_mul_right q q) hq2n)
    have hI'_ne : I' ≠ ⊥ := fun hb ↦ hI_ne (by rw [hI', hb, Ideal.mul_bot])
    have hI'_norm : q ∣ Ideal.absNorm I' := by
      have hm := congrArg Ideal.absNorm hI'
      rw [map_mul, hI_norm, h𝔭_norm] at hm
      obtain ⟨k, hk⟩ := hq2n
      rw [hk, mul_assoc] at hm
      exact ⟨k, mul_left_cancel₀ hq.ne_zero hm.symm⟩
    obtain ⟨I'', hI''⟩ := ramified_prime_dvd_of_absNorm hq 𝔭 h𝔭_prime h𝔭_sq I' hI'_ne hI'_norm
    have hmem : α ∈ Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1 := by
      have hle : Ideal.span {α} ≤ Ideal.span {((q : ℕ) : 𝓞 K)} * 𝔞.1 := by
        rw [hI_eq, hI', hI'', ← h𝔭_sq]
        calc 𝔞.1 * (𝔭.1 * (𝔭.1 * I''))
            = (𝔭.1 * 𝔭.1) * 𝔞.1 * I'' := by ring
          _ ≤ (𝔭.1 * 𝔭.1) * 𝔞.1 * ⊤ := Ideal.mul_mono_right le_top
          _ = (𝔭.1 * 𝔭.1) * 𝔞.1 := Ideal.mul_top _
      exact hle (Ideal.subset_span rfl)
    obtain ⟨β, hβ_𝔞, hβ_eq⟩ := hspan_q_mul _ hmem
    refine ⟨φ₁.1 (algebraMap (𝓞 K) K β) * qinv g, hβ_mem_bim β hβ_𝔞, ?_⟩
    have h1 : c * g = ((q : ℚ) : ℍ[ℚ, q₁, 0, q₃]) * φ₁.1 (algebraMap (𝓞 K) K β) := by
      have h2 := congrArg (fun z : 𝓞 K ↦ φ₁.1 (algebraMap (𝓞 K) K z)) hβ_eq
      rw [map_mul, map_mul, hα_eq, map_natCast, map_natCast] at h2
      simpa [← QuaternionAlgebra.coe_natCast] using h2
    have h2 := congrArg (· * qinv g) h1
    rw [mul_assoc c, mul_qinv hg_qnrd, mul_one, mul_assoc, QuaternionAlgebra.coe_mul_eq_smul] at h2
    simpa [← Int.cast_smul_eq_zsmul ℚ] using h2

/-- **Divisibility of anti-intertwiners by a ramified prime `𝔭` (`𝔭² = (q)`)**, stated directly for
`d₂ = c₂ * alElem C e₂.1` by reducing to `intertwiner_ramified_props` via `e₂W = alAct (conjEmbClass e₂)`. -/
theorem antiIntertwiner_ramified_props (hjac : jacobiSym D p = -1)
    {q : ℕ} (hq : q.Prime)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = q)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {c₂ : ℍ[ℚ, q₁, 0, q₃]} {n₂ : ℕ} (hn₂_pos : 0 < n₂)
    (hc₂ : c₂ ∈ AntiIntertwineSet C hD_fund e₁ e₂ n₂) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    let d₂ := c₂ * alElem C e₂.1
    (q ∣ n₂ → ∀ πK ∈ 𝔭.1, ∃ z ∈ bimodN C e₁.1 e₂.1,
      (embRep C hd e₁).1 (algebraMap (𝓞 _) _ πK) * d₂ = (q : ℤ) • z) ∧
    (q ∣ n₂ → ∀ w ∈ C.I e₁.1, w * d₂ ∈ embIdealMulOK C e₂.1 (embRep C hd e₂).1 𝔭.1) ∧
    (q * q ∣ n₂ → ∃ z ∈ bimodN C e₁.1 e₂.1, d₂ = (q : ℤ) • z) := by
  intro hd d₂
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let e₂W := alAct C hd (conjEmbClass C hd e₂)
  have he₂W : e₂W ∈ EmbClassPos C hD_neg hD_fund hjac :=
    alAct_conjEmbClass_mem_EmbClassPos C hD_neg hD_fund hjac he₂
  have he₂W_eq : mkEmbClass C hd (alPerm C e₂.1)
      (conjOptEmb C hd (alPerm C e₂.1) (alEmb C hd e₂.1 (embRep C hd e₂))) =
      mkEmbClass C hd e₂W.1 (embRep C hd e₂W) := by
    rw [← conjEmbClass_mk, ← alAct_mk, mkEmbClass_embRep, ← alAct_conjEmbClass, mkEmbClass_embRep]
  have hj : alPerm C e₂.1 = e₂W.1 := congrArg Sigma.fst he₂W_eq
  have hex_u : ∀ (k' : Fin h) (hj' : alPerm C e₂.1 = k') (ψ : OptEmb (C.O k') D hd),
      mkEmbClass C hd (alPerm C e₂.1)
        (conjOptEmb C hd (alPerm C e₂.1) (alEmb C hd e₂.1 (embRep C hd e₂))) =
        mkEmbClass C hd k' ψ →
      ∃ u : (C.O (alPerm C e₂.1))ˣ,
        ∀ z : K,
          ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, q₁, 0, q₃]) *
            (alElem C e₂.1 * (embRep C hd e₂).1 (conjK D z) * qinv (alElem C e₂.1)) *
            qinv ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, q₁, 0, q₃]) = ψ.1 z := by
    rintro k' rfl ψ hmk
    obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp hmk
    exact ⟨u, fun z ↦ congrFun (congrArg (fun τ : OptEmb (C.O (alPerm C e₂.1)) D hd ↦ (τ.1 : _ → _)) hu) z⟩
  obtain ⟨u, hu⟩ := hex_u e₂W.1 hj (embRep C hd e₂W) he₂W_eq
  set uH : ℍ[ℚ, q₁, 0, q₃] := ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, q₁, 0, q₃])
  set uiH : ℍ[ℚ, q₁, 0, q₃] := (((u⁻¹ : (C.O (alPerm C e₂.1))ˣ) : C.O (alPerm C e₂.1)) : ℍ[ℚ, q₁, 0, q₃])
  have hu_qnrd : qnrd uH = 1 := C.nrd_unit (alPerm C e₂.1) u
  have hui_qnrd : qnrd uiH = 1 := C.nrd_unit (alPerm C e₂.1) u⁻¹
  have hqi_u : qinv uH = uiH := qinv_unit (classList_intOrder C (alPerm C e₂.1)) u
  have hu_ui : uH * uiH = 1 := by rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have hui_u : uiH * uH = 1 := by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
  have hα_ne := qnrd_alElem_ne_zero C e₂.1
  have hφW_ua : ∀ z : K, (embRep C hd e₂W).1 z * (uH * alElem C e₂.1) =
      (uH * alElem C e₂.1) * (embRep C hd e₂).1 (conjK D z) := fun z ↦ by
    rw [← hu z, hqi_u]
    calc uH * (alElem C e₂.1 * (embRep C hd e₂).1 (conjK D z) * qinv (alElem C e₂.1)) * uiH *
          (uH * alElem C e₂.1)
        = uH * (alElem C e₂.1 * (embRep C hd e₂).1 (conjK D z) * qinv (alElem C e₂.1)) * (uiH * uH) *
            alElem C e₂.1 := by simp only [mul_assoc]
      _ = uH * alElem C e₂.1 * (embRep C hd e₂).1 (conjK D z) * (qinv (alElem C e₂.1) * alElem C e₂.1) := by
            rw [hui_u, mul_one]; simp only [mul_assoc]
      _ = (uH * alElem C e₂.1) * (embRep C hd e₂).1 (conjK D z) := by
            rw [qinv_mul hα_ne, mul_one]
  have hua_bim : uH * alElem C e₂.1 ∈ bimodN C e₂W.1 e₂.1 :=
    hj ▸ bimodN_mul_left C (u : C.O (alPerm C e₂.1)).2 (alElem_mem_bimodN C e₂.1)
  have hc2t_in : c₂ * uiH ∈ IntertwineSet C hD_fund e₁ e₂W n₂ := by
    refine ⟨hj ▸ bimodN_mul_right C hc₂.1 ((u⁻¹ : (C.O (alPerm C e₂.1))ˣ) : C.O (alPerm C e₂.1)).2, ?_, ?_⟩
    · have hconj : conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : K) := by ext <;> simp [conjK]
      have hcomm_c2 : (embRep C hd e₁).1 ⟨0, 1⟩ * c₂ =
          c₂ * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) := by
        have h1 := congrArg (· * qinv (alElem C e₂.1)) hc₂.2.1
        simpa only [mul_assoc, mul_qinv hα_ne, mul_one, neg_mul, mul_neg] using h1
      have huδ := hu ⟨0, 1⟩
      rw [hconj, map_neg, mul_neg, neg_mul, hqi_u] at huδ
      rw [← mul_assoc, hcomm_c2, mul_assoc, ← huδ]
      calc c₂ * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * uiH)
          = c₂ * (uiH * uH) * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) * uiH := by
              rw [hui_u, mul_one]; simp only [mul_assoc]
        _ = c₂ * uiH * (uH * -(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * uiH) := by
              simp only [mul_assoc]
    · rw [qnrd_mul, hc₂.2.2, hui_qnrd, mul_one, ← hj]
  have hd2_eq : d₂ = (c₂ * uiH) * (uH * alElem C e₂.1) := by
    simp only [d₂, mul_assoc, ← mul_assoc uiH uH, hui_u, one_mul]
  have hprops := intertwiner_ramified_props C hD_neg hD_fund hjac hq 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq
    he₁ he₂W hn₂_pos hc2t_in
  have hconj_𝔭 : conjIdeal 𝔭.1 = 𝔭.1 := conjIdeal_eq_of_ramified 𝔭 h𝔭_prime h𝔭_sq
  refine ⟨?_, ?_, ?_⟩
  · intro hqn πK hπK
    obtain ⟨z, hz_bim, hz_eq⟩ := hprops.1 hqn πK hπK
    refine ⟨z * (uH * alElem C e₂.1), bimodN_mul C hz_bim hua_bim, ?_⟩
    rw [hd2_eq, ← mul_assoc, hz_eq, Algebra.smul_mul_assoc]
  · intro hqn w hw
    have h1 := hprops.2.1 hqn w hw
    rw [hd2_eq, ← mul_assoc]
    refine AddSubgroup.closure_induction
      (p := fun y _ ↦ y * (uH * alElem C e₂.1) ∈ embIdealMulOK C e₂.1 (embRep C hd e₂).1 𝔭.1) ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨y, hy, γ, hγ, rfl⟩
      rw [mul_assoc, hφW_ua, ← mul_assoc]
      have hy_mem : y * (uH * alElem C e₂.1) ∈ C.I e₂.1 := (mem_bimodN_iff C e₂W.1 e₂.1 _).mp hua_bim y hy
      have hγ' : conjOK γ ∈ 𝔭.1 := by rw [← hconj_𝔭, mem_conjIdeal_iff, conjOK_invol]; exact hγ
      exact AddSubgroup.subset_closure ⟨y * (uH * alElem C e₂.1), hy_mem, conjOK γ, hγ', rfl⟩
    · rw [zero_mul]; exact (embIdealMulOK C _ _ _).zero_mem
    · intro a b _ _ ha hb; rw [add_mul]; exact (embIdealMulOK C _ _ _).add_mem ha hb
    · intro a _ ha; rw [neg_mul]; exact (embIdealMulOK C _ _ _).neg_mem ha
  · intro hq2n
    obtain ⟨z, hz_bim, hz_eq⟩ := hprops.2.2 hq2n
    refine ⟨z * (uH * alElem C e₂.1), bimodN_mul C hz_bim hua_bim, ?_⟩
    rw [hd2_eq, hz_eq, Algebra.smul_mul_assoc]

end RamifiedIntertwiners

/-! ## Section 4: Local gluing when `q ∣ n₁` (`interior_gluing_q_dvd_n1`) -/

section GluingWhenDivisible

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)
variable {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
variable [Fact (¬ IsSquare (D : ℚ))]

include hD_neg in
/-- Helper: when `4 ∣ D` (`D = 4 * d₀`), `ωK := ⟨0, 1/2⟩` lies in `𝓞 K` with `2 • φ ωK = φ ⟨0, 1⟩`,
`(φ ωK)² = d₀ • 1`, `(φ ωK).re = 0`, and `qnrd (φ ωK) = -d₀`. -/
theorem half_delta_props {d₀ : ℤ} (hd₀ : D = 4 * d₀) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    ∃ ωK : 𝓞 K, ωK.1 = ⟨0, (1 / 2 : ℚ)⟩ ∧
      ∀ (i : Fin h) (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one),
        φ.1 ωK.1 ∈ C.O i ∧
        φ.1 ⟨0, 1⟩ = (2 : ℤ) • φ.1 ωK.1 ∧
        φ.1 ωK.1 * φ.1 ωK.1 = (d₀ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) ∧
        (φ.1 ωK.1).re = 0 ∧
        qnrd (φ.1 ωK.1) = ((-d₀ : ℤ) : ℚ) ∧
        star (φ.1 ωK.1) = -φ.1 ωK.1 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hω_int : IsIntegral ℤ (⟨0, (1 / 2 : ℚ)⟩ : K) := by
    rw [mem_O_K_iff_exists_int hD_neg hD_fund]
    refine ⟨-2 * d₀, 1, ?_⟩
    change (⟨0, (1 / 2 : ℚ)⟩ : K) = ⟨((-2 * d₀ : ℤ) : ℚ), 0⟩ + ⟨(1 : ℚ), 0⟩ * omegaD D
    ext <;> simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, hd₀] <;> push_cast <;> ring
  refine ⟨⟨⟨0, (1 / 2 : ℚ)⟩, hω_int⟩, rfl, fun i φ ↦ ?_⟩
  obtain ⟨_, hδ_re, hδ_qn, _, _, _⟩ := delta_mem_and_props C hD_neg hD_fund.emod_four_eq_zero_or_one φ
  have hmem : φ.1 ⟨0, (1 / 2 : ℚ)⟩ ∈ C.O i := optEmb_apply_OK_mem C hD_neg hD_fund φ ⟨⟨0, 1 / 2⟩, hω_int⟩
  have h2ω : φ.1 ⟨0, 1⟩ = (2 : ℤ) • φ.1 ⟨0, (1 / 2 : ℚ)⟩ := by
    have h1 : (⟨0, 1⟩ : K) = (2 : ℚ) • ⟨0, (1 / 2 : ℚ)⟩ := by ext <;> simp
    rw [h1, map_smul]; norm_cast
  have hsq : φ.1 ⟨0, (1 / 2 : ℚ)⟩ * φ.1 ⟨0, (1 / 2 : ℚ)⟩ = (d₀ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
    have h1 : (⟨0, (1 / 2 : ℚ)⟩ : K) * ⟨0, (1 / 2 : ℚ)⟩ = algebraMap ℚ K (d₀ : ℚ) := by
      have hDq : (D : ℚ) = 4 * (d₀ : ℚ) := by exact_mod_cast hd₀
      dsimp only [K]
      ext
      · simp only [QuadraticAlgebra.re_mul, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.re_one, smul_eq_mul, mul_one, hDq]; ring
      · simp only [QuadraticAlgebra.im_mul, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul,
          QuadraticAlgebra.im_one, smul_eq_mul, mul_zero]; ring
    rw [← map_mul, h1, φ.1.commutes, Algebra.algebraMap_eq_smul_one, Int.cast_smul_eq_zsmul ℚ]
  have hre : (φ.1 ⟨0, (1 / 2 : ℚ)⟩).re = 0 := by
    have h1 := congrArg QuaternionAlgebra.re h2ω
    rw [hδ_re, ← Int.cast_smul_eq_zsmul ℚ] at h1; simp at h1; linarith
  have hqn : qnrd (φ.1 ⟨0, (1 / 2 : ℚ)⟩) = ((-d₀ : ℤ) : ℚ) := by
    have h1 := congrArg qnrd h2ω
    rw [hδ_qn, qnrd_zsmul_quat] at h1
    have hDq : (D : ℚ) = 4 * (d₀ : ℚ) := by exact_mod_cast hd₀
    push_cast; linarith
  have hst : star (φ.1 ⟨0, (1 / 2 : ℚ)⟩) = -φ.1 ⟨0, (1 / 2 : ℚ)⟩ := by
    have hre' : (φ.1 ⟨0, 2⁻¹⟩).re = 0 := by simpa using hre
    ext <;> simp [hre']
  exact ⟨hmem, h2ω, hsq, hre, hqn, hst⟩

include hD_neg hD_fund in
/-- Helper: `δK = ⟨0, 1⟩ ∈ 𝔭` whenever `𝔭² = (q)` and `q ∣ D.natAbs`. -/
private theorem deltaK_mem_ramified {q : ℕ} (hqD : q ∣ D.natAbs)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    ∃ δK : 𝓞 K, δK.1 = ⟨0, 1⟩ ∧ δK ∈ 𝔭.1 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
    rw [mem_O_K_iff_exists_int hD_neg hD_fund]
    refine ⟨-D, 2, ?_⟩
    ext <;> simp [omegaD, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
  refine ⟨⟨⟨0, 1⟩, hδ_int⟩, rfl, ?_⟩
  have hsq : (⟨⟨0, 1⟩, hδ_int⟩ : 𝓞 K) * ⟨⟨0, 1⟩, hδ_int⟩ = (D : 𝓞 K) := by
    apply Subtype.ext
    change (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ = (D : QuadraticAlgebra ℚ (D : ℚ) 0)
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast]; ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast]; ring
  have hq_mem : ((q : ℕ) : 𝓞 K) ∈ 𝔭.1 :=
    (show Ideal.span {((q : ℕ) : 𝓞 K)} ≤ 𝔭.1 by rw [← h𝔭_sq]; exact Ideal.mul_le_left)
      (Ideal.subset_span rfl)
  obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hqD
  have hsq_mem : (⟨⟨0, 1⟩, hδ_int⟩ : 𝓞 K) * ⟨⟨0, 1⟩, hδ_int⟩ ∈ 𝔭.1 := by
    rw [hsq, show (D : 𝓞 K) = ((q : ℕ) : 𝓞 K) * (k : 𝓞 K) by exact_mod_cast hk]
    exact 𝔭.1.mul_mem_right _ hq_mem
  rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h

/-- Helper: `(1 + ωK) ∈ 𝔭` when `D = 4 * d₀`, `d₀ % 4 = 3`, and `𝔭² = (2)`. -/
private theorem one_add_omegaK_mem_ramified {d₀ : ℤ} (hd₀ : D = 4 * d₀) (hd₀_mod4 : d₀ % 4 = 3)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (ωK : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (hωK_val : ωK.1 = ⟨0, (1 / 2 : ℚ)⟩) :
    (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) + ωK ∈ 𝔭.1 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have h2_mem : ((2 : ℕ) : 𝓞 K) ∈ 𝔭.1 :=
    (show Ideal.span {((2 : ℕ) : 𝓞 K)} ≤ 𝔭.1 by rw [← h𝔭_sq]; exact Ideal.mul_le_left)
      (Ideal.subset_span rfl)
  have hsq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) ∈ 𝔭.1 := by
    have heq : ((1 : 𝓞 K) + ωK) * ((1 : 𝓞 K) + ωK) =
        ((2 : ℕ) : 𝓞 K) * ((((1 + d₀) / 2 : ℤ) : 𝓞 K) + ωK) := by
      apply Subtype.ext
      change ((1 + ωK.1) * (1 + ωK.1) : QuadraticAlgebra ℚ (D : ℚ) 0) =
        ((2 : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((((1 + d₀) / 2 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) + ωK.1)
      have h2d : (2 : ℚ) * (((1 + d₀) / 2 : ℤ) : ℚ) = 1 + (d₀ : ℚ) := by
        have : 2 * ((1 + d₀) / 2) = 1 + d₀ := by omega
        exact_mod_cast this
      have hDq : (D : ℚ) = 4 * (d₀ : ℚ) := by exact_mod_cast hd₀
      rw [hωK_val]
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_one, QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast, hDq]
        push_cast; linarith
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_one, QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast]
        push_cast; ring
    rw [heq]; exact 𝔭.1.mul_mem_right _ h2_mem
  rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h

/-- Helper: `ωK ∈ 𝔭` when `D = 8 * k₀` and `𝔭² = (2)`. -/
private theorem omegaK_mem_ramified {k₀ : ℤ} (hk₀_D : D = 8 * k₀)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (ωK : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (hωK_val : ωK.1 = ⟨0, (1 / 2 : ℚ)⟩) :
    ωK ∈ 𝔭.1 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have h2_mem : ((2 : ℕ) : 𝓞 K) ∈ 𝔭.1 :=
    (show Ideal.span {((2 : ℕ) : 𝓞 K)} ≤ 𝔭.1 by rw [← h𝔭_sq]; exact Ideal.mul_le_left)
      (Ideal.subset_span rfl)
  have hsq : ωK * ωK ∈ 𝔭.1 := by
    have heq : ωK * ωK = ((2 : ℕ) : 𝓞 K) * (k₀ : 𝓞 K) := by
      apply Subtype.ext
      change (ωK.1 * ωK.1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
        ((2 : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0) * (k₀ : QuadraticAlgebra ℚ (D : ℚ) 0)
      have hDq : (D : ℚ) = 8 * (k₀ : ℚ) := by exact_mod_cast hk₀_D
      rw [hωK_val]
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast, hDq]; push_cast; ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_intCast]; push_cast; ring
    rw [heq]; exact 𝔭.1.mul_mem_right _ h2_mem
  rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h

set_option maxHeartbeats 1200000 in
/-- **Local gluing when `q ∣ n₁`** (all prime discriminants `P`: odd `q ≠ p`, `P = -4`, and `P = ±8`). -/
theorem interior_gluing_q_dvd_n1 (hjac : jacobiSym D p = -1)
    {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) {P : ℤ}
    (hP_cases : (q ≠ 2 ∧ P.natAbs = q ∧ q ∣ D.natAbs) ∨
                (q = 2 ∧ P = -4 ∧ (4 : ℤ) ∣ D ∧ ¬ (8 : ℤ) ∣ D) ∨
                (q = 2 ∧ (P = 8 ∨ P = -8) ∧ (8 : ℤ) ∣ D))
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime)
    (h𝔭_norm : Ideal.absNorm 𝔭.1 = q)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {((q : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {c₁ c₂ : ℍ[ℚ, q₁, 0, q₃]} {m n₁ n₂ : ℕ} (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂)
    (hc₁ : c₁ ∈ IntertwineSet C hD_fund e₁ e₂ n₁)
    (hc₂ : c₂ ∈ AntiIntertwineSet C hD_fund e₁ e₂ n₂)
    (hsum : n₁ + p * n₂ = m * D.natAbs)
    (hq_dvd : q ∣ n₁) :
    ∃ z ∈ bimodN C e₁.1 e₂.1,
      (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 ⟨0, 1⟩ * (c₁ + c₂ * alElem C e₂.1) =
        (P.natAbs : ℤ) • z := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  let d₂ : ℍ[ℚ, q₁, 0, q₃] := c₂ * alElem C e₂.1
  have hd₂_bim : d₂ ∈ bimodN C e₁.1 e₂.1 := bimodN_mul C hc₂.1 (alElem_mem_bimodN C e₂.1)
  have hd₂_anti : φ₁.1 ⟨0, 1⟩ * d₂ = -d₂ * φ₂.1 ⟨0, 1⟩ := hc₂.2.1
  have hd₂_nrd : qnrd d₂ = nrdScaleN C e₁.1 e₂.1 * ((p * n₂ : ℕ) : ℚ) := by
    rw [qnrd_mul, hc₂.2.2, qnrd_alElem_eq C e₂.1]
    have hns := nrdScaleN_mul C e₁.1 (alPerm C e₂.1) e₂.1
    push_cast; linear_combination ((p : ℚ) * (n₂ : ℚ)) * hns
  have hq_dvd_D : q ∣ D.natAbs := by
    rcases hP_cases with ⟨_, _, hqD⟩ | ⟨rfl, _, h4D, _⟩ | ⟨rfl, _, h8D⟩
    · exact hqD
    · exact Int.natCast_dvd.mp (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4D)
    · exact Int.natCast_dvd.mp (dvd_trans (by decide : (2 : ℤ) ∣ 8) h8D)
  have hq_dvd_n₂ : q ∣ n₂ := by
    have h1 : q ∣ p * n₂ := by
      have hmn : q ∣ m * D.natAbs := dvd_mul_of_dvd_right hq_dvd_D m
      rw [← hsum] at hmn
      exact (Nat.dvd_add_right hq_dvd).mp hmn
    exact ((Nat.coprime_primes hq (hp_prime C)).mpr hqp).dvd_of_dvd_mul_left h1
  have hp1 := intertwiner_ramified_props C hD_neg hD_fund hjac hq 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq
    he₁ he₂ hn₁_pos hc₁
  have hp2 := antiIntertwiner_ramified_props C hD_neg hD_fund hjac hq 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq
    he₁ he₂ hn₂_pos hc₂
  rcases hP_cases with ⟨hq2, hP_abs, _⟩ | ⟨hq2, hP4, h4D, hn8D⟩ | ⟨hq2, hP8, h8D⟩
  · -- Case 1: Odd prime `q ≠ 2`, `P.natAbs = q`.
    rw [hP_abs]
    obtain ⟨δK, hδK_val, hδ_mem⟩ := deltaK_mem_ramified hD_neg hD_fund hq_dvd_D 𝔭 h𝔭_prime h𝔭_sq
    obtain ⟨z₁, hz₁_bim, hz₁_eq⟩ := hp1.1 hq_dvd δK hδ_mem
    obtain ⟨z₂, hz₂_bim, hz₂_eq⟩ := hp2.1 hq_dvd_n₂ δK hδ_mem
    change φ₁.1 δK.1 * c₁ = (q : ℤ) • z₁ at hz₁_eq
    change φ₁.1 δK.1 * d₂ = (q : ℤ) • z₂ at hz₂_eq
    rw [hδK_val] at hz₁_eq hz₂_eq
    refine ⟨z₁ + z₂, (bimodN C e₁.1 e₂.1).add_mem hz₁_bim hz₂_bim, ?_⟩
    rw [mul_add, hz₁_eq, hz₂_eq, smul_add]
  · -- Case 2: `q = 2`, `P = -4`, `4 ∣ D`, `¬ 8 ∣ D` (`d₀ = D/4 ≡ 3 mod 4`).
    subst hq2; subst hP4
    obtain ⟨d₀, hd₀⟩ := h4D
    have hd₀_mod4 : d₀ % 4 = 3 := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
      · omega
      · have hdiv : D / 4 = d₀ := by omega
        rw [hdiv] at h4
        have h2nd : ¬ (2 : ℤ) ∣ d₀ := fun ⟨k, hk⟩ ↦ hn8D ⟨k, by linarith⟩
        rcases h4 with h | h <;> omega
    obtain ⟨ωK, hωK_val, hω_props⟩ := half_delta_props C hD_neg hD_fund hd₀
    have hω₁ := hω_props e₁.1 φ₁
    have hω₂ := hω_props e₂.1 φ₂
    have h1ω_mem : (1 : 𝓞 K) + ωK ∈ 𝔭.1 :=
      one_add_omegaK_mem_ramified hd₀ hd₀_mod4 𝔭 h𝔭_prime h𝔭_sq ωK hωK_val
    change ∃ z ∈ bimodN C e₁.1 e₂.1, φ₁.1 ⟨0, 1⟩ * (c₁ + d₂) = (4 : ℤ) • z
    suffices h2 : ∃ z ∈ bimodN C e₁.1 e₂.1, c₁ + d₂ = (2 : ℤ) • z by
      obtain ⟨z, hz, hz_eq⟩ := h2
      refine ⟨φ₁.1 ωK.1 * z, bimodN_mul_left C hω₁.1 hz, ?_⟩
      rw [hω₁.2.1, hz_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
    by_cases h4n1 : 4 ∣ n₁
    · have h4n2 : 4 ∣ n₂ := by
        have h4D_n : 4 ∣ D.natAbs := Int.natCast_dvd.mp ⟨d₀, hd₀⟩
        have h1 : 4 ∣ p * n₂ := by
          have hmn : 4 ∣ m * D.natAbs := dvd_mul_of_dvd_right h4D_n m
          rw [← hsum] at hmn; exact (Nat.dvd_add_right h4n1).mp hmn
        have hcop4p : Nat.Coprime 4 p :=
          Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two (hp_prime C)).mpr hqp)
        exact hcop4p.dvd_of_dvd_mul_left h1
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hp1.2.2 h4n1
      obtain ⟨z₂, hz₂, hz₂_eq⟩ := hp2.2.2 h4n2
      change d₂ = ((2 : ℕ) : ℤ) • z₂ at hz₂_eq
      exact ⟨z₁ + z₂, (bimodN C e₁.1 e₂.1).add_mem hz₁ hz₂, by
        rw [Nat.cast_ofNat] at hz₁_eq hz₂_eq
        rw [hz₁_eq, hz₂_eq, smul_add]⟩
    · -- `n₁ ≡ 2 (mod 4)` and `n₂ ≡ 2 (mod 4)`: factor out `z₂` at `e₂`, use `zmod2_mat_comm_sq_one`.
      have hn1_half_odd : Odd (n₁ / 2) := by
        rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := hq_dvd
        rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        by_contra h0; exact h4n1 ⟨k / 2, by omega⟩
      have hn2_half_odd : Odd (n₂ / 2) := by
        have h4D_n : 4 ∣ D.natAbs := Int.natCast_dvd.mp ⟨d₀, hd₀⟩
        obtain ⟨k1, hk1⟩ := hq_dvd; obtain ⟨k2, hk2⟩ := hq_dvd_n₂; obtain ⟨kD, hkD⟩ := h4D_n
        rw [hk1, Nat.mul_div_cancel_left k1 (by decide : 0 < 2)] at hn1_half_odd
        rw [hk2, Nat.mul_div_cancel_left k2 (by decide : 0 < 2)]
        obtain ⟨a, ha⟩ := hn1_half_odd
        obtain ⟨kp, hkp⟩ := (hp_prime C).odd_of_ne_two (hp_ne_two C)
        rw [hk1, hk2, hkD, ha, hkp] at hsum
        have h2k : 2 * (2 * a + 1) + (2 * kp + 1) * (2 * k2) = 4 * (m * kD) := by linarith
        have hk2_odd : k2 % 2 = 1 := by
          have hmul : (2 * kp + 1) * (2 * k2) = 4 * (kp * k2) + 2 * k2 := by ring
          omega
        exact ⟨k2 / 2, by omega⟩
      let e₂' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭) e₂
      let φ₂' := embRep C hd e₂'
      have hω₂' := hω_props e₂'.1 φ₂'
      obtain ⟨z₂, hz₂_bim, hz₂_nrd, hz₂_comm, hz₂_t, hz₂_div, _⟩ :=
        ramified_rep C hD_neg hD_fund Nat.prime_two 𝔭 h𝔭_norm h𝔭_sq e₂
      obtain ⟨u₁, hu₁_bim, hu₁_eq⟩ := hz₂_div e₁.1 c₁ (hp1.2.1 hq_dvd)
      obtain ⟨v₂, hv₂_bim, hv₂_eq⟩ := hz₂_div e₁.1 d₂ (hp2.2.1 hq_dvd_n₂)
      rw [Nat.cast_ofNat] at hu₁_eq hv₂_eq
      have hz₂_self : z₂ * adjN C e₂.1 e₂'.1 z₂ = (2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat]; exact self_mul_adjN_of_qnrd C hz₂_nrd
      have hu₁_nrd : qnrd u₁ = nrdScaleN C e₁.1 e₂'.1 * ((n₁ / 2 : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hu₁_eq
        rw [qnrd_mul, hc₁.2.2, hz₂_nrd, qnrd_zsmul_quat] at h1
        have hsc := nrdScaleN_mul C e₁.1 e₂.1 e₂'.1
        have hn1q : (n₁ : ℚ) = 2 * ((n₁ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
        rw [hn1q] at h1; push_cast at h1 ⊢
        have h4 : 4 * qnrd u₁ = 4 * (nrdScaleN C e₁.1 e₂'.1 * ((n₁ / 2 : ℕ) : ℚ)) := by
          linear_combination -h1 + 4 * ((n₁ / 2 : ℕ) : ℚ) * hsc
        linarith
      have hv₂_nrd : qnrd v₂ = nrdScaleN C e₁.1 e₂'.1 * ((p * (n₂ / 2) : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hv₂_eq
        rw [qnrd_mul, hd₂_nrd, hz₂_nrd, qnrd_zsmul_quat] at h1
        have hsc := nrdScaleN_mul C e₁.1 e₂.1 e₂'.1
        have hn2q : (n₂ : ℚ) = 2 * ((n₂ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd_n₂).symm
        push_cast at h1 ⊢; rw [hn2q] at h1
        have h4 : 4 * qnrd v₂ = 4 * (nrdScaleN C e₁.1 e₂'.1 * ((p : ℚ) * ((n₂ / 2 : ℕ) : ℚ))) := by
          linear_combination -h1 + 4 * ((p : ℚ) * ((n₂ / 2 : ℕ) : ℚ)) * hsc
        linarith
      have hsum_fac : c₁ + d₂ = (u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂ := by
        have h1 : (2 : ℚ) • (c₁ + d₂) = (2 : ℚ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := by
          have hz : (2 : ℤ) • (c₁ + d₂) = (2 : ℤ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := by
            calc (2 : ℤ) • (c₁ + d₂) = (c₁ + d₂) * ((2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])) := by
                    rw [Algebra.mul_smul_comm, mul_one]
              _ = ((c₁ + d₂) * z₂) * adjN C e₂.1 e₂'.1 z₂ := by rw [← hz₂_self, mul_assoc]
              _ = ((2 : ℤ) • (u₁ + v₂)) * adjN C e₂.1 e₂'.1 z₂ := by rw [add_mul, hu₁_eq, hv₂_eq, ← smul_add]
              _ = (2 : ℤ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := Algebra.smul_mul_assoc _ _ _
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      set r : ℍ[ℚ, q₁, 0, q₃] := adjN C e₁.1 e₂'.1 u₁ * v₂
      have hr_O : r ∈ C.O e₂'.1 := by
        change r ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
        exact bimodN_mul C (adjN_mem_bimodN C hu₁_bim) hv₂_bim
      have hr_nrd : qnrd r = ((p * (n₁ / 2) * (n₂ / 2) : ℕ) : ℚ) := by
        rw [qnrd_mul, qnrd_adjN, hu₁_nrd, hv₂_nrd]
        have hne := nrdScaleN_ne_zero C e₁.1 e₂'.1
        push_cast; field_simp [hne]
      have hu₁_comm : φ₁.1 ωK.1 * u₁ = u₁ * φ₂'.1 ωK.1 := by
        have h1 : (2 : ℚ) • (φ₁.1 ωK.1 * u₁) = (2 : ℚ) • (u₁ * φ₂'.1 ωK.1) := by
          have hz : (2 : ℤ) • (φ₁.1 ωK.1 * u₁) = (2 : ℤ) • (u₁ * φ₂'.1 ωK.1) := by
            rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, ← hu₁_eq,
              ← mul_assoc, comm_all_of_comm_delta hc₁.2.1 ωK.1, mul_assoc, hz₂_comm ωK.1, ← mul_assoc]
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hv₂_anti : φ₁.1 ωK.1 * v₂ = -v₂ * φ₂'.1 ωK.1 := by
        have h1 : (2 : ℚ) • (φ₁.1 ωK.1 * v₂) = (2 : ℚ) • (-v₂ * φ₂'.1 ωK.1) := by
          have hz : (2 : ℤ) • (φ₁.1 ωK.1 * v₂) = (2 : ℤ) • (-v₂ * φ₂'.1 ωK.1) := by
            rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc (2 : ℤ) v₂, ← hv₂_eq,
              ← mul_assoc]
            have hc2ω : φ₁.1 ωK.1 * d₂ = -d₂ * φ₂.1 ωK.1 := by
              have h := anticomm_all_of_anticomm_delta hd₂_anti ωK.1
              have hc : conjK D ωK.1 = -ωK.1 := by ext <;> simp [conjK, hωK_val]
              rw [hc, map_neg, mul_neg] at h; simpa [neg_mul] using h
            rw [hc2ω, neg_mul, neg_mul, mul_assoc d₂, hz₂_comm ωK.1, ← mul_assoc]
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hωr_anti : φ₂'.1 ωK.1 * r = -r * φ₂'.1 ωK.1 := by
        have hadj_comm : adjN C e₁.1 e₂'.1 u₁ * φ₁.1 ωK.1 = φ₂'.1 ωK.1 * adjN C e₁.1 e₂'.1 u₁ := by
          have h1 := congrArg star hu₁_comm
          simp only [star_mul, hω₁.2.2.2.2.2, hω₂'.2.2.2.2.2, mul_neg, neg_mul] at h1
          simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
        calc φ₂'.1 ωK.1 * r = (φ₂'.1 ωK.1 * adjN C e₁.1 e₂'.1 u₁) * v₂ := (mul_assoc _ _ _).symm
          _ = adjN C e₁.1 e₂'.1 u₁ * (φ₁.1 ωK.1 * v₂) := by rw [← hadj_comm, mul_assoc]
          _ = -r * φ₂'.1 ωK.1 := by rw [hv₂_anti]; simp only [r, mul_neg, neg_mul, mul_assoc]
      -- Mod 2 representation on `C.O e₂'.1` + `zmod2_mat_comm_sq_one`.
      obtain ⟨M2⟩ := exists_matrixUnitsPow_of_glue (C.glue e₂'.1 e₂'.1) (C.n_glue_diag e₂'.1)
        (C.latt_glue_diag e₂'.1) (C.star_mem e₂'.1) Nat.prime_two (hp_ne_two C).symm 1
      rw [pow_one] at M2
      let f2 := matRepOfMatrixUnits (classList_intOrder C e₂'.1) (by decide : 0 < 2) M2
      let ωO : C.O e₂'.1 := ⟨φ₂'.1 ωK.1, hω₂'.1⟩
      let rO : C.O e₂'.1 := ⟨r, hr_O⟩
      have hW2 : f2 ωO * f2 ωO = 1 := by
        rw [← map_mul]
        have h1 : ωO * ωO = (d₀ : ℤ) • (1 : C.O e₂'.1) := Subtype.ext hω₂'.2.2.1
        rw [h1, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2)]
        have hd0m : (d₀ : ZMod 2) = 1 := by
          rw [show d₀ = 2 * (d₀ / 2) + 1 by omega]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hd0m, one_smul]
      have hWne : f2 ωO ≠ 1 := by
        intro h1
        have h0 : f2 (ωO - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
        obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (ωO - 1)).mp h0
        have hnb := congrArg qnrd hbeq
        rw [qnrd_zsmul_quat] at hnb
        have hn1 : qnrd ((ωO - 1 : C.O e₂'.1) : ℍ[ℚ, q₁, 0, q₃]) = ((1 - d₀ : ℤ) : ℚ) := by
          have hsub : ((ωO - 1 : C.O e₂'.1) : ℍ[ℚ, q₁, 0, q₃]) =
              φ₂'.1 (algebraMap (𝓞 K) K (ωK - 1)) := by rw [map_sub, map_one, map_sub, map_one]; rfl
          rw [hsub, qnrd_optEmb_OK C hD_neg hD_fund φ₂', absNorm_span_singleton_eq_norm_K hD_neg]
          change (ωK.1 - 1).re ^ 2 - (D : ℚ) * (ωK.1 - 1).im ^ 2 = ((1 - d₀ : ℤ) : ℚ)
          rw [hωK_val]; simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, hd₀]; push_cast; ring
        have hnb_z : ((nrdZ (⟨b, hbO⟩ : C.O e₂'.1) : ℤ) : ℚ) = qnrd b :=
          (classList_intOrder C e₂'.1).nrdZ_cast ⟨b, hbO⟩
        have hz : (1 - d₀ : ℤ) = 4 * nrdZ (⟨b, hbO⟩ : C.O e₂'.1) := by
          have hq' : ((1 - d₀ : ℤ) : ℚ) = ((4 * nrdZ (⟨b, hbO⟩ : C.O e₂'.1) : ℤ) : ℚ) := by
            rw [← hn1, hnb, ← hnb_z]; push_cast; ring
          exact_mod_cast hq'
        omega
      have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
        rw [← map_mul, ← map_mul]
        have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hωr_anti)
        rw [h1, map_neg]
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        ext i j; exact hneg _
      have hdet2 : (f2 rO).det = 1 := by
        rw [det_matRepOfMatrixUnits, nrdZ_eq_of_qnrd C rO ((p * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr_nrd)]
        rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
          zmod2_odd_nat p ((hp_prime C).odd_of_ne_two (hp_ne_two C)),
          zmod2_odd_nat _ hn1_half_odd, zmod2_odd_nat _ hn2_half_odd]
        decide
      have h1r_mul : ∃ z ∈ bimodN C e₂'.1 e₂.1,
          ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) * adjN C e₂.1 e₂'.1 z₂ +
            r * adjN C e₂.1 e₂'.1 z₂ = (2 : ℤ) • z := by
        have hn1_m2 : (((n₁ / 2 : ℕ) : ℤ) : ZMod 2) = 1 := by
          rw [Int.cast_natCast]; exact zmod2_odd_nat _ hn1_half_odd
        rcases zmod2_mat_comm_sq_one (f2 ωO) (f2 rO) hW2 hWne hcomm2 hdet2 with hR1 | hRW
        · have h0 : f2 (((n₁ / 2 : ℕ) : ℤ) • (1 : C.O e₂'.1) + rO) = 0 := by
            rw [map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2), hn1_m2, one_smul, hR1]
            have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
            ext i j; exact hadd _
          obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 _).mp h0
          refine ⟨b * adjN C e₂.1 e₂'.1 z₂, bimodN_mul_left C hbO (adjN_mem_bimodN C hz₂_bim), ?_⟩
          rw [← add_mul, ← Algebra.smul_mul_assoc]; congr 1
        · obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t (1 + ωK) h1ω_mem
          have h1ω'_eq : φ₂'.1 (algebraMap (𝓞 K) K (1 + ωK)) = t * z₂ := by
            have h1 : z₂ * φ₂'.1 (algebraMap (𝓞 K) K (1 + ωK)) = z₂ * (t * z₂) := by
              rw [← hz₂_comm _, ht_eq, mul_assoc]
            have h2 := congrArg (adjN C e₂.1 e₂'.1 z₂ * ·) h1
            rw [← mul_assoc, ← mul_assoc, adjN_mul_self_of_qnrd C hz₂_nrd,
              Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
            have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
          have h1ω'_adj : (1 + φ₂'.1 ωK.1) * adjN C e₂.1 e₂'.1 z₂ = (2 : ℤ) • t := by
            have h1 : 1 + φ₂'.1 ωK.1 = φ₂'.1 (algebraMap (𝓞 K) K (1 + ωK)) := by
              rw [map_add, map_one, map_add, map_one]; rfl
            rw [h1, h1ω'_eq, mul_assoc, hz₂_self, Algebra.mul_smul_comm, mul_one]
          have h0 : f2 (((n₁ / 2 : ℕ) : ℤ) • (1 : C.O e₂'.1) + rO - (1 + ωO)) = 0 := by
            rw [map_sub, map_add, map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2),
              hn1_m2, one_smul, hRW, sub_self]
          obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 _).mp h0
          refine ⟨b * adjN C e₂.1 e₂'.1 z₂ + t,
            (bimodN C e₂'.1 e₂.1).add_mem (bimodN_mul_left C hbO (adjN_mem_bimodN C hz₂_bim)) ht_bim, ?_⟩
          have hdecomp : ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + r = (2 : ℤ) • b + (1 + φ₂'.1 ωK.1) :=
            eq_add_of_sub_eq hbeq
          rw [← add_mul, hdecomp, add_mul, Algebra.smul_mul_assoc, h1ω'_adj, smul_add]
      obtain ⟨z₀, hz₀_bim, hz₀_eq⟩ := h1r_mul
      have hprod : ((n₁ / 2 : ℕ) : ℤ) • (c₁ + d₂) = (2 : ℤ) • (u₁ * z₀) := by
        have h1 := congrArg (u₁ * ·) hz₀_eq
        rw [Algebra.mul_smul_comm] at h1
        rw [← h1, hsum_fac, mul_add, ← mul_assoc, ← mul_assoc,
          Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
        have hu1s : u₁ * adjN C e₁.1 e₂'.1 u₁ = ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]; exact self_mul_adjN_of_qnrd C hu₁_nrd
        rw [← mul_assoc u₁ (adjN C e₁.1 e₂'.1 u₁), hu1s,
          Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, ← smul_add, add_mul]
      have hcop_z : IsCoprime ((n₁ / 2 : ℕ) : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
            have hodd : (n₁ / 2) % 2 = 1 := Nat.odd_iff.mp hn1_half_odd; omega).symm)
      obtain ⟨a_b, b_b, hab⟩ := hcop_z
      refine ⟨a_b • (u₁ * z₀) + b_b • (c₁ + d₂),
        (bimodN C e₁.1 e₂.1).add_mem
          ((bimodN C e₁.1 e₂.1).zsmul_mem (bimodN_mul C hu₁_bim hz₀_bim) a_b)
          ((bimodN C e₁.1 e₂.1).zsmul_mem ((bimodN C e₁.1 e₂.1).add_mem hc₁.1 hd₂_bim) b_b), ?_⟩
      calc c₁ + d₂ = (1 : ℤ) • (c₁ + d₂) := (one_zsmul _).symm
        _ = (a_b * ((n₁ / 2 : ℕ) : ℤ) + b_b * 2) • (c₁ + d₂) := by rw [hab]
        _ = a_b • (((n₁ / 2 : ℕ) : ℤ) • (c₁ + d₂)) + b_b • ((2 : ℤ) • (c₁ + d₂)) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (2 : ℤ) • _ := by rw [hprod, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
  · -- Case 3: `q = 2`, `P = ±8`, `8 ∣ D` (`d₀ = 2 * k₀` with `k₀` odd).
    subst hq2
    have hP_abs : P.natAbs = 8 := by rcases hP8 with rfl | rfl <;> decide
    obtain ⟨k₀, hk₀_D⟩ := h8D
    set d₀ : ℤ := 2 * k₀
    have hd₀ : D = 4 * d₀ := by linarith
    have hk₀_odd : Odd (-k₀) := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
      · omega
      · have hdiv : D / 4 = 2 * k₀ := by omega
        rw [hdiv] at hsf
        have h2ndvd : ¬ (2 : ℤ) ∣ k₀ := by
          rintro ⟨s, rfl⟩; have hu : IsUnit (2 : ℤ) := hsf 2 ⟨s, by ring⟩
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        have : k₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0)
        exact ⟨(-k₀ - 1) / 2, by omega⟩
    obtain ⟨ωK, hωK_val, hω_props⟩ := half_delta_props C hD_neg hD_fund hd₀
    have hω₁ := hω_props e₁.1 φ₁
    have hω₂ := hω_props e₂.1 φ₂
    have hω_mem_𝔭 : ωK ∈ 𝔭.1 := omegaK_mem_ramified hk₀_D 𝔭 h𝔭_prime h𝔭_sq ωK hωK_val
    rw [hP_abs]
    suffices h4 : ∃ z ∈ bimodN C e₁.1 e₂.1, φ₁.1 ωK.1 * (c₁ + d₂) = (4 : ℤ) • z by
      obtain ⟨z, hz, hz_eq⟩ := h4
      refine ⟨z, hz, ?_⟩
      change φ₁.1 ⟨0, 1⟩ * (c₁ + d₂) = (8 : ℤ) • z
      rw [hω₁.2.1, Algebra.smul_mul_assoc, hz_eq, smul_smul]; norm_num
    by_cases h4n1 : 4 ∣ n₁
    · have h4n2 : 4 ∣ n₂ := by
        have h4D_n : 4 ∣ D.natAbs := Int.natCast_dvd.mp ⟨d₀, hd₀⟩
        have h1 : 4 ∣ p * n₂ := by
          have hmn : 4 ∣ m * D.natAbs := dvd_mul_of_dvd_right h4D_n m
          rw [← hsum] at hmn; exact (Nat.dvd_add_right h4n1).mp hmn
        exact (Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two (hp_prime C)).mpr hqp)).dvd_of_dvd_mul_left h1
      obtain ⟨c₁', hc₁'_bim, hc₁'_eq⟩ := hp1.2.2 h4n1
      obtain ⟨d₂', hd₂'_bim, hd₂'_eq⟩ := hp2.2.2 h4n2
      change d₂ = ((2 : ℕ) : ℤ) • d₂' at hd₂'_eq
      rw [Nat.cast_ofNat] at hc₁'_eq hd₂'_eq
      suffices h2' : ∃ z ∈ bimodN C e₁.1 e₂.1, φ₁.1 ωK.1 * (c₁' + d₂') = (2 : ℤ) • z by
        obtain ⟨z, hz, hz_eq⟩ := h2'
        refine ⟨z, hz, ?_⟩
        rw [hc₁'_eq, hd₂'_eq, ← smul_add, Algebra.mul_smul_comm, hz_eq, smul_smul]; norm_num
      have hc₁'_comm : φ₁.1 ⟨0, 1⟩ * c₁' = c₁' * φ₂.1 ⟨0, 1⟩ := by
        have h1 : (2 : ℚ) • (φ₁.1 ⟨0, 1⟩ * c₁') = (2 : ℚ) • (c₁' * φ₂.1 ⟨0, 1⟩) := by
          have := hc₁.2.1; rw [hc₁'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at this
          simpa [← Int.cast_smul_eq_zsmul ℚ] using this
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hd₂'_anti : φ₁.1 ⟨0, 1⟩ * d₂' = -d₂' * φ₂.1 ⟨0, 1⟩ := by
        have h1 : (2 : ℚ) • (φ₁.1 ⟨0, 1⟩ * d₂') = (2 : ℚ) • (-d₂' * φ₂.1 ⟨0, 1⟩) := by
          have := hd₂_anti
          rw [hd₂'_eq, Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc, ← smul_neg] at this
          simpa [← Int.cast_smul_eq_zsmul ℚ, neg_mul] using this
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hc₁'_nrd : qnrd c₁' = nrdScaleN C e₁.1 e₂.1 * ((n₁ / 4 : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hc₁'_eq
        rw [hc₁.2.2, qnrd_zsmul_quat] at h1
        have hn1q : (n₁ : ℚ) = 4 * ((n₁ / 4 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h4n1).symm
        rw [hn1q] at h1; push_cast at h1 ⊢; linarith
      have hd₂'_nrd : qnrd d₂' = nrdScaleN C e₁.1 e₂.1 * ((p * (n₂ / 4) : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hd₂'_eq
        rw [hd₂_nrd, qnrd_zsmul_quat] at h1
        have hn2q : (n₂ : ℚ) = 4 * ((n₂ / 4 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h4n2).symm
        push_cast at h1 ⊢; rw [hn2q] at h1; linarith
      by_cases h8n1 : 8 ∣ n₁
      · have h2_n1' : 2 ∣ n₁ / 4 := by obtain ⟨k, hk⟩ := h8n1; exact ⟨k, by omega⟩
        have h2_n2' : 2 ∣ n₂ / 4 := by
          have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp ⟨k₀, hk₀_D⟩
          obtain ⟨k1, hk1⟩ := h8n1; obtain ⟨kD, hkD⟩ := h8D_n
          have h8n2 : 8 ∣ p * n₂ := by
            rw [hk1, hkD] at hsum
            have h1 : 8 * k1 + p * n₂ = 8 * (m * kD) := by linarith
            exact ⟨m * kD - k1, by omega⟩
          have h8n2' : 8 ∣ n₂ :=
            (Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two (hp_prime C)).mpr hqp)).dvd_of_dvd_mul_left h8n2
          obtain ⟨k2, hk2⟩ := h8n2'; exact ⟨k2, by omega⟩
        have hn1'_pos : 0 < n₁ / 4 := Nat.div_pos (Nat.le_of_dvd hn₁_pos h4n1) (by decide)
        have hn2'_pos : 0 < n₂ / 4 := Nat.div_pos (Nat.le_of_dvd hn₂_pos h4n2) (by decide)
        have h1' := intertwiner_ramified_props C hD_neg hD_fund hjac Nat.prime_two 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq
          he₁ he₂ hn1'_pos ⟨hc₁'_bim, hc₁'_comm, hc₁'_nrd⟩
        -- Factor `c₂' := d₂' * qinv (alElem e₂.1) ∈ AntiIntertwineSet e₁ e₂ (n₂/4)` via `antiIntertwine_mul_qinv_alElem_mem_bimodN`.
        have hc₂'_bim : d₂' * qinv (alElem C e₂.1) ∈ bimodN C e₁.1 (alPerm C e₂.1) :=
          antiIntertwine_mul_qinv_alElem_mem_bimodN C hD_neg hD_fund hjac he₁ he₂ hd₂'_bim hd₂'_anti
        have hc₂'_mul : (d₂' * qinv (alElem C e₂.1)) * alElem C e₂.1 = d₂' := by
          rw [mul_assoc, qinv_mul (qnrd_alElem_ne_zero C e₂.1), mul_one]
        have hc₂'_nrd : qnrd (d₂' * qinv (alElem C e₂.1)) = nrdScaleN C e₁.1 (alPerm C e₂.1) * ((n₂ / 4 : ℕ) : ℚ) := by
          rw [qnrd_mul, qnrd_qinv, hd₂'_nrd, qnrd_alElem_eq C e₂.1]
          have hns : nrdScaleN C e₁.1 e₂.1 * (nrdScaleN C (alPerm C e₂.1) e₂.1)⁻¹ = nrdScaleN C e₁.1 (alPerm C e₂.1) := by
            rw [nrdScaleN_inv, nrdScaleN_mul]
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
          push_cast; rw [mul_inv]
          calc nrdScaleN C e₁.1 e₂.1 * ((p : ℚ) * ((n₂ / 4 : ℕ) : ℚ)) *
                ((p : ℚ)⁻¹ * (nrdScaleN C (alPerm C e₂.1) e₂.1)⁻¹)
              = (nrdScaleN C e₁.1 e₂.1 * (nrdScaleN C (alPerm C e₂.1) e₂.1)⁻¹) *
                ((p : ℚ) * (p : ℚ)⁻¹) * ((n₂ / 4 : ℕ) : ℚ) := by ring
            _ = nrdScaleN C e₁.1 (alPerm C e₂.1) * ((n₂ / 4 : ℕ) : ℚ) := by rw [hns, mul_inv_cancel₀ hp0, mul_one]
        have h2' := antiIntertwiner_ramified_props C hD_neg hD_fund hjac Nat.prime_two 𝔭 h𝔭_prime h𝔭_norm h𝔭_sq
          he₁ he₂ hn2'_pos ⟨hc₂'_bim, by rwa [hc₂'_mul], hc₂'_nrd⟩
        obtain ⟨z₁, hz₁, hz₁_eq⟩ := h1'.1 h2_n1' ωK hω_mem_𝔭
        obtain ⟨z₂, hz₂, hz₂_eq⟩ := h2'.1 h2_n2' ωK hω_mem_𝔭
        rw [hc₂'_mul, Nat.cast_ofNat] at hz₂_eq
        rw [Nat.cast_ofNat] at hz₁_eq
        change φ₁.1 ωK.1 * c₁' = (2 : ℤ) • z₁ at hz₁_eq
        change φ₁.1 ωK.1 * d₂' = (2 : ℤ) • z₂ at hz₂_eq
        exact ⟨z₁ + z₂, (bimodN C e₁.1 e₂.1).add_mem hz₁ hz₂, by rw [mul_add, hz₁_eq, hz₂_eq, smul_add]⟩
      · -- `n₁/4` odd, `n₂/4` odd: use `zmod2_mat_nilp_comm`.
        have hn1'_odd : Odd (n₁ / 4) := by
          rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := h4n1
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
          by_contra h0; exact h8n1 ⟨k / 2, by omega⟩
        have hn2'_odd : Odd (n₂ / 4) := by
          have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp ⟨k₀, hk₀_D⟩
          obtain ⟨k1, hk1⟩ := h4n1; obtain ⟨k2, hk2⟩ := h4n2; obtain ⟨kD, hkD⟩ := h8D_n
          rw [hk1, Nat.mul_div_cancel_left k1 (by decide : 0 < 4)] at hn1'_odd
          rw [hk2, Nat.mul_div_cancel_left k2 (by decide : 0 < 4)]
          obtain ⟨a, ha⟩ := hn1'_odd
          obtain ⟨kp, hkp⟩ := (hp_prime C).odd_of_ne_two (hp_ne_two C)
          rw [hk1, hk2, hkD, ha, hkp] at hsum
          have hsum4 : 4 * (2 * a + 1) + (2 * kp + 1) * (4 * k2) = 8 * (m * kD) := by linarith
          have hk2_odd : k2 % 2 = 1 := by
            have hmul : (2 * kp + 1) * (4 * k2) = 8 * (kp * k2) + 4 * k2 := by ring
            omega
          exact ⟨k2 / 2, by omega⟩
        set r' : ℍ[ℚ, q₁, 0, q₃] := adjN C e₁.1 e₂.1 c₁' * d₂'
        have hr'_O : r' ∈ C.O e₂.1 := by
          change r' ∈ (C.O e₂.1).toAddSubgroup; rw [← bimodN_self C e₂.1]
          exact bimodN_mul C (adjN_mem_bimodN C hc₁'_bim) hd₂'_bim
        have hr'_nrd : qnrd r' = ((p * (n₁ / 4) * (n₂ / 4) : ℕ) : ℚ) := by
          rw [qnrd_mul, qnrd_adjN, hc₁'_nrd, hd₂'_nrd]
          have hne := nrdScaleN_ne_zero C e₁.1 e₂.1; push_cast; field_simp [hne]
        have hc₁'_ω : φ₁.1 ωK.1 * c₁' = c₁' * φ₂.1 ωK.1 := comm_all_of_comm_delta hc₁'_comm ωK.1
        have hd₂'_ω : φ₁.1 ωK.1 * d₂' = -d₂' * φ₂.1 ωK.1 := by
          have h := anticomm_all_of_anticomm_delta hd₂'_anti ωK.1
          have hc : conjK D ωK.1 = -ωK.1 := by ext <;> simp [conjK, hωK_val]
          rw [hc, map_neg, mul_neg] at h; simpa [neg_mul] using h
        have hωr'_anti : φ₂.1 ωK.1 * r' = -r' * φ₂.1 ωK.1 := by
          have hadj_comm : adjN C e₁.1 e₂.1 c₁' * φ₁.1 ωK.1 = φ₂.1 ωK.1 * adjN C e₁.1 e₂.1 c₁' := by
            have h1 := congrArg star hc₁'_ω
            simp only [star_mul, hω₁.2.2.2.2.2, hω₂.2.2.2.2.2, mul_neg, neg_mul] at h1
            simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
          calc φ₂.1 ωK.1 * r' = (φ₂.1 ωK.1 * adjN C e₁.1 e₂.1 c₁') * d₂' := (mul_assoc _ _ _).symm
            _ = adjN C e₁.1 e₂.1 c₁' * (φ₁.1 ωK.1 * d₂') := by rw [← hadj_comm, mul_assoc]
            _ = -r' * φ₂.1 ωK.1 := by rw [hd₂'_ω]; simp only [r', mul_neg, neg_mul, mul_assoc]
        obtain ⟨M2⟩ := exists_matrixUnitsPow_of_glue (C.glue e₂.1 e₂.1) (C.n_glue_diag e₂.1)
          (C.latt_glue_diag e₂.1) (C.star_mem e₂.1) Nat.prime_two (hp_ne_two C).symm 1
        rw [pow_one] at M2
        let f2 := matRepOfMatrixUnits (classList_intOrder C e₂.1) (by decide : 0 < 2) M2
        let ωO : C.O e₂.1 := ⟨φ₂.1 ωK.1, hω₂.1⟩
        let rO : C.O e₂.1 := ⟨r', hr'_O⟩
        have hW2 : f2 ωO * f2 ωO = 0 := by
          rw [← map_mul]
          have h1 : ωO * ωO = (d₀ : ℤ) • (1 : C.O e₂.1) := Subtype.ext hω₂.2.2.1
          rw [h1, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2)]
          simp [d₀, show (2 : ZMod 2) = 0 by decide]
        have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
          rw [← map_mul, ← map_mul]
          have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hωr'_anti)
          rw [h1, map_neg]
          have hneg : ∀ x : ZMod 2, -x = x := by decide
          ext i j; exact hneg _
        have hdet2 : (f2 rO).det = 1 := by
          rw [det_matRepOfMatrixUnits, nrdZ_eq_of_qnrd C rO ((p * (n₁ / 4) * (n₂ / 4) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr'_nrd)]
          rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
            zmod2_odd_nat p ((hp_prime C).odd_of_ne_two (hp_ne_two C)),
            zmod2_odd_nat _ hn1'_odd, zmod2_odd_nat _ hn2'_odd]
          decide
        have hn1_m2 : (((n₁ / 4 : ℕ) : ℤ) : ZMod 2) = 1 := by
          rw [Int.cast_natCast]; exact zmod2_odd_nat _ hn1'_odd
        have h0 : f2 (ωO * (((n₁ / 4 : ℕ) : ℤ) • 1 + rO)) = 0 := by
          rw [map_mul, map_add, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2), hn1_m2, one_smul]
          exact zmod2_mat_nilp_comm (f2 ωO) (f2 rO) hW2 hcomm2 hdet2
        obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 _).mp h0
        rw [Nat.cast_ofNat] at hbeq
        have hprod : ((n₁ / 4 : ℕ) : ℤ) • (φ₁.1 ωK.1 * (c₁' + d₂')) = (2 : ℤ) • (c₁' * b) := by
          have h1 := congrArg (c₁' * ·) hbeq
          rw [Algebra.mul_smul_comm] at h1
          rw [← h1]
          have hc1s : c₁' * adjN C e₁.1 e₂.1 c₁' = ((n₁ / 4 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]; exact self_mul_adjN_of_qnrd C hc₁'_nrd
          change ((n₁ / 4 : ℕ) : ℤ) • (φ₁.1 ωK.1 * (c₁' + d₂')) =
            c₁' * (φ₂.1 ωK.1 * (((n₁ / 4 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + r'))
          rw [← mul_assoc, ← hc₁'_ω, mul_assoc (φ₁.1 ωK.1), mul_add c₁', Algebra.mul_smul_comm, mul_one,
            ← mul_assoc c₁' (adjN C e₁.1 e₂.1 c₁'), hc1s, Algebra.smul_mul_assoc, one_mul,
            ← smul_add, Algebra.mul_smul_comm]
        have hcop_z : IsCoprime ((n₁ / 4 : ℕ) : ℤ) (2 : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            rw [Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
              have hodd : (n₁ / 4) % 2 = 1 := Nat.odd_iff.mp hn1'_odd; omega).symm)
        obtain ⟨a_b, b_b, hab⟩ := hcop_z
        have hW_bim : φ₁.1 ωK.1 * (c₁' + d₂') ∈ bimodN C e₁.1 e₂.1 :=
          bimodN_mul_left C hω₁.1 ((bimodN C e₁.1 e₂.1).add_mem hc₁'_bim hd₂'_bim)
        refine ⟨a_b • (c₁' * b) + b_b • (φ₁.1 ωK.1 * (c₁' + d₂')),
          (bimodN C e₁.1 e₂.1).add_mem
            ((bimodN C e₁.1 e₂.1).zsmul_mem (bimodN_mul_right C hc₁'_bim hbO) a_b)
            ((bimodN C e₁.1 e₂.1).zsmul_mem hW_bim b_b), ?_⟩
        calc φ₁.1 ωK.1 * (c₁' + d₂') = (1 : ℤ) • _ := (one_zsmul _).symm
          _ = (a_b * ((n₁ / 4 : ℕ) : ℤ) + b_b * 2) • _ := by rw [hab]
          _ = a_b • (((n₁ / 4 : ℕ) : ℤ) • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (2 : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]
    · -- `n₁ ≡ 2 (mod 4)` and `n₂ ≡ 2 (mod 4)`: factor out `z₂` at `e₂`, use `zmod4_mat_det2_det3_mod2`!
      let e₂' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭) e₂
      let φ₂' := embRep C hd e₂'
      have hω₂' := hω_props e₂'.1 φ₂'
      obtain ⟨z₂, hz₂_bim, hz₂_nrd, hz₂_comm, hz₂_t, hz₂_div, _⟩ :=
        ramified_rep C hD_neg hD_fund Nat.prime_two 𝔭 h𝔭_norm h𝔭_sq e₂
      obtain ⟨u₁, hu₁_bim, hu₁_eq⟩ := hz₂_div e₁.1 c₁ (hp1.2.1 hq_dvd)
      obtain ⟨v₂, hv₂_bim, hv₂_eq⟩ := hz₂_div e₁.1 d₂ (hp2.2.1 hq_dvd_n₂)
      rw [Nat.cast_ofNat] at hu₁_eq hv₂_eq
      have hz₂_self : z₂ * adjN C e₂.1 e₂'.1 z₂ = (2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat]; exact self_mul_adjN_of_qnrd C hz₂_nrd
      have hu₁_nrd : qnrd u₁ = nrdScaleN C e₁.1 e₂'.1 * ((n₁ / 2 : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hu₁_eq
        rw [qnrd_mul, hc₁.2.2, hz₂_nrd, qnrd_zsmul_quat] at h1
        have hsc := nrdScaleN_mul C e₁.1 e₂.1 e₂'.1
        have hn1q : (n₁ : ℚ) = 2 * ((n₁ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
        rw [hn1q] at h1; push_cast at h1 ⊢
        have h4 : 4 * qnrd u₁ = 4 * (nrdScaleN C e₁.1 e₂'.1 * ((n₁ / 2 : ℕ) : ℚ)) := by
          linear_combination -h1 + 4 * ((n₁ / 2 : ℕ) : ℚ) * hsc
        linarith
      have hv₂_nrd : qnrd v₂ = nrdScaleN C e₁.1 e₂'.1 * ((p * (n₂ / 2) : ℕ) : ℚ) := by
        have h1 := congrArg qnrd hv₂_eq
        rw [qnrd_mul, hd₂_nrd, hz₂_nrd, qnrd_zsmul_quat] at h1
        have hsc := nrdScaleN_mul C e₁.1 e₂.1 e₂'.1
        have hn2q : (n₂ : ℚ) = 2 * ((n₂ / 2 : ℕ) : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd_n₂).symm
        push_cast at h1 ⊢; rw [hn2q] at h1
        have h4 : 4 * qnrd v₂ = 4 * (nrdScaleN C e₁.1 e₂'.1 * ((p : ℚ) * ((n₂ / 2 : ℕ) : ℚ))) := by
          linear_combination -h1 + 4 * ((p : ℚ) * ((n₂ / 2 : ℕ) : ℚ)) * hsc
        linarith
      have hn1_half_odd : Odd (n₁ / 2) := by
        rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := hq_dvd
        rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        by_contra h0; exact h4n1 ⟨k / 2, by omega⟩
      have hsum_half : n₁ / 2 + p * (n₂ / 2) = m * (D.natAbs / 2) := by
        obtain ⟨k1, hk1⟩ := hq_dvd; obtain ⟨k2, hk2⟩ := hq_dvd_n₂; obtain ⟨kD, hkD⟩ := hq_dvd_D
        rw [hk1, hk2, hkD] at hsum ⊢
        rw [Nat.mul_div_cancel_left k1 (by decide : 0 < 2), Nat.mul_div_cancel_left k2 (by decide : 0 < 2),
          Nat.mul_div_cancel_left kD (by decide : 0 < 2)]
        have h2eq : 2 * (k1 + p * k2) = 2 * (m * kD) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
      have h4_dvd_halfD : 4 ∣ D.natAbs / 2 := by
        have h8D_n : 8 ∣ D.natAbs := Int.natCast_dvd.mp ⟨k₀, hk₀_D⟩
        obtain ⟨k, hk⟩ := h8D_n; rw [hk]; exact ⟨k, by omega⟩
      have hsum_fac : c₁ + d₂ = (u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂ := by
        have h1 : (2 : ℚ) • (c₁ + d₂) = (2 : ℚ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := by
          have hz : (2 : ℤ) • (c₁ + d₂) = (2 : ℤ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := by
            calc (2 : ℤ) • (c₁ + d₂) = (c₁ + d₂) * ((2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])) := by
                    rw [Algebra.mul_smul_comm, mul_one]
              _ = ((c₁ + d₂) * z₂) * adjN C e₂.1 e₂'.1 z₂ := by rw [← hz₂_self, mul_assoc]
              _ = ((2 : ℤ) • (u₁ + v₂)) * adjN C e₂.1 e₂'.1 z₂ := by rw [add_mul, hu₁_eq, hv₂_eq, ← smul_add]
              _ = (2 : ℤ) • ((u₁ + v₂) * adjN C e₂.1 e₂'.1 z₂) := Algebra.smul_mul_assoc _ _ _
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t ωK hω_mem_𝔭
      change φ₂.1 ωK.1 = z₂ * t at ht_eq
      have hω'_eq : φ₂'.1 ωK.1 = t * z₂ := by
        have h1 : z₂ * φ₂'.1 ωK.1 = z₂ * (t * z₂) := by rw [← hz₂_comm ωK.1, ht_eq, mul_assoc]
        have h2 := congrArg (adjN C e₂.1 e₂'.1 z₂ * ·) h1
        rw [← mul_assoc, ← mul_assoc, adjN_mul_self_of_qnrd C hz₂_nrd,
          Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
        have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
      have hω'_adj : φ₂'.1 ωK.1 * adjN C e₂.1 e₂'.1 z₂ = (2 : ℤ) • t := by
        rw [hω'_eq, mul_assoc, hz₂_self, Algebra.mul_smul_comm, mul_one]
      set r : ℍ[ℚ, q₁, 0, q₃] := adjN C e₁.1 e₂'.1 u₁ * v₂
      have hr_O : r ∈ C.O e₂'.1 := by
        change r ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
        exact bimodN_mul C (adjN_mem_bimodN C hu₁_bim) hv₂_bim
      have hr_nrd : qnrd r = ((p * (n₁ / 2) * (n₂ / 2) : ℕ) : ℚ) := by
        rw [qnrd_mul, qnrd_adjN, hu₁_nrd, hv₂_nrd]
        have hne := nrdScaleN_ne_zero C e₁.1 e₂'.1; push_cast; field_simp [hne]
      have hu₁_comm : φ₁.1 ωK.1 * u₁ = u₁ * φ₂'.1 ωK.1 := by
        have h1 : (2 : ℚ) • (φ₁.1 ωK.1 * u₁) = (2 : ℚ) • (u₁ * φ₂'.1 ωK.1) := by
          have hz : (2 : ℤ) • (φ₁.1 ωK.1 * u₁) = (2 : ℤ) • (u₁ * φ₂'.1 ωK.1) := by
            rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, ← hu₁_eq,
              ← mul_assoc, comm_all_of_comm_delta hc₁.2.1 ωK.1, mul_assoc, hz₂_comm ωK.1, ← mul_assoc]
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hv₂_anti : φ₁.1 ωK.1 * v₂ = -v₂ * φ₂'.1 ωK.1 := by
        have h1 : (2 : ℚ) • (φ₁.1 ωK.1 * v₂) = (2 : ℚ) • (-v₂ * φ₂'.1 ωK.1) := by
          have hz : (2 : ℤ) • (φ₁.1 ωK.1 * v₂) = (2 : ℤ) • (-v₂ * φ₂'.1 ωK.1) := by
            rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc (2 : ℤ) v₂, ← hv₂_eq,
              ← mul_assoc]
            have hc2ω : φ₁.1 ωK.1 * d₂ = -d₂ * φ₂.1 ωK.1 := by
              have h := anticomm_all_of_anticomm_delta hd₂_anti ωK.1
              have hc : conjK D ωK.1 = -ωK.1 := by ext <;> simp [conjK, hωK_val]
              rw [hc, map_neg, mul_neg] at h; simpa [neg_mul] using h
            rw [hc2ω, neg_mul, neg_mul, mul_assoc d₂, hz₂_comm ωK.1, ← mul_assoc]
          simpa [← Int.cast_smul_eq_zsmul ℚ] using hz
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      have hωr_anti : φ₂'.1 ωK.1 * r = -r * φ₂'.1 ωK.1 := by
        have hadj_comm : adjN C e₁.1 e₂'.1 u₁ * φ₁.1 ωK.1 = φ₂'.1 ωK.1 * adjN C e₁.1 e₂'.1 u₁ := by
          have h1 := congrArg star hu₁_comm
          simp only [star_mul, hω₁.2.2.2.2.2, hω₂'.2.2.2.2.2, mul_neg, neg_mul] at h1
          simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
        calc φ₂'.1 ωK.1 * r = (φ₂'.1 ωK.1 * adjN C e₁.1 e₂'.1 u₁) * v₂ := (mul_assoc _ _ _).symm
          _ = adjN C e₁.1 e₂'.1 u₁ * (φ₁.1 ωK.1 * v₂) := by rw [← hadj_comm, mul_assoc]
          _ = -r * φ₂'.1 ωK.1 := by rw [hv₂_anti]; simp only [r, mul_neg, neg_mul, mul_assoc]
      have hr_re : r.re = 0 := re_zero_of_anticomm_delta hω₂'.2.2.2.1 (by
        rw [hω₂'.2.2.2.2.1]; exact_mod_cast (by omega : -d₀ ≠ 0)) hωr_anti
      -- Mod 4 matrix representation on `C.O e₂'.1` + `zmod4_mat_det2_det3_mod2`!
      obtain ⟨M4⟩ := exists_matrixUnitsPow_of_glue (C.glue e₂'.1 e₂'.1) (C.n_glue_diag e₂'.1)
        (C.latt_glue_diag e₂'.1) (C.star_mem e₂'.1) Nat.prime_two (hp_ne_two C).symm 2
      rw [show (2 : ℕ) ^ 2 = 4 by decide] at M4
      let ρ4 := matRepOfMatrixUnits (classList_intOrder C e₂'.1) (by decide : 0 < 4) M4
      let ωO : C.O e₂'.1 := ⟨φ₂'.1 ωK.1, hω₂'.1⟩
      let rO : C.O e₂'.1 := ⟨r, hr_O⟩
      set W := ρ4 ωO
      set R := ρ4 rO
      have hWtr : W.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C ωO hω₂'.2.2.2.1, Int.cast_zero]
      have hRtr : R.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C rO hr_re, Int.cast_zero]
      have hWR : W * R + R * W = 0 := by
        rw [← map_mul, ← map_mul, ← map_add]
        have h0 : ωO * rO + rO * ωO = 0 := Subtype.ext (by
          change φ₂'.1 ωK.1 * r + r * φ₂'.1 ωK.1 = 0; rw [hωr_anti, neg_mul, neg_add_cancel])
        rw [h0, map_zero]
      obtain ⟨hWd, hRd, hanti4⟩ := traceless_anticomm_entries W R hWtr hRtr hWR
      have hWdet : -(W 0 0 * W 0 0) - W 0 1 * W 1 0 = 2 := by
        have hd' := det_matRepOfMatrixUnits (classList_intOrder C e₂'.1) (by decide : 0 < 4) M4 ωO
        rw [nrdZ_eq_of_qnrd C ωO (-d₀) hω₂'.2.2.2.2.1] at hd'
        have h2m : ((-d₀ : ℤ) : ZMod 4) = 2 := by
          obtain ⟨t₀, ht₀⟩ := hk₀_odd
          have hsub : ((-d₀ - 2 : ℤ) : ZMod 4) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨t₀, by dsimp only [d₀]; push_cast; linarith⟩
          rw [Int.cast_sub, Int.cast_ofNat] at hsub; exact sub_eq_zero.mp hsub
        rw [h2m] at hd'; linear_combination hWd.symm.trans hd'
      have hRdet : -(R 0 0 * R 0 0) - R 0 1 * R 1 0 = 3 := by
        have hd' := det_matRepOfMatrixUnits (classList_intOrder C e₂'.1) (by decide : 0 < 4) M4 rO
        rw [nrdZ_eq_of_qnrd C rO ((p * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) (by rw [Int.cast_natCast]; exact hr_nrd)] at hd'
        have h3m : (((p * (n₁ / 2) * (n₂ / 2) : ℕ) : ℤ) : ZMod 4) = 3 := by
          have hsum4 : ((n₁ / 2 : ℕ) : ZMod 4) + (p : ZMod 4) * ((n₂ / 2 : ℕ) : ZMod 4) = 0 := by
            have h1 : ((n₁ / 2 + p * (n₂ / 2) : ℕ) : ZMod 4) = ((m * (D.natAbs / 2) : ℕ) : ZMod 4) := by rw [hsum_half]
            have h0 : ((D.natAbs / 2 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ 4).mpr h4_dvd_halfD
            simpa [h0] using h1
          have hpn2 : (p : ZMod 4) * ((n₂ / 2 : ℕ) : ZMod 4) = -((n₁ / 2 : ℕ) : ZMod 4) :=
            eq_neg_of_add_eq_zero_right hsum4
          have hsq1 : ((n₁ / 2 : ℕ) : ZMod 4) ^ 2 = 1 := by
            obtain ⟨t₀, ht₀⟩ := hn1_half_odd; rw [ht₀]; push_cast
            have : (2 * (t₀ : ZMod 4) + 1) ^ 2 = 4 * (t₀ : ZMod 4) ^ 2 + 4 * (t₀ : ZMod 4) + 1 := by ring
            rw [this, show (4 : ZMod 4) = 0 by decide]; simp
          push_cast
          calc (p : ZMod 4) * ((n₁ / 2 : ℕ) : ZMod 4) * ((n₂ / 2 : ℕ) : ZMod 4)
              = ((n₁ / 2 : ℕ) : ZMod 4) * ((p : ZMod 4) * ((n₂ / 2 : ℕ) : ZMod 4)) := by ring
            _ = -((n₁ / 2 : ℕ) : ZMod 4) ^ 2 := by rw [hpn2]; ring
            _ = 3 := by rw [hsq1]; decide
        rw [h3m] at hd'; linear_combination hRd.symm.trans hd'
      obtain ⟨hx1, hy0, hz0⟩ := zmod4_mat_det2_det3_mod2 (W 0 0) (W 0 1) (W 1 0) (R 0 0) (R 0 1) (R 1 0)
        hWdet hRdet hanti4
      -- Reduce mod 2: `((n₁ / 2) • 1 - rO)` lies in `2 • C.O e₂'.1`!
      have hR11 : R 1 1 = -R 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hRtr)
      have h2_div : ∃ b ∈ C.O e₂'.1, ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - r = (2 : ℤ) • b := by
        let xO : C.O e₂'.1 := ((n₁ / 2 : ℕ) : ℤ) • 1 - rO
        have h2x0 : ρ4 ((2 : ℤ) • xO) = 0 := by
          rw [map_zsmul, map_sub, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 4),
            ← Int.cast_smul_eq_zsmul (ZMod 4), Int.cast_natCast, show ρ4 rO = R from rfl]
          have h2eq : ∀ u : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u = 0 → (2 : ZMod 4) * u = 0 := by
            decide
          have h2eq1 : ∀ u : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u = 1 → (2 : ZMod 4) * u = 2 := by
            decide
          have hn1_2 : (2 : ZMod 4) * ((n₁ / 2 : ℕ) : ZMod 4) = 2 := by
            apply h2eq1; rw [map_natCast]; exact zmod2_odd_nat _ hn1_half_odd
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.smul_apply, Matrix.sub_apply,
              smul_eq_mul, mul_sub, mul_add, hR11, hn1_2, h2eq1 _ hx1, h2eq _ hy0, h2eq _ hz0]
          decide
        obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 4) M4 ((2 : ℤ) • xO)).mp h2x0
        refine ⟨b, hbO, ?_⟩
        have h1 : (2 : ℚ) • (((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - r) = (2 : ℚ) • ((2 : ℤ) • b) := by
          have h2 : (2 : ℤ) • (((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - r) = (4 : ℤ) • b := hbeq
          simpa [← Int.cast_smul_eq_zsmul ℚ, smul_smul, show (4 : ℚ) = 2 * 2 by norm_num] using h2
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      obtain ⟨b, hbO, hbeq⟩ := h2_div
      have hprod : ((n₁ / 2 : ℕ) : ℤ) • (φ₁.1 ωK.1 * (c₁ + d₂)) = (4 : ℤ) • (u₁ * b * t) := by
        have h1 : adjN C e₁.1 e₂'.1 u₁ * (φ₁.1 ωK.1 * (c₁ + d₂)) = (4 : ℤ) • (b * t) := by
          have hadj_comm : adjN C e₁.1 e₂'.1 u₁ * φ₁.1 ωK.1 = φ₂'.1 ωK.1 * adjN C e₁.1 e₂'.1 u₁ := by
            have h' := congrArg star hu₁_comm
            simp only [star_mul, hω₁.2.2.2.2.2, hω₂'.2.2.2.2.2, mul_neg, neg_mul] at h'
            simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h']
          have hu1a : adjN C e₁.1 e₂'.1 u₁ * u₁ = ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]; exact adjN_mul_self_of_qnrd C hu₁_nrd
          calc adjN C e₁.1 e₂'.1 u₁ * (φ₁.1 ωK.1 * (c₁ + d₂))
              = (φ₂'.1 ωK.1 * (adjN C e₁.1 e₂'.1 u₁ * (u₁ + v₂))) * adjN C e₂.1 e₂'.1 z₂ := by
                  rw [hsum_fac, ← mul_assoc, hadj_comm]; simp only [mul_assoc]
            _ = (φ₂'.1 ωK.1 * (((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + r)) * adjN C e₂.1 e₂'.1 z₂ := by
                  rw [mul_add, hu1a]
            _ = ((((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - r) * φ₂'.1 ωK.1) * adjN C e₂.1 e₂'.1 z₂ := by
                  rw [mul_add, sub_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul,
                    hωr_anti, neg_mul, sub_eq_add_neg]
            _ = ((2 : ℤ) • b) * ((2 : ℤ) • t) := by rw [hbeq, mul_assoc, hω'_adj]
            _ = (4 : ℤ) • (b * t) := by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
        have h2 := congrArg (u₁ * ·) h1
        have hu1s : u₁ * adjN C e₁.1 e₂'.1 u₁ = ((n₁ / 2 : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]; exact self_mul_adjN_of_qnrd C hu₁_nrd
        rw [← mul_assoc, hu1s, Algebra.smul_mul_assoc, one_mul,
          Algebra.mul_smul_comm, ← mul_assoc u₁ b t] at h2
        exact h2
      have hcop_z : IsCoprime ((n₁ / 2 : ℕ) : ℤ) (4 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 by decide]
          exact Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ ↦ by
            have hodd : (n₁ / 2) % 2 = 1 := Nat.odd_iff.mp hn1_half_odd; omega).symm)
      obtain ⟨a_b, b_b, hab⟩ := hcop_z
      have hW_bim : φ₁.1 ωK.1 * (c₁ + d₂) ∈ bimodN C e₁.1 e₂.1 :=
        bimodN_mul_left C hω₁.1 ((bimodN C e₁.1 e₂.1).add_mem hc₁.1 hd₂_bim)
      refine ⟨a_b • (u₁ * b * t) + b_b • (φ₁.1 ωK.1 * (c₁ + d₂)),
        (bimodN C e₁.1 e₂.1).add_mem
          ((bimodN C e₁.1 e₂.1).zsmul_mem (bimodN_mul C (bimodN_mul_right C hu₁_bim hbO) ht_bim) a_b)
          ((bimodN C e₁.1 e₂.1).zsmul_mem hW_bim b_b), ?_⟩
      calc φ₁.1 ωK.1 * (c₁ + d₂) = (1 : ℤ) • _ := (one_zsmul _).symm
        _ = (a_b * ((n₁ / 2 : ℕ) : ℤ) + b_b * 4) • _ := by rw [hab]
        _ = a_b • (((n₁ / 2 : ℕ) : ℤ) • _) + b_b • ((4 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (4 : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]

end GluingWhenDivisible

/-! ## Section 5: Ramified-prime transport and sign-flip (`interior_gluing_not_dvd_flip`) -/

section RamifiedTransportAndFlip

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)
variable {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
variable [Fact (¬ IsSquare (D : ℚ))]

set_option maxHeartbeats 1200000 in
/-- **Ramified-prime transport `(c₁, c₂) ↦ (c₁', c₂')`** along `𝔭₀` (`𝔭₀² = (q₀)`): maps
`IntertwineSet e₁ e₂ n₁ × AntiIntertwineSet e₁ e₂ n₂` injectively into
`IntertwineSet e₁' e₂' n₁ × AntiIntertwineSet e₁' e₂' n₂`, preserves gluing modulo any `Q` coprime
to `q₀`, and gives the conjugation formula `r' = q₀⁻¹ • (adjN z₂ * r * z₂)`. -/
theorem ramifiedTransport_props (hjac : jacobiSym D p = -1)
    {q₀ : ℕ} (hq₀ : q₀.Prime)
    (𝔭₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭₀_prime : 𝔭₀.1.IsPrime)
    (h𝔭₀_sq : 𝔭₀.1 * 𝔭₀.1 = Ideal.span {((q₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {z₁ z₂ : ℍ[ℚ, q₁, 0, q₃]}
    (hz₁_bim : z₁ ∈ bimodN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1)
    (hz₂_bim : z₂ ∈ bimodN C e₂.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1)
    (hz₁_nrd : qnrd z₁ = nrdScaleN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1 * (q₀ : ℚ))
    (hz₂_nrd : qnrd z₂ = nrdScaleN C e₂.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1 * (q₀ : ℚ))
    (hz₁_comm : ∀ α, (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 α * z₁ =
      z₁ * (embRep C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁)).1 α)
    (hz₂_comm : ∀ α, (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 α * z₂ =
      z₂ * (embRep C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂)).1 α)
    (hz₁_adj_in : ∀ w ∈ C.I (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1,
      w * adjN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1 z₁ ∈
        embIdealMulOK C e₁.1 (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 𝔭₀.1)
    (hz₂_div : ∀ (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
      (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C e₂.1 (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 𝔭₀.1) →
      ∃ c' ∈ bimodN C i₀ (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1, c * z₂ = (q₀ : ℤ) • c')
    {c₁ c₂ : ℍ[ℚ, q₁, 0, q₃]} {n₁ n₂ : ℕ}
    (hc₁ : c₁ ∈ IntertwineSet C hD_fund e₁ e₂ n₁)
    (hc₂ : c₂ ∈ AntiIntertwineSet C hD_fund e₁ e₂ n₂) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    let e₁' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁
    let e₂' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂
    let c₁' := (q₀ : ℚ)⁻¹ • (adjN C e₁.1 e₁'.1 z₁ * c₁ * z₂)
    let d₂' := (q₀ : ℚ)⁻¹ • (adjN C e₁.1 e₁'.1 z₁ * (c₂ * alElem C e₂.1) * z₂)
    let c₂' := d₂' * qinv (alElem C e₂'.1)
    c₁' ∈ IntertwineSet C hD_fund e₁' e₂' n₁ ∧
    c₂' ∈ AntiIntertwineSet C hD_fund e₁' e₂' n₂ ∧
    c₂' * alElem C e₂'.1 = d₂' ∧
    (q₀ : ℚ)⁻¹ • (z₁ * c₁' * adjN C e₂.1 e₂'.1 z₂) = c₁ ∧
    ((q₀ : ℚ)⁻¹ • (z₁ * d₂' * adjN C e₂.1 e₂'.1 z₂)) * qinv (alElem C e₂.1) = c₂ ∧
    (∀ Q : ℕ, Nat.Coprime Q q₀ →
      ((∃ z ∈ bimodN C e₁'.1 e₂'.1, (embRep C hd e₁').1 ⟨0, 1⟩ * (c₁' + c₂' * alElem C e₂'.1) = (Q : ℤ) • z) ↔
       (∃ z ∈ bimodN C e₁.1 e₂.1, (embRep C hd e₁).1 ⟨0, 1⟩ * (c₁ + c₂ * alElem C e₂.1) = (Q : ℤ) • z))) := by
  intro hd e₁' e₂' c₁' d₂' c₂'
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  let φ₁' := embRep C hd e₁'
  let φ₂' := embRep C hd e₂'
  let d₂ : ℍ[ℚ, q₁, 0, q₃] := c₂ * alElem C e₂.1
  have hq₀_ne : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne_zero
  have hd₂_bim : d₂ ∈ bimodN C e₁.1 e₂.1 := bimodN_mul C hc₂.1 (alElem_mem_bimodN C e₂.1)
  have hd₂_nrd : qnrd d₂ = nrdScaleN C e₁.1 e₂.1 * ((p * n₂ : ℕ) : ℚ) := by
    rw [qnrd_mul, hc₂.2.2, qnrd_alElem_eq C e₂.1]
    have hns := nrdScaleN_mul C e₁.1 (alPerm C e₂.1) e₂.1
    push_cast; linear_combination ((p : ℚ) * (n₂ : ℚ)) * hns
  have hconj_𝔭₀ : conjIdeal 𝔭₀.1 = 𝔭₀.1 := conjIdeal_eq_of_ramified 𝔭₀ h𝔭₀_prime h𝔭₀_sq
  have he₁' : e₁' ∈ EmbClassPos C hD_neg hD_fund hjac := by
    obtain ⟨A, rfl⟩ := he₁; exact ⟨ClassGroup.mk0 𝔭₀ * A, clKAct_mul C hD_neg hD_fund _ _ _⟩
  have he₂' : e₂' ∈ EmbClassPos C hD_neg hD_fund hjac := by
    obtain ⟨B, rfl⟩ := he₂; exact ⟨ClassGroup.mk0 𝔭₀ * B, clKAct_mul C hD_neg hD_fund _ _ _⟩
  have hadj_z1_comm : ∀ α, φ₁'.1 α * adjN C e₁.1 e₁'.1 z₁ = adjN C e₁.1 e₁'.1 z₁ * φ₁.1 α := fun α ↦ by
    have h2 : (q₀ : ℚ) • (φ₁'.1 α * adjN C e₁.1 e₁'.1 z₁) = (q₀ : ℚ) • (adjN C e₁.1 e₁'.1 z₁ * φ₁.1 α) := by
      calc (q₀ : ℚ) • (φ₁'.1 α * adjN C e₁.1 e₁'.1 z₁)
          = (adjN C e₁.1 e₁'.1 z₁ * z₁) * (φ₁'.1 α * adjN C e₁.1 e₁'.1 z₁) := by
              rw [adjN_mul_self_of_qnrd C hz₁_nrd, Algebra.smul_mul_assoc, one_mul]
        _ = adjN C e₁.1 e₁'.1 z₁ * (z₁ * φ₁'.1 α) * adjN C e₁.1 e₁'.1 z₁ := by simp only [mul_assoc]
        _ = adjN C e₁.1 e₁'.1 z₁ * (φ₁.1 α * z₁) * adjN C e₁.1 e₁'.1 z₁ := by rw [← hz₁_comm α]
        _ = adjN C e₁.1 e₁'.1 z₁ * φ₁.1 α * (z₁ * adjN C e₁.1 e₁'.1 z₁) := by simp only [mul_assoc]
        _ = (q₀ : ℚ) • (adjN C e₁.1 e₁'.1 z₁ * φ₁.1 α) := by
              rw [self_mul_adjN_of_qnrd C hz₁_nrd, Algebra.mul_smul_comm, mul_one]
    have h3 := congrArg ((q₀ : ℚ)⁻¹ • ·) h2; simpa [smul_smul, hq₀_ne] using h3
  -- Membership `c₁' ∈ bimodN e₁'.1 e₂'.1` and `d₂' ∈ bimodN e₁'.1 e₂'.1` via `hz₂_div`!
  have hc₁'_bim : c₁' ∈ bimodN C e₁'.1 e₂'.1 := by
    have hmul : ∀ w ∈ C.I e₁'.1, w * (adjN C e₁.1 e₁'.1 z₁ * c₁) ∈ embIdealMulOK C e₂.1 φ₂.1 𝔭₀.1 := by
      intro w hw
      rw [← mul_assoc]
      refine AddSubgroup.closure_induction
        (p := fun y _ ↦ y * c₁ ∈ embIdealMulOK C e₂.1 φ₂.1 𝔭₀.1) ?_ ?_ ?_ ?_ (hz₁_adj_in w hw)
      · rintro _ ⟨u, hu, π, hπ, rfl⟩
        rw [mul_assoc, comm_all_of_comm_delta hc₁.2.1 _, ← mul_assoc]
        exact AddSubgroup.subset_closure ⟨u * c₁, (mem_bimodN_iff C e₁.1 e₂.1 c₁).mp hc₁.1 u hu, π, hπ, rfl⟩
      · rw [zero_mul]; exact (embIdealMulOK C _ _ _).zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact (embIdealMulOK C _ _ _).add_mem ha hb
      · intro a _ ha; rw [neg_mul]; exact (embIdealMulOK C _ _ _).neg_mem ha
    obtain ⟨u, hu_bim, hu_eq⟩ := hz₂_div e₁'.1 (adjN C e₁.1 e₁'.1 z₁ * c₁) hmul
    have heq : c₁' = u := by
      dsimp only [c₁']
      rw [hu_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hq₀_ne, one_smul]
    rwa [heq]
  have hd₂'_bim : d₂' ∈ bimodN C e₁'.1 e₂'.1 := by
    have hmul : ∀ w ∈ C.I e₁'.1, w * (adjN C e₁.1 e₁'.1 z₁ * d₂) ∈ embIdealMulOK C e₂.1 φ₂.1 𝔭₀.1 := by
      intro w hw
      rw [← mul_assoc]
      refine AddSubgroup.closure_induction
        (p := fun y _ ↦ y * d₂ ∈ embIdealMulOK C e₂.1 φ₂.1 𝔭₀.1) ?_ ?_ ?_ ?_ (hz₁_adj_in w hw)
      · rintro _ ⟨u, hu, π, hπ, rfl⟩
        rw [mul_assoc, anticomm_all_of_anticomm_delta hc₂.2.1 _, ← mul_assoc]
        have hπ' : conjOK π ∈ 𝔭₀.1 := by rw [← hconj_𝔭₀, mem_conjIdeal_iff, conjOK_invol]; exact hπ
        exact AddSubgroup.subset_closure ⟨u * d₂, (mem_bimodN_iff C e₁.1 e₂.1 d₂).mp hd₂_bim u hu, conjOK π, hπ', rfl⟩
      · rw [zero_mul]; exact (embIdealMulOK C _ _ _).zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact (embIdealMulOK C _ _ _).add_mem ha hb
      · intro a _ ha; rw [neg_mul]; exact (embIdealMulOK C _ _ _).neg_mem ha
    obtain ⟨u, hu_bim, hu_eq⟩ := hz₂_div e₁'.1 (adjN C e₁.1 e₁'.1 z₁ * d₂) hmul
    have heq : d₂' = u := by
      dsimp only [d₂']
      rw [hu_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hq₀_ne, one_smul]
    rwa [heq]
  have hc₁'_comm : φ₁'.1 ⟨0, 1⟩ * c₁' = c₁' * φ₂'.1 ⟨0, 1⟩ := by
    dsimp only [c₁']
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    calc φ₁'.1 ⟨0, 1⟩ * (adjN C e₁.1 e₁'.1 z₁ * c₁ * z₂)
        = (φ₁'.1 ⟨0, 1⟩ * adjN C e₁.1 e₁'.1 z₁) * c₁ * z₂ := by simp only [mul_assoc]
      _ = adjN C e₁.1 e₁'.1 z₁ * (φ₁.1 ⟨0, 1⟩ * c₁) * z₂ := by rw [hadj_z1_comm ⟨0, 1⟩]; simp only [mul_assoc]
      _ = adjN C e₁.1 e₁'.1 z₁ * c₁ * (φ₂.1 ⟨0, 1⟩ * z₂) := by
            have h := hc₁.2.1; change φ₁.1 ⟨0, 1⟩ * c₁ = c₁ * φ₂.1 ⟨0, 1⟩ at h
            rw [h]; simp only [mul_assoc]
      _ = adjN C e₁.1 e₁'.1 z₁ * c₁ * z₂ * φ₂'.1 ⟨0, 1⟩ := by
            have h := hz₂_comm ⟨0, 1⟩; change φ₂.1 ⟨0, 1⟩ * z₂ = z₂ * φ₂'.1 ⟨0, 1⟩ at h
            rw [h]; simp only [mul_assoc]
  have hd₂'_anti : φ₁'.1 ⟨0, 1⟩ * d₂' = -d₂' * φ₂'.1 ⟨0, 1⟩ := by
    dsimp only [d₂']
    rw [Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc, ← smul_neg]; congr 1
    calc φ₁'.1 ⟨0, 1⟩ * (adjN C e₁.1 e₁'.1 z₁ * d₂ * z₂)
        = (φ₁'.1 ⟨0, 1⟩ * adjN C e₁.1 e₁'.1 z₁) * d₂ * z₂ := by simp only [mul_assoc]
      _ = adjN C e₁.1 e₁'.1 z₁ * (φ₁.1 ⟨0, 1⟩ * d₂) * z₂ := by rw [hadj_z1_comm ⟨0, 1⟩]; simp only [mul_assoc]
      _ = -(adjN C e₁.1 e₁'.1 z₁ * d₂ * (φ₂.1 ⟨0, 1⟩ * z₂)) := by
            have h := hc₂.2.1; change φ₁.1 ⟨0, 1⟩ * d₂ = -d₂ * φ₂.1 ⟨0, 1⟩ at h
            rw [h]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(adjN C e₁.1 e₁'.1 z₁ * d₂ * z₂ * φ₂'.1 ⟨0, 1⟩) := by
            have h := hz₂_comm ⟨0, 1⟩; change φ₂.1 ⟨0, 1⟩ * z₂ = z₂ * φ₂'.1 ⟨0, 1⟩ at h
            rw [h]; simp only [mul_assoc]
  have hsc_trans : (nrdScaleN C e₁.1 e₁'.1)⁻¹ * nrdScaleN C e₁.1 e₂.1 * nrdScaleN C e₂.1 e₂'.1 =
      nrdScaleN C e₁'.1 e₂'.1 := by
    rw [nrdScaleN_inv, nrdScaleN_mul, nrdScaleN_mul]
  have hc₁'_nrd : qnrd c₁' = nrdScaleN C e₁'.1 e₂'.1 * (n₁ : ℚ) := by
    dsimp only [c₁']
    rw [qnrd_smul, qnrd_mul, qnrd_mul, qnrd_adjN, hz₁_nrd, hc₁.2.2, hz₂_nrd]
    rw [← hsc_trans]
    have hns1 := nrdScaleN_ne_zero C e₁.1 e₁'.1
    field_simp [hq₀_ne, hns1]; ring
  have hd₂'_nrd : qnrd d₂' = nrdScaleN C e₁'.1 e₂'.1 * ((p * n₂ : ℕ) : ℚ) := by
    dsimp only [d₂']
    rw [qnrd_smul, qnrd_mul, qnrd_mul, qnrd_adjN, hz₁_nrd, hd₂_nrd, hz₂_nrd]
    rw [← hsc_trans]
    have hns1 := nrdScaleN_ne_zero C e₁.1 e₁'.1
    field_simp [hq₀_ne, hns1]; ring
  have hc₂'_bim : c₂' ∈ bimodN C e₁'.1 (alPerm C e₂'.1) :=
    antiIntertwine_mul_qinv_alElem_mem_bimodN C hD_neg hD_fund hjac he₁' he₂' hd₂'_bim hd₂'_anti
  have hc₂'_mul : c₂' * alElem C e₂'.1 = d₂' := by
    dsimp only [c₂']; rw [mul_assoc, qinv_mul (qnrd_alElem_ne_zero C e₂'.1), mul_one]
  have hc₂'_nrd : qnrd c₂' = nrdScaleN C e₁'.1 (alPerm C e₂'.1) * (n₂ : ℚ) := by
    dsimp only [c₂']
    rw [qnrd_mul, qnrd_qinv, hd₂'_nrd, qnrd_alElem_eq C e₂'.1]
    have hns : nrdScaleN C e₁'.1 e₂'.1 * (nrdScaleN C (alPerm C e₂'.1) e₂'.1)⁻¹ = nrdScaleN C e₁'.1 (alPerm C e₂'.1) := by
      rw [nrdScaleN_inv, nrdScaleN_mul]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    push_cast; rw [mul_inv]
    calc nrdScaleN C e₁'.1 e₂'.1 * ((p : ℚ) * (n₂ : ℚ)) * ((p : ℚ)⁻¹ * (nrdScaleN C (alPerm C e₂'.1) e₂'.1)⁻¹)
        = (nrdScaleN C e₁'.1 e₂'.1 * (nrdScaleN C (alPerm C e₂'.1) e₂'.1)⁻¹) * ((p : ℚ) * (p : ℚ)⁻¹) * (n₂ : ℚ) := by ring
      _ = nrdScaleN C e₁'.1 (alPerm C e₂'.1) * (n₂ : ℚ) := by rw [hns, mul_inv_cancel₀ hp0, mul_one]
  have hrec1 : (q₀ : ℚ)⁻¹ • (z₁ * c₁' * adjN C e₂.1 e₂'.1 z₂) = c₁ := by
    dsimp only [c₁']
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    calc ((q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹) • (z₁ * (adjN C e₁.1 e₁'.1 z₁ * c₁ * z₂) * adjN C e₂.1 e₂'.1 z₂)
        = ((q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹) • ((z₁ * adjN C e₁.1 e₁'.1 z₁) * c₁ * (z₂ * adjN C e₂.1 e₂'.1 z₂)) := by
            simp only [mul_assoc]
      _ = c₁ := by
            rw [self_mul_adjN_of_qnrd C hz₁_nrd, self_mul_adjN_of_qnrd C hz₂_nrd,
              Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
              smul_smul, smul_smul]
            have h1 : (q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹ * (q₀ : ℚ) * (q₀ : ℚ) = 1 := by field_simp [hq₀_ne]
            rw [h1, one_smul]
  have hrec2 : ((q₀ : ℚ)⁻¹ • (z₁ * d₂' * adjN C e₂.1 e₂'.1 z₂)) * qinv (alElem C e₂.1) = c₂ := by
    have hd2_rec : (q₀ : ℚ)⁻¹ • (z₁ * d₂' * adjN C e₂.1 e₂'.1 z₂) = d₂ := by
      dsimp only [d₂']
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      calc ((q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹) • (z₁ * (adjN C e₁.1 e₁'.1 z₁ * d₂ * z₂) * adjN C e₂.1 e₂'.1 z₂)
          = ((q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹) • ((z₁ * adjN C e₁.1 e₁'.1 z₁) * d₂ * (z₂ * adjN C e₂.1 e₂'.1 z₂)) := by
              simp only [mul_assoc]
        _ = d₂ := by
              rw [self_mul_adjN_of_qnrd C hz₁_nrd, self_mul_adjN_of_qnrd C hz₂_nrd,
                Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
                smul_smul, smul_smul]
              have h1 : (q₀ : ℚ)⁻¹ * (q₀ : ℚ)⁻¹ * (q₀ : ℚ) * (q₀ : ℚ) = 1 := by field_simp [hq₀_ne]
              rw [h1, one_smul]
    rw [hd2_rec, show d₂ = c₂ * alElem C e₂.1 from rfl, mul_assoc,
      mul_qinv (qnrd_alElem_ne_zero C e₂.1), mul_one]
  refine ⟨⟨hc₁'_bim, hc₁'_comm, hc₁'_nrd⟩, ⟨hc₂'_bim, by rwa [hc₂'_mul], hc₂'_nrd⟩,
    hc₂'_mul, hrec1, hrec2, ?_⟩
  intro Q hcop
  rw [hc₂'_mul]
  have hcopZ : IsCoprime (q₀ : ℤ) (Q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop.symm)
  have hsum_eq : (q₀ : ℤ) • (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')) =
      adjN C e₁.1 e₁'.1 z₁ * (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) * z₂ := by
    have h1 : (q₀ : ℚ) • (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')) =
        adjN C e₁.1 e₁'.1 z₁ * (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) * z₂ := by
      dsimp only [c₁', d₂']
      rw [← smul_add, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hq₀_ne, one_smul,
        ← add_mul, ← mul_add, ← mul_assoc, ← mul_assoc, hadj_z1_comm ⟨0, 1⟩]
      simp only [d₂, mul_assoc]
    simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
  have hsum_back : (q₀ : ℤ) • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) =
      z₁ * (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')) * adjN C e₂.1 e₂'.1 z₂ := by
    have h1 : (q₀ : ℚ) • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) =
        z₁ * (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')) * adjN C e₂.1 e₂'.1 z₂ := by
      have h2 := congrArg (fun x ↦ (q₀ : ℚ)⁻¹ • (z₁ * x * adjN C e₂.1 e₂'.1 z₂)) hsum_eq
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq₀_ne, one_smul] at h2
      rw [h2]
      calc (q₀ : ℚ) • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂))
          = (q₀ : ℚ)⁻¹ • ((q₀ : ℚ) • ((q₀ : ℚ) • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)))) := by
              rw [smul_smul, smul_smul]; congr 1; field_simp [hq₀_ne]
        _ = (q₀ : ℚ)⁻¹ • ((z₁ * adjN C e₁.1 e₁'.1 z₁) * (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) *
              (z₂ * adjN C e₂.1 e₂'.1 z₂)) := by
              rw [self_mul_adjN_of_qnrd C hz₁_nrd, self_mul_adjN_of_qnrd C hz₂_nrd,
                Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
        _ = _ := by simp only [mul_assoc]
    simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
  have hW_bim : φ₁.1 ⟨0, 1⟩ * (c₁ + d₂) ∈ bimodN C e₁.1 e₂.1 :=
    bimodN_mul_left C (delta_mem_and_props C hD_neg hd φ₁).1 ((bimodN C e₁.1 e₂.1).add_mem hc₁.1 hd₂_bim)
  have hW'_bim : φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂') ∈ bimodN C e₁'.1 e₂'.1 :=
    bimodN_mul_left C (delta_mem_and_props C hD_neg hd φ₁').1 ((bimodN C e₁'.1 e₂'.1).add_mem hc₁'_bim hd₂'_bim)
  constructor
  · rintro ⟨z', hz'_bim, hz'_eq⟩
    obtain ⟨u, v, huv⟩ := hcopZ
    have hmul : (q₀ : ℤ) • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)) = (Q : ℤ) • (z₁ * z' * adjN C e₂.1 e₂'.1 z₂) := by
      rw [hsum_back, hz'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    refine ⟨u • (z₁ * z' * adjN C e₂.1 e₂'.1 z₂) + v • (φ₁.1 ⟨0, 1⟩ * (c₁ + d₂)),
      (bimodN C e₁.1 e₂.1).add_mem
        ((bimodN C e₁.1 e₂.1).zsmul_mem (bimodN_mul C (bimodN_mul C hz₁_bim hz'_bim) (adjN_mem_bimodN C hz₂_bim)) u)
        ((bimodN C e₁.1 e₂.1).zsmul_mem hW_bim v), ?_⟩
    calc φ₁.1 ⟨0, 1⟩ * (c₁ + d₂) = (1 : ℤ) • _ := (one_zsmul _).symm
      _ = (u * (q₀ : ℤ) + v * (Q : ℤ)) • _ := by rw [huv]
      _ = u • ((q₀ : ℤ) • _) + v • ((Q : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = (Q : ℤ) • _ := by rw [hmul, smul_comm u (Q : ℤ), smul_comm v (Q : ℤ), ← smul_add]
  · rintro ⟨z, hz_bim, hz_eq⟩
    obtain ⟨u, v, huv⟩ := hcopZ
    have hmul : (q₀ : ℤ) • (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')) = (Q : ℤ) • (adjN C e₁.1 e₁'.1 z₁ * z * z₂) := by
      rw [hsum_eq, hz_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    refine ⟨u • (adjN C e₁.1 e₁'.1 z₁ * z * z₂) + v • (φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂')),
      (bimodN C e₁'.1 e₂'.1).add_mem
        ((bimodN C e₁'.1 e₂'.1).zsmul_mem (bimodN_mul C (bimodN_mul C (adjN_mem_bimodN C hz₁_bim) hz_bim) hz₂_bim) u)
        ((bimodN C e₁'.1 e₂'.1).zsmul_mem hW'_bim v), ?_⟩
    calc φ₁'.1 ⟨0, 1⟩ * (c₁' + d₂') = (1 : ℤ) • _ := (one_zsmul _).symm
      _ = (u * (q₀ : ℤ) + v * (Q : ℤ)) • _ := by rw [huv]
      _ = u • ((q₀ : ℤ) • _) + v • ((Q : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = (Q : ℤ) • _ := by rw [hmul, smul_comm u (Q : ℤ), smul_comm v (Q : ℤ), ← smul_add]

set_option maxHeartbeats 1600000 in
/-- **Sign-flip at a ramified prime `P₀` when `¬ q₀ ∣ n₁`** (all prime discriminants: odd `q₀ ≠ p`,
`P₀ = -4`, and `P₀ = ±8`). -/
theorem interior_gluing_not_dvd_flip (hjac : jacobiSym D p = -1)
    {q₀ : ℕ} (hq₀ : q₀.Prime) (hq₀p : q₀ ≠ p) {P₀ : ℤ}
    (hP₀_cases : (q₀ ≠ 2 ∧ P₀.natAbs = q₀ ∧ q₀ ∣ D.natAbs) ∨
                 (q₀ = 2 ∧ P₀ = -4 ∧ (4 : ℤ) ∣ D ∧ ¬ (8 : ℤ) ∣ D) ∨
                 (q₀ = 2 ∧ (P₀ = 8 ∨ P₀ = -8) ∧ (8 : ℤ) ∣ D))
    (𝔭₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (h𝔭₀_prime : 𝔭₀.1.IsPrime)
    (h𝔭₀_sq : 𝔭₀.1 * 𝔭₀.1 = Ideal.span {((q₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {z₁ z₂ : ℍ[ℚ, q₁, 0, q₃]}
    (hz₁_bim : z₁ ∈ bimodN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1)
    (hz₂_bim : z₂ ∈ bimodN C e₂.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1)
    (hz₁_nrd : qnrd z₁ = nrdScaleN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1 * (q₀ : ℚ))
    (hz₂_nrd : qnrd z₂ = nrdScaleN C e₂.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1 * (q₀ : ℚ))
    (hz₁_comm : ∀ α, (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 α * z₁ =
      z₁ * (embRep C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁)).1 α)
    (hz₂_comm : ∀ α, (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 α * z₂ =
      z₂ * (embRep C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂)).1 α)
    (hz₂_t : ∀ πK ∈ 𝔭₀.1, ∃ t ∈ bimodN C (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1 e₂.1,
      (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 (algebraMap (𝓞 _) _ πK) = z₂ * t)
    (hz₁_adj_in : ∀ w ∈ C.I (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1,
      w * adjN C e₁.1 (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁).1 z₁ ∈
        embIdealMulOK C e₁.1 (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 𝔭₀.1)
    (hz₂_div : ∀ (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
      (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C e₂.1 (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 𝔭₀.1) →
      ∃ c' ∈ bimodN C i₀ (clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂).1, c * z₂ = (q₀ : ℤ) • c')
    {c₁ c₂ : ℍ[ℚ, q₁, 0, q₃]} {m n₁ n₂ : ℕ}
    (hc₁ : c₁ ∈ IntertwineSet C hD_fund e₁ e₂ n₁)
    (hc₂ : c₂ ∈ AntiIntertwineSet C hD_fund e₁ e₂ n₂)
    (hsum : n₁ + p * n₂ = m * D.natAbs)
    (hq₀_ndvd : ¬ q₀ ∣ n₁) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    let e₁' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₁
    let e₂' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔭₀) e₂
    let c₁' := (q₀ : ℚ)⁻¹ • (adjN C e₁.1 e₁'.1 z₁ * c₁ * z₂)
    let d₂' := (q₀ : ℚ)⁻¹ • (adjN C e₁.1 e₁'.1 z₁ * (c₂ * alElem C e₂.1) * z₂)
    let c₂' := d₂' * qinv (alElem C e₂'.1)
    (∃ z ∈ bimodN C e₁'.1 e₂'.1, (embRep C hd e₁').1 ⟨0, 1⟩ * (c₁' + c₂' * alElem C e₂'.1) = (P₀.natAbs : ℤ) • z) ↔
    ¬ (∃ z ∈ bimodN C e₁.1 e₂.1, (embRep C hd e₁).1 ⟨0, 1⟩ * (c₁ + c₂ * alElem C e₂.1) = (P₀.natAbs : ℤ) • z) := by
  intro hd e₁' e₂' c₁' d₂' c₂'
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  let φ₁' := embRep C hd e₁'
  let φ₂' := embRep C hd e₂'
  set δ₁ := φ₁.1 ⟨0, 1⟩; set δ₂ := φ₂.1 ⟨0, 1⟩
  set δ₁' := φ₁'.1 ⟨0, 1⟩; set δ₂' := φ₂'.1 ⟨0, 1⟩
  let d₂ : ℍ[ℚ, q₁, 0, q₃] := c₂ * alElem C e₂.1
  have hq₀_ne : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne_zero
  obtain ⟨hc₁', hc₂', hc₂'_mul, _, _, _⟩ :=
    ramifiedTransport_props C hD_neg hD_fund hjac hq₀ 𝔭₀ h𝔭₀_prime h𝔭₀_sq he₁ he₂
      hz₁_bim hz₂_bim hz₁_nrd hz₂_nrd hz₁_comm hz₂_comm hz₁_adj_in hz₂_div hc₁ hc₂
  rw [hc₂'_mul]
  have hd₂_bim : d₂ ∈ bimodN C e₁.1 e₂.1 := bimodN_mul C hc₂.1 (alElem_mem_bimodN C e₂.1)
  have hd₂'_bim : d₂' ∈ bimodN C e₁'.1 e₂'.1 := by
    have h := bimodN_mul C hc₂'.1 (alElem_mem_bimodN C e₂'.1)
    rwa [hc₂'_mul] at h
  have hd₂_nrd : qnrd d₂ = nrdScaleN C e₁.1 e₂.1 * ((p * n₂ : ℕ) : ℚ) := by
    rw [qnrd_mul, hc₂.2.2, qnrd_alElem_eq C e₂.1]
    have hns := nrdScaleN_mul C e₁.1 (alPerm C e₂.1) e₂.1
    push_cast; linear_combination ((p : ℚ) * (n₂ : ℚ)) * hns
  have hδ₁_p := delta_mem_and_props C hD_neg hd φ₁
  have hδ₂_p := delta_mem_and_props C hD_neg hd φ₂
  have hδ₁'_p := delta_mem_and_props C hD_neg hd φ₁'
  have hδ₂'_p := delta_mem_and_props C hD_neg hd φ₂'
  have hD_abs_q : -(D : ℚ) = (D.natAbs : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2.symm
  set r : ℍ[ℚ, q₁, 0, q₃] := adjN C e₁.1 e₂.1 c₁ * d₂
  set r' : ℍ[ℚ, q₁, 0, q₃] := adjN C e₁'.1 e₂'.1 c₁' * d₂'
  have hr_O : r ∈ C.O e₂.1 := by
    change r ∈ (C.O e₂.1).toAddSubgroup; rw [← bimodN_self C e₂.1]
    exact bimodN_mul C (adjN_mem_bimodN C hc₁.1) hd₂_bim
  have hr'_O : r' ∈ C.O e₂'.1 := by
    change r' ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
    exact bimodN_mul C (adjN_mem_bimodN C hc₁'.1) hd₂'_bim
  have hr_nrd : qnrd r = ((p * n₁ * n₂ : ℕ) : ℚ) := by
    rw [qnrd_mul, qnrd_adjN, hc₁.2.2, hd₂_nrd]
    have hne := nrdScaleN_ne_zero C e₁.1 e₂.1; push_cast; field_simp [hne]
  have hδ₂r_anti : δ₂ * r = -r * δ₂ := by
    have hadj : adjN C e₁.1 e₂.1 c₁ * δ₁ = δ₂ * adjN C e₁.1 e₂.1 c₁ := by
      have h1 := congrArg star hc₁.2.1
      change star (δ₁ * c₁) = star (c₁ * δ₂) at h1
      have hs1 : star δ₁ = -δ₁ := hδ₁_p.2.2.2.1
      have hs2 : star δ₂ = -δ₂ := hδ₂_p.2.2.2.1
      simp only [star_mul, hs1, hs2, mul_neg, neg_mul] at h1
      simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
    calc δ₂ * r = (δ₂ * adjN C e₁.1 e₂.1 c₁) * d₂ := (mul_assoc _ _ _).symm
      _ = adjN C e₁.1 e₂.1 c₁ * (δ₁ * d₂) := by rw [← hadj, mul_assoc]
      _ = -r * δ₂ := by
            have h := hc₂.2.1; change δ₁ * d₂ = -d₂ * δ₂ at h
            rw [h]; simp only [r, mul_neg, neg_mul, mul_assoc]
  have hr_re : r.re = 0 := re_zero_of_anticomm_delta hδ₂_p.2.1 hδ₂_p.2.2.2.2.2 hδ₂r_anti
  have hr'_eq : r' = (q₀ : ℚ)⁻¹ • (adjN C e₂.1 e₂'.1 z₂ * r * z₂) := by
    have hadj_c1' : adjN C e₁'.1 e₂'.1 c₁' =
        (q₀ : ℚ)⁻¹ • (adjN C e₂.1 e₂'.1 z₂ * adjN C e₁.1 e₂.1 c₁ * z₁) := by
      dsimp only [c₁']
      simp only [adjN, star_smul_quat, star_mul, star_star, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      have hsc : nrdScaleN C e₁'.1 e₂'.1 =
          (nrdScaleN C e₁.1 e₁'.1)⁻¹ * nrdScaleN C e₁.1 e₂.1 * nrdScaleN C e₂.1 e₂'.1 := by
        rw [nrdScaleN_inv, nrdScaleN_mul, nrdScaleN_mul]
      rw [hsc]
      have h1 := nrdScaleN_ne_zero C e₁.1 e₁'.1
      have h2 := nrdScaleN_ne_zero C e₁.1 e₂.1
      have h3 := nrdScaleN_ne_zero C e₂.1 e₂'.1
      field_simp [h1, h2, h3, hq₀_ne]
    show adjN C e₁'.1 e₂'.1 c₁' * d₂' = _
    rw [hadj_c1']
    dsimp only [d₂']
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hmid : adjN C e₂.1 e₂'.1 z₂ * adjN C e₁.1 e₂.1 c₁ * z₁ * (adjN C e₁.1 e₁'.1 z₁ * d₂ * z₂) =
        (q₀ : ℚ) • (adjN C e₂.1 e₂'.1 z₂ * r * z₂) := by
      calc adjN C e₂.1 e₂'.1 z₂ * adjN C e₁.1 e₂.1 c₁ * z₁ * (adjN C e₁.1 e₁'.1 z₁ * d₂ * z₂)
          = adjN C e₂.1 e₂'.1 z₂ * adjN C e₁.1 e₂.1 c₁ * (z₁ * adjN C e₁.1 e₁'.1 z₁) * d₂ * z₂ := by
              simp only [mul_assoc]
        _ = (q₀ : ℚ) • (adjN C e₂.1 e₂'.1 z₂ * r * z₂) := by
              rw [self_mul_adjN_of_qnrd C hz₁_nrd, Algebra.mul_smul_comm, mul_one,
                Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
              simp only [r, mul_assoc]
    rw [hmid, smul_smul]; congr 1; field_simp [hq₀_ne]
  have hcop_n1_z : IsCoprime (n₁ : ℤ) (P₀.natAbs : ℤ) := by
    have hcop_n : Nat.Coprime n₁ P₀.natAbs := by
      have hcopq : Nat.Coprime n₁ q₀ := (hq₀.coprime_iff_not_dvd.mpr hq₀_ndvd).symm
      rcases hP₀_cases with ⟨_, hP_abs, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, hP8, _⟩
      · rwa [hP_abs]
      · exact Nat.Coprime.pow_right 2 hcopq
      · rcases hP8 with rfl | rfl <;> exact Nat.Coprime.pow_right 3 hcopq
    exact Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast, Int.natAbs_natCast])
  -- Reduce gluing in `bimodN` to gluing in `C.O` via `adjN c₁` (for both `(e₁, e₂)` and `(e₁', e₂')`).
  have hred_gen : ∀ (x₁ x₂ : EmbClass C hd) (u₁ v₂ : ℍ[ℚ, q₁, 0, q₃]),
      u₁ ∈ IntertwineSet C hD_fund x₁ x₂ n₁ →
      v₂ ∈ bimodN C x₁.1 x₂.1 →
      ((∃ z ∈ bimodN C x₁.1 x₂.1, (embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂) = (P₀.natAbs : ℤ) • z) ↔
       (∃ u ∈ C.O x₂.1, (n₁ : ℤ) • (embRep C hd x₂).1 ⟨0, 1⟩ +
         (embRep C hd x₂).1 ⟨0, 1⟩ * (adjN C x₁.1 x₂.1 u₁ * v₂) = (P₀.natAbs : ℤ) • u)) := by
    intro x₁ x₂ u₁ v₂ hu₁ hv₂
    have hx₁p := delta_mem_and_props C hD_neg hd (embRep C hd x₁)
    have hx₂p := delta_mem_and_props C hD_neg hd (embRep C hd x₂)
    have hadj : adjN C x₁.1 x₂.1 u₁ * ((embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂)) =
        (n₁ : ℤ) • (embRep C hd x₂).1 ⟨0, 1⟩ + (embRep C hd x₂).1 ⟨0, 1⟩ * (adjN C x₁.1 x₂.1 u₁ * v₂) := by
      have hadj_δ : adjN C x₁.1 x₂.1 u₁ * (embRep C hd x₁).1 ⟨0, 1⟩ =
          (embRep C hd x₂).1 ⟨0, 1⟩ * adjN C x₁.1 x₂.1 u₁ := by
        have h1 := congrArg star hu₁.2.1
        simp only [star_mul, hx₁p.2.2.2.1, hx₂p.2.2.2.1, mul_neg, neg_mul] at h1
        simp only [adjN, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_inj.mp h1]
      have hu1a : adjN C x₁.1 x₂.1 u₁ * u₁ = (n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
        simpa [← Int.cast_smul_eq_zsmul ℚ] using adjN_mul_self_of_qnrd C hu₁.2.2
      calc adjN C x₁.1 x₂.1 u₁ * ((embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂))
          = (embRep C hd x₂).1 ⟨0, 1⟩ * (adjN C x₁.1 x₂.1 u₁ * u₁ + adjN C x₁.1 x₂.1 u₁ * v₂) := by
              rw [← mul_assoc, hadj_δ, mul_assoc, mul_add]
        _ = (n₁ : ℤ) • (embRep C hd x₂).1 ⟨0, 1⟩ + (embRep C hd x₂).1 ⟨0, 1⟩ * (adjN C x₁.1 x₂.1 u₁ * v₂) := by
              rw [hu1a, mul_add, Algebra.mul_smul_comm, mul_one]
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      refine ⟨adjN C x₁.1 x₂.1 u₁ * z, ?_, by rw [← hadj, hz_eq, Algebra.mul_smul_comm]⟩
      change _ ∈ (C.O x₂.1).toAddSubgroup; rw [← bimodN_self C x₂.1]
      exact bimodN_mul C (adjN_mem_bimodN C hu₁.1) hz
    · rintro ⟨u, hu, hu_eq⟩
      have hu1s : u₁ * adjN C x₁.1 x₂.1 u₁ = (n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
        simpa [← Int.cast_smul_eq_zsmul ℚ] using self_mul_adjN_of_qnrd C hu₁.2.2
      have hprod : (n₁ : ℤ) • ((embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂)) = (P₀.natAbs : ℤ) • (u₁ * u) := by
        have h1 := congrArg (u₁ * ·) (hadj.trans hu_eq)
        rw [← mul_assoc, hu1s, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm] at h1
        exact h1
      obtain ⟨a_b, b_b, hab⟩ := hcop_n1_z
      have hW_bim : (embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂) ∈ bimodN C x₁.1 x₂.1 :=
        bimodN_mul_left C hx₁p.1 ((bimodN C x₁.1 x₂.1).add_mem hu₁.1 hv₂)
      refine ⟨a_b • (u₁ * u) + b_b • ((embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂)),
        (bimodN C x₁.1 x₂.1).add_mem
          ((bimodN C x₁.1 x₂.1).zsmul_mem (bimodN_mul_right C hu₁.1 hu) a_b)
          ((bimodN C x₁.1 x₂.1).zsmul_mem hW_bim b_b), ?_⟩
      calc (embRep C hd x₁).1 ⟨0, 1⟩ * (u₁ + v₂) = (1 : ℤ) • _ := (one_zsmul _).symm
        _ = (a_b * (n₁ : ℤ) + b_b * (P₀.natAbs : ℤ)) • _ := by rw [hab]
        _ = a_b • ((n₁ : ℤ) • _) + b_b • ((P₀.natAbs : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (P₀.natAbs : ℤ) • _ := by rw [hprod, smul_add, smul_comm a_b, smul_comm b_b]
  rw [hred_gen e₁' e₂' c₁' d₂' hc₁' hd₂'_bim, hred_gen e₁ e₂ c₁ d₂ hc₁ hd₂_bim]
  change (∃ u ∈ C.O e₂'.1, (n₁ : ℤ) • δ₂' + δ₂' * r' = (P₀.natAbs : ℤ) • u) ↔
    ¬ (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • δ₂ + δ₂ * r = (P₀.natAbs : ℤ) • u)
  rcases hP₀_cases with ⟨hq₀_odd, hP_abs, hq₀_dvd_D⟩ | ⟨hq₀_two, hP4, h4D, hn8D⟩ | ⟨hq₀_two, hP8, h8D⟩
  · -- Case 1: Odd prime `q₀ ≠ 2`, `P₀.natAbs = q₀`.
    rw [hP_abs]
    have hq₀2D : ¬ q₀ ^ 2 ∣ D.natAbs := by
      intro hsq
      have hq2 : q₀ * q₀ ∣ D.natAbs := by simpa [sq] using hsq
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
      · exact hq₀.ne_one (Nat.isUnit_iff.mp (Int.squarefree_natAbs.mpr hsf q₀ hq2))
      · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
        have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
        have hcop4 : Nat.Coprime (q₀ * q₀) 4 :=
          (Nat.Coprime.mul_left ((Nat.coprime_primes hq₀ Nat.prime_two).mpr hq₀_odd)
            ((Nat.coprime_primes hq₀ Nat.prime_two).mpr hq₀_odd)).pow_right 2
        rw [show (D / 4).natAbs = D.natAbs / 4 by omega] at hsfN
        obtain ⟨k, hk⟩ := h4D
        have hq2_4 : q₀ * q₀ ∣ D.natAbs / 4 := by
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
          exact hcop4.dvd_of_dvd_mul_left (hk ▸ hq2)
        exact hq₀.ne_one (Nat.isUnit_iff.mp (hsfN q₀ hq2_4))
    obtain ⟨δK, hδK_val, hδ_mem⟩ := deltaK_mem_ramified hD_neg hD_fund hq₀_dvd_D 𝔭₀ h𝔭₀_prime h𝔭₀_sq
    obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t δK hδ_mem
    change φ₂.1 δK.1 = z₂ * t at ht_eq
    rw [hδK_val] at ht_eq
    have hδ₂'_eq : δ₂' = t * z₂ := by
      have h1 : z₂ * δ₂' = z₂ * (t * z₂) := by rw [← hz₂_comm ⟨0, 1⟩, ht_eq, mul_assoc]
      have h2 := congrArg (adjN C e₂.1 e₂'.1 z₂ * ·) h1
      rw [← mul_assoc, ← mul_assoc, adjN_mul_self_of_qnrd C hz₂_nrd,
        Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
      have h3 := congrArg ((q₀ : ℚ)⁻¹ • ·) h2; simpa [smul_smul, hq₀_ne] using h3
    have hδ₂'_r' : δ₂' * r' = t * r * z₂ := by
      rw [hδ₂'_eq, hr'_eq, Algebra.mul_smul_comm]
      calc (q₀ : ℚ)⁻¹ • (t * z₂ * (adjN C e₂.1 e₂'.1 z₂ * r * z₂))
          = (q₀ : ℚ)⁻¹ • (t * (z₂ * adjN C e₂.1 e₂'.1 z₂) * r * z₂) := by simp only [mul_assoc]
        _ = t * r * z₂ := by
              rw [self_mul_adjN_of_qnrd C hz₂_nrd, Algebra.mul_smul_comm, mul_one,
                Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul,
                inv_mul_cancel₀ hq₀_ne, one_smul]
    have ht_nrd : qnrd t = nrdScaleN C e₂'.1 e₂.1 * ((D.natAbs / q₀ : ℕ) : ℚ) := by
      have h1 := congrArg qnrd ht_eq
      change qnrd δ₂ = qnrd (z₂ * t) at h1
      rw [hδ₂_p.2.2.1, hD_abs_q, qnrd_mul, hz₂_nrd] at h1
      have hDq : (D.natAbs : ℚ) = (q₀ : ℚ) * ((D.natAbs / q₀ : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq₀_dvd_D).symm
      rw [hDq] at h1
      have h2 : nrdScaleN C e₂.1 e₂'.1 * qnrd t = ((D.natAbs / q₀ : ℕ) : ℚ) := by
        apply mul_left_cancel₀ hq₀_ne; linarith
      have h3 := congrArg (nrdScaleN C e₂'.1 e₂.1 * ·) h2
      rw [← mul_assoc, nrdScaleN_mul_symm, one_mul] at h3; exact h3
    have hcop_t : IsCoprime ((D.natAbs / q₀ : ℕ) : ℤ) (q₀ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        rw [Int.natAbs_natCast, Int.natAbs_natCast]
        refine (hq₀.coprime_iff_not_dvd.mpr fun hd ↦ hq₀2D ?_).symm
        obtain ⟨k, hk⟩ := hq₀_dvd_D
        rw [hk, Nat.mul_div_cancel_left k hq₀.pos] at hd
        obtain ⟨s, rfl⟩ := hd
        exact ⟨s, by rw [hk, sq]; ring⟩)
    have hts : t * adjN C e₂'.1 e₂.1 t = ((D.natAbs / q₀ : ℕ) : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]; exact self_mul_adjN_of_qnrd C ht_nrd
    have htrans : ∀ s : ℤ,
        t * ((n₁ : ℤ) • δ₂ + s • (δ₂ * r)) * adjN C e₂'.1 e₂.1 t =
        ((D.natAbs / q₀ : ℕ) : ℤ) • ((n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r')) := fun s ↦ by
      have h1 : (n₁ : ℤ) • δ₂ + s • (δ₂ * r) = (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) := by
        rw [← ht_eq, hδ₂r_anti, neg_mul, smul_neg, sub_eq_add_neg]
      rw [h1, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have ha : t * (z₂ * t) * adjN C e₂'.1 e₂.1 t = ((D.natAbs / q₀ : ℕ) : ℤ) • δ₂' := by
        calc t * (z₂ * t) * adjN C e₂'.1 e₂.1 t = (t * z₂) * (t * adjN C e₂'.1 e₂.1 t) := by simp only [mul_assoc]
          _ = ((D.natAbs / q₀ : ℕ) : ℤ) • δ₂' := by rw [← hδ₂'_eq, hts, Algebra.mul_smul_comm, mul_one]
      have hb : t * (r * (z₂ * t)) * adjN C e₂'.1 e₂.1 t = ((D.natAbs / q₀ : ℕ) : ℤ) • (δ₂' * r') := by
        calc t * (r * (z₂ * t)) * adjN C e₂'.1 e₂.1 t = (t * r * z₂) * (t * adjN C e₂'.1 e₂.1 t) := by simp only [mul_assoc]
          _ = ((D.natAbs / q₀ : ℕ) : ℤ) • (δ₂' * r') := by rw [← hδ₂'_r', hts, Algebra.mul_smul_comm, mul_one]
      rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
    have hmap_sign : ∀ s : ℤ,
        (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • δ₂ + s • (δ₂ * r) = (q₀ : ℤ) • u) →
        (∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r') = (q₀ : ℤ) • u') := by
      rintro s ⟨u, hu, hu_eq⟩
      set W' := (n₁ : ℤ) • δ₂' + (-s) • (δ₂' * r')
      have hW'_O : W' ∈ C.O e₂'.1 :=
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem hδ₂'_p.1 n₁)
          ((C.O e₂'.1).zsmul_mem ((C.O e₂'.1).mul_mem hδ₂'_p.1 hr'_O) (-s))
      have hmul : ((D.natAbs / q₀ : ℕ) : ℤ) • W' = (q₀ : ℤ) • (t * u * adjN C e₂'.1 e₂.1 t) := by
        rw [← htrans s, hu_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have htu_O : t * u * adjN C e₂'.1 e₂.1 t ∈ C.O e₂'.1 := by
        change _ ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
        exact bimodN_mul C (bimodN_mul_right C ht_bim hu) (adjN_mem_bimodN C ht_bim)
      obtain ⟨a_b, b_b, hab⟩ := hcop_t
      refine ⟨a_b • (t * u * adjN C e₂'.1 e₂.1 t) + b_b • W',
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem htu_O a_b) ((C.O e₂'.1).zsmul_mem hW'_O b_b), ?_⟩
      calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
        _ = (a_b * ((D.natAbs / q₀ : ℕ) : ℤ) + b_b * (q₀ : ℤ)) • W' := by rw [hab]
        _ = a_b • (((D.natAbs / q₀ : ℕ) : ℤ) • W') + b_b • ((q₀ : ℤ) • W') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (q₀ : ℤ) • _ := by rw [hmul, smul_comm a_b (q₀ : ℤ), smul_comm b_b (q₀ : ℤ), ← smul_add]
    have hnot_both : ¬ ((∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • δ₂' + δ₂' * r' = (q₀ : ℤ) • u') ∧
        (∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • δ₂' - δ₂' * r' = (q₀ : ℤ) • u')) := by
      rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      have hsum_u : ((2 * n₁ : ℕ) : ℤ) • δ₂' = (q₀ : ℤ) • (u₁ + u₂) := by
        have hadd := congrArg₂ (· + ·) h1 h2
        rw [← smul_add] at hadd
        rw [← hadd, Nat.cast_mul, Nat.cast_ofNat, mul_zsmul, two_zsmul]; abel
      have hcop2n1 : IsCoprime ((2 * n₁ : ℕ) : ℤ) (q₀ : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast, Int.natAbs_natCast]
          exact Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hq₀).mpr (Ne.symm hq₀_odd))
            (hq₀.coprime_iff_not_dvd.mpr hq₀_ndvd).symm)
      obtain ⟨a_b, b_b, hab⟩ := hcop2n1
      let u0 := a_b • (u₁ + u₂) + b_b • δ₂'
      have hu0_O : u0 ∈ C.O e₂'.1 :=
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem ((C.O e₂'.1).add_mem hu₁ hu₂) a_b)
          ((C.O e₂'.1).zsmul_mem hδ₂'_p.1 b_b)
      have hδ_div : δ₂' = (q₀ : ℤ) • u0 := by
        calc δ₂' = (1 : ℤ) • δ₂' := (one_zsmul δ₂').symm
          _ = (a_b * ((2 * n₁ : ℕ) : ℤ) + b_b * (q₀ : ℤ)) • δ₂' := by rw [hab]
          _ = a_b • (((2 * n₁ : ℕ) : ℤ) • δ₂') + b_b • ((q₀ : ℤ) • δ₂') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (q₀ : ℤ) • u0 := by rw [hsum_u, smul_comm a_b (q₀ : ℤ), smul_comm b_b (q₀ : ℤ), ← smul_add]
      have hqn_u0 := congrArg qnrd hδ_div
      rw [hδ₂'_p.2.2.1, hD_abs_q, qnrd_zsmul_quat] at hqn_u0
      have hnu : ((nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) : ℤ) : ℚ) = qnrd u0 :=
        (classList_intOrder C e₂'.1).nrdZ_cast ⟨u0, hu0_O⟩
      have hz : (D.natAbs : ℤ) = (q₀ : ℤ) ^ 2 * nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) := by
        have h1 : ((D.natAbs : ℤ) : ℚ) = (((q₀ : ℤ) ^ 2 * nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) : ℤ) : ℚ) := by
          rw [Int.cast_natCast, hqn_u0, ← hnu]; push_cast; ring
        exact_mod_cast h1
      exact hq₀2D (Int.natCast_dvd_natCast.mp (by rw [Nat.cast_pow]; exact ⟨nrdZ ⟨u0, hu0_O⟩, hz⟩))
    constructor
    · intro h' h
      have hminus := hmap_sign 1 (by simpa using h)
      exact hnot_both ⟨h', by simpa [sub_eq_add_neg] using hminus⟩
    · intro hnot
      have hdich := odd_prime_gluing_dichotomy C hD_neg hq₀ hq₀_odd hq₀p hq₀_dvd_D hq₀2D
        hδ₂_p.1 hr_O hδ₂_p.2.1 hr_re (by rw [hδ₂_p.2.2.1, hD_abs_q]) hδ₂r_anti hr_nrd hsum hq₀_ndvd
      have hminus : ∃ u ∈ C.O e₂.1, (n₁ : ℤ) • δ₂ - δ₂ * r = (q₀ : ℤ) • u := hdich.resolve_left hnot
      have hplus := hmap_sign (-1) (by simpa [sub_eq_add_neg] using hminus)
      simpa using hplus
  · -- Case 2: `q₀ = 2`, `P₀ = -4`, `4 ∣ D`, `¬ 8 ∣ D` (`d₀ % 4 = 3`).
    subst hq₀_two; subst hP4
    obtain ⟨d₀, hd₀⟩ := h4D
    have hd₀_mod4 : d₀ % 4 = 3 := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
      · omega
      · have hdiv : D / 4 = d₀ := by omega
        rw [hdiv] at h4
        have h2nd : ¬ (2 : ℤ) ∣ d₀ := fun ⟨k, hk⟩ ↦ hn8D ⟨k, by linarith⟩
        rcases h4 with h | h <;> omega
    obtain ⟨ωK, hωK_val, hω_props⟩ := half_delta_props C hD_neg hD_fund hd₀
    have hω₂p := hω_props e₂.1 φ₂
    have hω₂'p := hω_props e₂'.1 φ₂'
    set ω₂ := φ₂.1 ωK.1; set ω₂' := φ₂'.1 ωK.1
    have hn1_odd : Odd n₁ := Nat.odd_iff.mpr (by omega)
    have hn2_odd : Odd n₂ := by
      have h4D_n : 4 ∣ D.natAbs := Int.natCast_dvd.mp ⟨d₀, hd₀⟩
      obtain ⟨kD, hkD⟩ := h4D_n; obtain ⟨a, ha⟩ := hn1_odd
      obtain ⟨kp, hkp⟩ := (hp_prime C).odd_of_ne_two (hp_ne_two C)
      rw [hkD, ha, hkp] at hsum
      have h4m : 2 * a + 1 + (2 * kp + 1) * n₂ = 4 * (m * kD) := by linarith
      have hn2_o : n₂ % 2 = 1 := by
        have hmul : (2 * kp + 1) * n₂ = 2 * (kp * n₂) + n₂ := by ring
        omega
      exact ⟨n₂ / 2, by omega⟩
    have hω₂r_anti : ω₂ * r = -r * ω₂ := by
      have h1 := hδ₂r_anti
      change φ₂.1 ⟨0, 1⟩ * r = -r * φ₂.1 ⟨0, 1⟩ at h1
      rw [hω₂p.2.1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h1
      have h2 : (2 : ℚ) • (ω₂ * r) = (2 : ℚ) • (-r * ω₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
    have h2_mem_𝔭₀ : ((2 : ℕ) : 𝓞 K) ∈ 𝔭₀.1 :=
      (show Ideal.span {((2 : ℕ) : 𝓞 K)} ≤ 𝔭₀.1 by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left)
        (Ideal.subset_span rfl)
    have hred_4 : ∀ (x : EmbClass C hd) (u : ℍ[ℚ, q₁, 0, q₃]), u ∈ C.O x.1 →
        ((∃ v ∈ C.O x.1, (n₁ : ℤ) • (embRep C hd x).1 ⟨0, 1⟩ + (embRep C hd x).1 ⟨0, 1⟩ * u = (4 : ℤ) • v) ↔
          ∃ v ∈ C.O x.1, (1 : ℍ[ℚ, q₁, 0, q₃]) + u = (2 : ℤ) • v) := by
      intro x u hu
      have hωxp := hω_props x.1 (embRep C hd x)
      constructor
      · rintro ⟨v, hv, hv_eq⟩
        have h1 : (embRep C hd x).1 ωK.1 * ((n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u) = (2 : ℤ) • v := by
          have h2 : (2 : ℚ) • ((embRep C hd x).1 ωK.1 * ((n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u)) =
              (2 : ℚ) • ((2 : ℤ) • v) := by
            rw [mul_add, Algebra.mul_smul_comm, mul_one, smul_add, ← Algebra.smul_mul_assoc,
              smul_comm (2 : ℚ) (n₁ : ℤ),
              show (2 : ℚ) • (embRep C hd x).1 ωK.1 = (embRep C hd x).1 ⟨0, 1⟩ by rw [hωxp.2.1]; norm_cast,
              hv_eq]
            simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
        have hmul := congrArg ((embRep C hd x).1 ωK.1 * ·) h1
        rw [← mul_assoc, hωxp.2.2.1, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm] at hmul
        have hcop : IsCoprime d₀ (2 : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            have : ¬ 2 ∣ d₀.natAbs := fun h ↦ by have : (2 : ℤ) ∣ d₀ := Int.natCast_dvd.mpr h; omega
            simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr this).symm)
        obtain ⟨a_b, b_b, hab⟩ := hcop
        have hsum_O : (n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u ∈ C.O x.1 :=
          (C.O x.1).add_mem ((C.O x.1).zsmul_mem (C.O x.1).one_mem n₁) hu
        obtain ⟨k1, hk1⟩ := hn1_odd
        have h1u : (1 : ℍ[ℚ, q₁, 0, q₃]) + u =
            ((n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u) - (2 : ℤ) • ((k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])) := by
          rw [hk1]; push_cast; rw [add_zsmul, one_zsmul, mul_zsmul]; abel
        refine ⟨a_b • ((embRep C hd x).1 ωK.1 * v) + b_b • ((n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u) -
            (k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]),
          (C.O x.1).sub_mem ((C.O x.1).add_mem
            ((C.O x.1).zsmul_mem ((C.O x.1).mul_mem hωxp.1 hv) a_b)
            ((C.O x.1).zsmul_mem hsum_O b_b)) ((C.O x.1).zsmul_mem (C.O x.1).one_mem k1), ?_⟩
        rw [h1u, smul_sub]; congr 1
        calc (n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u = (1 : ℤ) • _ := (one_zsmul _).symm
          _ = (a_b * d₀ + b_b * 2) • _ := by rw [hab]
          _ = a_b • (d₀ • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (2 : ℤ) • _ := by rw [hmul, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
      · rintro ⟨v, hv, hv_eq⟩
        obtain ⟨k1, hk1⟩ := hn1_odd
        refine ⟨(embRep C hd x).1 ωK.1 * (v + (k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])),
          (C.O x.1).mul_mem hωxp.1 ((C.O x.1).add_mem hv ((C.O x.1).zsmul_mem (C.O x.1).one_mem k1)), ?_⟩
        have hnu : (n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u = (2 : ℤ) • (v + (k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])) := by
          rw [smul_add, ← hv_eq, hk1]; push_cast; rw [add_zsmul, one_zsmul, mul_zsmul]; abel
        calc (n₁ : ℤ) • (embRep C hd x).1 ⟨0, 1⟩ + (embRep C hd x).1 ⟨0, 1⟩ * u
            = (embRep C hd x).1 ⟨0, 1⟩ * ((n₁ : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + u) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one]
          _ = ((2 : ℤ) • (embRep C hd x).1 ωK.1) * ((2 : ℤ) • (v + (k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]))) := by
                rw [hωxp.2.1, hnu]
          _ = (4 : ℤ) • ((embRep C hd x).1 ωK.1 * (v + (k1 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]))) := by
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
    change (∃ u ∈ C.O e₂'.1, (n₁ : ℤ) • φ₂'.1 ⟨0, 1⟩ + φ₂'.1 ⟨0, 1⟩ * r' = (4 : ℤ) • u) ↔
      ¬ (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • φ₂.1 ⟨0, 1⟩ + φ₂.1 ⟨0, 1⟩ * r = (4 : ℤ) • u)
    rw [hred_4 e₂' r' hr'_O, hred_4 e₂ r hr_O]
    have h1ω_mem : (1 : 𝓞 K) + ωK ∈ 𝔭₀.1 :=
      one_add_omegaK_mem_ramified hd₀ hd₀_mod4 𝔭₀ h𝔭₀_prime h𝔭₀_sq ωK hωK_val
    obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t (1 + ωK) h1ω_mem
    have h1ω₂_eq : (1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂ = z₂ * t := by
      have h1 : algebraMap (𝓞 K) K (1 + ωK) = 1 + ωK.1 := by rw [map_add, map_one]; rfl
      rw [h1, map_add, map_one] at ht_eq; exact ht_eq
    have h1ω₂'_eq : (1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂' = t * z₂ := by
      have h1 : z₂ * ((1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂') = z₂ * (t * z₂) := by
        rw [mul_add, mul_one, ← hz₂_comm ωK.1,
          show z₂ + ω₂ * z₂ = (1 + ω₂) * z₂ by rw [add_mul, one_mul], h1ω₂_eq, mul_assoc]
      have h2 := congrArg (adjN C e₂.1 e₂'.1 z₂ * ·) h1
      rw [← mul_assoc, ← mul_assoc, adjN_mul_self_of_qnrd C hz₂_nrd,
        Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
    set m_t : ℕ := ((1 - d₀) / 2).natAbs
    have hm_t_eq : (m_t : ℤ) = (1 - d₀) / 2 := Int.natAbs_of_nonneg (by omega)
    have hm_t_odd : Odd m_t := by
      have : ((1 - d₀) / 2) % 2 = 1 := by omega
      exact ⟨(m_t - 1) / 2, by omega⟩
    have ht_nrd : qnrd t = nrdScaleN C e₂'.1 e₂.1 * (m_t : ℚ) := by
      have h1 := congrArg qnrd ht_eq
      have hn1 : qnrd (φ₂.1 (algebraMap (𝓞 K) K (1 + ωK))) = (1 - d₀ : ℚ) := by
        rw [qnrd_optEmb_OK C hD_neg hD_fund φ₂, absNorm_span_singleton_eq_norm_K hD_neg]
        change (1 + ωK.1).re ^ 2 - (D : ℚ) * (1 + ωK.1).im ^ 2 = (1 - d₀ : ℚ)
        rw [hωK_val]; simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, hd₀]; push_cast; ring
      rw [hn1, qnrd_mul, hz₂_nrd] at h1
      have h2m : (1 - d₀ : ℚ) = 2 * (m_t : ℚ) := by
        have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
        exact_mod_cast this
      rw [h2m] at h1; push_cast at h1
      have h2 : nrdScaleN C e₂.1 e₂'.1 * qnrd t = (m_t : ℚ) := by linarith
      have h3 := congrArg (nrdScaleN C e₂'.1 e₂.1 * ·) h2
      rw [← mul_assoc, nrdScaleN_mul_symm, one_mul] at h3; exact h3
    have hts : t * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
      simpa [← Int.cast_smul_eq_zsmul ℚ] using self_mul_adjN_of_qnrd C ht_nrd
    have hta : adjN C e₂'.1 e₂.1 t * t = (m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
      simpa [← Int.cast_smul_eq_zsmul ℚ] using adjN_mul_self_of_qnrd C ht_nrd
    have hkey_4 : t * ((m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) +
        (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) * r) * adjN C e₂'.1 e₂.1 t =
        ((m_t ^ 2 : ℕ) : ℤ) • ((1 : ℍ[ℚ, q₁, 0, q₃]) + r') := by
      have h1 : t * ((1 + ω₂) + (1 - ω₂) * r) * adjN C e₂'.1 e₂.1 t =
          (m_t : ℤ) • ((1 + ω₂') * (1 + r')) := by
        have ha : t * (1 + ω₂) * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • (1 + ω₂') := by
          rw [h1ω₂_eq, ← mul_assoc, ← h1ω₂'_eq, mul_assoc, hts, Algebra.mul_smul_comm, mul_one]
        have hb : t * ((1 - ω₂) * r) * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • ((1 + ω₂') * r') := by
          have hcomm_r : (1 - ω₂) * r = r * (1 + ω₂) := by
            rw [sub_mul, one_mul, mul_add, mul_one, hω₂r_anti, neg_mul, sub_eq_add_neg, neg_neg]
          have h1r' : (1 + ω₂') * r' = t * r * z₂ := by
            rw [h1ω₂'_eq, hr'_eq, Algebra.mul_smul_comm]
            calc (2 : ℚ)⁻¹ • (t * z₂ * (adjN C e₂.1 e₂'.1 z₂ * r * z₂))
                = (2 : ℚ)⁻¹ • (t * (z₂ * adjN C e₂.1 e₂'.1 z₂) * r * z₂) := by simp only [mul_assoc]
              _ = t * r * z₂ := by
                    rw [self_mul_adjN_of_qnrd C hz₂_nrd, Algebra.mul_smul_comm, mul_one,
                      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul]; norm_num
          rw [hcomm_r, h1ω₂_eq]
          calc t * (r * (z₂ * t)) * adjN C e₂'.1 e₂.1 t
              = (t * r * z₂) * (t * adjN C e₂'.1 e₂.1 t) := by simp only [mul_assoc]
            _ = (m_t : ℤ) • ((1 + ω₂') * r') := by rw [← h1r', hts, Algebra.mul_smul_comm, mul_one]
        rw [mul_add, add_mul, ha, hb, ← smul_add, mul_add (1 + ω₂'), mul_one]
      have h1m_t : (1 - ω₂') * t = t * (1 - ω₂) := by
        have h2 : (1 - ω₂') = (2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - (1 + ω₂') := by rw [two_zsmul]; abel
        have h3 : (1 - ω₂) = (2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - (1 + ω₂) := by rw [two_zsmul]; abel
        rw [h2, h3, sub_mul, mul_sub, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
          h1ω₂'_eq, h1ω₂_eq, mul_assoc]
      have hmul2 := congrArg ((1 - ω₂') * ·) h1
      rw [← mul_assoc, ← mul_assoc, h1m_t, Algebra.mul_smul_comm, ← mul_assoc (1 - ω₂')] at hmul2
      have hprod1 : (1 - ω₂') * (1 + ω₂') = (2 * m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
        rw [mul_add, mul_one, sub_mul, one_mul, hω₂'p.2.2.1]
        have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
        rw [← this, sub_zsmul, one_zsmul]; abel
      have hprod2 : (1 - ω₂) * ((1 + ω₂) + (1 - ω₂) * r) =
          (2 : ℤ) • ((m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) +
            (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) * r) := by
        rw [mul_add, ← mul_assoc]
        have ha : (1 - ω₂) * (1 + ω₂) = (2 : ℤ) • ((m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃])) := by
          rw [mul_add, mul_one, sub_mul, one_mul, hω₂p.2.2.1, smul_smul]
          have : (1 - d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
          rw [← this, sub_zsmul, one_zsmul]; abel
        have hb : (1 - ω₂) * (1 - ω₂) = (2 : ℤ) • (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) := by
          rw [mul_sub, mul_one, sub_mul, one_mul, hω₂p.2.2.1, smul_sub, smul_smul]
          have : 2 * ((1 + d₀) / 2 : ℤ) = 1 + d₀ := by omega
          rw [this, add_zsmul, one_zsmul, two_zsmul]; abel
        rw [ha, hb, Algebra.smul_mul_assoc, ← smul_add]
      rw [hprod1, Algebra.smul_mul_assoc, one_mul, smul_smul, mul_assoc t (1 - ω₂), hprod2,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hmul2
      have hq1 : (2 : ℚ) • (t * ((m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) +
            (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) * r) * adjN C e₂'.1 e₂.1 t) =
          (2 : ℚ) • (((m_t ^ 2 : ℕ) : ℤ) • ((1 : ℍ[ℚ, q₁, 0, q₃]) + r')) := by
        have h2q : ∀ y : ℍ[ℚ, q₁, 0, q₃], (2 : ℚ) • y = (2 : ℤ) • y := fun _ ↦ by norm_cast
        rw [h2q, hmul2, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
        congr 1; push_cast; ring
      have hq2 := congrArg ((2 : ℚ)⁻¹ • ·) hq1; simpa [smul_smul] using hq2
    have hcop_mt2 : IsCoprime ((m_t ^ 2 : ℕ) : ℤ) (2 : ℤ) := by
      have hcop_mt : IsCoprime (m_t : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa [Int.natAbs_natCast] using (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
            obtain ⟨a, ha⟩ := hm_t_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
      rw [Nat.cast_pow, sq]; exact hcop_mt.mul_left hcop_mt
    have hiff_4 : (∃ v ∈ C.O e₂'.1, (1 : ℍ[ℚ, q₁, 0, q₃]) + r' = (2 : ℤ) • v) ↔
        (∃ v ∈ C.O e₂.1, (1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂ * r = (2 : ℤ) • v) := by
      have hdiff_even : ∃ y ∈ C.O e₂.1,
          ((m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) * r) -
            ((1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂ * r) = (2 : ℤ) • y := by
        obtain ⟨q_m, hq_m⟩ := hm_t_odd
        have h2k : (2 : ℤ) ∣ (1 + d₀) / 2 := ⟨(1 + d₀) / 4, by omega⟩
        obtain ⟨q_k, hq_k⟩ := h2k
        refine ⟨(q_m : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + q_k • r - ω₂ * r,
          (C.O e₂.1).sub_mem ((C.O e₂.1).add_mem ((C.O e₂.1).zsmul_mem (C.O e₂.1).one_mem q_m)
            ((C.O e₂.1).zsmul_mem hr_O q_k)) ((C.O e₂.1).mul_mem hω₂p.1 hr_O), ?_⟩
        rw [sub_mul, Algebra.smul_mul_assoc, one_mul, hq_m, hq_k]
        push_cast; rw [add_zsmul, one_zsmul, mul_zsmul, mul_zsmul, smul_sub, smul_add, two_zsmul]; abel
      obtain ⟨y, hy_O, hy_eq⟩ := hdiff_even
      set A := (m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) + (((1 + d₀) / 2 : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) - ω₂) * r
      have hA_eq : A = ((1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂ * r) + (2 : ℤ) • y := (eq_add_of_sub_eq hy_eq).trans (add_comm _ _)
      have hA_O : A ∈ C.O e₂.1 := by
        rw [hA_eq]; exact (C.O e₂.1).add_mem
          ((C.O e₂.1).add_mem (C.O e₂.1).one_mem ((C.O e₂.1).mul_mem hω₂p.1 hr_O))
          ((C.O e₂.1).zsmul_mem hy_O 2)
      constructor
      · rintro ⟨v', hv', hv'_eq⟩
        have h1 : ((m_t ^ 2 : ℕ) : ℤ) • A = (2 : ℤ) • (adjN C e₂'.1 e₂.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) := by
          have h2 := congrArg (fun w ↦ adjN C e₂'.1 e₂.1 t * w * t) hkey_4
          rw [hv'_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc] at h2
          have hl : adjN C e₂'.1 e₂.1 t * (t * A * adjN C e₂'.1 e₂.1 t) * t = ((m_t ^ 2 : ℕ) : ℤ) • A := by
            calc adjN C e₂'.1 e₂.1 t * (t * A * adjN C e₂'.1 e₂.1 t) * t
                = (adjN C e₂'.1 e₂.1 t * t) * A * (adjN C e₂'.1 e₂.1 t * t) := by simp only [mul_assoc]
              _ = ((m_t ^ 2 : ℕ) : ℤ) • A := by
                    rw [hta, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
                      mul_one, smul_smul]; push_cast; rw [sq]
          rw [hl] at h2; rw [h2, smul_comm ((m_t ^ 2 : ℕ) : ℤ) (2 : ℤ), Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have htv_O : adjN C e₂'.1 e₂.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t ∈ C.O e₂.1 := by
          change _ ∈ (C.O e₂.1).toAddSubgroup; rw [← bimodN_self C e₂.1]
          exact bimodN_mul C (bimodN_mul_right C (adjN_mem_bimodN C ht_bim) ((C.O e₂'.1).zsmul_mem hv' _)) ht_bim
        obtain ⟨a_b, b_b, hab⟩ := hcop_mt2
        refine ⟨a_b • (adjN C e₂'.1 e₂.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) + b_b • A - y,
          (C.O e₂.1).sub_mem ((C.O e₂.1).add_mem ((C.O e₂.1).zsmul_mem htv_O a_b)
            ((C.O e₂.1).zsmul_mem hA_O b_b)) hy_O, ?_⟩
        rw [smul_sub]
        have hA_div : A = (2 : ℤ) • (a_b • (adjN C e₂'.1 e₂.1 t * ((m_t ^ 2 : ℕ) : ℤ) • v' * t) + b_b • A) := by
          calc A = (1 : ℤ) • A := (one_zsmul A).symm
            _ = (a_b * ((m_t ^ 2 : ℕ) : ℤ) + b_b * 2) • A := by rw [hab]
            _ = a_b • (((m_t ^ 2 : ℕ) : ℤ) • A) + b_b • ((2 : ℤ) • A) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (2 : ℤ) • _ := by rw [h1, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
        rw [← hA_div, hA_eq]; abel
      · rintro ⟨v, hv, hv_eq⟩
        have h1 : ((m_t ^ 2 : ℕ) : ℤ) • ((1 : ℍ[ℚ, q₁, 0, q₃]) + r') =
            (2 : ℤ) • (t * (v + y) * adjN C e₂'.1 e₂.1 t) := by
          rw [← hkey_4, hA_eq, hv_eq, ← smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have htv_O : t * (v + y) * adjN C e₂'.1 e₂.1 t ∈ C.O e₂'.1 := by
          change _ ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
          exact bimodN_mul C (bimodN_mul_right C ht_bim ((C.O e₂.1).add_mem hv hy_O)) (adjN_mem_bimodN C ht_bim)
        have h1r'_O : (1 : ℍ[ℚ, q₁, 0, q₃]) + r' ∈ C.O e₂'.1 := (C.O e₂'.1).add_mem (C.O e₂'.1).one_mem hr'_O
        obtain ⟨a_b, b_b, hab⟩ := hcop_mt2
        refine ⟨a_b • (t * (v + y) * adjN C e₂'.1 e₂.1 t) + b_b • ((1 : ℍ[ℚ, q₁, 0, q₃]) + r'),
          (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem htv_O a_b) ((C.O e₂'.1).zsmul_mem h1r'_O b_b), ?_⟩
        calc (1 : ℍ[ℚ, q₁, 0, q₃]) + r' = (1 : ℤ) • _ := (one_zsmul _).symm
          _ = (a_b * ((m_t ^ 2 : ℕ) : ℤ) + b_b * 2) • _ := by rw [hab]
          _ = a_b • (((m_t ^ 2 : ℕ) : ℤ) • _) + b_b • ((2 : ℤ) • _) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (2 : ℤ) • _ := by rw [h1, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
    rw [hiff_4]
    -- Apply `zmod2_mat_comm_sq_one` on `C.O e₂.1`!
    obtain ⟨M2⟩ := exists_matrixUnitsPow_of_glue (C.glue e₂.1 e₂.1) (C.n_glue_diag e₂.1)
      (C.latt_glue_diag e₂.1) (C.star_mem e₂.1) Nat.prime_two (hp_ne_two C).symm 1
    rw [pow_one] at M2
    let f2 := matRepOfMatrixUnits (classList_intOrder C e₂.1) (by decide : 0 < 2) M2
    let ωO : C.O e₂.1 := ⟨ω₂, hω₂p.1⟩
    let rO : C.O e₂.1 := ⟨r, hr_O⟩
    have hW2 : f2 ωO * f2 ωO = 1 := by
      rw [← map_mul]
      have h1 : ωO * ωO = (d₀ : ℤ) • (1 : C.O e₂.1) := Subtype.ext hω₂p.2.2.1
      rw [h1, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 2)]
      have hd0m : (d₀ : ZMod 2) = 1 := by
        rw [show d₀ = 2 * (d₀ / 2) + 1 by omega]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hd0m, one_smul]
    have hWne : f2 ωO ≠ 1 := by
      intro h1
      have h0 : f2 (ωO - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
      obtain ⟨b, hbO, hbeq⟩ := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (ωO - 1)).mp h0
      have hnb := congrArg qnrd hbeq
      rw [qnrd_zsmul_quat] at hnb
      have hn1 : qnrd ((ωO - 1 : C.O e₂.1) : ℍ[ℚ, q₁, 0, q₃]) = ((1 - d₀ : ℤ) : ℚ) := by
        have hsub : ((ωO - 1 : C.O e₂.1) : ℍ[ℚ, q₁, 0, q₃]) = φ₂.1 (algebraMap (𝓞 K) K (ωK - 1)) := by
          rw [map_sub, map_one, map_sub, map_one]; rfl
        rw [hsub, qnrd_optEmb_OK C hD_neg hD_fund φ₂, absNorm_span_singleton_eq_norm_K hD_neg]
        change (ωK.1 - 1).re ^ 2 - (D : ℚ) * (ωK.1 - 1).im ^ 2 = ((1 - d₀ : ℤ) : ℚ)
        rw [hωK_val]; simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, hd₀]; push_cast; ring
      have hnb_z : ((nrdZ (⟨b, hbO⟩ : C.O e₂.1) : ℤ) : ℚ) = qnrd b :=
        (classList_intOrder C e₂.1).nrdZ_cast ⟨b, hbO⟩
      have hz : (1 - d₀ : ℤ) = 4 * nrdZ (⟨b, hbO⟩ : C.O e₂.1) := by
        have hq' : ((1 - d₀ : ℤ) : ℚ) = ((4 * nrdZ (⟨b, hbO⟩ : C.O e₂.1) : ℤ) : ℚ) := by
          rw [← hn1, hnb, ← hnb_z]; push_cast; ring
        exact_mod_cast hq'
      omega
    have hcomm2 : f2 ωO * f2 rO = f2 rO * f2 ωO := by
      rw [← map_mul, ← map_mul]
      have h1 : ωO * rO = -(rO * ωO) := Subtype.ext (by simpa [neg_mul] using hω₂r_anti)
      rw [h1, map_neg]
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      ext i j; exact hneg _
    have hdet2 : (f2 rO).det = 1 := by
      rw [det_matRepOfMatrixUnits, nrdZ_eq_of_qnrd C rO ((p * n₁ * n₂ : ℕ) : ℤ) (by simpa using hr_nrd)]
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
        zmod2_odd_nat p ((hp_prime C).odd_of_ne_two (hp_ne_two C)),
        zmod2_odd_nat _ hn1_odd, zmod2_odd_nat _ hn2_odd]
      decide
    have h2_iff_1r : (∃ v ∈ C.O e₂.1, (1 : ℍ[ℚ, q₁, 0, q₃]) + r = (2 : ℤ) • v) ↔ f2 rO = 1 := by
      constructor
      · rintro ⟨v, hv, hv_eq⟩
        have h0 : f2 (1 + rO) = 0 := (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (1 + rO)).mpr ⟨v, hv, hv_eq⟩
        rw [map_add, map_one] at h0
        ext i j; have := congrFun (congrFun h0 i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at this
        revert this; generalize (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j = a; generalize f2 rO i j = b; decide +revert
      · intro hR1
        have h0 : f2 (1 + rO) = 0 := by
          rw [map_add, map_one, hR1]
          have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
          ext i j; exact hadd _
        exact (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (1 + rO)).mp h0
    have h2_iff_ωr : (∃ v ∈ C.O e₂.1, (1 : ℍ[ℚ, q₁, 0, q₃]) + ω₂ * r = (2 : ℤ) • v) ↔ f2 rO = f2 ωO := by
      constructor
      · rintro ⟨v, hv, hv_eq⟩
        have h0 : f2 (1 + ωO * rO) = 0 :=
          (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (1 + ωO * rO)).mpr ⟨v, hv, hv_eq⟩
        rw [map_add, map_one, map_mul] at h0
        have h1 : f2 ωO * f2 rO = 1 := by
          ext i j; have := congrFun (congrFun h0 i) j
          simp only [Matrix.add_apply, Matrix.zero_apply] at this
          revert this; generalize (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j = a; generalize (f2 ωO * f2 rO) i j = b; decide +revert
        calc f2 rO = (f2 ωO * f2 ωO) * f2 rO := by rw [hW2, one_mul]
          _ = f2 ωO * (f2 ωO * f2 rO) := mul_assoc _ _ _
          _ = f2 ωO := by rw [h1, mul_one]
      · intro hRW
        have h0 : f2 (1 + ωO * rO) = 0 := by
          rw [map_add, map_one, map_mul, hRW, hW2]
          have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
          ext i j; exact hadd _
        exact (matRep_mod_eq_zero_iff C (by decide : 0 < 2) M2 (1 + ωO * rO)).mp h0
    rw [h2_iff_ωr, h2_iff_1r]
    rcases zmod2_mat_comm_sq_one (f2 ωO) (f2 rO) hW2 hWne hcomm2 hdet2 with hR1 | hRW
    · simp [hR1, hWne.symm]
    · simp [hRW, hWne]
  · -- Case 3: `q₀ = 2`, `P₀ = ±8`, `8 ∣ D` (`d₀ = 2 * k₀`, `k₀` odd).
    subst hq₀_two
    have hP_abs : P₀.natAbs = 8 := by rcases hP8 with rfl | rfl <;> decide
    obtain ⟨k₀, hk₀_D⟩ := h8D
    set d₀ : ℤ := 2 * k₀
    have hd₀ : D = 4 * d₀ := by linarith
    have hk₀_odd : Odd (-k₀) := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
      · omega
      · have hdiv : D / 4 = 2 * k₀ := by omega
        rw [hdiv] at hsf
        have h2ndvd : ¬ (2 : ℤ) ∣ k₀ := by
          rintro ⟨s, rfl⟩; have hu : IsUnit (2 : ℤ) := hsf 2 ⟨s, by ring⟩
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        have : k₀ % 2 ≠ 0 := fun h0 ↦ h2ndvd (Int.dvd_of_emod_eq_zero h0)
        exact ⟨(-k₀ - 1) / 2, by omega⟩
    obtain ⟨ωK, hωK_val, hω_props⟩ := half_delta_props C hD_neg hD_fund hd₀
    have hω₂p := hω_props e₂.1 φ₂
    have hω₂'p := hω_props e₂'.1 φ₂'
    set ω₂ := φ₂.1 ωK.1; set ω₂' := φ₂'.1 ωK.1
    have hn1_odd : Odd n₁ := Nat.odd_iff.mpr (by omega)
    have hω₂r_anti : ω₂ * r = -r * ω₂ := by
      have h1 := hδ₂r_anti
      change φ₂.1 ⟨0, 1⟩ * r = -r * φ₂.1 ⟨0, 1⟩ at h1
      rw [hω₂p.2.1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h1
      have h2 : (2 : ℚ) • (ω₂ * r) = (2 : ℚ) • (-r * ω₂) := by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
    rw [hP_abs]
    have hred_8 : ∀ (x : EmbClass C hd) (u : ℍ[ℚ, q₁, 0, q₃]),
        ((∃ v ∈ C.O x.1, (n₁ : ℤ) • (embRep C hd x).1 ⟨0, 1⟩ + (embRep C hd x).1 ⟨0, 1⟩ * u = (8 : ℤ) • v) ↔
          ∃ v ∈ C.O x.1, (n₁ : ℤ) • (embRep C hd x).1 ωK.1 + (embRep C hd x).1 ωK.1 * u = (4 : ℤ) • v) := by
      intro x u
      have hωxp := hω_props x.1 (embRep C hd x)
      constructor <;> rintro ⟨v, hv, hv_eq⟩ <;> refine ⟨v, hv, ?_⟩
      · have h1 : (2 : ℚ) • ((n₁ : ℤ) • (embRep C hd x).1 ωK.1 + (embRep C hd x).1 ωK.1 * u) =
            (2 : ℚ) • ((4 : ℤ) • v) := by
          rw [smul_add, smul_comm (2 : ℚ) (n₁ : ℤ), ← Algebra.smul_mul_assoc,
            show (2 : ℚ) • (embRep C hd x).1 ωK.1 = (embRep C hd x).1 ⟨0, 1⟩ by rw [hωxp.2.1]; norm_cast, hv_eq]
          simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
        have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1; simpa [smul_smul] using h2
      · rw [hωxp.2.1, smul_comm (n₁ : ℤ) (2 : ℤ), Algebra.smul_mul_assoc, ← smul_add, hv_eq, smul_smul]; norm_num
    change (∃ v ∈ C.O e₂'.1, (n₁ : ℤ) • φ₂'.1 ⟨0, 1⟩ + φ₂'.1 ⟨0, 1⟩ * r' = (8 : ℤ) • v) ↔
      ¬ (∃ v ∈ C.O e₂.1, (n₁ : ℤ) • φ₂.1 ⟨0, 1⟩ + φ₂.1 ⟨0, 1⟩ * r = (8 : ℤ) • v)
    rw [hred_8 e₂' r', hred_8 e₂ r]
    have hω_mem : ωK ∈ 𝔭₀.1 := omegaK_mem_ramified hk₀_D 𝔭₀ h𝔭₀_prime h𝔭₀_sq ωK hωK_val
    obtain ⟨t, ht_bim, ht_eq⟩ := hz₂_t ωK hω_mem
    change ω₂ = z₂ * t at ht_eq
    have hω₂'_eq : ω₂' = t * z₂ := by
      have h1 : z₂ * ω₂' = z₂ * (t * z₂) := by
        have hc := hz₂_comm ωK.1; change ω₂ * z₂ = z₂ * ω₂' at hc
        rw [← hc, ht_eq, mul_assoc]
      have h2 := congrArg (adjN C e₂.1 e₂'.1 z₂ * ·) h1
      rw [← mul_assoc, ← mul_assoc, adjN_mul_self_of_qnrd C hz₂_nrd,
        Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul] at h2
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2; simpa [smul_smul] using h3
    have hω₂'_r' : ω₂' * r' = t * r * z₂ := by
      rw [hω₂'_eq, hr'_eq, Algebra.mul_smul_comm]
      calc (2 : ℚ)⁻¹ • (t * z₂ * (adjN C e₂.1 e₂'.1 z₂ * r * z₂))
          = (2 : ℚ)⁻¹ • (t * (z₂ * adjN C e₂.1 e₂'.1 z₂) * r * z₂) := by simp only [mul_assoc]
        _ = t * r * z₂ := by
              rw [self_mul_adjN_of_qnrd C hz₂_nrd, Algebra.mul_smul_comm, mul_one,
                Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul]; norm_num
    set m_t : ℕ := (-k₀).natAbs
    have hm_t_eq : (m_t : ℤ) = -k₀ := Int.natAbs_of_nonneg (by omega)
    have ht_nrd : qnrd t = nrdScaleN C e₂'.1 e₂.1 * (m_t : ℚ) := by
      have h1 := congrArg qnrd ht_eq
      change qnrd ω₂ = qnrd (z₂ * t) at h1
      rw [hω₂p.2.2.2.2.1, qnrd_mul, hz₂_nrd] at h1
      have h2m : ((-d₀ : ℤ) : ℚ) = 2 * (m_t : ℚ) := by
        have : (-d₀ : ℤ) = 2 * (m_t : ℤ) := by omega
        exact_mod_cast this
      rw [h2m] at h1; push_cast at h1
      have h2 : nrdScaleN C e₂.1 e₂'.1 * qnrd t = (m_t : ℚ) := by linarith
      have h3 := congrArg (nrdScaleN C e₂'.1 e₂.1 * ·) h2
      rw [← mul_assoc, nrdScaleN_mul_symm, one_mul] at h3; exact h3
    have hts : t * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • (1 : ℍ[ℚ, q₁, 0, q₃]) := by
      simpa [← Int.cast_smul_eq_zsmul ℚ] using self_mul_adjN_of_qnrd C ht_nrd
    have hcop_mt : IsCoprime (m_t : ℤ) (4 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        rw [Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 by decide]
        exact Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
          obtain ⟨a, ha⟩ := hk₀_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
    have hmap_sign : ∀ s : ℤ,
        (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • ω₂ + s • (ω₂ * r) = (4 : ℤ) • u) →
        (∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r') = (4 : ℤ) • u') := by
      rintro s ⟨u, hu, hu_eq⟩
      have htrans : t * ((n₁ : ℤ) • ω₂ + s • (ω₂ * r)) * adjN C e₂'.1 e₂.1 t =
          (m_t : ℤ) • ((n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r')) := by
        have h1 : (n₁ : ℤ) • ω₂ + s • (ω₂ * r) = (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) := by
          rw [← ht_eq, hω₂r_anti, neg_mul, smul_neg, sub_eq_add_neg]
        rw [h1, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have ha : t * (z₂ * t) * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • ω₂' := by
          calc t * (z₂ * t) * adjN C e₂'.1 e₂.1 t = (t * z₂) * (t * adjN C e₂'.1 e₂.1 t) := by simp only [mul_assoc]
            _ = (m_t : ℤ) • ω₂' := by rw [← hω₂'_eq, hts, Algebra.mul_smul_comm, mul_one]
        have hb : t * (r * (z₂ * t)) * adjN C e₂'.1 e₂.1 t = (m_t : ℤ) • (ω₂' * r') := by
          calc t * (r * (z₂ * t)) * adjN C e₂'.1 e₂.1 t = (t * r * z₂) * (t * adjN C e₂'.1 e₂.1 t) := by simp only [mul_assoc]
            _ = (m_t : ℤ) • (ω₂' * r') := by rw [← hω₂'_r', hts, Algebra.mul_smul_comm, mul_one]
        rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
      set W' := (n₁ : ℤ) • ω₂' + (-s) • (ω₂' * r')
      have hW'_O : W' ∈ C.O e₂'.1 :=
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem hω₂'p.1 n₁)
          ((C.O e₂'.1).zsmul_mem ((C.O e₂'.1).mul_mem hω₂'p.1 hr'_O) (-s))
      have hmul : (m_t : ℤ) • W' = (4 : ℤ) • (t * u * adjN C e₂'.1 e₂.1 t) := by
        rw [← htrans, hu_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have htu_O : t * u * adjN C e₂'.1 e₂.1 t ∈ C.O e₂'.1 := by
        change _ ∈ (C.O e₂'.1).toAddSubgroup; rw [← bimodN_self C e₂'.1]
        exact bimodN_mul C (bimodN_mul_right C ht_bim hu) (adjN_mem_bimodN C ht_bim)
      obtain ⟨a_b, b_b, hab⟩ := hcop_mt
      refine ⟨a_b • (t * u * adjN C e₂'.1 e₂.1 t) + b_b • W',
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem htu_O a_b) ((C.O e₂'.1).zsmul_mem hW'_O b_b), ?_⟩
      calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
        _ = (a_b * (m_t : ℤ) + b_b * 4) • W' := by rw [hab]
        _ = a_b • ((m_t : ℤ) • W') + b_b • ((4 : ℤ) • W') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = (4 : ℤ) • _ := by rw [hmul, smul_comm a_b (4 : ℤ), smul_comm b_b (4 : ℤ), ← smul_add]
    have hnot_both : ¬ ((∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • ω₂' + ω₂' * r' = (4 : ℤ) • u') ∧
        (∃ u' ∈ C.O e₂'.1, (n₁ : ℤ) • ω₂' - ω₂' * r' = (4 : ℤ) • u')) := by
      rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      have hsum_u : (n₁ : ℤ) • ω₂' = (2 : ℤ) • (u₁ + u₂) := by
        have hadd := congrArg₂ (· + ·) h1 h2
        have h2' : (2 : ℚ) • ((n₁ : ℤ) • ω₂') = (2 : ℚ) • ((2 : ℤ) • (u₁ + u₂)) := by
          have hl : (2 : ℚ) • ((n₁ : ℤ) • ω₂') = ((n₁ : ℤ) • ω₂' + ω₂' * r') + ((n₁ : ℤ) • ω₂' - ω₂' * r') := by
            rw [show (2 : ℚ) • _ = (2 : ℤ) • _ by norm_cast, two_zsmul]; abel
          rw [hl, hadd, ← smul_add]; simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
        have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2'; simpa [smul_smul] using h3
      have hcop_2 : IsCoprime (n₁ : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa [Int.natAbs_natCast] using (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
            obtain ⟨a, ha⟩ := hn1_odd; obtain ⟨b, hb⟩ := h2; omega).symm)
      obtain ⟨a_b, b_b, hab⟩ := hcop_2
      let u0 := a_b • (u₁ + u₂) + b_b • ω₂'
      have hu0_O : u0 ∈ C.O e₂'.1 :=
        (C.O e₂'.1).add_mem ((C.O e₂'.1).zsmul_mem ((C.O e₂'.1).add_mem hu₁ hu₂) a_b)
          ((C.O e₂'.1).zsmul_mem hω₂'p.1 b_b)
      have hω_div : ω₂' = (2 : ℤ) • u0 := by
        calc ω₂' = (1 : ℤ) • ω₂' := (one_zsmul ω₂').symm
          _ = (a_b * (n₁ : ℤ) + b_b * 2) • ω₂' := by rw [hab]
          _ = a_b • ((n₁ : ℤ) • ω₂') + b_b • ((2 : ℤ) • ω₂') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = (2 : ℤ) • u0 := by rw [hsum_u, smul_comm a_b (2 : ℤ), smul_comm b_b (2 : ℤ), ← smul_add]
      have hqn_u0 := congrArg qnrd hω_div
      rw [hω₂'p.2.2.2.2.1, qnrd_zsmul_quat] at hqn_u0
      have hnu : ((nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) : ℤ) : ℚ) = qnrd u0 :=
        (classList_intOrder C e₂'.1).nrdZ_cast ⟨u0, hu0_O⟩
      have hz : -d₀ = 4 * nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) := by
        have hq' : ((-d₀ : ℤ) : ℚ) = ((4 * nrdZ (⟨u0, hu0_O⟩ : C.O e₂'.1) : ℤ) : ℚ) := by
          rw [hqn_u0, ← hnu]; push_cast; ring
        exact_mod_cast hq'
      obtain ⟨a, ha⟩ := hk₀_odd; omega
    -- Dichotomy via `zmod4_mat_det2_det3_exists_sign` on `C.O e₂.1`!
    have hdich : (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • ω₂ + ω₂ * r = (4 : ℤ) • u) ∨
        (∃ u ∈ C.O e₂.1, (n₁ : ℤ) • ω₂ - ω₂ * r = (4 : ℤ) • u) := by
      obtain ⟨M4⟩ := exists_matrixUnitsPow_of_glue (C.glue e₂.1 e₂.1) (C.n_glue_diag e₂.1)
        (C.latt_glue_diag e₂.1) (C.star_mem e₂.1) Nat.prime_two (hp_ne_two C).symm 2
      rw [show (2 : ℕ) ^ 2 = 4 by decide] at M4
      let ρ4 := matRepOfMatrixUnits (classList_intOrder C e₂.1) (by decide : 0 < 4) M4
      let ωO : C.O e₂.1 := ⟨ω₂, hω₂p.1⟩
      let rO : C.O e₂.1 := ⟨r, hr_O⟩
      set W := ρ4 ωO
      set R := ρ4 rO
      have hWtr : W.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C ωO hω₂p.2.2.2.1, Int.cast_zero]
      have hRtr : R.trace = 0 := by rw [trace_matRepOfMatrixUnits, trdZ_eq_zero_of_re C rO hr_re, Int.cast_zero]
      have hW11 : W 1 1 = -W 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hWtr)
      have hR11 : R 1 1 = -R 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hRtr)
      have hWR : W * R + R * W = 0 := by
        rw [← map_mul, ← map_mul, ← map_add]
        have h0 : ωO * rO + rO * ωO = 0 := Subtype.ext (by
          change ω₂ * r + r * ω₂ = 0; rw [hω₂r_anti, neg_mul, neg_add_cancel])
        rw [h0, map_zero]
      obtain ⟨hWd, hRd, hanti4⟩ := traceless_anticomm_entries W R hWtr hRtr hWR
      have hWdet : -(W 0 0 * W 0 0) - W 0 1 * W 1 0 = 2 := by
        have hd' := det_matRepOfMatrixUnits (classList_intOrder C e₂.1) (by decide : 0 < 4) M4 ωO
        rw [nrdZ_eq_of_qnrd C ωO (-d₀) hω₂p.2.2.2.2.1] at hd'
        have h2m : ((-d₀ : ℤ) : ZMod 4) = 2 := by
          obtain ⟨t₀, ht₀⟩ := hk₀_odd
          have hsub : ((-d₀ - 2 : ℤ) : ZMod 4) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨t₀, by dsimp only [d₀]; push_cast; linarith⟩
          rw [Int.cast_sub, Int.cast_ofNat] at hsub; exact sub_eq_zero.mp hsub
        rw [h2m] at hd'; linear_combination hWd.symm.trans hd'
      have hRdet : -(R 0 0 * R 0 0) - R 0 1 * R 1 0 = 3 := by
        have hd' := det_matRepOfMatrixUnits (classList_intOrder C e₂.1) (by decide : 0 < 4) M4 rO
        rw [nrdZ_eq_of_qnrd C rO ((p * n₁ * n₂ : ℕ) : ℤ) (by simpa using hr_nrd)] at hd'
        have h3m : (((p * n₁ * n₂ : ℕ) : ℤ) : ZMod 4) = 3 := by
          have h4D_n : 4 ∣ D.natAbs := Int.natCast_dvd.mp ⟨d₀, hd₀⟩
          have hsum4 : (n₁ : ZMod 4) + (p : ZMod 4) * (n₂ : ZMod 4) = 0 := by
            have h1 : ((n₁ + p * n₂ : ℕ) : ZMod 4) = ((m * D.natAbs : ℕ) : ZMod 4) := by rw [hsum]
            have h0 : (D.natAbs : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ 4).mpr h4D_n
            simpa [h0] using h1
          have hpn2 : (p : ZMod 4) * (n₂ : ZMod 4) = -(n₁ : ZMod 4) := eq_neg_of_add_eq_zero_right hsum4
          have hsq1 : (n₁ : ZMod 4) ^ 2 = 1 := by
            obtain ⟨t₀, ht₀⟩ := hn1_odd; rw [ht₀]; push_cast
            have : (2 * (t₀ : ZMod 4) + 1) ^ 2 = 4 * (t₀ : ZMod 4) ^ 2 + 4 * (t₀ : ZMod 4) + 1 := by ring
            rw [this, show (4 : ZMod 4) = 0 by decide]; simp
          push_cast
          calc (p : ZMod 4) * (n₁ : ZMod 4) * (n₂ : ZMod 4)
              = (n₁ : ZMod 4) * ((p : ZMod 4) * (n₂ : ZMod 4)) := by ring
            _ = -(n₁ : ZMod 4) ^ 2 := by rw [hpn2]; ring
            _ = 3 := by rw [hsq1]; decide
        rw [h3m] at hd'; linear_combination hRd.symm.trans hd'
      have hWeq : W = !![W 0 0, W 0 1; W 1 0, -W 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hW11]
      have hReq : R = !![R 0 0, R 0 1; R 1 0, -R 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hR11]
      have hsign := zmod4_mat_det2_det3_exists_sign (W 0 0) (W 0 1) (W 1 0) (R 0 0) (R 0 1) (R 1 0)
        hWdet hRdet hanti4
      rw [← hWeq, ← hReq] at hsign
      have hn1_m4 : (n₁ : ZMod 4) = 1 ∨ (n₁ : ZMod 4) = -1 := by
        obtain ⟨t₀, ht₀⟩ := hn1_odd
        have : n₁ % 4 = 1 ∨ n₁ % 4 = 3 := by omega
        rcases this with h1 | h3
        · left; rw [← ZMod.natCast_mod n₁ 4, h1]; decide
        · right; rw [← ZMod.natCast_mod n₁ 4, h3]; decide
      have hplus_of : W * ((n₁ : ZMod 4) • 1 + R) = 0 →
          ∃ u ∈ C.O e₂.1, (n₁ : ℤ) • ω₂ + ω₂ * r = (4 : ℤ) • u := fun h0 ↦ by
        have h0' : ρ4 ((n₁ : ℤ) • ωO + ωO * rO) = 0 := by
          rw [map_add, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod 4), Int.cast_natCast]
          calc (n₁ : ZMod 4) • W + W * R = W * ((n₁ : ZMod 4) • 1 + R) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one]
            _ = 0 := h0
        exact (matRep_mod_eq_zero_iff C (by decide : 0 < 4) M4 _).mp h0'
      have hminus_of : W * ((n₁ : ZMod 4) • 1 - R) = 0 →
          ∃ u ∈ C.O e₂.1, (n₁ : ℤ) • ω₂ - ω₂ * r = (4 : ℤ) • u := fun h0 ↦ by
        have h0' : ρ4 ((n₁ : ℤ) • ωO - ωO * rO) = 0 := by
          rw [map_sub, map_zsmul, map_mul, ← Int.cast_smul_eq_zsmul (ZMod 4), Int.cast_natCast]
          calc (n₁ : ZMod 4) • W - W * R = W * ((n₁ : ZMod 4) • 1 - R) := by
                rw [mul_sub, Algebra.mul_smul_comm, mul_one]
            _ = 0 := h0
        exact (matRep_mod_eq_zero_iff C (by decide : 0 < 4) M4 _).mp h0'
      rcases hn1_m4 with h1 | hm1
      · rcases hsign with hp | hm
        · left; exact hplus_of (by rw [h1, one_smul]; exact hp)
        · right; exact hminus_of (by rw [h1, one_smul]; exact hm)
      · rcases hsign with hp | hm
        · right; exact hminus_of (by rw [hm1, neg_smul, one_smul, ← neg_add', mul_neg, hp, neg_zero])
        · left; exact hplus_of (by rw [hm1, neg_smul, one_smul,
            show -(1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) + R = -(1 - R) by abel, mul_neg, hm, neg_zero])
    constructor
    · intro h' h
      have hminus := hmap_sign 1 (by simpa using h)
      exact hnot_both ⟨h', by simpa [sub_eq_add_neg] using hminus⟩
    · intro hnot
      have hminus := hdich.resolve_left hnot
      have hplus := hmap_sign (-1) (by simpa [sub_eq_add_neg] using hminus)
      simpa using hplus

end RamifiedTransportAndFlip

end TauTrack.Corners.Embeddings
