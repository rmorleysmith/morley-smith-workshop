module

public import TauTrack.GrossZagier.GrossHeight11Orders
public import TauTrack.GrossZagier.Brandt11
public import TauTrack.GrossZagier.GrossPoints11
public import TauTrack.GrossZagier.GrossTraceLocal
import all TauTrack.GrossZagier.QuadFieldConj
import Aesop.Search.Queue
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight37Orders

/-!
# Optimal Embeddings, `Cl(K)`-Action, Eichler Embedding Count, and `m = 0` at Level 11

Part 2 of the level-11 Gross Proposition 6.4 proof (`GrossHeightPrime`):
constructs the optimal embedding set `X11 D` modulo `(O11 i)ˣ`, the Atkin–Lehner
involution `tau11`, the free `Cl(K)`-action `clKAct11`, the orbit decomposition
`X11 D = X11Pos ⊔ tau11(X11Pos)`, Eichler's general-`D` embedding count formula
`eichler_count_11_allD`, and the `m = 0` coefficient identity
`coeff11_zero_grossTheta11_eq_grossTraceRHS`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeightPrime

open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace Quaternion
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.HasseMinkowskiQuat (chiD_eval_eq_legendreSym)
open TauTrack.GrossZagier.GrossGenus
open scoped NumberField TensorProduct

section OptimalEmbeddings11

lemma card_units_O1 : Nat.card O1ˣ = 4 := by
  have hstar_O1 : ∀ x : Fin 4 → ℤ, ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] = star (ofCoord basisO1 x) := by
    intro x; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  let S : Finset (Fin 4 → ℤ) := {![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]}
  have hS_card : S.card = 4 := by decide
  have hunit_iff : ∀ x : Fin 4 → ℤ, IsUnit (⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩ : O1) ↔ x ∈ S := by
    intro x
    constructor
    · intro ⟨u, hu⟩
      have hu1 : ((u : O1) : B11) * ((u⁻¹ : O1ˣ) : B11) = 1 := congrArg Subtype.val u.val_inv
      obtain ⟨y, hy⟩ := (u⁻¹ : O1ˣ).1.2
      have hmul : nrd (ofCoord basisO1 x) * nrd (ofCoord basisO1 y) = 1 := by
        have h1 : nrd (((u : O1) : B11) * ((u⁻¹ : O1ˣ) : B11)) = 1 := by rw [hu1]; simp [nrd]
        rw [nrd_mul_B11, congrArg Subtype.val hu, ← hy] at h1
        exact h1
      have h2x : ∃ a : ℤ, 2 * nrd (ofCoord basisO1 x) = 2 * a := by
        refine ⟨x 0 ^ 2 + x 0 * x 2 + x 1 ^ 2 + x 1 * x 3 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      have h2y : ∃ b : ℤ, 2 * nrd (ofCoord basisO1 y) = 2 * b := by
        refine ⟨y 0 ^ 2 + y 0 * y 2 + y 1 ^ 2 + y 1 * y 3 + 3 * y 2 ^ 2 + 3 * y 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      obtain ⟨a, ha⟩ := h2x
      obtain ⟨b, hb⟩ := h2y
      have hab : a * b = 1 := by
        have hx1 : nrd (ofCoord basisO1 x) = a := by linarith
        have hy1 : nrd (ofCoord basisO1 y) = b := by linarith
        exact_mod_cast (by push_cast; rw [← hx1, ← hy1, hmul] : ((a * b : ℤ) : ℚ) = 1)
      have ha_pos : 0 ≤ a := by
        have h0 : 0 ≤ nrd (ofCoord basisO1 x) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; positivity
        exact_mod_cast (by linarith [h0, ha] : (0 : ℚ) ≤ a)
      have ha1 : a = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h <;> linarith
      have hq : 4 * a = (2 * x 0 + x 2) ^ 2 + (2 * x 1 + x 3) ^ 2 + 11 * x 2 ^ 2 + 11 * x 3 ^ 2 := by
        have hq' : 4 * nrd (ofCoord basisO1 x) = ((2 * x 0 + x 2 : ℤ) : ℚ) ^ 2 + ((2 * x 1 + x 3 : ℤ) : ℚ) ^ 2 +
            11 * (x 2 : ℚ) ^ 2 + 11 * (x 3 : ℚ) ^ 2 := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
        have hq'' : ((4 * a : ℤ) : ℚ) =
            (((2 * x 0 + x 2) ^ 2 + (2 * x 1 + x 3) ^ 2 + 11 * x 2 ^ 2 + 11 * x 3 ^ 2 : ℤ) : ℚ) := by
          push_cast at hq' ⊢; linarith [hq', ha]
        exact_mod_cast hq''
      rw [ha1] at hq
      have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 2), sq_nonneg (2 * x 1 + x 3), sq_nonneg (x 3)]
      have hx3 : x 3 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 2), sq_nonneg (2 * x 1 + x 3), sq_nonneg (x 2)]
      rw [hx2, hx3] at hq
      have hx_eq : x = ![x 0, x 1, 0, 0] := by ext i; fin_cases i <;> simp [hx2, hx3]
      rw [hx_eq]
      have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 1)]
      have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 0)]
      rcases hx0 with ⟨h0a, h0b⟩; rcases hx1 with ⟨h1a, h1b⟩
      interval_cases h0 : x 0 <;> interval_cases h1 : x 1 <;>
        (try (exfalso; omega)) <;> simp [S]
    · intro hx
      have h1 : nrd (ofCoord basisO1 x) = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [nrd, TauTrack.GrossZagier.ofCoord_O1]
      refine ⟨⟨⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩,
          ⟨ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3], ⟨_, rfl⟩⟩, ?_, ?_⟩, rfl⟩
      · ext1; change ofCoord basisO1 x * ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] = 1
        rw [hstar_O1, mul_star_eq_nrd, h1]; rfl
      · ext1; change ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] * ofCoord basisO1 x = 1
        rw [hstar_O1]
        have h' : star (ofCoord basisO1 x) * ofCoord basisO1 x = ((nrd (ofCoord basisO1 x) : ℚ) : B11) := by
          ext <;> simp <;> (try unfold nrd) <;> ring
        rw [h', h1]; rfl
  let e : O1ˣ ≃ S :=
    { toFun := fun u ↦ ⟨coordO1Equiv.symm u.1, (hunit_iff (coordO1Equiv.symm u.1)).mp (by
        have h : (⟨ofCoord basisO1 (coordO1Equiv.symm u.1), ⟨_, rfl⟩⟩ : O1) = u.1 :=
          coordO1Equiv.apply_symm_apply u.1
        rw [h]; exact u.isUnit)⟩
      invFun := fun ⟨x, hx⟩ ↦ ((hunit_iff x).mpr hx).unit
      left_inv := fun u ↦ by
        apply Units.ext
        exact coordO1Equiv.apply_symm_apply u.1
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        exact ofCoord_O1_injective (congrArg Subtype.val
          (coordO1Equiv.apply_symm_apply ⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

lemma card_units_O2 : Nat.card O2ˣ = 6 := by
  have hstar_O2 : ∀ x : Fin 4 → ℤ, ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] = star (ofCoord basisO2 x) := by
    intro x; ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring
  have hO2_inj : Function.Injective (ofCoord basisO2) := by
    intro x y hxy
    have h0 := congrArg QuaternionAlgebra.re hxy
    have h1 := congrArg QuaternionAlgebra.imI hxy
    have h2 := congrArg QuaternionAlgebra.imJ hxy
    have h3 := congrArg QuaternionAlgebra.imK hxy
    simp only [TauTrack.GrossZagier.ofCoord_O2] at h0 h1 h2 h3
    ext i; fin_cases i
    · have : (x 0 : ℚ) = y 0 := by linarith
      exact_mod_cast this
    · have : (x 1 : ℚ) = y 1 := by linarith
      exact_mod_cast this
    · have : (x 2 : ℚ) = y 2 := by linarith
      exact_mod_cast this
    · have : (x 3 : ℚ) = y 3 := by linarith
      exact_mod_cast this
  let S : Finset (Fin 4 → ℤ) :=
    {![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![1, 1, 0, 0], ![-1, -1, 0, 0]}
  have hS_card : S.card = 6 := by decide
  have hunit_iff : ∀ x : Fin 4 → ℤ, IsUnit (⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩ : O2) ↔ x ∈ S := by
    intro x
    constructor
    · intro ⟨u, hu⟩
      have hu1 : ((u : O2) : B11) * ((u⁻¹ : O2ˣ) : B11) = 1 := congrArg Subtype.val u.val_inv
      obtain ⟨y, hy⟩ := (u⁻¹ : O2ˣ).1.2
      have hmul : nrd (ofCoord basisO2 x) * nrd (ofCoord basisO2 y) = 1 := by
        have h1 : nrd (((u : O2) : B11) * ((u⁻¹ : O2ˣ) : B11)) = 1 := by rw [hu1]; simp [nrd]
        rw [nrd_mul_B11, congrArg Subtype.val hu, ← hy] at h1
        exact h1
      have h2x : ∃ a : ℤ, 2 * nrd (ofCoord basisO2 x) = 2 * a := by
        refine ⟨x 0 ^ 2 - x 0 * x 1 - x 0 * x 2 + x 1 ^ 2 + x 1 * x 2 + x 1 * x 3 +
            4 * x 2 ^ 2 + 4 * x 2 * x 3 + 4 * x 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
      have h2y : ∃ b : ℤ, 2 * nrd (ofCoord basisO2 y) = 2 * b := by
        refine ⟨y 0 ^ 2 - y 0 * y 1 - y 0 * y 2 + y 1 ^ 2 + y 1 * y 2 + y 1 * y 3 +
            4 * y 2 ^ 2 + 4 * y 2 * y 3 + 4 * y 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
      obtain ⟨a, ha⟩ := h2x
      obtain ⟨b, hb⟩ := h2y
      have hab : a * b = 1 := by
        have hx1 : nrd (ofCoord basisO2 x) = a := by linarith
        have hy1 : nrd (ofCoord basisO2 y) = b := by linarith
        exact_mod_cast (by push_cast; rw [← hx1, ← hy1, hmul] : ((a * b : ℤ) : ℚ) = 1)
      have ha_pos : 0 ≤ a := by
        have h0 : 0 ≤ nrd (ofCoord basisO2 x) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; positivity
        exact_mod_cast (by linarith [h0, ha] : (0 : ℚ) ≤ a)
      have ha1 : a = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h <;> linarith
      have hq : 16 * a = (4 * x 0 - 2 * x 1 - 2 * x 2) ^ 2 + (x 1 + 4 * x 2 - 3 * x 3) ^ 2 +
          11 * (2 * x 2 + 2 * x 3) ^ 2 + 11 * (x 1 + x 3) ^ 2 := by
        have hq' : 16 * nrd (ofCoord basisO2 x) = ((4 * x 0 - 2 * x 1 - 2 * x 2 : ℤ) : ℚ) ^ 2 +
            ((x 1 + 4 * x 2 - 3 * x 3 : ℤ) : ℚ) ^ 2 +
            11 * ((2 * x 2 + 2 * x 3 : ℤ) : ℚ) ^ 2 + 11 * ((x 1 + x 3 : ℤ) : ℚ) ^ 2 := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
        have hq'' : ((16 * a : ℤ) : ℚ) =
            (((4 * x 0 - 2 * x 1 - 2 * x 2) ^ 2 + (x 1 + 4 * x 2 - 3 * x 3) ^ 2 +
              11 * (2 * x 2 + 2 * x 3) ^ 2 + 11 * (x 1 + x 3) ^ 2 : ℤ) : ℚ) := by
          push_cast at hq' ⊢; linarith [hq', ha]
        exact_mod_cast hq''
      rw [ha1] at hq
      have hx23 : x 2 + x 3 = 0 := by
        have hsq1 : (2 * x 2 + 2 * x 3) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (x 1 + 4 * x 2 - 3 * x 3),
            sq_nonneg (x 1 + x 3)]
        nlinarith
      have hx13 : -1 ≤ x 1 + x 3 ∧ x 1 + x 3 ≤ 1 := by
        have hsq2 : (x 1 + x 3) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (x 1 + 4 * x 2 - 3 * x 3),
            sq_nonneg (2 * x 2 + 2 * x 3)]
        constructor <;> nlinarith
      have hx142 : -4 ≤ x 1 + 4 * x 2 - 3 * x 3 ∧ x 1 + 4 * x 2 - 3 * x 3 ≤ 4 := by
        have hsq3 : (x 1 + 4 * x 2 - 3 * x 3) ^ 2 ≤ 16 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (2 * x 2 + 2 * x 3),
            sq_nonneg (x 1 + x 3)]
        constructor <;> nlinarith
      have hx2 : x 2 = 0 := by omega
      have hx3 : x 3 = 0 := by omega
      rw [hx2, hx3] at hq
      have hx_eq : x = ![x 0, x 1, 0, 0] := by ext i; fin_cases i <;> simp [hx2, hx3]
      rw [hx_eq]
      have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (4 * x 0 - 2 * x 1)]
      have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith
      rcases hx0 with ⟨h0a, h0b⟩; rcases hx1 with ⟨h1a, h1b⟩
      interval_cases h0 : x 0 <;> interval_cases h1 : x 1 <;>
        (try (exfalso; omega)) <;> simp [S]
    · intro hx
      have h1 : nrd (ofCoord basisO2 x) = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2] <;> norm_num
      refine ⟨⟨⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩,
          ⟨ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3], ⟨_, rfl⟩⟩, ?_, ?_⟩, rfl⟩
      · ext1; change ofCoord basisO2 x * ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] = 1
        rw [hstar_O2, mul_star_eq_nrd, h1]; rfl
      · ext1; change ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] * ofCoord basisO2 x = 1
        rw [hstar_O2]
        have h' : star (ofCoord basisO2 x) * ofCoord basisO2 x = ((nrd (ofCoord basisO2 x) : ℚ) : B11) := by
          ext <;> simp <;> (try unfold nrd) <;> ring
        rw [h', h1]; rfl
  let coordO2 (q : O2) : Fin 4 → ℤ := Classical.choose q.2
  have hcoordO2 : ∀ q : O2, ofCoord basisO2 (coordO2 q) = q.1 := fun q ↦ Classical.choose_spec q.2
  let e : O2ˣ ≃ S :=
    { toFun := fun u ↦ ⟨coordO2 u.1, (hunit_iff (coordO2 u.1)).mp (by
        have h : (⟨ofCoord basisO2 (coordO2 u.1), ⟨_, rfl⟩⟩ : O2) = u.1 := Subtype.ext (hcoordO2 u.1)
        rw [h]; exact u.isUnit)⟩
      invFun := fun ⟨x, hx⟩ ↦ ((hunit_iff x).mpr hx).unit
      left_inv := fun u ↦ by ext1; exact Subtype.ext (hcoordO2 u.1)
      right_inv := fun ⟨x, hx⟩ ↦ by ext1; exact hO2_inj (hcoordO2 _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

private lemma algHom_of_emb_O1 {D : ℤ} (_hD_neg : D < 0) (x : embSet basisO1 D) :
    let q := ofCoord basisO1 x.1
    let δ := (2 : ℚ) • q - ((D : ℚ) : B11)
    δ * δ = ((D : ℚ) : B11) ∧ algHomOfSq δ (by
      have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
      have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
      rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, hq']
      ext <;> simp <;> ring) (omegaD D) = q := by
  intro q δ
  have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
  have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
    calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
          ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
      _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
  have hsq : δ * δ = ((D : ℚ) : B11) := by
    dsimp [δ]
    rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hq']
    ext <;> simp <;> ring
  refine ⟨hsq, ?_⟩
  rw [algHomOfSq_omegaD]
  dsimp [δ]
  ext <;> simp; ring

private noncomputable def embSetO1Equiv {D : ℤ} (_hD_neg : D < 0) :
    embSet basisO1 D ≃ { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O1 } where
  toFun x := ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 - ((D : ℚ) : B11))
    (algHom_of_emb_O1 _hD_neg x).1, by
      rw [(algHom_of_emb_O1 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩
  invFun φ := ⟨coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩, by
    unfold embSet
    simp only [Set.mem_ofPred_eq]
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
        φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩
  left_inv x := by
    ext1; apply ofCoord_O1_injective
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 -
          ((D : ℚ) : B11)) (algHom_of_emb_O1 _hD_neg x).1 (omegaD D),
          by rw [(algHom_of_emb_O1 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩) =
        algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 - ((D : ℚ) : B11))
          (algHom_of_emb_O1 _hD_neg x).1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply _)
    rw [hmem, (algHom_of_emb_O1 _hD_neg x).2]
  right_inv φ := by
    ext1
    apply AlgHom.ext; intro z
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have h_om : algHomOfSq ((2 : ℚ) • ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) -
        ((D : ℚ) : B11)) (algHom_of_emb_O1 _hD_neg ⟨coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩, by
          unfold embSet; simp only [Set.mem_ofPred_eq]
          have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
              φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩).1
        (omegaD D) = φ.1 (omegaD D) := by
      rw [algHomOfSq_omegaD, hmem]
      ext <;> simp; ring
    have hz : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
        (2 * z.im) • (omegaD D - algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) ((D : ℚ) / 2)) := by
      change z = ⟨z.re, 0⟩ + (2 * z.im) • (omegaD D - ⟨(D : ℚ) / 2, 0⟩)
      ext <;> simp [omegaD]; ring
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_add, map_sub, map_smul, AlgHom.commutes, h_om]

noncomputable def coordO2Equiv : O2 ≃+ (Fin 4 → ℤ) where
  toFun q := Classical.choose q.2
  invFun x := ⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv x := ofCoord_O2_injective (Classical.choose_spec (⟨x, rfl⟩ : ofCoord basisO2 x ∈ O2))
  map_add' a b := ofCoord_O2_injective (by
    rw [ofCoord_add, Classical.choose_spec a.2, Classical.choose_spec b.2,
      Classical.choose_spec (a + b).2]; rfl)

private lemma algHom_of_emb_O2 {D : ℤ} (_hD_neg : D < 0) (x : embSet basisO2 D) :
    let q := ofCoord basisO2 x.1
    let δ := (2 : ℚ) • q - ((D : ℚ) : B11)
    δ * δ = ((D : ℚ) : B11) ∧ algHomOfSq δ (by
      have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
      have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
      rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, hq']
      ext <;> simp <;> ring) (omegaD D) = q := by
  intro q δ
  have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
  have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
    calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
          ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
      _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
  have hsq : δ * δ = ((D : ℚ) : B11) := by
    dsimp [δ]
    rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hq']
    ext <;> simp <;> ring
  refine ⟨hsq, ?_⟩
  rw [algHomOfSq_omegaD]
  dsimp [δ]
  ext <;> simp; ring

private noncomputable def embSetO2Equiv {D : ℤ} (_hD_neg : D < 0) :
    embSet basisO2 D ≃ { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O2 } where
  toFun x := ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 - ((D : ℚ) : B11))
    (algHom_of_emb_O2 _hD_neg x).1, by
      rw [(algHom_of_emb_O2 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩
  invFun φ := ⟨coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩, by
    unfold embSet
    simp only [Set.mem_ofPred_eq]
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
        φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩
  left_inv x := by
    ext1; apply ofCoord_O2_injective
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 -
          ((D : ℚ) : B11)) (algHom_of_emb_O2 _hD_neg x).1 (omegaD D),
          by rw [(algHom_of_emb_O2 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩) =
        algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 - ((D : ℚ) : B11))
          (algHom_of_emb_O2 _hD_neg x).1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply _)
    rw [hmem, algHomOfSq_omegaD]
    ext <;> simp; ring
  right_inv φ := by
    ext1
    apply AlgHom.ext; intro z
    have hz : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
        (2 * z.im) • (omegaD D - algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) ((D : ℚ) / 2)) := by
      change z = ⟨z.re, 0⟩ + (2 * z.im) • (omegaD D - ⟨(D : ℚ) / 2, 0⟩)
      ext <;> simp [omegaD]; ring
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have h_om : algHomOfSq ((2 : ℚ) • ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) -
        ((D : ℚ) : B11)) (algHom_of_emb_O2 _hD_neg ⟨coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩, by
          unfold embSet; simp only [Set.mem_ofPred_eq]
          have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
              φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩).1
        (omegaD D) = φ.1 (omegaD D) := by
      rw [algHomOfSq_omegaD, hmem]
      ext <;> simp; ring
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_add, map_sub, map_smul, AlgHom.commutes, h_om]

/-- The element `j` of norm 11 normalizing both `O₁` and `O₂`. -/
def j11 : B11 := ⟨0, 0, 1, 0⟩

lemma j11_sq : j11 * j11 = (⟨-11, 0, 0, 0⟩ : B11) := by
  ext <;> simp [j11]

lemma nrd_j11 : nrd j11 = 11 := by
  simp [nrd, j11]

lemma j11_mem_O1 : j11 ∈ O1 := ⟨![-1, 0, 2, 0], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1]⟩

lemma j11_mem_O2 : j11 ∈ O2 :=
  ⟨![0, -1, 1, 1], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O2] <;> norm_num⟩

noncomputable def j11ConjHom : B11 →ₐ[ℚ] B11 where
  toFun x := (-1 / 11 : ℚ) • (j11 * x * j11)
  map_one' := by rw [mul_one, j11_sq]; ext <;> simp
  map_mul' x y := by
    have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
    have h1 : j11 * (x * y) * j11 = (-1 / 11 : ℚ) • ((j11 * x * j11) * (j11 * y * j11)) := by
      calc j11 * (x * y) * j11
          = (-1 / 11 : ℚ) • (j11 * x * ((-11 : ℚ) • (1 : B11)) * y * j11) := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_one, mul_assoc]
              norm_num
        _ = (-1 / 11 : ℚ) • ((j11 * x * j11) * (j11 * y * j11)) := by
              rw [← hsq]; simp only [mul_assoc]
    rw [h1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul, smul_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_one, j11_sq, smul_smul]
    ext <;> simp; ring

noncomputable def j11Conj : B11 ≃ₐ[ℚ] B11 :=
  AlgEquiv.ofAlgHom j11ConjHom j11ConjHom
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, j11ConjHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
      calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
          = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
              simp only [mul_assoc]; congr 1; norm_num
        _ = x := by
              rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
                smul_smul]
              norm_num)
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, j11ConjHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
      calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
          = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
              simp only [mul_assoc]; congr 1; norm_num
        _ = x := by
              rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
                smul_smul]
              norm_num)

lemma j11Conj_O1 {x : B11} (hx : x ∈ O1) : j11Conj x ∈ O1 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0, -v 1, v 2, -v 3], ?_⟩
  change ofCoord basisO1 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisO1 v * j11)
  ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1] <;> ring

lemma j11Conj_O2 {x : B11} (hx : x ∈ O2) : j11Conj x ∈ O2 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0 - v 1 - v 2, -v 1 - v 2 - v 3, v 3, v 2], ?_⟩
  change ofCoord basisO2 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisO2 v * j11)
  ext <;> (simp [j11, TauTrack.GrossZagier.ofCoord_O2]; ring)

lemma centralizer_K_in_B11 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) {z : B11}
    (hz : z * φ ⟨0, 1⟩ = φ ⟨0, 1⟩ * z) : z ∈ Set.range φ :=
  QuadFieldConj.centralizer_K_in_quat (by norm_num) (by norm_num) hD_neg φ hz

private lemma nrd_ne_eleven {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 11 = -1)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    α.re ^ 2 - (D : ℚ) * α.im ^ 2 ≠ 11 := by
  intro h
  have hleg : legendreSym 11 D = -1 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact chiD_eval_eq_legendreSym hD_fund (by decide) hchi
  have hnotsq : ¬ IsSquare (D : ZMod 11) := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (legendreSym.eq_neg_one_iff 11).mp hleg
  let M : ℕ := α.re.den * α.im.den
  have hM0 : M ≠ 0 := Nat.mul_ne_zero α.re.den_nz α.im.den_nz
  let x : ℤ := α.re.num * α.im.den
  let y : ℤ := α.im.num * α.re.den
  let z : ℤ := M
  have hrat : ((x : ℚ) / z) ^ 2 - (D : ℚ) * ((y : ℚ) / z) ^ 2 = 11 := by
    have ha : α.re = (x : ℚ) / z := by
      simp only [x, z, M]
      have hare : α.re = (α.re.num : ℚ) / (α.re.den : ℚ) := (Rat.num_div_den α.re).symm
      conv_lhs => rw [hare]
      push_cast
      have : (α.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.im.den_nz
      field_simp [this]
    have hb : α.im = (y : ℚ) / z := by
      simp only [y, z, M]
      have haim : α.im = (α.im.num : ℚ) / (α.im.den : ℚ) := (Rat.num_div_den α.im).symm
      conv_lhs => rw [haim]
      push_cast
      have : (α.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.re.den_nz
      field_simp [this]
    rw [← ha, ← hb, h]
  have hz0 : z ≠ 0 := Int.natCast_ne_zero.mpr hM0
  have hint : x ^ 2 - D * y ^ 2 = 11 * z ^ 2 := by
    have hz0q : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
    have hq : ((x ^ 2 - D * y ^ 2 : ℤ) : ℚ) = ((11 * z ^ 2 : ℤ) : ℚ) := by
      field_simp [hz0q] at hrat
      push_cast
      linarith
    exact_mod_cast hq
  clear h hrat
  have hmain : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → z ≠ 0 → x ^ 2 - D * y ^ 2 = 11 * z ^ 2 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y z hn hz0 hint
      by_cases hxy : (11 : ℤ) ∣ x ∧ (11 : ℤ) ∣ y
      · rcases hxy with ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩
        have hz2 : (11 : ℤ) ∣ z ^ 2 := ⟨x' ^ 2 - D * y' ^ 2, by linarith⟩
        have hz11 : (11 : ℤ) ∣ z := by
          have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
          exact hp.dvd_of_dvd_pow hz2
        obtain ⟨z', rfl⟩ := hz11
        have hz'0 : z' ≠ 0 := by intro h0; subst h0; simp at hz0
        have hlt : z'.natAbs < n := by
          rw [← hn, Int.natAbs_mul]
          have h11abs : (11 : ℤ).natAbs = 11 := by decide
          rw [h11abs]
          have : 0 < z'.natAbs := Int.natAbs_pos.mpr hz'0
          omega
        exact ih z'.natAbs hlt x' y' z' rfl hz'0 (by linarith)
      · have hmod : (x : ZMod 11) ^ 2 = (D : ZMod 11) * (y : ZMod 11) ^ 2 := by
          have h1 := congrArg (Int.cast : ℤ → ZMod 11) hint
          push_cast at h1
          have h11 : (11 : ZMod 11) = 0 := by decide
          rw [h11, zero_mul] at h1
          exact sub_eq_zero.mp h1
        have hy0 : (y : ZMod 11) ≠ 0 := by
          intro hy
          rw [hy, zero_pow (by decide), mul_zero] at hmod
          have hx0 : (x : ZMod 11) = 0 := sq_eq_zero_iff.mp hmod
          have h11x : (11 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp hx0
          have h11y : (11 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mp hy
          exact hxy ⟨h11x, h11y⟩
        apply hnotsq
        refine ⟨(x : ZMod 11) * (y : ZMod 11)⁻¹, ?_⟩
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        calc (D : ZMod 11) = (x : ZMod 11) ^ 2 * ((y : ZMod 11) ^ 2)⁻¹ := by
              rw [hmod, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy0), mul_one]
          _ = ((x : ZMod 11) * (y : ZMod 11)⁻¹) * ((x : ZMod 11) * (y : ZMod 11)⁻¹) := by
              ring
  exact hmain z.natAbs x y z rfl hz0 hint

lemma exists_base_emb_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 11 = -1) :
    ∃ (i₀ : Bool) (φ₀ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11),
      (if i₀ then φ₀ (omegaD D) ∈ O2 else φ₀ (omegaD D) ∈ O1) := by
  obtain ⟨δ₀, hδ₀_re, hδ₀_nrd⟩ := exists_pure_im_nrd_eq_B11 hD_neg hD_fund hchi
  have hδ₀_sq : δ₀ * δ₀ = ((D : ℚ) : B11) := by
    have hmul := mul_star_eq_nrd δ₀
    have hst : star δ₀ = -δ₀ := by ext <;> simp [hδ₀_re]
    rw [hst, mul_neg, hδ₀_nrd] at hmul
    have h1 := congrArg Neg.neg hmul
    simp only [neg_neg] at h1
    rw [h1]
    ext <;> simp
  let φ_raw := algHomOfSq δ₀ hδ₀_sq
  let w := φ_raw (omegaD D)
  have hw_sq : w * w - (D : ℚ) • w +
      (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := by
    have h1 := congrArg φ_raw (omegaD_sq D)
    rw [map_zero, map_add, map_sub, map_mul, map_smul] at h1
    have hc : φ_raw (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) =
        (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rwa [hc] at h1
  let d : ℕ := w.re.den * w.imI.den * w.imJ.den * w.imK.den
  let M : ℕ := 2 * d
  have hM0 : M ≠ 0 := by
    have h1 := w.re.den_nz
    have h2 := w.imI.den_nz
    have h3 := w.imJ.den_nz
    have h4 := w.imK.den_nz
    positivity
  have hMw : (M : ℚ) • w ∈ O1 := by
    have hmul : ∀ (q : ℚ) (k : ℕ), k ∣ d → ∃ z : ℤ, (q.den : ℕ) = k → (M : ℚ) * q = 2 * (z : ℚ) := by
      intro q k hk
      refine ⟨(d / k : ℕ) * q.num, fun hqk ↦ ?_⟩
      have hd_eq : d = (d / k) * q.den := by rw [hqk]; exact (Nat.div_mul_cancel hk).symm
      have hq' : (q.den : ℚ) * q = q.num := by
        have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        conv_lhs => rhs; rw [hq_eq]
        have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        field_simp [this]
      calc (M : ℚ) * q = 2 * ((d : ℚ) * q) := by simp only [M, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = 2 * (((d / k : ℕ) : ℚ) * ((q.den : ℚ) * q)) := by
              conv_lhs => rw [hd_eq]
              simp only [Nat.cast_mul]
              ring
        _ = 2 * (((((d / k : ℕ) : ℤ) * q.num : ℤ) : ℚ)) := by
              rw [hq']; simp only [Int.cast_mul, Int.cast_natCast]
    obtain ⟨z0, hz0⟩ := hmul w.re w.re.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    obtain ⟨z1, hz1⟩ := hmul w.imI w.imI.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    obtain ⟨z2, hz2⟩ := hmul w.imJ w.imJ.den (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    obtain ⟨z3, hz3⟩ := hmul w.imK w.imK.den (dvd_mul_left _ _)
    have h0 := hz0 rfl
    have h1 := hz1 rfl
    have h2 := hz2 rfl
    have h3 := hz3 rfl
    refine ⟨![2 * z0 - 2 * z2, 2 * z1 - 2 * z3, 4 * z2, 4 * z3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, h0, h1, h2, h3] <;> ring
  have hdvd4 : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, _⟩ | ⟨_, _⟩
    · have : D = 4 * (D / 4) + 1 := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
    · have : D = 4 * (D / 4) := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
  let c : ℤ := (D ^ 2 - D) / 4
  have hc : (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
    have : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd4
    exact_mod_cast (by linarith [show (4 : ℚ) * (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) by exact_mod_cast this] :
      (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4)
  let L : AddSubgroup B11 :=
    { carrier := { z : B11 | ∃ a b : B11, a ∈ O1 ∧ b ∈ O1 ∧ z = (M : ℚ) • a + b * ((M : ℚ) • w) }
      zero_mem' := ⟨0, 0, O1.zero_mem, O1.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, O1.add_mem ha₁ ha₂, O1.add_mem hb₁ hb₂, ?_⟩
        rw [smul_add, add_mul]; abel
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        refine ⟨-a, -b, O1.neg_mem ha, O1.neg_mem hb, ?_⟩
        rw [smul_neg, neg_mul]; abel }
  have hL_le : L ≤ O1.toAddSubgroup := by
    rintro z ⟨a, b, ha, hb, rfl⟩
    have hMa : (M : ℚ) • a ∈ O1 := by
      rw [show (M : ℚ) • a = (M : ℤ) • a by ext <;> simp]
      exact O1.toAddSubgroup.zsmul_mem ha M
    exact O1.add_mem hMa (O1.mul_mem hb hMw)
  have hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L := by
    rintro r hr z ⟨a, b, ha, hb, rfl⟩
    refine ⟨r * a, r * b, O1.mul_mem hr ha, O1.mul_mem hr hb, ?_⟩
    rw [mul_add, Algebra.mul_smul_comm, mul_assoc]
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have h1 : (M : ℚ) • (1 : B11) ∈ L := ⟨1, 0, O1.one_mem, O1.zero_mem, by simp⟩
    rw [hbot] at h1
    have hM0q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hre := congrArg QuaternionAlgebra.re h1
    simp [hM0q] at hre
  have hL_w : ∀ z ∈ L, z * w ∈ L := by
    rintro z ⟨a, b, ha, hb, rfl⟩
    have hww : w * w = (D : ℚ) • w - (c : ℚ) • (1 : B11) := by
      have hsub : w * w = (D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc w * w = (w * w - (D : ℚ) • w + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hw_sq, zero_add]
      rw [hsub, ← hc]
      ext <;> simp
    refine ⟨-(c : ℤ) • b, a + (D : ℤ) • b, O1.toAddSubgroup.zsmul_mem hb (-c),
      O1.add_mem ha (O1.toAddSubgroup.zsmul_mem hb D), ?_⟩
    have h1 : b * ((M : ℚ) • w) * w = (M : ℚ) • (b * (w * w)) := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    have h2 : (M : ℚ) • (b * ((D : ℚ) • w - (c : ℚ) • (1 : B11))) =
        ((D : ℤ) • b) * ((M : ℚ) • w) + (M : ℚ) • (-(c : ℤ) • b) := by
      ext <;> simp <;> ring
    rw [add_mul, h1, hww, h2, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    ext <;> simp <;> ring
  rcases leftIdeal_O1_two_classes L hL_le hL_mul hL_ne with ⟨x, hx, hLx⟩ | ⟨x, hx, hLx⟩
  · refine ⟨false, (conjB11 hx).toAlgHom.comp φ_raw, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, AlgHom.coe_comp,
      Function.comp_apply, AlgEquiv.coe_toAlgHom]
    have hx_mem : x ∈ L := by
      rw [hLx]; exact ⟨1, O1.one_mem, one_mul x⟩
    have hxw_mem : x * w ∈ L := hL_w x hx_mem
    rw [hLx] at hxw_mem
    obtain ⟨r, hr, hrx⟩ := hxw_mem
    dsimp [AddMonoidHom.mulRight] at hrx
    change x * w * invB11 x ∈ O1
    rw [← hrx, mul_assoc, mul_invB11 hx, mul_one]
    exact hr
  · refine ⟨true, (conjB11 hx).toAlgHom.comp φ_raw, ?_⟩
    simp only [↓reduceIte, AlgHom.coe_comp, Function.comp_apply,
      AlgEquiv.coe_toAlgHom]
    rw [← mul_mem_I12_11_iff_mem_O2]
    intro a ha
    have hax_mem : a * x ∈ L := by
      rw [hLx]; exact ⟨a, ha, rfl⟩
    have haxw_mem : a * x * w ∈ L := hL_w (a * x) hax_mem
    rw [hLx] at haxw_mem
    obtain ⟨a', ha', ha'x⟩ := haxw_mem
    dsimp [AddMonoidHom.mulRight] at ha'x
    change a * (x * w * invB11 x) ∈ I12_11
    have heq : a * (x * w * invB11 x) = (a * x * w) * invB11 x := by simp only [mul_assoc]
    rw [heq, ← ha'x, mul_assoc, mul_invB11 hx, mul_one]
    exact ha'

noncomputable def coordI12_11Equiv : (Fin 4 → ℤ) ≃+ I12_11 where
  toFun v := ⟨ofCoord basisI12_11 v, ⟨v, rfl⟩⟩
  invFun x := Classical.choose x.2
  left_inv v :=
    ofCoord_I12_11_injective
      (Classical.choose_spec (⟨v, rfl⟩ : ∃ w, ofCoord basisI12_11 w = ofCoord basisI12_11 v))
  right_inv x := Subtype.ext (Classical.choose_spec x.2)
  map_add' u v := by
    ext1
    change ofCoord basisI12_11 (u + v) = ofCoord basisI12_11 u + ofCoord basisI12_11 v
    ext <;> simp [ofCoord_I12_11] <;> ring

def R11 (i : Bool) : AddSubgroup B11 := if i then I12_11 else O1.toAddSubgroup

def O11 (i : Bool) : Subring B11 := if i then O2 else O1

lemma R11_le_O1 (i : Bool) : R11 i ≤ O1.toAddSubgroup := by
  cases i
  · exact le_rfl
  · exact I12_11_le_O1

lemma R11_mul_left_O1 (i : Bool) {r x : B11} (hr : r ∈ O1) (hx : x ∈ R11 i) :
    r * x ∈ R11 i := by
  cases i
  · exact O1.mul_mem hr hx
  · exact O1_mul_mem_I12_11 hr hx

lemma mul_mem_R11_iff (i : Bool) (y : B11) :
    (∀ a ∈ R11 i, a * y ∈ R11 i) ↔ y ∈ O11 i := by
  cases i
  · constructor
    · intro h; simpa [R11, O11] using h 1 O1.one_mem
    · intro hy a ha; exact O1.mul_mem ha hy
  · exact mul_mem_I12_11_iff_mem_O2 y

noncomputable def coordR11Equiv (i : Bool) : (Fin 4 → ℤ) ≃+ R11 i :=
  match i with
  | false => coordO1Equiv
  | true => coordI12_11Equiv

def idealProd11 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : AddSubgroup B11 :=
  AddSubgroup.closure { w : B11 | ∃ z ∈ L, ∃ α ∈ 𝔞, w = z * φ (α : _) }

lemma idealProd11_le {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : idealProd11 φ L 𝔞 ≤ L := by
  rw [idealProd11, AddSubgroup.closure_le]
  rintro _ ⟨z, hz, α, _, rfl⟩
  exact hLK α z hz

lemma idealProd11_mul_left {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLO : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ r ∈ O1, ∀ w ∈ idealProd11 φ L 𝔞, r * w ∈ idealProd11 φ L 𝔞 := by
  intro r hr w hw
  induction hw using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * z, hLO r hr z hz, α, hα, by rw [mul_assoc]⟩
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg]; exact AddSubgroup.neg_mem _ hx

lemma idealProd11_mul_K {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ w ∈ idealProd11 φ L 𝔞,
      w * φ (β : _) ∈ idealProd11 φ L 𝔞 := by
  intro β w hw
  induction hw using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    refine AddSubgroup.subset_closure ⟨z, hz, α * β, 𝔞.mul_mem_right β hα, ?_⟩
    rw [mul_assoc, ← map_mul]
    rfl
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx

lemma idealProd11_top {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L) :
    idealProd11 φ L ⊤ = L := by
  refine le_antisymm (idealProd11_le φ hLK ⊤) (fun z hz ↦ ?_)
  exact AddSubgroup.subset_closure ⟨z, hz, 1, Submodule.mem_top, by simp⟩

lemma idealProd11_mul_ideal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    idealProd11 φ (idealProd11 φ L 𝔞) 𝔟 = idealProd11 φ L (𝔞 * 𝔟) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨w, hw, β, hβ, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨z, hz, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨z, hz, α * β, Ideal.mul_mem_mul hα hβ, ?_⟩
      rw [mul_assoc, ← map_mul]; rfl
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, γ, hγ, rfl⟩
    refine Submodule.mul_induction_on hγ (fun α hα β hβ ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine AddSubgroup.subset_closure
        ⟨z * φ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, β, hβ, ?_⟩
      rw [mul_assoc, ← map_mul]; rfl
    · change z * φ ((x : _) + (y : _)) ∈ _
      rw [map_add, mul_add]
      exact AddSubgroup.add_mem _ hx hy

lemma relIndex_pos_of_ne_bot_11 (i : Bool) {L : AddSubgroup B11} (hL_le : L ≤ R11 i)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥) :
    0 < L.relIndex (R11 i) := by
  have hne : ∃ z ∈ L, z ≠ 0 := by
    by_contra h
    push Not at h
    apply hL_ne
    ext z; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hz ↦ h z hz, fun hz ↦ hz ▸ L.zero_mem⟩
  obtain ⟨z, hzL, hz0⟩ := hne
  have hzO1 : z ∈ O1 := R11_le_O1 i (hL_le hzL)
  obtain ⟨vz, hvz⟩ := hzO1
  have hstar_O1 : star z ∈ O1 := by
    refine ⟨![vz 0 + vz 2, -vz 1, -vz 2, -vz 3], ?_⟩
    rw [← hvz]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hnrd_pos : 0 < nrd z := nrd_pos_B11 hz0
  have hnrd_int : ∃ m : ℤ, (m : ℚ) = nrd z ∧ 0 < m := by
    refine ⟨(vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2), ?_, ?_⟩
    · rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    · have hq : ((vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2 : ℤ) : ℚ) = nrd z := by
        rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      exact_mod_cast hq.symm ▸ hnrd_pos
  obtain ⟨m, hm, hm0⟩ := hnrd_int
  have hm_mem : ((m : ℚ) : B11) ∈ L := by
    have hmul : star z * z = ⟨nrd z, 0, 0, 0⟩ := by
      ext <;> simp [nrd] <;> ring
    rw [hm]
    change (⟨nrd z, 0, 0, 0⟩ : B11) ∈ L
    rw [← hmul]
    exact hL_mul (star z) hstar_O1 z hzL
  have hm_R11 : ∀ x ∈ R11 i, (m : ℤ) • x ∈ L := by
    intro x hx
    have hxO1 : x ∈ O1 := R11_le_O1 i hx
    have heq : (m : ℤ) • x = x * ((m : ℚ) : B11) := by
      ext <;> simp <;> ring
    rw [heq]
    exact hL_mul x hxO1 _ hm_mem
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0.ne'
  have : NeZero m.natAbs := ⟨hm_pos.ne'⟩
  let f : (Fin 4 → ZMod m.natAbs) → (R11 i ⧸ L.addSubgroupOf (R11 i)) := fun v ↦
    QuotientAddGroup.mk (coordR11Equiv i (fun k ↦ ((v k).val : ℤ)))
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c := (coordR11Equiv i).symm x
    refine ⟨fun k ↦ (c k : ZMod m.natAbs), ?_⟩
    dsimp only [f]
    rw [QuotientAddGroup.eq]
    have hdiff : ∃ y : R11 i, -coordR11Equiv i (fun k ↦ (((c k : ZMod m.natAbs).val : ℤ))) + x = m • y := by
      have hdvd : ∀ k : Fin 4, m ∣ (c k - ((c k : ZMod m.natAbs).val : ℤ)) := by
        intro k
        rw [← Int.natAbs_of_nonneg hm0.le, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      refine ⟨coordR11Equiv i (fun k ↦ (c k - ((c k : ZMod m.natAbs).val : ℤ)) / m), ?_⟩
      apply (coordR11Equiv i).symm.injective
      rw [map_add, map_neg, map_zsmul, (coordR11Equiv i).symm_apply_apply,
        (coordR11Equiv i).symm_apply_apply]
      ext k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linarith [Int.mul_ediv_cancel' (hdvd k)]
    obtain ⟨y, hy⟩ := hdiff
    change (-coordR11Equiv i (fun k ↦ (((c k : ZMod m.natAbs).val : ℤ))) + x : R11 i).1 ∈ L
    rw [hy]
    exact hm_R11 y.1 y.2
  have : Finite (R11 i ⧸ L.addSubgroupOf (R11 i)) := Finite.of_surjective f hf
  exact Nat.pos_of_ne_zero (@AddSubgroup.index_ne_zero_of_finite _ _ _ this)

lemma algHom_mem_O11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Bool)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : φ (α : _) ∈ O11 i := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  change φ α.1 ∈ O11 i
  rw [hmn, map_add, map_mul, map_intCast, map_intCast]
  exact (O11 i).add_mem (intCast_mem (O11 i) m) ((O11 i).mul_mem (intCast_mem (O11 i) n) hφ)

lemma isIntegral_O11 (i : Bool) {y : B11} (hy : y ∈ O11 i) : IsIntegral ℤ y := by
  have hO1 : ∀ z ∈ O1, IsIntegral ℤ z := by
    rintro z ⟨v, rfl⟩
    let tr_z : ℤ := 2 * v 0 + v 2
    let nr_z : ℤ := v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z), ?_, ?_⟩
    · have hdeg : (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z).degree ≤ 1 := by
        compute_degree!
      exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul_X,
        Polynomial.eval₂_C]
      have hre2 : 2 * (ofCoord basisO1 v).re = tr_z := by
        simp [TauTrack.GrossZagier.ofCoord_O1, tr_z]; ring
      have hnr2 : nrd (ofCoord basisO1 v) = nr_z := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1, nr_z]; ring
      have hsq : ofCoord basisO1 v ^ 2 =
          ((2 * (ofCoord basisO1 v).re) • ofCoord basisO1 v) -
            ((nrd (ofCoord basisO1 v) : ℚ) : B11) := by
        rw [sq, mul_self_eq]
      rw [hsq, hre2, hnr2]
      ext <;> simp
  have hO2 : ∀ z ∈ O2, IsIntegral ℤ z := by
    rintro z ⟨v, rfl⟩
    let tr_z : ℤ := 2 * v 0 - v 1 - v 2
    let nr_z : ℤ := v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z), ?_, ?_⟩
    · have hdeg : (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z).degree ≤ 1 := by
        compute_degree!
      exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul_X,
        Polynomial.eval₂_C]
      have hre2 : 2 * (ofCoord basisO2 v).re = tr_z := by
        simp [TauTrack.GrossZagier.ofCoord_O2, tr_z]; ring
      have hnr2 : nrd (ofCoord basisO2 v) = nr_z := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2, nr_z]; ring
      have hsq : ofCoord basisO2 v ^ 2 =
          ((2 * (ofCoord basisO2 v).re) • ofCoord basisO2 v) -
            ((nrd (ofCoord basisO2 v) : ℚ) : B11) := by
        rw [sq, mul_self_eq]
      rw [hsq, hre2, hnr2]
      ext <;> simp
  cases i
  · exact hO1 y hy
  · exact hO2 y hy

private lemma exists_prime_ideal_dvd_11_case2 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L₂ : AddSubgroup B11} (hL₂_le : L₂ ≤ R11 i₁)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    {p : ℕ} [Fact p.Prime] (π : R11 i₁ →+ (Fin 4 → ZMod p))
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ x : R11 i₁, π x = 0 ↔ ∃ y : R11 i₁, x = (p : ℤ) • y)
    (hπ_smul : ∀ (c : ZMod p) (x : R11 i₁), c • π x = π ((c.val : ℤ) • x))
    (W : Submodule (ZMod p) (Fin 4 → ZMod p))
    (hW_def : ∀ v, v ∈ W ↔ ∃ x : R11 i₁, x.1 ∈ L₂ ∧ π x = v)
    (ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hρ_surj : Function.Surjective ρ)
    (matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p))
    (hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : O1), ρ r = M → ∀ x : R11 i₁,
      matAct M (π x) = π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩)
    (hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W)
    (hW2 : Module.finrank (ZMod p) W = 2) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd11 φ₁ (R11 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)) = 4 := by
    simp
  let S := (Fin 4 → ZMod p) ⧸ W
  have hS_dim : Module.finrank (ZMod p) S = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank W
    simp only [Module.finrank_pi, Fintype.card_fin, hW2] at hq
    dsimp only [S]
    omega
  let sAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) S :=
    { toFun := fun M ↦ W.mapQ W (matAct M) (fun v hv ↦ hW_inv M v hv)
      map_one' := by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_mul' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_zero' := by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_add' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp }
  let S11 : Submodule (ZMod p) S := (⊤ : Submodule (ZMod p) S).map (sAct e11)
  have hS11_dim : Module.finrank (ZMod p) S11 = 1 := by
    have h := mat2_submodule_finrank sAct ⊤ (fun _ _ _ ↦ Submodule.mem_top)
    rw [finrank_top, hS_dim] at h
    dsimp only [S11, e11]
    omega
  have hS11_ne : S11 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hS11_dim
    omega
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS11_ne
  have hS11_span : ∀ s ∈ S11, ∃ c : ZMod p, s = c • s₀ := by
    intro s hs
    have hspan : Submodule.span (ZMod p) {s₀} = S11 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs₀_mem)
      · rw [finrank_span_singleton hs₀_ne, hS11_dim]
    rw [← hspan, Submodule.mem_span_singleton] at hs
    rcases hs with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  let R_mul (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : R11 i₁) : R11 i₁ :=
    ⟨x.1 * φ₁ (α : _), (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) x.1 x.2⟩
  let R_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (v : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
    π (R_mul α (Classical.choose (hπ_surj v)))
  have hR_eq : ∀ (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : R11 i₁),
      R_fun α (π x) = π (R_mul α x) := by
    intro α x
    dsimp only [R_fun]
    set x₀ := Classical.choose (hπ_surj (π x))
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp (by rw [map_sub, hx₀, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hdiff : R_mul α x₀ - R_mul α x = (p : ℤ) • R_mul α x' := by
      ext1
      have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change x₀.1 * φ₁ (α : _) - x.1 * φ₁ (α : _) = (p : ℤ) • (x'.1 * φ₁ (α : _))
      rw [← sub_mul, hx'1, smul_mul_assoc]
    rw [hdiff]
    exact (hπ_ker _).mpr ⟨_, rfl⟩
  let R_lin (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
    { toFun := R_fun α
      map_add' := fun u v ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj u
        obtain ⟨y, rfl⟩ := hπ_surj v
        rw [← map_add, hR_eq, hR_eq, hR_eq, ← map_add]
        congr 1; ext1; exact add_mul x.1 y.1 _
      map_smul' := fun c u ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj u
        rw [RingHom.id_apply, hπ_smul, hR_eq, hR_eq]
        have heq : R_mul α ((c.val : ℤ) • x) = (c.val : ℤ) • R_mul α x := by
          ext1; change ((c.val : ℤ) • x.1) * φ₁ (α : _) = (c.val : ℤ) • (x.1 * φ₁ (α : _))
          rw [smul_mul_assoc]
        rw [heq, ← hπ_smul] }
  have hR_W : ∀ α, ∀ v ∈ W, R_lin α v ∈ W := by
    intro α v hv
    obtain ⟨x, hxL, rfl⟩ := (hW_def v).mp hv
    change R_fun α (π x) ∈ W
    rw [hR_eq]
    exact (hW_def _).mpr ⟨_, hL₂_K α x.1 hxL, rfl⟩
  have hR_comm : ∀ α M v, R_lin α (matAct M v) = matAct M (R_lin α v) := by
    intro α M v
    obtain ⟨x, rfl⟩ := hπ_surj v
    obtain ⟨r, hr⟩ := hρ_surj M
    change R_fun α (matAct M (π x)) = matAct M (R_fun α (π x))
    rw [hmatAct_eq M r hr x, hR_eq α _, hR_eq α x, hmatAct_eq M r hr _]
    congr 1; ext1; exact mul_assoc r.1 x.1 _
  let R_quot (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : S →ₗ[ZMod p] S :=
    W.mapQ W (R_lin α) (hR_W α)
  have hRq_comm : ∀ α M s, R_quot α (sAct M s) = sAct M (R_quot α s) := by
    intro α M s
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
    simp only [R_quot, sAct, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    erw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    rw [hR_comm]
  have hRq_S11 : ∀ α, R_quot α s₀ ∈ S11 := by
    intro α
    rcases hs₀_mem with ⟨s, _, rfl⟩
    refine ⟨R_quot α s, Submodule.mem_top, ?_⟩
    exact (hRq_comm α e11 s).symm
  let ψ_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : ZMod p :=
    Classical.choose (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hψ_s0 : ∀ α, R_quot α s₀ = ψ_fun α • s₀ := fun α ↦
    Classical.choose_spec (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hRq_all : ∀ α (s : S), R_quot α s = ψ_fun α • s := by
    intro α s
    let e22 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 0, 1]
    let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
    let e21 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
    have he_sum : e11 + e22 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22]
    have he21_12 : e21 * e12 = e22 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
    have hs1 : sAct e11 s ∈ S11 := ⟨s, Submodule.mem_top, rfl⟩
    have hs2 : sAct e12 s ∈ S11 := by
      refine ⟨sAct e12 s, Submodule.mem_top, ?_⟩
      rw [← mul_apply_eq_comp, ← map_mul sAct]
      have he11_12 : e11 * e12 = e12 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he11_12]
    obtain ⟨c₁, hc₁⟩ := hS11_span _ hs1
    obtain ⟨c₂, hc₂⟩ := hS11_span _ hs2
    have hs_eq : s = c₁ • s₀ + c₂ • sAct e21 s₀ := by
      calc s = sAct 1 s := by rw [map_one]; rfl
        _ = sAct (e11 + e22) s := by rw [he_sum]
        _ = sAct e11 s + sAct (e21 * e12) s := by rw [map_add, he21_12]; rfl
        _ = c₁ • s₀ + sAct e21 (c₂ • s₀) := by rw [hc₁, map_mul]; simp [hc₂]
        _ = c₁ • s₀ + c₂ • sAct e21 s₀ := by rw [map_smul]
    conv_lhs => rw [hs_eq]
    rw [map_add, map_smul, map_smul, hψ_s0, hRq_comm, hψ_s0, map_smul]
    conv_rhs => rw [hs_eq]
    rw [smul_add, smul_comm c₁ (ψ_fun α), smul_comm c₂ (ψ_fun α)]
  let ψ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) →+* ZMod p :=
    { toFun := ψ_fun
      map_one' := by
        have h1 : R_quot 1 s₀ = s₀ := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply]
          congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun 1 (π x) = π x; rw [hR_eq]
          congr 1; ext1; change x.1 * φ₁ 1 = x.1; rw [map_one, mul_one]
        have h2 : (ψ_fun 1 - 1) • s₀ = 0 := by
          rw [sub_smul, one_smul, ← hψ_s0, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne)
      map_mul' := fun α β ↦ by
        have hmul : R_quot (α * β) s₀ = R_quot β (R_quot α s₀) := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply, Submodule.mapQ_apply]
          congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun (α * β) (π x) = R_fun β (R_fun α (π x))
          rw [hR_eq (α * β), hR_eq α, hR_eq β]
          congr 1; ext1
          change x.1 * φ₁ ((α : _) * (β : _)) = (x.1 * φ₁ (α : _)) * φ₁ (β : _)
          rw [map_mul, mul_assoc]
        have h2 : (ψ_fun (α * β) - ψ_fun α * ψ_fun β) • s₀ = 0 := by
          rw [sub_smul, ← hψ_s0, hmul, hψ_s0, map_smul, hψ_s0, smul_smul, mul_comm (ψ_fun α), sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne)
      map_zero' := by
        have h0 : R_quot 0 s₀ = 0 := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply]
          rw [← map_zero W.mkQ]; congr 1
          obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun 0 (π x) = 0; rw [hR_eq]
          have : R_mul 0 x = 0 := by ext1; change x.1 * φ₁ 0 = 0; rw [map_zero, mul_zero]
          rw [this, map_zero]
        have h2 : ψ_fun 0 • s₀ = 0 := by rw [← hψ_s0, h0]
        exact (smul_eq_zero.mp h2).resolve_right hs₀_ne
      map_add' := fun α β ↦ by
        have hadd : R_quot (α + β) s₀ = R_quot α s₀ + R_quot β s₀ := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]
          erw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
          rw [← Submodule.Quotient.mk_add]; congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun (α + β) (π x) = R_fun α (π x) + R_fun β (π x)
          rw [hR_eq, hR_eq, hR_eq, ← map_add]
          congr 1; ext1
          change x.1 * φ₁ ((α : _) + (β : _)) = x.1 * φ₁ (α : _) + x.1 * φ₁ (β : _)
          rw [map_add, mul_add]
        have h2 : (ψ_fun (α + β) - (ψ_fun α + ψ_fun β)) • s₀ = 0 := by
          rw [sub_smul, add_smul, ← hψ_s0, ← hψ_s0, ← hψ_s0, hadd, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne) }
  let 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := RingHom.ker ψ
  have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_intCast]; simp
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
    have hre := congrArg QuadraticAlgebra.re hp0
    simp at hre
    exact hp_prime.ne_zero hre
  let L_ideal := idealProd11 φ₁ (R11 i₁) 𝔭
  have hL_ideal_le : L_ideal ≤ R11 i₁ := idealProd11_le φ₁
    (fun α z hz ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz) 𝔭
  let W_ideal : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : R11 i₁, x.1 ∈ L_ideal ∧ π x = v }
      zero_mem' := ⟨0, L_ideal.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, L_ideal.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨(c.val : ℤ) • x, L_ideal.zsmul_mem hx _, ?_⟩
        rw [← hπ_smul] }
  have hW_ideal_le : W_ideal ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : ∀ w ∈ L_ideal, ∀ hw : w ∈ R11 i₁, π ⟨w, hw⟩ ∈ W := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨z, hz, α, hα, rfl⟩
        intro hw'
        have hmem : π ⟨z * φ₁ (α : _), hw'⟩ = R_lin α (π ⟨z, hz⟩) := by
          change π (R_mul α ⟨z, hz⟩) = R_fun α (π ⟨z, hz⟩)
          exact (hR_eq α ⟨z, hz⟩).symm
        rw [hmem, ← Submodule.Quotient.mk_eq_zero W]
        have hq : W.mkQ (R_lin α (π ⟨z, hz⟩)) = R_quot α (W.mkQ (π ⟨z, hz⟩)) := by
          simp only [R_quot]; erw [Submodule.mapQ_apply]
        change W.mkQ (R_lin α (π ⟨z, hz⟩)) = 0
        rw [hq, hRq_all, show ψ_fun α = ψ α from rfl, (RingHom.mem_ker.mp hα), zero_smul]
      | zero => intro _; rw [show (⟨0, _⟩ : R11 i₁) = 0 from rfl, map_zero]; exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro hab
        have ha' := hL_ideal_le ha
        have hb' := hL_ideal_le hb
        have heq : (⟨a + b, hab⟩ : R11 i₁) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
        rw [heq, map_add]
        exact W.add_mem (iha ha') (ihb hb')
      | neg a ha iha =>
        intro hna
        have ha' := hL_ideal_le ha
        have heq : (⟨-a, hna⟩ : R11 i₁) = -⟨a, ha'⟩ := rfl
        rw [heq, map_neg]
        exact W.neg_mem (iha ha')
    exact hsub x.1 hx x.2
  have hW_ideal_inv : ∀ M, ∀ v ∈ W_ideal, matAct M v ∈ W_ideal := by
    rintro M _ ⟨x, hxL, rfl⟩
    obtain ⟨r, hr⟩ := hρ_surj M
    rw [hmatAct_eq M r hr x]
    exact ⟨_, idealProd11_mul_left φ₁ (fun r hr z hz ↦ R11_mul_left_O1 i₁ hr hz) 𝔭 r.1 r.2 x.1 hxL, rfl⟩
  have hW_ideal_ne : W_ideal ≠ ⊥ := by
    intro hbot
    have h_int : ∀ α ∈ 𝔭, IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      intro α hα
      have hp_dvd_α : ∀ a ∈ R11 i₁, a * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ R11 i₁ := by
        intro a ha
        have ha_mem : a * φ₁ (α : _) ∈ L_ideal := AddSubgroup.subset_closure ⟨a, ha, α, hα, rfl⟩
        have ha_R11 : a * φ₁ (α : _) ∈ R11 i₁ := hL_ideal_le ha_mem
        have hπ_zero : π ⟨a * φ₁ (α : _), ha_R11⟩ ∈ W_ideal := ⟨_, ha_mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hπ_zero
        obtain ⟨y, hy⟩ := (hπ_ker ⟨a * φ₁ (α : _), ha_R11⟩).mp hπ_zero
        have hy1 : a * φ₁ (α : _) = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have heq : a * ((p : ℚ)⁻¹ • φ₁ (α : _)) = y.1 := by
          rw [Algebra.mul_smul_comm, hy1, show (p : ℤ) • y.1 = (p : ℚ) • y.1 by ext <;> simp,
            smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
        rw [heq]; exact y.2
      have hO11 : ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ O11 i₁ := (mul_mem_R11_iff i₁ _).mp hp_dvd_α
      have hφ_int : IsIntegral ℤ (φ₁ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
        rw [map_smul]; exact isIntegral_O11 i₁ hO11
      rcases hφ_int with ⟨P, hP_mon, hP_ev⟩
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ₁.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
          algebraMap ℤ B11 := by
        ext1; simp
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
    let ω : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨omegaD D, omegaD_isIntegral hD_fund⟩
    let c : ℤ := (ψ ω).val
    have hmem : ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_sub, map_intCast]
      simp [c]
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund _).mp (h_int _ hmem)
    have heq : (p : ℚ) • ((m : QuadraticAlgebra ℚ (D : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D) = omegaD D - (c : ℚ) := by
      rw [← hmn, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
      have hsub : ((ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : 𝓞 _) :
          QuadraticAlgebra ℚ (D : ℚ) 0) = omegaD D - (c : QuadraticAlgebra ℚ (D : ℚ) 0) := by
        push_cast; rfl
      rw [hsub]; ext <;> simp
    have him := congrArg QuadraticAlgebra.im heq
    simp [omegaD] at him
    have hpn : (p : ℤ) * n = 1 := by
      exact_mod_cast (by push_cast; linarith : ((p * n : ℤ) : ℚ) = 1)
    have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨n, hpn.symm⟩
    exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp hp_dvd1)
  have hW_ideal_dim : Module.finrank (ZMod p) W_ideal =
      2 * Module.finrank (ZMod p) (W_ideal.map (matAct e11)) :=
    mat2_submodule_finrank matAct W_ideal hW_ideal_inv
  have hW_ideal_pos : 0 < Module.finrank (ZMod p) W_ideal := by
    by_contra h0
    exact hW_ideal_ne (Submodule.finrank_eq_zero.mp (by omega))
  have hW_ideal_eq : W_ideal = W := by
    apply Submodule.eq_of_le_of_finrank_eq hW_ideal_le
    have hle : Module.finrank (ZMod p) W_ideal ≤ Module.finrank (ZMod p) W :=
      Submodule.finrank_mono hW_ideal_le
    omega
  have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_intCast]; simp
  refine ⟨𝔭, h𝔭_ne_bot, h𝔭_ne_top, hp_mem, fun z hzL ↦ ?_⟩
  have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W_ideal := by
    rw [hW_ideal_eq]; exact (hW_def _).mpr ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
  obtain ⟨x, hxL, hzx⟩ := hπz
  have hker : π (⟨z, hL₂_le hzL⟩ - x) = 0 := by rw [map_sub, hzx, sub_self]
  obtain ⟨y, hy⟩ := (hπ_ker _).mp hker
  have hz_eq : z = x.1 + y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
    have hy1 : z - x.1 = (p : ℤ) • y.1 := congrArg Subtype.val hy
    have hpy : (p : ℤ) • y.1 = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
      have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
          ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
      rw [hcoe, map_intCast]; ext <;> simp <;> ring
    rw [← hpy, ← hy1]; abel
  rw [hz_eq]
  exact L_ideal.add_mem hxL (AddSubgroup.subset_closure ⟨y.1, y.2, _, hp_mem, rfl⟩)

private lemma exists_prime_ideal_dvd_11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L₂ : AddSubgroup B11} (hL₂_le : L₂ ≤ R11 i₁)
    (hL₂_mul : ∀ r ∈ O1, ∀ z ∈ L₂, r * z ∈ L₂)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    (hL₂_ne : L₂ ≠ ⊥)
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) (hp_dvd : p ∣ L₂.relIndex (R11 i₁)) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd11 φ₁ (R11 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  -- Reduction mod p of `R11 i₁`
  let π : R11 i₁ →+ (Fin 4 → ZMod p) :=
    { toFun := fun x k ↦ (((coordR11Equiv i₁).symm x k : ℤ) : ZMod p)
      map_zero' := by ext k; simp
      map_add' := fun x y ↦ by ext k; simp }
  have hπ_surj : Function.Surjective π := by
    intro v
    refine ⟨coordR11Equiv i₁ (fun k ↦ ((v k).val : ℤ)), ?_⟩
    ext k; simp [π]
  have hπ_ker : ∀ x : R11 i₁, π x = 0 ↔ ∃ y : R11 i₁, x = (p : ℤ) • y := by
    intro x
    constructor
    · intro hx
      have hdvd : ∀ k : Fin 4, (p : ℤ) ∣ (coordR11Equiv i₁).symm x k := by
        intro k
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact congrFun hx k
      refine ⟨coordR11Equiv i₁ (fun k ↦ (coordR11Equiv i₁).symm x k / p), ?_⟩
      apply (coordR11Equiv i₁).symm.injective
      rw [map_zsmul, (coordR11Equiv i₁).symm_apply_apply]
      ext k
      exact (Int.mul_ediv_cancel' (hdvd k)).symm
    · rintro ⟨y, rfl⟩
      ext k
      simp [π]
  -- Image `W` of `L₂` in `Fin 4 → ZMod p`
  let W : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : R11 i₁, x.1 ∈ L₂ ∧ π x = v }
      zero_mem' := ⟨0, L₂.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, L₂.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨(c.val : ℤ) • x, L₂.zsmul_mem hx _, ?_⟩
        ext k
        simp [π] }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hsurj_q : Function.Surjective (fun q : R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁) ↦ (p : ℤ) • q) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hxW : π x ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨z, hzL, hzx⟩ := hxW
      have hker : π (x - z) = 0 := by rw [map_sub, hzx, sub_self]
      obtain ⟨y, hy⟩ := (hπ_ker (x - z)).mp hker
      refine ⟨QuotientAddGroup.mk y, ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((p : ℤ) • y) + x : R11 i₁).1 ∈ L₂
      have heq : -((p : ℤ) • y) + x = z := by
        rw [← hy]; abel
      rw [heq]; exact hzL
    have hidx_pos : 0 < L₂.relIndex (R11 i₁) :=
      relIndex_pos_of_ne_bot_11 i₁ hL₂_le hL₂_mul hL₂_ne
    have hfin : Finite (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) :=
      Nat.finite_of_card_ne_zero hidx_pos.ne'
    let _ := Fintype.ofFinite (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁))
    let g : (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) →+ (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) :=
      { toFun := fun q ↦ (p : ℤ) • q
        map_zero' := by simp
        map_add' := fun a b ↦ smul_add (p : ℤ) a b }
    have hbij : Function.Bijective g :=
      ⟨Finite.injective_iff_surjective.mpr hsurj_q, hsurj_q⟩
    have hcard : Fintype.card (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) = L₂.relIndex (R11 i₁) := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [← hcard] at hp_dvd
    obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd
    have hq0 : q ≠ 0 := by
      intro h0; subst h0; simp at hq_ord; exact hp_prime.ne_one hq_ord.symm
    have hgq : g q = 0 := by
      change (p : ℤ) • q = 0
      rw [natCast_zsmul, ← hq_ord, addOrderOf_nsmul_eq_zero]
    exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))
  -- Matrix algebra action on `Fin 4 → ZMod p`
  obtain ⟨ρ, hρ_surj, hρ_ker⟩ := exists_mat2_rep_O1_mod_p hp11
  let matActFun : Matrix (Fin 2) (Fin 2) (ZMod p) → (Fin 4 → ZMod p) → (Fin 4 → ZMod p) :=
    fun M v ↦
      let r := Classical.choose (hρ_surj M)
      let x := Classical.choose (hπ_surj v)
      π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩
  have hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : O1) (hr : ρ r = M) (x : R11 i₁),
      matActFun M (π x) = π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ := by
    intro M r hr x
    dsimp only [matActFun]
    set r₀ := Classical.choose (hρ_surj M)
    set x₀ := Classical.choose (hπ_surj (π x))
    have hr₀ : ρ r₀ = M := Classical.choose_spec (hρ_surj M)
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    have hdr : ρ (r₀ - r) = 0 := by rw [map_sub, hr₀, hr, sub_self]
    obtain ⟨r', hr'⟩ := (hρ_ker (r₀ - r)).mp hdr
    have hdx : π (x₀ - x) = 0 := by rw [map_sub, hx₀, sub_self]
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp hdx
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hdiff : (⟨r₀.1 * x₀.1, R11_mul_left_O1 i₁ r₀.2 x₀.2⟩ : R11 i₁) -
        ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ =
        (p : ℤ) • (⟨r'.1 * x₀.1 + r.1 * x'.1,
          R11 i₁ |>.add_mem (R11_mul_left_O1 i₁ r'.2 x₀.2) (R11_mul_left_O1 i₁ r.2 x'.2)⟩ : R11 i₁) := by
      ext1
      have hr'1 : r₀.1 - r.1 = (p : ℤ) • r'.1 := congrArg Subtype.val hr'
      have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change r₀.1 * x₀.1 - r.1 * x.1 = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1)
      calc r₀.1 * x₀.1 - r.1 * x.1
          = (r₀.1 - r.1) * x₀.1 + r.1 * (x₀.1 - x.1) := by rw [sub_mul, mul_sub]; abel
        _ = ((p : ℤ) • r'.1) * x₀.1 + r.1 * ((p : ℤ) • x'.1) := by rw [hr'1, hx'1]
        _ = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_add]
    rw [hdiff]
    exact (hπ_ker _).mpr ⟨_, rfl⟩
  let matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p) :=
    { toFun := fun M ↦
        { toFun := matActFun M
          map_add' := fun u v ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u
            obtain ⟨y, rfl⟩ := hπ_surj v
            obtain ⟨r, hr⟩ := hρ_surj M
            rw [← map_add, hmatAct_eq M r hr x, hmatAct_eq M r hr y,
              hmatAct_eq M r hr (x + y), ← map_add]
            congr 1; ext1; change r.1 * (x.1 + y.1) = r.1 * x.1 + r.1 * y.1; rw [mul_add]
          map_smul' := fun c u ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u
            obtain ⟨r, hr⟩ := hρ_surj M
            have hcx : c • π x = π ((c.val : ℤ) • x) := by
              ext k; simp [π]
            rw [RingHom.id_apply, hcx, hmatAct_eq M r hr ((c.val : ℤ) • x),
              hmatAct_eq M r hr x]
            have heq : (⟨r.1 * ((c.val : ℤ) • x).1,
                R11_mul_left_O1 i₁ r.2 ((c.val : ℤ) • x).2⟩ : R11 i₁) =
                (c.val : ℤ) • ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ := by
              ext1; change r.1 * ((c.val : ℤ) • x.1) = (c.val : ℤ) • (r.1 * x.1)
              rw [mul_smul_comm]
            rw [heq]
            ext k; simp [π] }
      map_one' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h1 : ρ (⟨1, O1.one_mem⟩ : O1) = 1 := map_one ρ
        change matActFun 1 (π x) = π x
        rw [hmatAct_eq 1 ⟨1, O1.one_mem⟩ h1 x]
        congr 1; ext1; exact one_mul x.1
      map_mul' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ * r₂) = M₁ * M₂ := by rw [map_mul, hr₁, hr₂]
        change matActFun (M₁ * M₂) (π x) = matActFun M₁ (matActFun M₂ (π x))
        rw [hmatAct_eq (M₁ * M₂) (r₁ * r₂) hr12 x, hmatAct_eq M₂ r₂ hr₂ x,
          hmatAct_eq M₁ r₁ hr₁ _]
        congr 1; ext1; exact mul_assoc r₁.1 r₂.1 x.1
      map_zero' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h0 : ρ 0 = 0 := map_zero ρ
        change matActFun 0 (π x) = 0
        rw [hmatAct_eq 0 0 h0 x]
        have : (⟨(0 : O1).1 * x.1, R11_mul_left_O1 i₁ (0 : O1).2 x.2⟩ : R11 i₁) = 0 := by
          ext1; exact zero_mul x.1
        rw [this, map_zero]
      map_add' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ + r₂) = M₁ + M₂ := by rw [map_add, hr₁, hr₂]
        change matActFun (M₁ + M₂) (π x) = matActFun M₁ (π x) + matActFun M₂ (π x)
        rw [hmatAct_eq (M₁ + M₂) (r₁ + r₂) hr12 x, hmatAct_eq M₁ r₁ hr₁ x,
          hmatAct_eq M₂ r₂ hr₂ x, ← map_add]
        congr 1; ext1; exact add_mul r₁.1 r₂.1 x.1 }
  have hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W := by
    rintro M _ ⟨x, hxL, rfl⟩
    obtain ⟨r, hr⟩ := hρ_surj M
    change matActFun M (π x) ∈ W
    rw [hmatAct_eq M r hr x]
    exact ⟨_, hL₂_mul r.1 r.2 x.1 hxL, rfl⟩
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  have hfin_even : ∀ U : Submodule (ZMod p) (Fin 4 → ZMod p),
      (∀ M, ∀ u ∈ U, matAct M u ∈ U) →
      Module.finrank (ZMod p) U = 2 * Module.finrank (ZMod p) (U.map (matAct e11)) :=
    fun U hU ↦ mat2_submodule_finrank matAct U hU
  have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)) = 4 := by
    simp
  have htop11 : Module.finrank (ZMod p) ((⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)).map (matAct e11)) = 2 := by
    have h := hfin_even ⊤ (fun M u _ ↦ Submodule.mem_top)
    rw [htop_dim] at h
    omega
  have hW_dim_lt : Module.finrank (ZMod p) W < 4 :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)) htop_dim
  have hW_dim : Module.finrank (ZMod p) W = 2 * Module.finrank (ZMod p) (W.map (matAct e11)) :=
    hfin_even W hW_inv
  have h01 : Module.finrank (ZMod p) (W.map (matAct e11)) = 0 ∨
      Module.finrank (ZMod p) (W.map (matAct e11)) = 1 := by omega
  rcases h01 with h0 | h1
  · have hW0 : Module.finrank (ZMod p) W = 0 := by rw [hW_dim, h0]
    have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    have hp_ideal_ne : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨α, hα⟩ := htop
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
      have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • α.1 := by
        have h := congrArg Subtype.val hα
        change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
        rw [h]; ext <;> simp
      rw [hmn] at h1
      have hre := congrArg QuadraticAlgebra.re h1
      have him := congrArg QuadraticAlgebra.im h1
      simp only [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        smul_eq_mul, zero_mul, add_zero, zero_add, mul_zero] at hre him
      have hn0 : n = 0 := by
        have hq : ((p * n : ℤ) : ℚ) = 0 := by push_cast; linarith
        have hz : p * n = 0 := by exact_mod_cast hq
        exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hp_prime.ne_zero)
      rw [hn0] at hre
      have hm1 : (p : ℤ) * m = 1 := by
        exact_mod_cast (by push_cast; linarith : ((p * m : ℤ) : ℚ) = 1)
      have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨m, hm1.symm⟩
      exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp hp_dvd1)
    obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal _ hp_ideal_ne
    refine ⟨𝔭, ?_, h𝔭_max.ne_top, h𝔭_le (Ideal.subset_span rfl), ?_⟩
    · intro hbot
      have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
        h𝔭_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at hp_mem
      have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
      have hre := congrArg QuadraticAlgebra.re hp0
      simp at hre
      exact hp_prime.ne_zero hre
    · intro z hzL
      have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W := ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
      rw [hW_bot, Submodule.mem_bot] at hπz
      obtain ⟨y, hy⟩ := (hπ_ker ⟨z, hL₂_le hzL⟩).mp hπz
      have hz_eq : z = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
        have hy1 : z = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
            ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
        rw [hy1, hcoe, map_intCast]
        ext <;> simp <;> ring
      rw [hz_eq]
      exact AddSubgroup.subset_closure ⟨y.1, y.2, _, h𝔭_le (Ideal.subset_span rfl), rfl⟩
  · have hW2 : Module.finrank (ZMod p) W = 2 := by rw [hW_dim, h1]
    exact exists_prime_ideal_dvd_11_case2 hD_neg hD_fund i₁ φ₁ hφ₁ hL₂_le hL₂_K π hπ_surj hπ_ker
      (fun c x ↦ by ext k; simp [π]) W (fun v ↦ Iff.rfl) ρ hρ_surj matAct hmatAct_eq hW_inv hW2

lemma j11_ne_zero : j11 ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.imJ h
  simp [j11] at this

lemma invB11_j11_eq : invB11 j11 = (-1 / 11 : ℚ) • j11 := by
  ext <;> simp [invB11, QuadFieldConj.invQuat, j11, nrd]; norm_num

lemma j11Conj_eq_conjB11 (x : B11) : j11Conj x = conjB11 j11_ne_zero x := by
  change (-1 / 11 : ℚ) • (j11 * x * j11) = j11 * x * invB11 j11
  rw [invB11_j11_eq, Algebra.mul_smul_comm]

lemma j11_mul_R11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : j11 * x ∈ R11 i :=
  R11_mul_left_O1 i j11_mem_O1 hx

lemma R11_mul_j11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : x * j11 ∈ R11 i := by
  have hj : j11 ∈ O11 i := by cases i; exact j11_mem_O1; exact j11_mem_O2
  exact (mul_mem_R11_iff i j11).mpr hj x hx

lemma j11Conj_R11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : j11Conj x ∈ R11 i := by
  cases i
  · exact j11Conj_O1 hx
  · change j11Conj x ∈ I12_11
    obtain ⟨v, rfl⟩ := hx
    refine ⟨![v 0 + v 2, v 1, -v 2, -v 1 - v 3], ?_⟩
    change ofCoord basisI12_11 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisI12_11 v * j11)
    ext <;> (simp [j11, ofCoord_I12_11]; ring)

private lemma invB11_j11_mul_mem_R11_iff_mul_invB11_j11 (i : Bool) (z : B11) :
    invB11 j11 * z ∈ R11 i ↔ z * invB11 j11 ∈ R11 i := by
  constructor
  · intro h
    have h1 : j11Conj (invB11 j11 * z) ∈ R11 i := j11Conj_R11 i h
    rw [j11Conj_eq_conjB11] at h1
    have heq : conjB11 j11_ne_zero (invB11 j11 * z) = z * invB11 j11 := by
      change j11 * (invB11 j11 * z) * invB11 j11 = z * invB11 j11
      rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
    rwa [heq] at h1
  · intro h
    have h1 : j11Conj (z * invB11 j11) ∈ R11 i := j11Conj_R11 i h
    rw [j11Conj_eq_conjB11] at h1
    have heq : conjB11 j11_ne_zero (z * invB11 j11) = invB11 j11 * z := by
      change j11 * (z * invB11 j11) * invB11 j11 = invB11 j11 * z
      rw [invB11_j11_eq]
      ext <;> simp [j11] <;> ring
    rwa [heq] at h1

private lemma invB11_j11_mul_O1_iff (v : Fin 4 → ℤ) :
    invB11 j11 * ofCoord basisO1 v ∈ O1 ↔
      (11 : ℤ) ∣ (v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2) := by
  have h11_sq : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  constructor
  · rintro ⟨w, hw⟩
    have hmul : ofCoord basisO1 v = j11 * ofCoord basisO1 w := by
      calc ofCoord basisO1 v = j11 * (invB11 j11 * ofCoord basisO1 v) := by
            rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
        _ = j11 * ofCoord basisO1 w := by rw [← hw]
    have hnr : nrd (ofCoord basisO1 v) = 11 * nrd (ofCoord basisO1 w) := by
      rw [hmul, nrd_mul_B11, nrd_j11]
    have hnr_v : nrd (ofCoord basisO1 v) =
        ((v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 : ℤ) : ℚ) := by
      simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    have hnr_w : nrd (ofCoord basisO1 w) =
        ((w 0 ^ 2 + w 0 * w 2 + 3 * w 2 ^ 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 3 ^ 2 : ℤ) : ℚ) := by
      simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    rw [hnr_v, hnr_w] at hnr
    refine ⟨w 0 ^ 2 + w 0 * w 2 + 3 * w 2 ^ 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 3 ^ 2, ?_⟩
    exact_mod_cast hnr
  · intro hdvd
    have h4 : (11 : ℤ) ∣ (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 := by
      have hid : (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 =
          4 * (v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2) -
            11 * (v 2 ^ 2 + v 3 ^ 2) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd 4) (dvd_mul_right 11 _)
    have hz : ((2 * v 0 + v 2 : ℤ) : ZMod 11) ^ 2 + ((2 * v 1 + v 3 : ℤ) : ZMod 11) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h4
      simpa using this
    obtain ⟨ha, hb⟩ := h11_sq _ _ hz
    have hd1 : (11 : ℤ) ∣ (2 * v 0 + v 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp ha
    have hd2 : (11 : ℤ) ∣ (2 * v 1 + v 3) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hb
    obtain ⟨k1, hk1⟩ := hd1
    obtain ⟨k2, hk2⟩ := hd2
    -- Note `k1 ≡ v 2 (mod 2)` and `k2 ≡ v 3 (mod 2)`
    have h2_1 : (2 : ℤ) ∣ (v 2 - k1) := by omega
    have h2_2 : (2 : ℤ) ∣ (v 3 - k2) := by omega
    obtain ⟨w0, hw0⟩ := h2_1
    obtain ⟨w1, hw1⟩ := h2_2
    refine ⟨![w0 + k1, -w1 - k2, -k1, k2], ?_⟩
    have hv0 : (v 0 : ℚ) = (11 * k1 - (2 * w0 + k1)) / 2 := by
      have : 2 * v 0 = 11 * k1 - (2 * w0 + k1) := by omega
      linarith [show (2 : ℚ) * (v 0 : ℚ) = 11 * (k1 : ℚ) - (2 * (w0 : ℚ) + (k1 : ℚ)) by exact_mod_cast this]
    have hv1 : (v 1 : ℚ) = (11 * k2 - (2 * w1 + k2)) / 2 := by
      have : 2 * v 1 = 11 * k2 - (2 * w1 + k2) := by omega
      linarith [show (2 : ℚ) * (v 1 : ℚ) = 11 * (k2 : ℚ) - (2 * (w1 : ℚ) + (k2 : ℚ)) by exact_mod_cast this]
    have hv2 : (v 2 : ℚ) = 2 * w0 + k1 := by exact_mod_cast (by omega : v 2 = 2 * w0 + k1)
    have hv3 : (v 3 : ℚ) = 2 * w1 + k2 := by exact_mod_cast (by omega : v 3 = 2 * w1 + k2)
    rw [invB11_j11_eq]
    ext <;> (simp [j11, TauTrack.GrossZagier.ofCoord_O1, hv0, hv1, hv2, hv3]; ring)

lemma I12_11_mul_star_I12_11_div2 {x z : B11} (hx : x ∈ I12_11) (hz : z ∈ I12_11) :
    (1 / 2 : ℚ) • (x * star z) ∈ O1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hz
  refine ⟨![2 * u 0 * v 0 + u 0 * v 2 + u 1 * v 0 + 2 * u 1 * v 1 + u 1 * v 2 + u 1 * v 3 +
      u 2 * v 0 + 2 * u 2 * v 2 + u 3 * v 1 + u 3 * v 2 + 2 * u 3 * v 3,
    -u 0 * v 1 - u 0 * v 2 - 2 * u 0 * v 3 + u 1 * v 0 - u 1 * v 2 + u 2 * v 0 +
      u 2 * v 1 - u 2 * v 3 + 2 * u 3 * v 0 + u 3 * v 2,
    u 0 * v 1 - u 1 * v 0 - u 1 * v 2 + u 2 * v 1 + u 2 * v 3 - u 3 * v 2,
    u 0 * v 2 - u 1 * v 3 - u 2 * v 0 + u 3 * v 1], ?_⟩
  ext <;> (simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1]; ring)

private lemma mem_I12_11_of_eleven_smul {x : B11} (hx : x ∈ O1)
    (h11 : (11 : ℤ) • x ∈ I12_11) : x ∈ I12_11 := by
  obtain ⟨u, rfl⟩ := hx
  have h11' : ofCoord basisO1 (fun k ↦ 11 * u k) ∈ I12_11 := by
    have heq : ofCoord basisO1 (fun k ↦ 11 * u k) = (11 : ℤ) • ofCoord basisO1 u := by
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    rwa [heq]
  rw [mem_I12_11_iff_mod2] at h11' ⊢
  have heq : (fun i ↦ ((11 * u i : ℤ) : ZMod 2)) = (fun i ↦ (u i : ZMod 2)) := by
    ext i
    push_cast
    have h11 : (11 : ZMod 2) = 1 := by decide
    rw [h11, one_mul]
  rwa [heq] at h11'

private lemma le_j11_mul_R11_of_eleven_dvd_relIndex (i₁ : Bool)
    {L : AddSubgroup B11} (hL_le : L ≤ R11 i₁)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    (h11_dvd : 11 ∣ L.relIndex (R11 i₁)) :
    ∀ z ∈ L, invB11 j11 * z ∈ R11 i₁ := by
  intro z hzL
  by_contra hnot
  have hzO1 : z ∈ O1 := R11_le_O1 i₁ (hL_le hzL)
  obtain ⟨vz, hvz⟩ := hzO1
  set nz : ℤ := vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2
  have hnz_eq : nrd z = (nz : ℚ) := by
    rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1, nz]; ring
  have hnot_O1 : invB11 j11 * z ∉ O1 := by
    intro hO1
    apply hnot
    cases i₁
    · exact hO1
    · apply mem_I12_11_of_eleven_smul hO1
      have h11_eq : (11 : ℤ) • (invB11 j11 * z) = -j11 * z := by
        rw [invB11_j11_eq, ← smul_mul_assoc]
        congr 1
        ext <;> simp [j11]; norm_num
      rw [h11_eq]
      have hj_neg : -j11 ∈ O1 := O1.neg_mem j11_mem_O1
      exact R11_mul_left_O1 true hj_neg (hL_le hzL)
  have hnot_dvd11 : ¬ (11 : ℤ) ∣ nz := by
    intro hdvd
    exact hnot_O1 (hvz ▸ (invB11_j11_mul_O1_iff vz).mpr hdvd)
  have hsurj11 : Function.Surjective (fun q : R11 i₁ ⧸ L.addSubgroupOf (R11 i₁) ↦ (11 : ℤ) • q) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    cases i₁
    · -- `R11 false = O1`
      have hcop : IsCoprime nz (11 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).coprime_iff_not_dvd.mpr hnot_dvd11).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hstar_O1 : star z ∈ O1 := by
        refine ⟨![vz 0 + vz 2, -vz 1, -vz 2, -vz 3], ?_⟩
        rw [← hvz]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      have hmemL : x.1 * ((a : ℤ) • star z) * z ∈ L := by
        have hr : x.1 * ((a : ℤ) • star z) ∈ O1 :=
          O1.mul_mem x.2 (O1.toAddSubgroup.zsmul_mem hstar_O1 a)
        exact hL_mul _ hr z hzL
      have hmul_eq : x.1 * ((a : ℤ) • star z) * z = (a * nz : ℤ) • x.1 := by
        have hsz : star z * z = (⟨(nz : ℚ), 0, 0, 0⟩ : B11) := by
          rw [← hnz_eq]; ext <;> simp [nrd] <;> ring
        rw [mul_assoc, Algebra.smul_mul_assoc, hsz]
        ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((11 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((11 : ℤ) • (b • x.1)) + x.1 = (a * nz : ℤ) • x.1 := by
        have h1 : a * nz = 1 - 11 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]
      exact hmemL
    · -- `R11 true = I12_11`
      have h2_dvd : (2 : ℤ) ∣ nz := by
        obtain ⟨u, hu⟩ := hL_le hzL
        have hq2 : (nz : ℚ) = 2 * ((2 * u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + 2 * u 3 ^ 2 +
            u 0 * u 1 + 2 * u 0 * u 2 + u 1 * u 2 + 2 * u 1 * u 3 + u 2 * u 3 : ℤ) : ℚ) := by
          rw [← hnz_eq, ← hu]; simp [nrd, ofCoord_I12_11]; ring
        exact ⟨2 * u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + 2 * u 3 ^ 2 +
          u 0 * u 1 + 2 * u 0 * u 2 + u 1 * u 2 + 2 * u 1 * u 3 + u 2 * u 3,
          by exact_mod_cast hq2⟩
      obtain ⟨k, hk⟩ := h2_dvd
      have hnot_dvd_k : ¬ (11 : ℤ) ∣ k := fun h ↦ hnot_dvd11 (hk ▸ dvd_mul_of_dvd_right h 2)
      have hcop : IsCoprime k (11 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).coprime_iff_not_dvd.mpr hnot_dvd_k).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hr : (1 / 2 : ℚ) • (x.1 * star z) ∈ O1 :=
        I12_11_mul_star_I12_11_div2 x.2 (hL_le hzL)
      have hmemL : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z ∈ L :=
        hL_mul _ (O1.toAddSubgroup.zsmul_mem hr a) z hzL
      have hmul_eq : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z = (a * k : ℤ) • x.1 := by
        have hsz : star z * z = (⟨2 * (k : ℚ), 0, 0, 0⟩ : B11) := by
          have hk' : (nz : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
          rw [← hk', ← hnz_eq]; ext <;> simp [nrd] <;> ring
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc, hsz]
        ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((11 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((11 : ℤ) • (b • x.1)) + x.1 = (a * k : ℤ) • x.1 := by
        have h1 : a * k = 1 - 11 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]
      exact hmemL
  have hidx_pos : 0 < L.relIndex (R11 i₁) := relIndex_pos_of_ne_bot_11 i₁ hL_le hL_mul hL_ne
  have hfin : Finite (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) :=
    Nat.finite_of_card_ne_zero hidx_pos.ne'
  let _ := Fintype.ofFinite (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁))
  let g : (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) →+ (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) :=
    { toFun := fun q ↦ (11 : ℤ) • q
      map_zero' := by simp
      map_add' := fun a b ↦ smul_add (11 : ℤ) a b }
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj11, hsurj11⟩
  have hcard : Fintype.card (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) = L.relIndex (R11 i₁) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard] at h11_dvd
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card 11 h11_dvd
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq_ord
  have hgq : g q = 0 := by
    change (11 : ℤ) • q = 0
    rw [show (11 : ℤ) • q = (11 : ℕ) • q from rfl, ← hq_ord, addOrderOf_nsmul_eq_zero]
  exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))

lemma idealProd11_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (m : ℤ) :
    idealProd11 φ L (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      L.map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    rw [Ideal.mem_span_singleton] at hα
    obtain ⟨β, rfl⟩ := hα
    refine ⟨z * φ (β : _), hLK β z hz, ?_⟩
    change ((m : ℚ) : B11) * (z * φ (β : _)) = z * φ (((m : 𝓞 _) * β : 𝓞 _) : _)
    have hcoe : (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) * β : 𝓞 _) : QuadraticAlgebra ℚ (D : ℚ) 0) =
        ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * (β : _) := by push_cast; rfl
    rw [hcoe, map_mul, map_intCast]
    ext <;> simp <;> ring
  · rintro _ ⟨z, hz, rfl⟩
    refine AddSubgroup.subset_closure ⟨z, hz, (m : 𝓞 _), Ideal.subset_span rfl, ?_⟩
    change ((m : ℚ) : B11) * z =
      z * φ (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0))
    have hcoe : (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
        ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by rfl
    rw [hcoe, map_intCast]
    ext <;> simp <;> ring

lemma idealProd11_map_mulLeft {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (c : B11) :
    idealProd11 φ (L.map (AddMonoidHom.mulLeft c)) 𝔞 =
      (idealProd11 φ L 𝔞).map (AddMonoidHom.mulLeft c) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, α, hα, rfl⟩
    refine ⟨z * φ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, ?_⟩
    exact (mul_assoc c z _).symm
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨z, hz, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨c * z, ⟨z, hz, rfl⟩, α, hα, ?_⟩
      exact (mul_assoc c z _).symm
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx

private lemma isIntegral_of_right_mul_O1_leftIdeal {L : AddSubgroup B11}
    (hL_le : L ≤ O1.toAddSubgroup) (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    {y : B11} (hy : ∀ z ∈ L, z * y ∈ L) : IsIntegral ℤ y := by
  rcases leftIdeal_O1_two_classes L hL_le hL_mul hL_ne with ⟨g, hg, hLg⟩ | ⟨g, hg, hLg⟩
  · have hO1 : conjB11 hg y ∈ O1 := by
      have h1 : g ∈ L := hLg ▸ ⟨1, O1.one_mem, one_mul g⟩
      have h2 : g * y ∈ L := hy g h1
      rw [hLg] at h2
      obtain ⟨r, hr, hrg⟩ := h2
      change g * y * invB11 g ∈ O1
      rw [← show r * g = g * y from hrg, mul_assoc, mul_invB11 hg, mul_one]
      exact hr
    have hconj_int : IsIntegral ℤ (conjB11 hg y) := isIntegral_O11 false hO1
    have hback := hconj_int.map ((conjB11 hg).symm.restrictScalars ℤ).toAlgHom
    simpa using hback
  · have hO2 : conjB11 hg y ∈ O2 := by
      rw [← mul_mem_I12_11_iff_mem_O2]
      intro a ha
      have h1 : a * g ∈ L := hLg ▸ ⟨a, ha, rfl⟩
      have h2 : (a * g) * y ∈ L := hy _ h1
      rw [hLg] at h2
      obtain ⟨a', ha', ha'g⟩ := h2
      change a * (g * y * invB11 g) ∈ I12_11
      have heq : a * (g * y * invB11 g) = (a * g * y) * invB11 g := by simp only [mul_assoc]
      rw [heq, ← show a' * g = a * g * y from ha'g, mul_assoc, mul_invB11 hg, mul_one]
      exact ha'
    have hconj_int : IsIntegral ℤ (conjB11 hg y) := isIntegral_O11 true hO2
    have hback := hconj_int.map ((conjB11 hg).symm.restrictScalars ℤ).toAlgHom
    simpa using hback

private lemma exists_ideal_mul_j11_pow {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L : AddSubgroup B11} (hL_le : L ≤ R11 i₁)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L)
    (hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L)
    (hL_ne : L ≠ ⊥) :
    ∃ (k : ℕ) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ ∧ L = (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ k)) := by
  have hR11_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ R11 i₁, z * φ₁ (α : _) ∈ R11 i₁ :=
    fun α z hz ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz
  -- Strong induction on `n = L.relIndex (R11 i₁)`
  suffices h : ∀ n : ℕ, ∀ L : AddSubgroup B11, L.relIndex (R11 i₁) = n →
      L ≤ R11 i₁ → (∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) →
      (∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L) →
      L ≠ ⊥ →
      ∃ (k : ℕ) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
        𝔞 ≠ ⊥ ∧ L = (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ k)) by
    exact h (L.relIndex (R11 i₁)) L rfl hL_le hL_mul hL_K hL_ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hL_le hL_mul hL_K hL_ne
    have hn_pos : 0 < n := hn ▸ relIndex_pos_of_ne_bot_11 i₁ hL_le hL_mul hL_ne
    by_cases hn1 : n = 1
    · refine ⟨0, ⊤, top_ne_bot, ?_⟩
      rw [pow_zero, idealProd11_top φ₁ hR11_K]
      have hL_eq : L = R11 i₁ := by
        have hrel1 : L.relIndex (R11 i₁) = 1 := hn.trans hn1
        have htop : L.addSubgroupOf (R11 i₁) = ⊤ :=
          AddSubgroup.index_eq_one.mp hrel1
        refine le_antisymm hL_le fun x hx ↦ ?_
        have hx' : (⟨x, hx⟩ : R11 i₁) ∈ L.addSubgroupOf (R11 i₁) := htop ▸ AddSubgroup.mem_top _
        exact hx'
      rw [hL_eq]
      ext x
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, one_mul, exists_eq_right]
    · have hn_gt1 : 1 < n := by omega
      let p := n.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd : p ∣ L.relIndex (R11 i₁) := hn ▸ Nat.minFac_dvd n
      by_cases hp11 : p = 11
      · -- Case `p = 11`: factor out `j11` on the left
        rw [hp11] at hp_dvd
        have hL_j11 : ∀ z ∈ L, invB11 j11 * z ∈ R11 i₁ :=
          le_j11_mul_R11_of_eleven_dvd_relIndex i₁ hL_le hL_mul hL_ne hp_dvd
        let L' : AddSubgroup B11 := L.map (AddMonoidHom.mulLeft (invB11 j11))
        have hL'_le : L' ≤ R11 i₁ := by rintro _ ⟨z, hz, rfl⟩; exact hL_j11 z hz
        have hL'_mul : ∀ r ∈ O1, ∀ z ∈ L', r * z ∈ L' := by
          rintro r hr _ ⟨z, hz, rfl⟩
          refine ⟨j11Conj r * z, hL_mul _ (j11Conj_O1 hr) z hz, ?_⟩
          change invB11 j11 * (j11Conj r * z) = r * (invB11 j11 * z)
          rw [j11Conj_eq_conjB11]
          change invB11 j11 * (j11 * r * invB11 j11 * z) = r * (invB11 j11 * z)
          calc invB11 j11 * (j11 * r * invB11 j11 * z)
              = (invB11 j11 * j11) * r * (invB11 j11 * z) := by simp only [mul_assoc]
            _ = r * (invB11 j11 * z) := by rw [invB11_mul j11_ne_zero, one_mul]
        have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
          rintro α _ ⟨z, hz, rfl⟩
          refine ⟨z * φ₁ (α : _), hL_K α z hz, ?_⟩
          change invB11 j11 * (z * φ₁ (α : _)) = (invB11 j11 * z) * φ₁ (α : _)
          rw [mul_assoc]
        have hL'_ne : L' ≠ ⊥ := by
          intro hbot
          apply hL_ne
          ext z; simp only [AddSubgroup.mem_bot]
          refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ L.zero_mem⟩
          have hz' : invB11 j11 * z ∈ L' := ⟨z, hz, rfl⟩
          rw [hbot, AddSubgroup.mem_bot] at hz'
          calc z = j11 * (invB11 j11 * z) := by rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
            _ = 0 := by rw [hz', mul_zero]
        have hL_eq_map : L = L'.map (AddMonoidHom.mulLeft j11) := by
          ext z; constructor
          · intro hz
            refine ⟨invB11 j11 * z, ⟨z, hz, rfl⟩, ?_⟩
            change j11 * (invB11 j11 * z) = z
            rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            change j11 * (invB11 j11 * w) ∈ L
            rwa [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
        -- Show `L'.relIndex (R11 i₁) < n`
        let R₁ : AddSubgroup B11 := (R11 i₁).map (AddMonoidHom.mulLeft j11)
        have hR₁_le : R₁ ≤ R11 i₁ := by rintro _ ⟨x, hx, rfl⟩; exact j11_mul_R11 i₁ hx
        have hL_le_R₁ : L ≤ R₁ := by
          rw [hL_eq_map]; exact AddSubgroup.map_mono hL'_le
        have hR₁_ne : R₁ ≠ R11 i₁ := by
          intro heq
          cases i₁
          · have h1 : (1 : B11) ∈ R₁ := heq ▸ O1.one_mem
            rcases h1 with ⟨x, hxO1, hx1⟩
            have hx_eq : invB11 j11 = x := by
              calc invB11 j11 = invB11 j11 * (j11 * x) := by rw [show j11 * x = 1 from hx1, mul_one]
                _ = x := by rw [← mul_assoc, invB11_mul j11_ne_zero, one_mul]
            have h11 : (11 : ℤ) ∣ (1 : ℤ) := by
              have h1O1 : invB11 j11 * ofCoord basisO1 ![1, 0, 0, 0] ∈ O1 := by
                rw [TauTrack.GrossZagier.ofCoord_one_O1, mul_one, hx_eq]; exact hxO1
              simpa using (invB11_j11_mul_O1_iff ![1, 0, 0, 0]).mp h1O1
            omega
          · have h2 : (ofCoord basisI12_11 ![1, 0, 0, 0]) ∈ R₁ := heq ▸ ⟨![1, 0, 0, 0], rfl⟩
            rcases h2 with ⟨x, hxI, hx2⟩
            have h2_eq : ofCoord basisI12_11 ![1, 0, 0, 0] = ofCoord basisO1 ![2, 0, 0, 0] := by
              ext <;> simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1]
            have h11 : (11 : ℤ) ∣ (4 : ℤ) := by
              have h2O1 : invB11 j11 * ofCoord basisO1 ![2, 0, 0, 0] ∈ O1 := by
                rw [← h2_eq, ← show j11 * x = ofCoord basisI12_11 ![1, 0, 0, 0] from hx2,
                  ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
                exact R11_le_O1 true hxI
              simpa using (invB11_j11_mul_O1_iff ![2, 0, 0, 0]).mp h2O1
            omega
        have hmul_inj : Function.Injective (AddMonoidHom.mulLeft j11) := by
          intro a b hab
          have := congrArg (invB11 j11 * ·) hab
          simpa only [AddMonoidHom.coe_mulLeft, ← mul_assoc, invB11_mul j11_ne_zero, one_mul] using this
        have hrel_eq : L.relIndex R₁ = L'.relIndex (R11 i₁) := by
          rw [hL_eq_map]
          exact AddSubgroup.relIndex_map_map_of_injective L' (R11 i₁) hmul_inj
        have hR₁_gt1 : 1 < R₁.relIndex (R11 i₁) := by
          have hpos : 0 < R₁.relIndex (R11 i₁) := by
            have hmul := AddSubgroup.relIndex_mul_relIndex L R₁ (R11 i₁) hL_le_R₁ hR₁_le
            rw [hn] at hmul
            exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
          have hne1 : R₁.relIndex (R11 i₁) ≠ 1 := by
            intro h1
            apply hR₁_ne
            have htop : R₁.addSubgroupOf (R11 i₁) = ⊤ := AddSubgroup.index_eq_one.mp h1
            refine le_antisymm hR₁_le fun x hx ↦ ?_
            have hx' : (⟨x, hx⟩ : R11 i₁) ∈ R₁.addSubgroupOf (R11 i₁) := htop ▸ AddSubgroup.mem_top _
            exact hx'
          omega
        have hlt : L'.relIndex (R11 i₁) < n := by
          have hmul := AddSubgroup.relIndex_mul_relIndex L R₁ (R11 i₁) hL_le_R₁ hR₁_le
          rw [hn, hrel_eq] at hmul
          have hpos' : 0 < L'.relIndex (R11 i₁) :=
            relIndex_pos_of_ne_bot_11 i₁ hL'_le hL'_mul hL'_ne
          nlinarith
        obtain ⟨k, 𝔞, h𝔞_ne, hL'_eq⟩ := ih (L'.relIndex (R11 i₁)) hlt L' rfl hL'_le hL'_mul hL'_K hL'_ne
        refine ⟨k + 1, 𝔞, h𝔞_ne, ?_⟩
        rw [hL_eq_map, hL'_eq, AddSubgroup.map_map]
        congr 1; ext1 z
        change j11 * (j11 ^ k * z) = j11 ^ (k + 1) * z
        rw [pow_succ', mul_assoc]
      · -- Case `p ≠ 11`: factor out a prime ideal `𝔭` of `𝓞 K`
        obtain ⟨𝔭, h𝔭_ne, h𝔭_top, hp_mem, hL_le_𝔭⟩ :=
          exists_prime_ideal_dvd_11 hD_neg hD_fund i₁ φ₁ hφ₁ hL_le hL_mul hL_K hL_ne hp11 hp_dvd
        have hspan_le : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
        obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hspan_le
        have hp_ne_OK : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
          intro h0
          have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
          simp at hre
          exact hp_prime.ne_zero hre
        have h𝔮_ne : 𝔮 ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.mul_bot] at h𝔮_eq
          exact hp_ne_OK (Ideal.span_singleton_eq_bot.mp h𝔮_eq)
        have hL𝔮_le : idealProd11 φ₁ L 𝔮 ≤ (R11 i₁).map (AddMonoidHom.mulLeft ((p : ℚ) : B11)) := by
          calc idealProd11 φ₁ L 𝔮
              ≤ idealProd11 φ₁ (idealProd11 φ₁ (R11 i₁) 𝔭) 𝔮 := by
                  rw [idealProd11, AddSubgroup.closure_le]
                  rintro _ ⟨z, hz, α, hα, rfl⟩
                  exact AddSubgroup.subset_closure ⟨z, hL_le_𝔭 hz, α, hα, rfl⟩
            _ = idealProd11 φ₁ (R11 i₁) (𝔭 * 𝔮) := idealProd11_mul_ideal φ₁ (R11 i₁) 𝔭 𝔮
            _ = idealProd11 φ₁ (R11 i₁) (Ideal.span {((p : ℤ) : 𝓞 _)}) := by rw [← h𝔮_eq]
            _ = (R11 i₁).map (AddMonoidHom.mulLeft (((p : ℤ) : ℚ) : B11)) :=
                  idealProd11_span_int φ₁ (R11 i₁) hR11_K p
            _ = (R11 i₁).map (AddMonoidHom.mulLeft ((p : ℚ) : B11)) := by simp
        let L' : AddSubgroup B11 :=
          (idealProd11 φ₁ L 𝔮).map (AddMonoidHom.mulLeft (((p : ℚ)⁻¹ : ℚ) : B11))
        have hp_q0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hpinv_mul_p : (((p : ℚ)⁻¹ : ℚ) : B11) * ((p : ℚ) : B11) = 1 := by
          ext <;> simp [hp_q0]
        have hL'_le : L' ≤ R11 i₁ := by
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨x, hx, hwx⟩ := hL𝔮_le hw
          change (((p : ℚ)⁻¹ : ℚ) : B11) * w ∈ R11 i₁
          rw [← show ((p : ℚ) : B11) * x = w from hwx, ← mul_assoc, hpinv_mul_p, one_mul]
          exact hx
        have hL'_mul : ∀ r ∈ O1, ∀ z ∈ L', r * z ∈ L' := by
          rintro r hr _ ⟨w, hw, rfl⟩
          refine ⟨r * w, idealProd11_mul_left φ₁ hL_mul 𝔮 r hr w hw, ?_⟩
          change (((p : ℚ)⁻¹ : ℚ) : B11) * (r * w) = r * ((((p : ℚ)⁻¹ : ℚ) : B11) * w)
          ext <;> simp <;> ring
        have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
          rintro α _ ⟨w, hw, rfl⟩
          refine ⟨w * φ₁ (α : _), idealProd11_mul_K φ₁ L 𝔮 α w hw, ?_⟩
          change (((p : ℚ)⁻¹ : ℚ) : B11) * (w * φ₁ (α : _)) =
            ((((p : ℚ)⁻¹ : ℚ) : B11) * w) * φ₁ (α : _)
          rw [mul_assoc]
        have hL'_𝔭 : idealProd11 φ₁ L' 𝔭 = L := by
          rw [show L' = (idealProd11 φ₁ L 𝔮).map (AddMonoidHom.mulLeft (((p : ℚ)⁻¹ : ℚ) : B11)) from rfl,
            idealProd11_map_mulLeft, idealProd11_mul_ideal, mul_comm 𝔮 𝔭, ← h𝔮_eq,
            idealProd11_span_int φ₁ L hL_K p, AddSubgroup.map_map]
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
          have hcancel : ∀ w : B11, (((p : ℚ)⁻¹ : ℚ) : B11) * ((((p : ℤ) : ℚ) : B11) * w) = w := fun w ↦ by
            rw [← mul_assoc]; simp only [Int.cast_natCast, hpinv_mul_p, one_mul]
          constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hcancel]
          · intro hz; exact ⟨z, hz, hcancel z⟩
        have hL_le_L' : L ≤ L' := by
          rw [← hL'_𝔭]; exact idealProd11_le φ₁ hL'_K 𝔭
        have hL'_ne : L' ≠ ⊥ := fun hbot ↦ hL_ne (le_bot_iff.mp (hL_le_L'.trans hbot.le))
        have hL_ne_L' : L ≠ L' := by
          intro hEq
          have hstab : ∀ α ∈ 𝔮, ∀ z ∈ L, z * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ L := by
            intro α hα z hz
            rw [hEq]
            refine ⟨z * φ₁ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, ?_⟩
            change (((p : ℚ)⁻¹ : ℚ) : B11) * (z * φ₁ (α : _)) = z * ((p : ℚ)⁻¹ • φ₁ (α : _))
            ext <;> simp
          have h𝔮_le_span : 𝔮 ≤ Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
            intro α hα
            rw [Ideal.mem_span_singleton]
            have hφ_int : IsIntegral ℤ (φ₁ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
              rw [map_smul]
              exact isIntegral_of_right_mul_O1_leftIdeal (hL_le.trans (R11_le_O1 i₁)) hL_mul hL_ne
                (hstab α hα)
            have hint : IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
              obtain ⟨P, hP_mon, hP_ev⟩ := hφ_int
              refine ⟨P, hP_mon, ?_⟩
              apply RingHom.injective φ₁.toRingHom
              rw [map_zero, ← hP_ev]
              have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
                  algebraMap ℤ B11 := by ext1; simp
              rw [← heq]
              exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
            refine ⟨⟨(p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0), hint⟩, ?_⟩
            ext1
            change (α : QuadraticAlgebra ℚ (D : ℚ) 0) =
              ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))
            rw [Algebra.mul_smul_comm]
            have : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) := by
              ext <;> simp
            rw [this, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hp_q0, one_smul]
          have h𝔮_eq_mul : 𝔭 * 𝔮 = ⊤ * 𝔮 := by
            rw [Ideal.top_mul]
            exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_span)
          exact h𝔭_top (mul_right_cancel₀ h𝔮_ne h𝔮_eq_mul)
        have hlt : L'.relIndex (R11 i₁) < n := by
          have hmul := AddSubgroup.relIndex_mul_relIndex L L' (R11 i₁) hL_le_L' hL'_le
          rw [hn] at hmul
          have hpos' : 0 < L'.relIndex (R11 i₁) :=
            relIndex_pos_of_ne_bot_11 i₁ hL'_le hL'_mul hL'_ne
          have hgt1 : 1 < L.relIndex L' := by
            have hpos1 : 0 < L.relIndex L' :=
              Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
            have hne1 : L.relIndex L' ≠ 1 := by
              intro h1
              apply hL_ne_L'
              have htop : L.addSubgroupOf L' = ⊤ := AddSubgroup.index_eq_one.mp h1
              refine le_antisymm hL_le_L' fun x hx ↦ ?_
              have hx' : (⟨x, hx⟩ : L') ∈ L.addSubgroupOf L' := htop ▸ AddSubgroup.mem_top _
              exact hx'
            omega
          nlinarith
        obtain ⟨k, 𝔞, h𝔞_ne, hL'_eq⟩ := ih (L'.relIndex (R11 i₁)) hlt L' rfl hL'_le hL'_mul hL'_K hL'_ne
        refine ⟨k, 𝔞 * 𝔭, mul_ne_zero h𝔞_ne h𝔭_ne, ?_⟩
        rw [← hL'_𝔭, hL'_eq, idealProd11_map_mulLeft, idealProd11_mul_ideal]

/-! ### `X11 D`: Optimal embeddings modulo `(O11 i)ˣ` and the `Cl(K)`-action -/

lemma invB11_ne_zero {x : B11} (hx : x ≠ 0) : invB11 x ≠ 0 := by
  intro h0
  have := mul_invB11 hx
  rw [h0, mul_zero] at this
  exact one_ne_zero this.symm

lemma R11_map_mulRight_eq_iff {i₁ i₂ : Bool} {g₁ g₂ : B11} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (heq : (R11 i₁).map (AddMonoidHom.mulRight g₁) = (R11 i₂).map (AddMonoidHom.mulRight g₂)) :
    i₁ = i₂ ∧ ∃ u : (O11 i₁)ˣ, g₁ = (u.1 : B11) * g₂ := by
  set g := g₂ * invB11 g₁
  have hg : g ≠ 0 := by
    intro h0
    have := congrArg (· * g₁) h0
    simp only [g, mul_assoc, invB11_mul hg₁, mul_one, zero_mul] at this
    exact hg₂ this
  have hR : (R11 i₂).map (AddMonoidHom.mulRight g) = R11 i₁ := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : x * g₂ ∈ (R11 i₁).map (AddMonoidHom.mulRight g₁) := heq.symm ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨w, hw, hwg⟩
      change x * (g₂ * invB11 g₁) ∈ R11 i₁
      rw [← mul_assoc, ← show w * g₁ = x * g₂ from hwg, mul_assoc, mul_invB11 hg₁, mul_one]
      exact hw
    · intro hz
      have hmem : z * g₁ ∈ (R11 i₂).map (AddMonoidHom.mulRight g₂) := heq ▸ ⟨z, hz, rfl⟩
      rcases hmem with ⟨x, hx, hxg⟩
      refine ⟨x, hx, ?_⟩
      change x * (g₂ * invB11 g₁) = z
      rw [← mul_assoc, show x * g₂ = z * g₁ from hxg, mul_assoc, mul_invB11 hg₁, mul_one]
  have hO_iff : ∀ y : B11, y ∈ O11 i₁ ↔ conjB11 hg y ∈ O11 i₂ := by
    intro y
    rw [← mul_mem_R11_iff i₁, ← mul_mem_R11_iff i₂]
    constructor
    · intro hy a ha
      have ha1 : a * g ∈ R11 i₁ := hR ▸ ⟨a, ha, rfl⟩
      have h1 : (a * g) * y ∈ R11 i₁ := hy (a * g) ha1
      rw [← hR] at h1
      rcases h1 with ⟨b, hb, hbg⟩
      have heq_b : a * conjB11 hg y = b := by
        change a * (g * y * invB11 g) = b
        calc a * (g * y * invB11 g) = (a * g * y) * invB11 g := by simp only [mul_assoc]
          _ = (b * g) * invB11 g := by rw [← show b * g = a * g * y from hbg]
          _ = b := by rw [mul_assoc, mul_invB11 hg, mul_one]
      rwa [heq_b]
    · intro hy x hx
      rw [← hR] at hx
      rcases hx with ⟨a, ha, hax⟩
      have h1 : a * conjB11 hg y ∈ R11 i₂ := hy a ha
      have h2 : (a * conjB11 hg y) * g ∈ R11 i₁ := hR ▸ ⟨_, h1, rfl⟩
      have heq_x : (a * conjB11 hg y) * g = x * y := by
        change a * (g * y * invB11 g) * g = x * y
        calc a * (g * y * invB11 g) * g = a * g * y * (invB11 g * g) := by simp only [mul_assoc]
          _ = (a * g) * y := by rw [invB11_mul hg, mul_one]
          _ = x * y := by rw [show a * g = x from hax]
      rwa [heq_x] at h2
  have hi : i₁ = i₂ := by
    -- `conjB11 hg` induces a ring equivalence `O11 i₁ ≃+* O11 i₂`, hence `Nat.card (O11 i₁)ˣ = Nat.card (O11 i₂)ˣ`
    let eR : O11 i₁ ≃+* O11 i₂ :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨conjB11 hg y, (hO_iff y).mp hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨(conjB11 hg).symm y, (hO_iff _).mpr (by simpa using hy)⟩
        left_inv := fun ⟨y, _⟩ ↦ by ext1; exact (conjB11 hg).symm_apply_apply y
        right_inv := fun ⟨y, _⟩ ↦ by ext1; exact (conjB11 hg).apply_symm_apply y
        map_mul' := fun a b ↦ by ext1; exact map_mul (conjB11 hg) a.1 b.1
        map_add' := fun a b ↦ by ext1; exact map_add (conjB11 hg) a.1 b.1 }
    have hcard : Nat.card (O11 i₁)ˣ = Nat.card (O11 i₂)ˣ :=
      Nat.card_congr (Units.mapEquiv eR.toMulEquiv).toEquiv
    cases i₁ <;> cases i₂
    · rfl
    · change Nat.card O1ˣ = Nat.card O2ˣ at hcard; rw [card_units_O1, card_units_O2] at hcard; omega
    · change Nat.card O2ˣ = Nat.card O1ˣ at hcard; rw [card_units_O1, card_units_O2] at hcard; omega
    · rfl
  subst hi
  have hg_mem : g ∈ O11 i₁ := (mul_mem_R11_iff i₁ g).mp (fun a ha ↦ hR ▸ ⟨a, ha, rfl⟩)
  have hginv_mem : invB11 g ∈ O11 i₁ := by
    rw [← mul_mem_R11_iff i₁]
    intro a ha
    rw [← hR] at ha
    rcases ha with ⟨b, hb, hba⟩
    have heq_b : a * invB11 g = b := by
      rw [← show b * g = a from hba, mul_assoc, mul_invB11 hg, mul_one]
    rwa [heq_b]
  let u : (O11 i₁)ˣ :=
    { val := ⟨invB11 g, hginv_mem⟩
      inv := ⟨g, hg_mem⟩
      val_inv := by ext1; exact invB11_mul hg
      inv_val := by ext1; exact mul_invB11 hg }
  refine ⟨rfl, u, ?_⟩
  change g₁ = invB11 g * g₂
  have hinv_g : invB11 g = g₁ * invB11 g₂ := by
    calc invB11 g = invB11 g * ((g₂ * invB11 g₁) * (g₁ * invB11 g₂)) := by
          rw [mul_assoc g₂, ← mul_assoc (invB11 g₁), invB11_mul hg₁, one_mul, mul_invB11 hg₂, mul_one]
      _ = (invB11 g * g) * (g₁ * invB11 g₂) := by simp only [g, mul_assoc]
      _ = g₁ * invB11 g₂ := by rw [invB11_mul hg, one_mul]
  rw [hinv_g, mul_assoc, invB11_mul hg₂, mul_one]

/-- Optimal embeddings of `𝓞 K` into `O11 i` (represented by `φ : K →ₐ[ℚ] B11` with `φ (omegaD D) ∈ O11 i`). -/
abbrev Emb11 (D : ℤ) (i : Bool) : Type :=
  { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O11 i }

abbrev Emb11Pair (D : ℤ) : Type := Σ i : Bool, Emb11 D i

def embRel11 (D : ℤ) (x y : Emb11Pair D) : Prop :=
  x.1 = y.1 ∧ ∃ u : (O11 x.1)ˣ, ∀ z, y.2.1 z = (u.1 : B11) * x.2.1 z * invB11 (u.1 : B11)

lemma unit_O11_ne_zero (i : Bool) (u : (O11 i)ˣ) : (u.1 : B11) ≠ 0 := by
  intro h0
  have h1 : ((u.1 : O11 i) * (u.inv : O11 i) : O11 i) = 1 := u.val_inv
  have h2 := congrArg Subtype.val h1
  change (u.1 : B11) * (u.inv : B11) = 1 at h2
  rw [h0, zero_mul] at h2
  exact zero_ne_one h2

lemma invB11_unit_O11 (i : Bool) (u : (O11 i)ˣ) : invB11 (u.1 : B11) = (u.inv : B11) := by
  have hmul : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
  calc invB11 (u.1 : B11) = ((u.inv : B11) * (u.1 : B11)) * invB11 (u.1 : B11) := by rw [hmul, one_mul]
    _ = (u.inv : B11) * ((u.1 : B11) * invB11 (u.1 : B11)) := mul_assoc _ _ _
    _ = (u.inv : B11) := by rw [mul_invB11 (unit_O11_ne_zero i u), mul_one]

def embSetoid11 (D : ℤ) : Setoid (Emb11Pair D) where
  r := embRel11 D
  iseqv :=
    { refl := fun x ↦ ⟨rfl, 1, fun z ↦ by
        change x.2.1 z = (1 : B11) * x.2.1 z * invB11 (1 : B11)
        have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, QuadFieldConj.invQuat, nrd]
        rw [h1, one_mul, mul_one]⟩
      symm := by
        rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
        refine ⟨rfl, u⁻¹, fun z ↦ ?_⟩
        have hz := hu z
        rw [invB11_unit_O11] at hz ⊢
        change φ₁ z = (u.inv : B11) * φ₂ z * (u.1 : B11)
        rw [hz]
        have h1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
        symm
        calc (u.inv : B11) * ((u.1 : B11) * φ₁ z * (u.inv : B11)) * (u.1 : B11)
            = ((u.inv : B11) * (u.1 : B11)) * φ₁ z * ((u.inv : B11) * (u.1 : B11)) := by simp only [mul_assoc]
          _ = φ₁ z := by rw [h1, one_mul, mul_one]
      trans := by
        rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨i₃, φ₃, hφ₃⟩ ⟨rfl, u, hu⟩ ⟨rfl, v, hv⟩
        refine ⟨rfl, v * u, fun z ↦ ?_⟩
        rw [hv z, hu z, invB11_unit_O11, invB11_unit_O11, invB11_unit_O11]
        change (v.1 : B11) * ((u.1 : B11) * φ₁ z * (u.inv : B11)) * (v.inv : B11) =
          ((v.1 : B11) * (u.1 : B11)) * φ₁ z * ((u.inv : B11) * (v.inv : B11))
        simp only [mul_assoc] }

/-- The set of `(O11 i)ˣ`-conjugacy classes of optimal embeddings of `𝓞 K` into `O11 i` (`i ∈ {false, true}`). -/
abbrev X11 (D : ℤ) : Type := Quotient (embSetoid11 D)

def X11.ord {D : ℤ} : X11 D → Bool :=
  Quotient.lift (fun x ↦ x.1) (fun _ _ h ↦ h.1)

/-- The Atkin–Lehner / Frobenius involution `τ₁₁` on `X11 D` given by `j11`-conjugation. -/
noncomputable def tau11 (D : ℤ) : X11 D → X11 D :=
  Quotient.lift
    (fun ⟨i, φ, hφ⟩ ↦ Quotient.mk (embSetoid11 D) ⟨i, j11Conj.toAlgHom.comp φ, by
      cases i; exact j11Conj_O1 hφ; exact j11Conj_O2 hφ⟩)
    (by
      rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
      apply Quotient.sound
      have hu_j : j11Conj (u.1 : B11) ∈ O11 i₁ := by
        cases i₁; exact j11Conj_O1 u.1.2; exact j11Conj_O2 u.1.2
      have huinv_j : j11Conj (u.inv : B11) ∈ O11 i₁ := by
        cases i₁; exact j11Conj_O1 u.inv.2; exact j11Conj_O2 u.inv.2
      let uj : (O11 i₁)ˣ :=
        { val := ⟨j11Conj (u.1 : B11), hu_j⟩
          inv := ⟨j11Conj (u.inv : B11), huinv_j⟩
          val_inv := by
            ext1; change j11Conj (u.1 : B11) * j11Conj (u.inv : B11) = 1
            rw [← map_mul, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv, map_one]
          inv_val := by
            ext1; change j11Conj (u.inv : B11) * j11Conj (u.1 : B11) = 1
            rw [← map_mul, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, map_one] }
      refine ⟨rfl, uj, fun z ↦ ?_⟩
      change j11Conj (φ₂ z) = j11Conj (u.1 : B11) * j11Conj (φ₁ z) * invB11 (uj.1 : B11)
      rw [invB11_unit_O11, hu z, invB11_unit_O11]
      change j11Conj ((u.1 : B11) * φ₁ z * (u.inv : B11)) =
        j11Conj (u.1 : B11) * j11Conj (φ₁ z) * j11Conj (u.inv : B11)
      rw [map_mul, map_mul])

lemma j11Conj_invol (x : B11) : j11Conj (j11Conj x) = x := by
  change (-1 / 11 : ℚ) • (j11 * ((-1 / 11 : ℚ) • (j11 * x * j11)) * j11) = x
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
  calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
      = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
          simp only [mul_assoc]; congr 1; norm_num
    _ = x := by
          rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
            smul_smul]
          norm_num

lemma tau11_invol (D : ℤ) (x : X11 D) : tau11 D (tau11 D x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    dsimp only [tau11]
    apply Quotient.sound
    refine ⟨rfl, 1, fun z ↦ ?_⟩
    have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, QuadFieldConj.invQuat, nrd]
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      Units.val_one, OneMemClass.coe_one, h1, one_mul, mul_one, j11Conj_invol]

lemma tau11_ord (D : ℤ) (x : X11 D) : (tau11 D x).ord = x.ord := by
  induction x using Quotient.ind with
  | _ x => rfl

/-- Complex conjugation on `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
noncomputable def conjX11 (D : ℤ) : X11 D → X11 D :=
  Quotient.lift
    (fun ⟨i, φ, hφ⟩ ↦ Quotient.mk (embSetoid11 D) ⟨i, φ.comp (conjK D), by
      change φ (conjK D (omegaD D)) ∈ O11 i
      rw [conjK_omegaD, map_sub, map_intCast]
      exact (O11 i).sub_mem (intCast_mem (O11 i) D) hφ⟩)
    (by
      rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
      apply Quotient.sound
      exact ⟨rfl, u, fun z ↦ hu (conjK D z)⟩)

lemma conjX11_invol (D : ℤ) (x : X11 D) : conjX11 D (conjX11 D x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    apply Quotient.sound
    refine ⟨rfl, 1, fun z ↦ ?_⟩
    have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, QuadFieldConj.invQuat, nrd]
    change φ z = (1 : B11) * φ (conjK D (conjK D z)) * invB11 (1 : B11)
    have hcc : conjK D (conjK D z) = z := by ext <;> simp [conjK]
    rw [h1, hcc, one_mul, mul_one]

lemma conjX11_ord (D : ℤ) (x : X11 D) : (conjX11 D x).ord = x.ord := by
  induction x using Quotient.ind with
  | _ x => rfl

/-- Given a nonzero ideal `𝔞` of `𝓞 K` and `(i, φ)`, `idealProd11 φ (R11 i) 𝔞` is equal to
`(R11 j).map (AddMonoidHom.mulRight g)` for some `j : Bool` and `g ≠ 0`. -/
lemma idealProd11_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ (j : Bool) (g : B11) (hg : g ≠ 0),
      idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g) ∧
        (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j := by
  have hL_le_R : idealProd11 φ (R11 i) 𝔞 ≤ R11 i :=
    idealProd11_le φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz) 𝔞
  have hL_le : idealProd11 φ (R11 i) 𝔞 ≤ O1.toAddSubgroup := hL_le_R.trans (R11_le_O1 i)
  have hL_mul : ∀ r ∈ O1, ∀ z ∈ idealProd11 φ (R11 i) 𝔞, r * z ∈ idealProd11 φ (R11 i) 𝔞 :=
    idealProd11_mul_left φ (fun r hr z hz ↦ R11_mul_left_O1 i hr hz) 𝔞
  have hL_ne : idealProd11 φ (R11 i) 𝔞 ≠ ⊥ := by
    intro hbot
    obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    have hR_ne : ∃ z ∈ R11 i, z ≠ 0 := by
      cases i
      · exact ⟨1, O1.one_mem, one_ne_zero⟩
      · refine ⟨ofCoord basisI12_11 ![1, 0, 0, 0], ⟨![1, 0, 0, 0], rfl⟩, ?_⟩
        intro h0
        have := congrArg QuaternionAlgebra.re h0
        simp [ofCoord_I12_11] at this
    obtain ⟨z, hz, hz0⟩ := hR_ne
    have hmem : z * φ (α : _) ∈ idealProd11 φ (R11 i) 𝔞 :=
      AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have hφα0 : φ (α : _) ≠ 0 := by
      intro h0
      have hα_val : (α : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 :=
        RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)
      exact hα0 (Subtype.ext hα_val)
    have hmul0 : z = 0 := by
      have := congrArg (· * invB11 (φ (α : _))) hmem
      simp only [mul_assoc, mul_invB11 hφα0, mul_one, zero_mul] at this
      exact this
    exact hz0 hmul0
  have hstep : ∀ (j : Bool) (g : B11) (hg : g ≠ 0),
      idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g) →
      (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j := by
    intro j g hg hEq
    rw [← mul_mem_R11_iff j]
    intro a ha
    have hag : a * g ∈ idealProd11 φ (R11 i) 𝔞 := hEq ▸ ⟨a, ha, rfl⟩
    have hagw : (a * g) * φ (omegaD D) ∈ idealProd11 φ (R11 i) 𝔞 :=
      idealProd11_mul_K φ (R11 i) 𝔞 ⟨omegaD D, omegaD_isIntegral hD_fund⟩ _ hag
    rw [hEq] at hagw
    rcases hagw with ⟨b, hb, hbg⟩
    have heq : a * ((conjB11 hg).toAlgHom.comp φ (omegaD D)) = b := by
      change a * (g * φ (omegaD D) * invB11 g) = b
      calc a * (g * φ (omegaD D) * invB11 g) = (a * g * φ (omegaD D)) * invB11 g := by simp only [mul_assoc]
        _ = (b * g) * invB11 g := by rw [← show b * g = a * g * φ (omegaD D) from hbg]
        _ = b := by rw [mul_assoc, mul_invB11 hg, mul_one]
    rwa [heq]
  rcases leftIdeal_O1_two_classes _ hL_le hL_mul hL_ne with ⟨g, hg, hEq⟩ | ⟨g, hg, hEq⟩
  · exact ⟨false, g, hg, hEq, hstep false g hg hEq⟩
  · exact ⟨true, g, hg, hEq, hstep true g hg hEq⟩

lemma idealProd11_span_singleton {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    idealProd11 φ L (Ideal.span {α}) = L.map (AddMonoidHom.mulRight (φ (α : _))) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, β, hβ, rfl⟩
    rw [Ideal.mem_span_singleton] at hβ
    obtain ⟨γ, rfl⟩ := hβ
    refine ⟨z * φ (γ : _), hLK γ z hz, ?_⟩
    change (z * φ (γ : _)) * φ (α : _) = z * φ (((α * γ : 𝓞 _) : _))
    have hcoe : (((α * γ : 𝓞 _) : QuadraticAlgebra ℚ (D : ℚ) 0)) = (γ : _) * (α : _) := by
      push_cast; ring
    rw [hcoe, map_mul, mul_assoc]
  · rintro _ ⟨z, hz, rfl⟩
    exact AddSubgroup.subset_closure ⟨z, hz, α, Ideal.subset_span rfl, rfl⟩

lemma idealProd11_conjB11 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {g : B11} (hg : g ≠ 0) :
    idealProd11 ((conjB11 hg).toAlgHom.comp φ) L 𝔞 =
      (idealProd11 φ (L.map (AddMonoidHom.mulRight g)) 𝔞).map (AddMonoidHom.mulRight (invB11 g)) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    refine ⟨(z * g) * φ (α : _), AddSubgroup.subset_closure ⟨z * g, ⟨z, hz, rfl⟩, α, hα, rfl⟩, ?_⟩
    change z * g * φ (α : _) * invB11 g = z * (g * φ (α : _) * invB11 g)
    simp only [mul_assoc]
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨_, ⟨z, hz, rfl⟩, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨z, hz, α, hα, ?_⟩
      change z * g * φ (α : _) * invB11 g = z * (g * φ (α : _) * invB11 g)
      simp only [mul_assoc]
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx

lemma idealProd11_rep_sigma {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ p : Σ _j : Bool, { g : B11 // g ≠ 0 },
      idealProd11 φ (R11 i) 𝔞 = (R11 p.1).map (AddMonoidHom.mulRight p.2.1) ∧
        (conjB11 p.2.2).toAlgHom.comp φ (omegaD D) ∈ O11 p.1 := by
  obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
  exact ⟨⟨j, g, hg⟩, hEq, hφ'⟩

noncomputable def idealAct11Raw {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    (x : Emb11Pair D) : X11 D :=
  let p := Classical.choose (idealProd11_rep_sigma hD_neg hD_fund x.1 x.2.1 x.2.2 𝔞 h𝔞)
  let hp := Classical.choose_spec (idealProd11_rep_sigma hD_neg hD_fund x.1 x.2.1 x.2.2 𝔞 h𝔞)
  Quotient.mk (embSetoid11 D) ⟨p.1, (conjB11 p.2.2).toAlgHom.comp x.2.1, hp.2⟩

lemma idealAct11Raw_eq_of_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {g : B11} (hg : g ≠ 0)
    (hEq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g))
    (hφ' : (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j) :
    idealAct11Raw hD_neg hD_fund 𝔞 h𝔞 ⟨i, φ, hφ⟩ =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ := by
  set p := Classical.choose (idealProd11_rep_sigma hD_neg hD_fund i φ hφ 𝔞 h𝔞)
  have hp := Classical.choose_spec (idealProd11_rep_sigma hD_neg hD_fund i φ hφ 𝔞 h𝔞)
  obtain ⟨hj, u, hu⟩ := R11_map_mulRight_eq_iff p.2.2 hg (hp.1.symm.trans hEq)
  have hsound : Quotient.mk (embSetoid11 D) ⟨p.1, (conjB11 p.2.2).toAlgHom.comp φ, hp.2⟩ =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ := by
    apply Quotient.sound
    refine ⟨hj, u⁻¹, fun z ↦ ?_⟩
    change g * φ z * invB11 g = (u.inv : B11) * (p.2.1 * φ z * invB11 p.2.1) * invB11 (u.inv : B11)
    have hinv_uinv : invB11 (u.inv : B11) = (u.1 : B11) := invB11_unit_O11 p.1 u⁻¹
    have hgu : g = (u.inv : B11) * p.2.1 := by
      rw [hu, ← mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, one_mul]
    have hinv_g : invB11 g = invB11 p.2.1 * (u.1 : B11) := by
      calc invB11 g = invB11 g * (g * (invB11 p.2.1 * (u.1 : B11))) := by
            rw [hgu, mul_assoc (u.inv : B11), ← mul_assoc p.2.1, mul_invB11 p.2.2, one_mul,
              show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
        _ = (invB11 g * g) * (invB11 p.2.1 * (u.1 : B11)) := by simp only [mul_assoc]
        _ = invB11 p.2.1 * (u.1 : B11) := by rw [invB11_mul hg, one_mul]
    rw [hinv_uinv, hinv_g, hgu]
    simp only [mul_assoc]
  exact hsound

noncomputable def idealAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) : X11 D → X11 D :=
  Quotient.lift (idealAct11Raw hD_neg hD_fund 𝔞 h𝔞) (by
    rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero i₁ u
    have hφ₂_eq : φ₂ = (conjB11 hu_ne).toAlgHom.comp φ₁ := by
      apply AlgHom.ext; intro z; exact hu z
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i₁ φ₁ hφ₁ 𝔞 h𝔞
    rw [idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ₁ hg hEq hφ']
    have hR_u : (R11 i₁).map (AddMonoidHom.mulRight (u.1 : B11)) = R11 i₁ := by
      ext z; constructor
      · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff i₁ _).mpr u.1.2 a ha
      · intro hz
        refine ⟨z * (u.inv : B11), (mul_mem_R11_iff i₁ _).mpr u.inv.2 z hz, ?_⟩
        change z * (u.inv : B11) * (u.1 : B11) = z
        rw [mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
    have hg' : g * invB11 (u.1 : B11) ≠ 0 := by
      intro h0
      have := congrArg (· * (u.1 : B11)) h0
      simp only [mul_assoc, invB11_mul hu_ne, mul_one, zero_mul] at this
      exact hg this
    have hEq2 : idealProd11 φ₂ (R11 i₁) 𝔞 = (R11 j).map (AddMonoidHom.mulRight (g * invB11 (u.1 : B11))) := by
      rw [hφ₂_eq, idealProd11_conjB11, hR_u, hEq, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z g (invB11 (u.1 : B11))
    have hconj_eq : (conjB11 hg').toAlgHom.comp φ₂ = (conjB11 hg).toAlgHom.comp φ₁ := by
      apply AlgHom.ext; intro z
      rw [hφ₂_eq]
      change (g * invB11 (u.1 : B11)) * ((u.1 : B11) * φ₁ z * invB11 (u.1 : B11)) *
          invB11 (g * invB11 (u.1 : B11)) = g * φ₁ z * invB11 g
      have hinv : invB11 (g * invB11 (u.1 : B11)) = (u.1 : B11) * invB11 g := by
        calc invB11 (g * invB11 (u.1 : B11))
            = invB11 (g * invB11 (u.1 : B11)) * ((g * invB11 (u.1 : B11)) * ((u.1 : B11) * invB11 g)) := by
                rw [mul_assoc g, ← mul_assoc (invB11 (u.1 : B11)), invB11_mul hu_ne, one_mul,
                  mul_invB11 hg, mul_one]
          _ = (invB11 (g * invB11 (u.1 : B11)) * (g * invB11 (u.1 : B11))) * ((u.1 : B11) * invB11 g) := by
                simp only [mul_assoc]
          _ = (u.1 : B11) * invB11 g := by rw [invB11_mul hg', one_mul]
      rw [hinv]
      calc g * invB11 (u.1 : B11) * ((u.1 : B11) * φ₁ z * invB11 (u.1 : B11)) * ((u.1 : B11) * invB11 g)
          = g * (invB11 (u.1 : B11) * (u.1 : B11)) * φ₁ z * (invB11 (u.1 : B11) * (u.1 : B11)) * invB11 g := by
              simp only [mul_assoc]
        _ = g * φ₁ z * invB11 g := by rw [invB11_mul hu_ne, mul_one, mul_one]
    have hφ₂' : (conjB11 hg').toAlgHom.comp φ₂ (omegaD D) ∈ O11 j := by
      rw [hconj_eq]; exact hφ'
    rw [idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ₂ hg' hEq2 hφ₂']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq.symm)))

lemma idealAct11_eq_of_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {g : B11} (hg : g ≠ 0)
    (hEq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g))
    (hφ' : (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j) :
    idealAct11 hD_neg hD_fund 𝔞 h𝔞 (Quotient.mk (embSetoid11 D) ⟨i, φ, hφ⟩) =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ :=
  idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq hφ'

lemma idealAct11_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X11 D) :
    idealAct11 hD_neg hD_fund ⊤ top_ne_bot x = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    have hEq : idealProd11 φ (R11 i) ⊤ = (R11 i).map (AddMonoidHom.mulRight (1 : B11)) := by
      rw [idealProd11_top φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz)]
      ext z; simp [AddMonoidHom.coe_mulRight]
    have h1 : (conjB11 (one_ne_zero : (1 : B11) ≠ 0)).toAlgHom.comp φ = φ := by
      apply AlgHom.ext; intro z; change (1 : B11) * φ z * invB11 (1 : B11) = φ z
      have : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, QuadFieldConj.invQuat, nrd]
      rw [this, one_mul, mul_one]
    rw [idealAct11_eq_of_rep hD_neg hD_fund ⊤ top_ne_bot hφ one_ne_zero hEq (by rw [h1]; exact hφ)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))

lemma idealAct11_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (x : X11 D) :
    idealAct11 hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) x =
      idealAct11 hD_neg hD_fund 𝔟 h𝔟 (idealAct11 hD_neg hD_fund 𝔞 h𝔞 x) := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    obtain ⟨j, g, hg, hEq1, hφ1⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
    set φ1 := (conjB11 hg).toAlgHom.comp φ
    obtain ⟨k, h, hh, hEq2, hφ2⟩ := idealProd11_rep hD_neg hD_fund j φ1 hφ1 𝔟 h𝔟
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq1 hφ1,
      idealAct11_eq_of_rep hD_neg hD_fund 𝔟 h𝔟 hφ1 hh hEq2 hφ2]
    have hhg : h * g ≠ 0 := by
      intro h0
      have := congrArg (· * invB11 g) h0
      simp only [mul_assoc, mul_invB11 hg, mul_one, zero_mul] at this
      exact hh this
    have hEq12 : idealProd11 φ (R11 i) (𝔞 * 𝔟) = (R11 k).map (AddMonoidHom.mulRight (h * g)) := by
      rw [← idealProd11_mul_ideal, hEq1]
      have hmap : idealProd11 φ ((R11 j).map (AddMonoidHom.mulRight g)) 𝔟 =
          (idealProd11 φ1 (R11 j) 𝔟).map (AddMonoidHom.mulRight g) := by
        rw [show φ1 = (conjB11 hg).toAlgHom.comp φ from rfl, idealProd11_conjB11, AddSubgroup.map_map]
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
        constructor
        · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg, mul_one]⟩
        · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg, mul_one]
      rw [hmap, hEq2, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z h g
    have hconj12 : (conjB11 hhg).toAlgHom.comp φ = (conjB11 hh).toAlgHom.comp φ1 := by
      apply AlgHom.ext; intro z
      change (h * g) * φ z * invB11 (h * g) = h * (g * φ z * invB11 g) * invB11 h
      have hinv : invB11 (h * g) = invB11 g * invB11 h := by
        calc invB11 (h * g) = invB11 (h * g) * ((h * g) * (invB11 g * invB11 h)) := by
              rw [mul_assoc h, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hh, mul_one]
          _ = (invB11 (h * g) * (h * g)) * (invB11 g * invB11 h) := by simp only [mul_assoc]
          _ = invB11 g * invB11 h := by rw [invB11_mul hhg, one_mul]
      rw [hinv]; simp only [mul_assoc]
    rw [idealAct11_eq_of_rep hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hφ hhg hEq12 (by rw [hconj12]; exact hφ2)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj12))

lemma idealAct11_span_singleton {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)} (hα : α ≠ 0) (x : X11 D) :
    idealAct11 hD_neg hD_fund (Ideal.span {α}) (mt Ideal.span_singleton_eq_bot.mp hα) x = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    have hφα : φ (α : _) ≠ 0 := by
      intro h0
      exact hα (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
    have hEq : idealProd11 φ (R11 i) (Ideal.span {α}) = (R11 i).map (AddMonoidHom.mulRight (φ (α : _))) :=
      idealProd11_span_singleton φ (R11 i)
        (fun β z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ β) z hz) α
    have hcomm : (conjB11 hφα).toAlgHom.comp φ = φ := by
      apply AlgHom.ext; intro z
      change φ (α : _) * φ z * invB11 (φ (α : _)) = φ z
      rw [← map_mul, mul_comm (α : QuadraticAlgebra ℚ (D : ℚ) 0) z, map_mul, mul_assoc, mul_invB11 hφα, mul_one]
    rw [idealAct11_eq_of_rep hD_neg hD_fund (Ideal.span {α}) (mt Ideal.span_singleton_eq_bot.mp hα)
      hφ hφα hEq (by rw [hcomm]; exact hφ)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hcomm))

lemma idealAct11_tau11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (x : X11 D) :
    tau11 D (idealAct11 hD_neg hD_fund 𝔞 h𝔞 x) = idealAct11 hD_neg hD_fund 𝔞 h𝔞 (tau11 D x) := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq hφ']
    have hφj : j11Conj.toAlgHom.comp φ (omegaD D) ∈ O11 i := by
      cases i; exact j11Conj_O1 hφ; exact j11Conj_O2 hφ
    have hgj : j11Conj g ≠ 0 := by
      intro h0
      exact hg (by rw [← j11Conj_invol g, h0, map_zero])
    have hEq_j : idealProd11 (j11Conj.toAlgHom.comp φ) (R11 i) 𝔞 =
        (R11 j).map (AddMonoidHom.mulRight (j11Conj g)) := by
      have h1 : idealProd11 (j11Conj.toAlgHom.comp φ) (R11 i) 𝔞 =
          (idealProd11 φ (R11 i) 𝔞).map j11Conj.toAddMonoidHom := by
        refine le_antisymm ?_ ?_
        · rw [idealProd11, AddSubgroup.closure_le]
          rintro _ ⟨z, hz, α, hα, rfl⟩
          refine ⟨j11Conj z * φ (α : _), AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 i hz, α, hα, rfl⟩, ?_⟩
          change j11Conj (j11Conj z * φ (α : _)) = z * j11Conj (φ (α : _))
          rw [map_mul, j11Conj_invol]
        · rintro _ ⟨w, hw, rfl⟩
          induction hw using AddSubgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨z, hz, α, hα, rfl⟩
            refine AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 i hz, α, hα, ?_⟩
            change j11Conj (z * φ (α : _)) = j11Conj z * j11Conj (φ (α : _))
            exact map_mul j11Conj z (φ (α : _))
          | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
          | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
          | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
      rw [h1, hEq]
      ext z; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨j11Conj a, j11Conj_R11 j ha, ?_⟩
        change j11Conj a * j11Conj g = j11Conj (a * g)
        exact (map_mul j11Conj a g).symm
      · rintro ⟨a, ha, rfl⟩
        refine ⟨j11Conj a * g, ⟨j11Conj a, j11Conj_R11 j ha, rfl⟩, ?_⟩
        change j11Conj (j11Conj a * g) = a * j11Conj g
        rw [map_mul, j11Conj_invol]
    have hconj_j : (conjB11 hgj).toAlgHom.comp (j11Conj.toAlgHom.comp φ) =
        j11Conj.toAlgHom.comp ((conjB11 hg).toAlgHom.comp φ) := by
      apply AlgHom.ext; intro z
      change j11Conj g * j11Conj (φ z) * invB11 (j11Conj g) = j11Conj (g * φ z * invB11 g)
      have hinv_j : invB11 (j11Conj g) = j11Conj (invB11 g) := by
        calc invB11 (j11Conj g) = invB11 (j11Conj g) * (j11Conj g * j11Conj (invB11 g)) := by
              rw [← map_mul, mul_invB11 hg, map_one, mul_one]
          _ = (invB11 (j11Conj g) * j11Conj g) * j11Conj (invB11 g) := by simp only [mul_assoc]
          _ = j11Conj (invB11 g) := by rw [invB11_mul hgj, one_mul]
      rw [hinv_j, map_mul, map_mul]
    have hφj' : (conjB11 hgj).toAlgHom.comp (j11Conj.toAlgHom.comp φ) (omegaD D) ∈ O11 j := by
      rw [hconj_j]; cases j; exact j11Conj_O1 hφ'; exact j11Conj_O2 hφ'
    change Quotient.mk (embSetoid11 D) ⟨j, j11Conj.toAlgHom.comp ((conjB11 hg).toAlgHom.comp φ), _⟩ =
      idealAct11 hD_neg hD_fund 𝔞 h𝔞 (Quotient.mk (embSetoid11 D) ⟨i, j11Conj.toAlgHom.comp φ, hφj⟩)
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφj hgj hEq_j hφj']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_j.symm))

/-- The `Cl(K)`-action on `X11 D`. -/
noncomputable def clKAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) : X11 D :=
  let 𝔞 := Classical.choose (ClassGroup.mk0_surjective A)
  idealAct11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

lemma clKAct11_mk0 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) (x : X11 D) :
    clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x =
      idealAct11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x := by
  dsimp only [clKAct11]
  set 𝔟 := Classical.choose (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  have h𝔟_eq : ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 :=
    Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  rw [ClassGroup.mk0_eq_mk0_iff] at h𝔟_eq
  obtain ⟨a, b, ha, hb, hab⟩ := h𝔟_eq
  have h1 := idealAct11_mul hD_neg hD_fund (Ideal.span {a}) 𝔟.1
    (mt Ideal.span_singleton_eq_bot.mp ha) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x
  have h2 := idealAct11_mul hD_neg hD_fund (Ideal.span {b}) 𝔞.1
    (mt Ideal.span_singleton_eq_bot.mp hb) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x
  rw [idealAct11_span_singleton hD_neg hD_fund ha] at h1
  rw [idealAct11_span_singleton hD_neg hD_fund hb] at h2
  have hEq : Ideal.span {a} * 𝔟.1 = Ideal.span {b} * 𝔞.1 := by
    simpa only [Ideal.submodule_span_eq] using hab
  rw [← h1, ← h2]
  congr 1

lemma clKAct11_one {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X11 D) :
    clKAct11 hD_neg hD_fund 1 x = x := by
  have h1 : (1 : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ClassGroup.mk0 1 :=
    (map_one ClassGroup.mk0).symm
  rw [h1, clKAct11_mk0]
  have htop : (1 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))).1 = ⊤ :=
    Ideal.one_eq_top
  convert idealAct11_top hD_neg hD_fund x using 2

lemma clKAct11_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    clKAct11 hD_neg hD_fund (A * B) x =
      clKAct11 hD_neg hD_fund B (clKAct11 hD_neg hD_fund A x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  obtain ⟨𝔟, rfl⟩ := ClassGroup.mk0_surjective B
  rw [← map_mul, clKAct11_mk0, clKAct11_mk0, clKAct11_mk0]
  exact idealAct11_mul hD_neg hD_fund 𝔞.1 𝔟.1
    (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x

lemma clKAct11_tau11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    tau11 D (clKAct11 hD_neg hD_fund A x) = clKAct11 hD_neg hD_fund A (tau11 D x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  rw [clKAct11_mk0, clKAct11_mk0]
  exact idealAct11_tau11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

lemma idealProd11_eq_self_iff_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔟 : 𝔟 ≠ ⊥)
    (heq : idealProd11 φ (R11 i) 𝔟 = R11 i) : 𝔟 = ⊤ := by
  by_contra hne
  obtain ⟨𝔭, h𝔭_max, h𝔟_le_𝔭⟩ := Ideal.exists_le_maximal 𝔟 hne
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun hbot ↦ h𝔟 (le_bot_iff.mp (h𝔟_le_𝔭.trans hbot.le))
  have h𝔭_eq : idealProd11 φ (R11 i) 𝔭 = R11 i := by
    refine le_antisymm
      (idealProd11_le φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz) 𝔭)
      (?_)
    conv_lhs => rw [← heq]
    rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    exact AddSubgroup.subset_closure ⟨z, hz, α, h𝔟_le_𝔭 hα, rfl⟩
  -- Pick a nonzero integer `m ∈ 𝔭` (e.g. `m = norm(α)` for `0 ≠ α ∈ 𝔭`)
  obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔭_ne
  obtain ⟨a, b, hab⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  have hconj_int : IsIntegral ℤ (conjK D α.1) := by
    rw [hab, map_add, map_mul, map_intCast, map_intCast, conjK_omegaD]
    exact IsIntegral.add (isIntegral_intCast a)
      (IsIntegral.mul (isIntegral_intCast b) (IsIntegral.sub (isIntegral_intCast D) (omegaD_isIntegral hD_fund)))
  let αbar : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨conjK D α.1, hconj_int⟩
  have hprod_int : ∃ m : ℤ, m ≠ 0 ∧ (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = α * αbar := by
    let c : ℤ := (D ^ 2 - D) / 4
    have hdvd4 : (4 : ℤ) ∣ D ^ 2 - D := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, _⟩ | ⟨_, _⟩
      · have : D = 4 * (D / 4) + 1 := by omega
        rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
      · have : D = 4 * (D / 4) := by omega
        rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
    have hc : (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
      have : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd4
      linarith [show (4 : ℚ) * (c : ℚ) = (D : ℚ) ^ 2 - (D : ℚ) by exact_mod_cast this]
    refine ⟨a ^ 2 + a * b * D + b ^ 2 * c, ?_, ?_⟩
    · intro h0
      have hre : (α.1 * conjK D α.1).re = ((a ^ 2 + a * b * D + b ^ 2 * c : ℤ) : ℚ) := by
        rw [hab]
        simp only [conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          Int.cast_add, Int.cast_mul, Int.cast_pow, hc]
        ring
      have hnr : (α.1 * conjK D α.1).re = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
        simp [conjK]; ring
      rw [h0, Int.cast_zero] at hre
      have hD_q : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
      have hsq : α.1.re ^ 2 + (-(D : ℚ)) * α.1.im ^ 2 = 0 := by linear_combination -hnr + hre
      have hre0 : α.1.re = 0 := by
        nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.im, mul_nonneg (show 0 ≤ -(D : ℚ) by linarith) (sq_nonneg α.1.im)]
      have him0 : α.1.im = 0 := by
        have him_sq : α.1.im ^ 2 = 0 := by nlinarith [sq_nonneg α.1.re]
        exact sq_eq_zero_iff.mp him_sq
      exact hα0 (Subtype.ext (by change α.1 = 0; ext <;> simp [hre0, him0]))
    · ext1
      change ((a ^ 2 + a * b * D + b ^ 2 * c : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = α.1 * conjK D α.1
      rw [hab]
      ext
      · rw [QuadraticAlgebra.re_intCast]
        simp only [conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          Int.cast_add, Int.cast_mul, Int.cast_pow, hc]
        ring
      · simp only [QuadraticAlgebra.im_intCast, conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast]
        ring
  obtain ⟨m, hm0, hm_eq⟩ := hprod_int
  have hm_mem : (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := hm_eq ▸ Ideal.mul_mem_right αbar 𝔭 hα
  have hspan_le : Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_mem)
  obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hspan_le
  have hm_ne_OK : (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
    simp at hre
    exact hm0 hre
  have h𝔮_ne : 𝔮 ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mul_bot] at h𝔮_eq
    exact hm_ne_OK (Ideal.span_singleton_eq_bot.mp h𝔮_eq)
  -- `idealProd11 φ (R11 i) 𝔮 = idealProd11 φ (R11 i) (𝔭 * 𝔮) = m • R11 i`, so `(m⁻¹ • φ β) ∈ O11 i` for all `β ∈ 𝔮`
  have h𝔮_eq_m : idealProd11 φ (R11 i) 𝔮 = (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) := by
    calc idealProd11 φ (R11 i) 𝔮
        = idealProd11 φ (idealProd11 φ (R11 i) 𝔭) 𝔮 := by rw [h𝔭_eq]
      _ = idealProd11 φ (R11 i) (𝔭 * 𝔮) := idealProd11_mul_ideal φ (R11 i) 𝔭 𝔮
      _ = idealProd11 φ (R11 i) (Ideal.span {(m : 𝓞 _)}) := by rw [← h𝔮_eq]
      _ = (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) :=
            idealProd11_span_int φ (R11 i)
              (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) m
  have hm_q0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have h𝔮_le_span : 𝔮 ≤ Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro β hβ
    rw [Ideal.mem_span_singleton]
    have hO11 : ((m : ℚ)⁻¹ • φ (β : _)) ∈ O11 i := by
      rw [← mul_mem_R11_iff i]
      intro a ha
      have hmem : a * φ (β : _) ∈ (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) :=
        h𝔮_eq_m ▸ AddSubgroup.subset_closure ⟨a, ha, β, hβ, rfl⟩
      rcases hmem with ⟨b, hb, hmb⟩
      have heq : a * ((m : ℚ)⁻¹ • φ (β : _)) = b := by
        rw [Algebra.mul_smul_comm, ← show ((m : ℚ) : B11) * b = a * φ (β : _) from hmb]
        ext <;> simp [hm_q0]
      rwa [heq]
    have hφ_int : IsIntegral ℤ (φ ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
      rw [map_smul]; exact isIntegral_O11 i hO11
    have hint : IsIntegral ℤ ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      obtain ⟨P, hP_mon, hP_ev⟩ := hφ_int
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
        RingHom.ext_int _ _
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    refine ⟨⟨(m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0), hint⟩, ?_⟩
    ext1
    change (β : QuadraticAlgebra ℚ (D : ℚ) 0) =
      ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0))
    rw [Algebra.mul_smul_comm]
    have : ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (m : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      ext <;> simp
    rw [this, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hm_q0, one_smul]
  have h𝔭_eq_top : 𝔭 = ⊤ :=
    mul_right_cancel₀ h𝔮_ne (by rw [Ideal.top_mul]; exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_span))
  exact h𝔭_max.ne_top h𝔭_eq_top

lemma clKAct11_free {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} {x : X11 D}
    (h : clKAct11 hD_neg hD_fund A x = x) : A = 1 := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0] at h
    have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hEq hφ'] at h
    have hrel := Quotient.exact h
    rcases hrel with ⟨rfl, u, hu⟩
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
    -- `u.1 * g` commutes with `φ`, so `u.1 * g = φ α` for some `α ∈ K`
    have hcomm : ∀ z, (u.1 : B11) * g * φ z = φ z * ((u.1 : B11) * g) := by
      intro z
      have hz := hu z
      change φ z = (u.1 : B11) * (g * φ z * invB11 g) * invB11 (u.1 : B11) at hz
      calc (u.1 : B11) * g * φ z
          = (u.1 : B11) * (g * φ z * (invB11 g * g)) := by rw [invB11_mul hg, mul_one]; simp only [mul_assoc]
        _ = (u.1 : B11) * (g * φ z * invB11 g) * (invB11 (u.1 : B11) * (u.1 : B11)) * g := by
              rw [invB11_mul hu_ne, mul_one]; simp only [mul_assoc]
        _ = ((u.1 : B11) * (g * φ z * invB11 g) * invB11 (u.1 : B11)) * ((u.1 : B11) * g) := by
              simp only [mul_assoc]
        _ = φ z * ((u.1 : B11) * g) := by rw [← hz]
    obtain ⟨α, hα_eq⟩ := centralizer_K_in_B11 hD_neg φ (hcomm ⟨0, 1⟩)
    have hEq_α : idealProd11 φ (R11 j) 𝔞.1 = (R11 j).map (AddMonoidHom.mulRight (φ α)) := by
      rw [hEq, hα_eq]
      have hR_u : (R11 j).map (AddMonoidHom.mulRight (u.1 : B11)) = R11 j := by
        ext z; constructor
        · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff j _).mpr u.1.2 a ha
        · intro hz
          refine ⟨z * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 z hz, ?_⟩
          change z * (u.inv : B11) * (u.1 : B11) = z
          rw [mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
      conv_lhs => rw [← hR_u]
      rw [AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z (u.1 : B11) g
    have hφα_ne : φ α ≠ 0 := by
      rw [hα_eq]
      intro h0
      have := congrArg ((u.inv : B11) * ·) h0
      rw [← mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val,
        one_mul, mul_zero] at this
      exact hg this
    have hα_ne : α ≠ 0 := fun h0 ↦ hφα_ne (h0 ▸ map_zero φ)
    -- `φ α ∈ O11 j`, so `α ∈ 𝓞 K`
    have hφα_O : φ α ∈ O11 j := by
      rw [← mul_mem_R11_iff j]
      intro a ha
      have hle := idealProd11_le φ
        (fun β z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ β) z hz) 𝔞.1
      have hmem : a * φ α ∈ idealProd11 φ (R11 j) 𝔞.1 := by rw [hEq_α]; exact ⟨a, ha, rfl⟩
      exact hle hmem
    have hα_int : IsIntegral ℤ α := by
      obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O11 j hφα_O
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
        RingHom.ext_int _ _
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    let α₀ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨α, hα_int⟩
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hα_ne (congrArg Subtype.val h0)
    -- `𝔞.1 ≤ Ideal.span {α₀}`
    have h𝔞_le : 𝔞.1 ≤ Ideal.span {α₀} := by
      intro β hβ
      rw [Ideal.mem_span_singleton]
      have hdiv_O : φ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) ∈ O11 j := by
        rw [← mul_mem_R11_iff j]
        intro a ha
        have hmem : a * φ (β : _) ∈ (R11 j).map (AddMonoidHom.mulRight (φ α)) :=
          hEq_α ▸ AddSubgroup.subset_closure ⟨a, ha, β, hβ, rfl⟩
        rcases hmem with ⟨b, hb, hba⟩
        have heq : a * φ ((β : _) * α⁻¹) = b := by
          rw [map_mul, ← mul_assoc, ← show b * φ α = a * φ (β : _) from hba, mul_assoc,
            ← map_mul, mul_inv_cancel₀ hα_ne, map_one, mul_one]
        rwa [heq]
      have hdiv_int : IsIntegral ℤ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) := by
        obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O11 j hdiv_O
        refine ⟨P, hP_mon, ?_⟩
        apply RingHom.injective φ.toRingHom
        rw [map_zero, ← hP_ev]
        have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
          RingHom.ext_int _ _
        rw [← heq]
        exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
      refine ⟨⟨(β : _) * α⁻¹, hdiv_int⟩, ?_⟩
      ext1; change (β : QuadraticAlgebra ℚ (D : ℚ) 0) = α * ((β : _) * α⁻¹)
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
    obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
    have h𝔟_prod : idealProd11 φ (R11 j) 𝔟 = R11 j := by
      have h1 : (idealProd11 φ (R11 j) 𝔟).map (AddMonoidHom.mulRight (φ α)) =
          (R11 j).map (AddMonoidHom.mulRight (φ α)) := by
        rw [← hEq_α, h𝔟_eq, mul_comm, ← idealProd11_mul_ideal,
          idealProd11_span_singleton φ _ (idealProd11_mul_K φ (R11 j) 𝔟) α₀]
        rfl
      ext z; constructor
      · intro hz
        have hmem : z * φ α ∈ (R11 j).map (AddMonoidHom.mulRight (φ α)) := h1 ▸ ⟨z, hz, rfl⟩
        rcases hmem with ⟨w, hw, hwz⟩
        have hzw : z = w := by
          have := congrArg (· * invB11 (φ α)) hwz
          simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB11 hφα_ne, mul_one] using this.symm
        rwa [hzw]
      · intro hz
        have hmem : z * φ α ∈ (idealProd11 φ (R11 j) 𝔟).map (AddMonoidHom.mulRight (φ α)) :=
          h1.symm ▸ ⟨z, hz, rfl⟩
        rcases hmem with ⟨w, hw, hwz⟩
        have hzw : z = w := by
          have := congrArg (· * invB11 (φ α)) hwz
          simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB11 hφα_ne, mul_one] using this.symm
        rwa [hzw]
    have h𝔟_top : 𝔟 = ⊤ := idealProd11_eq_self_iff_top hD_neg hD_fund j φ hφ 𝔟 h𝔟_ne h𝔟_prod
    have h𝔞_span : 𝔞.1 = Ideal.span {α₀} := by rw [h𝔟_eq, h𝔟_top, Ideal.mul_top]
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨α₀, by simpa only [Ideal.submodule_span_eq] using h𝔞_span⟩⟩

lemma clKAct11_or_tau11_transitive {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x₁ x₂ : X11 D) :
    ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      clKAct11 hD_neg hD_fund A x₁ = x₂ ∨ tau11 D (clKAct11 hD_neg hD_fund A x₁) = x₂ := by
  induction x₁ using Quotient.ind with
  | _ x₁ =>
    induction x₂ using Quotient.ind with
    | _ x₂ =>
      rcases x₁ with ⟨i₁, φ₁, hφ₁⟩
      rcases x₂ with ⟨i₂, φ₂, hφ₂⟩
      obtain ⟨g, hg, hφ₂_eq⟩ := QuadFieldConj.exists_conj_of_algHom (by norm_num) (by norm_num) hD_neg φ₁ φ₂
      -- Choose `M : ℕ+` so `M • (R11 i₂ * g) ≤ R11 i₁`
      have hexM : ∃ M : ℕ, 0 < M ∧
          (R11 i₂).map (AddMonoidHom.mulRight ((M : ℚ) • g)) ≤ R11 i₁ := by
        let b : Fin 4 → B11 := fun k ↦ (coordR11Equiv i₂ (Pi.single k 1)).1 * g
        have hden : ∀ k : Fin 4, ∃ m : ℕ, 0 < m ∧ (m : ℚ) • b k ∈ R11 i₁ := by
          intro k
          let q := b k
          let d : ℕ := 2 * q.re.den * q.imI.den * q.imJ.den * q.imK.den
          have hd0 : 0 < d := by
            have := q.re.den_nz; have := q.imI.den_nz; have := q.imJ.den_nz; have := q.imK.den_nz
            positivity
          refine ⟨2 * d, by omega, ?_⟩
          have hmul : ∀ r : ℚ, (r.den : ℕ) ∣ d → ∃ z : ℤ, (2 : ℚ) * ((d : ℚ) * r) = 2 * (z : ℚ) := by
            intro r hr
            refine ⟨(d / r.den : ℕ) * r.num, ?_⟩
            have h1 : (r.den : ℚ) * r = r.num := by
              have hne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
              calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [Rat.num_div_den]
                _ = r.num := mul_div_cancel₀ _ hne
            have h2 : d = (d / r.den) * r.den := (Nat.div_mul_cancel hr).symm
            have h3 : (d : ℚ) * r = (((d / r.den : ℕ) : ℤ) * r.num : ℤ) := by
              conv_lhs => rw [h2]; simp [Nat.cast_mul, mul_assoc, h1]
              push_cast; rfl
            rw [h3]
          obtain ⟨z0, hz0⟩ := hmul q.re (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
          obtain ⟨z1, hz1⟩ := hmul q.imI (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          obtain ⟨z2, hz2⟩ := hmul q.imJ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          obtain ⟨z3, hz3⟩ := hmul q.imK (dvd_mul_left _ _)
          have h0 : (d : ℚ) * (b k).re = (z0 : ℚ) := by linarith [hz0]
          have h1 : (d : ℚ) * (b k).imI = (z1 : ℚ) := by linarith [hz1]
          have h2 : (d : ℚ) * (b k).imJ = (z2 : ℚ) := by linarith [hz2]
          have h3 : (d : ℚ) * (b k).imK = (z3 : ℚ) := by linarith [hz3]
          cases i₁
          · refine ⟨![2 * z0 - 2 * z2, 2 * z1 - 2 * z3, 4 * z2, 4 * z3], ?_⟩
            ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, mul_assoc, h0, h1, h2, h3] <;> ring
          · refine ⟨![z0 + z2 + 2 * z3, -4 * z2, -4 * z3, z1 + 2 * z2 + z3], ?_⟩
            ext <;> simp [ofCoord_I12_11, mul_assoc, h0, h1, h2, h3] <;> ring
        choose m hm_pos hm_mem using hden
        let M : ℕ := m 0 * m 1 * m 2 * m 3
        have hM_pos : 0 < M := by have := hm_pos 0; have := hm_pos 1; have := hm_pos 2; have := hm_pos 3; positivity
        refine ⟨M, hM_pos, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hx_sum : x = ∑ k : Fin 4, ((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) •
            (coordR11Equiv i₂ (Pi.single k 1)).1 := by
          have h1 : (⟨x, hx⟩ : R11 i₂) =
              ∑ k : Fin 4, ((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) • coordR11Equiv i₂ (Pi.single k 1) := by
            apply (coordR11Equiv i₂).symm.injective
            rw [map_sum]
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          exact congrArg Subtype.val h1
        change x * ((M : ℚ) • g) ∈ R11 i₁
        rw [hx_sum, Finset.sum_mul]
        refine (R11 i₁).sum_mem fun k _ ↦ ?_
        have hk_dvd : m k ∣ M := by
          fin_cases k
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          · exact dvd_mul_left _ _
        obtain ⟨t, ht⟩ := hk_dvd
        have hterm : (((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) • (coordR11Equiv i₂ (Pi.single k 1)).1) *
            ((M : ℚ) • g) = (((coordR11Equiv i₂).symm ⟨x, hx⟩ k * (t : ℤ)) : ℤ) • ((m k : ℚ) • b k) := by
          dsimp only [b]
          rw [ht, Nat.cast_mul, mul_comm (m k : ℚ) (t : ℚ)]
          ext <;> (simp; ring)
        rw [hterm]
        exact (R11 i₁).zsmul_mem (hm_mem k) _
      obtain ⟨M, hM_pos, hL_le⟩ := hexM
      set gM : B11 := (M : ℚ) • g
      have hgM : gM ≠ 0 := by
        intro h0
        have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        exact hg (by simpa [gM, hMq] using congrArg ((M : ℚ)⁻¹ • ·) h0)
      let L : AddSubgroup B11 := (R11 i₂).map (AddMonoidHom.mulRight gM)
      have hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L := by
        rintro r hr _ ⟨a, ha, rfl⟩
        refine ⟨r * a, R11_mul_left_O1 i₂ hr ha, ?_⟩
        exact mul_assoc r a gM
      have hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L := by
        rintro α _ ⟨a, ha, rfl⟩
        refine ⟨a * φ₂ (α : _), (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂ hφ₂ α) a ha, ?_⟩
        change (a * φ₂ (α : _)) * gM = (a * gM) * φ₁ (α : _)
        have hφ₂_gM : φ₂ (α : _) * gM = gM * φ₁ (α : _) := by
          rw [hφ₂_eq]
          change (g * φ₁ (α : _) * invB11 g) * ((M : ℚ) • g) = ((M : ℚ) • g) * φ₁ (α : _)
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc (g * φ₁ (α : _)),
            invB11_mul hg, mul_one]
        rw [mul_assoc, hφ₂_gM, ← mul_assoc]
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        have hR_ne : ∃ a ∈ R11 i₂, a ≠ 0 := by
          cases i₂
          · exact ⟨1, O1.one_mem, one_ne_zero⟩
          · refine ⟨ofCoord basisI12_11 ![1, 0, 0, 0], ⟨![1, 0, 0, 0], rfl⟩, ?_⟩
            intro h0; have := congrArg QuaternionAlgebra.re h0; simp [ofCoord_I12_11] at this
        obtain ⟨a, ha, ha0⟩ := hR_ne
        have hmem : a * gM ∈ L := ⟨a, ha, rfl⟩
        rw [hbot, AddSubgroup.mem_bot] at hmem
        have := congrArg (· * invB11 gM) hmem
        rw [mul_assoc, mul_invB11 hgM, mul_one, zero_mul] at this
        exact ha0 this
      obtain ⟨k, 𝔞, h𝔞_ne, hL_fact⟩ :=
        exists_ideal_mul_j11_pow hD_neg hD_fund i₁ φ₁ hφ₁ hL_le hL_mul hL_K hL_ne
      let 𝔞0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞_ne⟩
      refine ⟨ClassGroup.mk0 𝔞0, ?_⟩
      rw [clKAct11_mk0]
      have hj11_pow : ∀ q : ℕ, j11 ^ (2 * q) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) := by
        intro q
        induction q with
        | zero => ext <;> simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, ih, pow_two, j11_sq, pow_succ]
          ext <;> simp
      rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · -- `k = q + q` is even: `clKAct11 [𝔞] x₁ = x₂`
        left
        have hk_eq : j11 ^ (q + q) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) := by
          rw [← two_mul]; exact hj11_pow q
        set c : ℚ := ((-11 : ℚ) ^ q)⁻¹
        have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero q (by norm_num))
        have hc_mul : c * (-11 : ℚ) ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero q (by norm_num))
        have hc_one : c • (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) = 1 := by ext <;> simp [hc_mul]
        set g' : B11 := c • gM
        have hg' : g' ≠ 0 := by
          intro h0
          exact hgM (by simpa [g', hc0] using congrArg (c⁻¹ • ·) h0)
        have hEq_a : idealProd11 φ₁ (R11 i₁) 𝔞 = (R11 i₂).map (AddMonoidHom.mulRight g') := by
          ext z; constructor
          · intro hz
            have hmem : j11 ^ (q + q) * z ∈ L := by
              change j11 ^ (q + q) * z ∈ (R11 i₂).map (AddMonoidHom.mulRight gM)
              rw [hL_fact]; exact ⟨z, hz, rfl⟩
            rcases hmem with ⟨a, ha, haz⟩
            refine ⟨a, ha, ?_⟩
            change a * (c • gM) = z
            rw [Algebra.mul_smul_comm, show a * gM = j11 ^ (q + q) * z from haz, hk_eq,
              ← Algebra.smul_mul_assoc, hc_one, one_mul]
          · rintro ⟨a, ha, rfl⟩
            have hmem : a * gM ∈ (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ (q + q))) :=
              hL_fact ▸ ⟨a, ha, rfl⟩
            rcases hmem with ⟨w, hw, hwz⟩
            have heq : a * g' = w := by
              change a * (c • gM) = w
              rw [Algebra.mul_smul_comm, ← show j11 ^ (q + q) * w = a * gM from hwz, hk_eq,
                ← Algebra.smul_mul_assoc, hc_one, one_mul]
            change a * g' ∈ idealProd11 φ₁ (R11 i₁) 𝔞
            rwa [heq]
        have hconj_eq : (conjB11 hg').toAlgHom.comp φ₁ = φ₂ := by
          apply AlgHom.ext; intro z
          change (c • ((M : ℚ) • g)) * φ₁ z * invB11 (c • ((M : ℚ) • g)) = φ₂ z
          rw [hφ₂_eq z]
          change (c • ((M : ℚ) • g)) * φ₁ z * invB11 (c • ((M : ℚ) • g)) = g * φ₁ z * invB11 g
          have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          have hcm : c * (M : ℚ) ≠ 0 := mul_ne_zero hc0 hMq
          have hinv : invB11 (c • ((M : ℚ) • g)) = (c * (M : ℚ))⁻¹ • invB11 g := by
            calc invB11 (c • ((M : ℚ) • g))
                = invB11 (c • ((M : ℚ) • g)) * ((c • ((M : ℚ) • g)) * ((c * (M : ℚ))⁻¹ • invB11 g)) := by
                    rw [smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
                      inv_mul_cancel₀ hcm, one_smul, mul_invB11 hg, mul_one]
              _ = (invB11 (c • ((M : ℚ) • g)) * (c • ((M : ℚ) • g))) * ((c * (M : ℚ))⁻¹ • invB11 g) := by
                    simp only [mul_assoc]
              _ = (c * (M : ℚ))⁻¹ • invB11 g := by rw [invB11_mul hg', one_mul]
          rw [hinv, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            smul_smul, inv_mul_cancel₀ hcm, one_smul]
        rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞_ne hφ₁ hg' hEq_a (by rw [hconj_eq]; exact hφ₂)]
        congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq))
      · -- `k = 2 * q + 1` is odd: `tau11 (clKAct11 [𝔞] x₁) = x₂`
        right
        have hk_eq : j11 ^ (2 * q + 1) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) * j11 := by
          rw [pow_succ, hj11_pow q]
        set c : ℚ := ((-11 : ℚ) ^ q)⁻¹
        have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero q (by norm_num))
        have hc_mul : c * (-11 : ℚ) ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero q (by norm_num))
        have hc_one : c • (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) = 1 := by ext <;> simp [hc_mul]
        set g' : B11 := invB11 j11 * (c • gM)
        have hg' : g' ≠ 0 := by
          intro h0
          have h1 := congrArg (j11 * ·) h0
          rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul, mul_zero] at h1
          exact hgM (by simpa [hc0] using congrArg (c⁻¹ • ·) h1)
        have hEq_a : idealProd11 φ₁ (R11 i₁) 𝔞 = (R11 i₂).map (AddMonoidHom.mulRight g') := by
          ext z; constructor
          · intro hz
            have hmem : j11 ^ (2 * q + 1) * z ∈ L := by
              change j11 ^ (2 * q + 1) * z ∈ (R11 i₂).map (AddMonoidHom.mulRight gM)
              rw [hL_fact]; exact ⟨z, hz, rfl⟩
            rcases hmem with ⟨a, ha, haz⟩
            refine ⟨j11Conj a, j11Conj_R11 i₂ ha, ?_⟩
            change j11Conj a * (invB11 j11 * (c • gM)) = z
            rw [j11Conj_eq_conjB11]
            change (j11 * a * invB11 j11) * (invB11 j11 * (c • gM)) = z
            have hja : (j11 * a * invB11 j11) * invB11 j11 = invB11 j11 * a := by
              rw [invB11_j11_eq]; ext <;> simp [j11] <;> ring
            rw [← mul_assoc, hja, mul_assoc, Algebra.mul_smul_comm,
              show a * gM = j11 ^ (2 * q + 1) * z from haz, hk_eq,
              ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hc_one, one_mul,
              ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
          · rintro ⟨a, ha, rfl⟩
            have hja : j11Conj a ∈ R11 i₂ := j11Conj_R11 i₂ ha
            have hmem : j11Conj a * gM ∈ (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ (2 * q + 1))) :=
              hL_fact ▸ ⟨j11Conj a, hja, rfl⟩
            rcases hmem with ⟨w, hw, hwz⟩
            have heq : a * g' = w := by
              have h1 : a * invB11 j11 = invB11 j11 * j11Conj a := by
                rw [j11Conj_eq_conjB11]; change a * invB11 j11 = invB11 j11 * (j11 * a * invB11 j11)
                rw [← mul_assoc, ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
              change a * (invB11 j11 * (c • gM)) = w
              rw [← mul_assoc, h1, mul_assoc, Algebra.mul_smul_comm,
                ← show j11 ^ (2 * q + 1) * w = j11Conj a * gM from hwz, hk_eq,
                ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hc_one, one_mul,
                ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
            change a * g' ∈ idealProd11 φ₁ (R11 i₁) 𝔞
            rwa [heq]
        have hconj_eq : j11Conj.toAlgHom.comp ((conjB11 hg').toAlgHom.comp φ₁) = φ₂ := by
          apply AlgHom.ext; intro z
          change j11Conj (conjB11 hg' (φ₁ z)) = φ₂ z
          rw [hφ₂_eq z, j11Conj_eq_conjB11]
          change j11 * ((invB11 j11 * (c • ((M : ℚ) • g))) * φ₁ z *
              invB11 (invB11 j11 * (c • ((M : ℚ) • g)))) * invB11 j11 = g * φ₁ z * invB11 g
          have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          have hcm : c * (M : ℚ) ≠ 0 := mul_ne_zero hc0 hMq
          have hinv : invB11 (invB11 j11 * (c • ((M : ℚ) • g))) =
              ((c * (M : ℚ))⁻¹ • invB11 g) * j11 := by
            calc invB11 (invB11 j11 * (c • ((M : ℚ) • g)))
                = invB11 (invB11 j11 * (c • ((M : ℚ) • g))) *
                    ((invB11 j11 * (c • ((M : ℚ) • g))) * (((c * (M : ℚ))⁻¹ • invB11 g) * j11)) := by
                      rw [smul_smul, mul_assoc (invB11 j11), ← mul_assoc ((c * (M : ℚ)) • g),
                        Algebra.smul_mul_assoc, Algebra.mul_smul_comm ((c * (M : ℚ))⁻¹) g (invB11 g),
                        smul_smul, mul_inv_cancel₀ hcm, one_smul, mul_invB11 hg, one_mul,
                        invB11_mul j11_ne_zero, mul_one]
              _ = (invB11 (invB11 j11 * (c • ((M : ℚ) • g))) * (invB11 j11 * (c • ((M : ℚ) • g)))) *
                    (((c * (M : ℚ))⁻¹ • invB11 g) * j11) := by simp only [mul_assoc]
              _ = ((c * (M : ℚ))⁻¹ • invB11 g) * j11 := by rw [invB11_mul hg', one_mul]
          rw [hinv, smul_smul]
          calc j11 * (invB11 j11 * ((c * (M : ℚ)) • g) * φ₁ z * (((c * (M : ℚ))⁻¹ • invB11 g) * j11)) *
                invB11 j11
              = (j11 * invB11 j11) * ((c * (M : ℚ)) • g) * φ₁ z * ((c * (M : ℚ))⁻¹ • invB11 g) *
                  (j11 * invB11 j11) := by simp only [mul_assoc]
            _ = g * φ₁ z * invB11 g := by
                  rw [mul_invB11 j11_ne_zero, one_mul, mul_one, Algebra.mul_smul_comm,
                    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul,
                    inv_mul_cancel₀ hcm, one_smul]
        have hφ' : (conjB11 hg').toAlgHom.comp φ₁ (omegaD D) ∈ O11 i₂ := by
          have h1 : j11Conj ((conjB11 hg').toAlgHom.comp φ₁ (omegaD D)) = φ₂ (omegaD D) :=
            AlgHom.congr_fun hconj_eq (omegaD D)
          rw [← j11Conj_invol ((conjB11 hg').toAlgHom.comp φ₁ (omegaD D)), h1]
          cases i₂; exact j11Conj_O1 hφ₂; exact j11Conj_O2 hφ₂
        rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞_ne hφ₁ hg' hEq_a hφ']
        change Quotient.mk (embSetoid11 D) ⟨i₂, j11Conj.toAlgHom.comp ((conjB11 hg').toAlgHom.comp φ₁), _⟩ = _
        congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq))

lemma not_isSquare_zmod11_of_chiD_neg_one {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ¬ IsSquare (D : ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact (legendreSym.eq_neg_one_iff 11).mp (chiD_eval_eq_legendreSym hD_fund (by decide) hχ11)

lemma dvd11_of_sq_sub_D_mul_sq {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 11))
    {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 - D * b ^ 2) : (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (a : ZMod 11) ^ 2 - (D : ZMod 11) * (b : ZMod 11) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h
    simpa using this
  have hb0 : (b : ZMod 11) = 0 := by
    by_contra hb
    apply hnot_sq
    refine ⟨(a : ZMod 11) * (b : ZMod 11)⁻¹, ?_⟩
    have h1 : (D : ZMod 11) * (b : ZMod 11) ^ 2 = (a : ZMod 11) ^ 2 := sub_eq_zero.mp hz |>.symm
    calc (D : ZMod 11) = ((D : ZMod 11) * (b : ZMod 11) ^ 2) * ((b : ZMod 11) ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
      _ = (a : ZMod 11) ^ 2 * ((b : ZMod 11) ^ 2)⁻¹ := by rw [h1]
      _ = ((a : ZMod 11) * (b : ZMod 11)⁻¹) * ((a : ZMod 11) * (b : ZMod 11)⁻¹) := by ring
  have ha0 : (a : ZMod 11) = 0 := by
    rw [hb0, zero_pow two_ne_zero, mul_zero, sub_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb0⟩

lemma not_sq_sub_D_mul_sq_eq_eleven_mul {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 11))
    (r : ℕ) (hr : ¬ 11 ∣ r) :
    ∀ (d : ℕ), 0 < d → ∀ (a b : ℤ), a ^ 2 - D * b ^ 2 ≠ 11 * (r : ℤ) * (d : ℤ) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b heq
    have hdvd11 : (11 : ℤ) ∣ a ^ 2 - D * b ^ 2 := ⟨(r : ℤ) * (d : ℤ) ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd11_of_sq_sub_D_mul_sq hnot_sq hdvd11
    have h1 : 11 * (a' ^ 2 - D * b' ^ 2) = (r : ℤ) * (d : ℤ) ^ 2 := by linarith
    have h11_rd : (11 : ℤ) ∣ (r : ℤ) * (d : ℤ) ^ 2 := ⟨a' ^ 2 - D * b' ^ 2, h1.symm⟩
    have h11_d2 : (11 : ℤ) ∣ (d : ℤ) ^ 2 :=
      ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp h11_rd).resolve_left
        (fun h ↦ hr (Int.ofNat_dvd.mp h))
    have h11_d : 11 ∣ d :=
      Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_of_dvd_pow h11_d2)
    obtain ⟨d', rfl⟩ := h11_d
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 11 * d' := by omega
    refine ih d' hd'_lt hd'_pos a' b' ?_
    push_cast at h1
    linarith

lemma mem_span_eleven_of_eleven_dvd_norm {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 11))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
    (hdvd : (11 : ℤ) ∣ (4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2)).num) :
    α ∈ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  have h4nr : 4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2) = (((2 * m + n * D) ^ 2 - D * n ^ 2 : ℤ) : ℚ) := by
    rw [hmn]; simp [omegaD]; ring
  rw [h4nr, Rat.num_intCast] at hdvd
  obtain ⟨h1, h2⟩ := dvd11_of_sq_sub_D_mul_sq hnot_sq hdvd
  obtain ⟨n', hn'⟩ := h2
  have hm_dvd : (11 : ℤ) ∣ 2 * m := by
    have : 2 * m = (2 * m + n * D) - n * D := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left ⟨n', hn'⟩ D)
  have h11_m : (11 : ℤ) ∣ m :=
    ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp hm_dvd).resolve_left (by decide)
  obtain ⟨m', hm'⟩ := h11_m
  rw [Ideal.mem_span_singleton]
  let β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    ⟨(m' : QuadraticAlgebra ℚ (D : ℚ) 0) + (n' : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D,
      (mem_O_K_iff_exists_int hD_neg hD_fund _).mpr ⟨m', n', rfl⟩⟩
  refine ⟨β, ?_⟩
  ext1
  change (α.1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
    ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m' : _) + (n' : _) * omegaD D)
  rw [hmn, hm', hn']
  push_cast; ring

lemma span_eleven_isPrime {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hnot_sq : ¬ IsSquare (D : ZMod 11)) :
    (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨α, hα⟩ := htop
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (11 : ℚ) • ((m : _) + (n : _) * omegaD D) := by
      have h := congrArg Subtype.val hα
      change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
      rw [h, hmn]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    have him := congrArg QuadraticAlgebra.im h1
    have hre := congrArg QuadraticAlgebra.re h1
    simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
    rw [him] at hre
    simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
    have hm : (11 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((11 * m : ℤ) : ℚ) = 1)
    omega
  · intro x y hxy
    rw [Ideal.mem_span_singleton] at hxy
    obtain ⟨z, hz⟩ := hxy
    have hnr_int : ∀ u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0),
        ∃ k : ℤ, (4 * (u.1.re ^ 2 - (D : ℚ) * u.1.im ^ 2)) = (k : ℚ) := by
      intro u
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund u.1).mp u.2
      refine ⟨(2 * m + n * D) ^ 2 - D * n ^ 2, ?_⟩
      rw [hmn]; simp [omegaD]; ring
    obtain ⟨kx, hkx⟩ := hnr_int x
    obtain ⟨ky, hky⟩ := hnr_int y
    obtain ⟨kz, hkz⟩ := hnr_int z
    have hmul : ((kx * ky : ℤ) : ℚ) = ((4 * 121 * kz : ℤ) : ℚ) := by
      have h1 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          (x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) * (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2) := by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
      have h2 : (x.1 * y.1) = (11 : ℚ) • z.1 := by
        have h := congrArg Subtype.val hz
        change x.1 * y.1 = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * z.1 at h
        rw [h]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      have h3 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          121 * (z.1.re ^ 2 - (D : ℚ) * z.1.im ^ 2) := by
        rw [h2]; simp; ring
      push_cast
      linarith [show (kx : ℚ) * (ky : ℚ) = 16 * ((x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) *
          (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2)) by rw [← hkx, ← hky]; ring]
    have hmul_z : kx * ky = 4 * 121 * kz := by exact_mod_cast hmul
    have h11_dvd : (11 : ℤ) ∣ kx * ky := ⟨4 * 11 * kz, by linarith⟩
    rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp h11_dvd with hx | hy
    · left; exact mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq x (by rw [hkx, Rat.num_intCast]; exact hx)
    · right; exact mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq y (by rw [hky, Rat.num_intCast]; exact hy)

lemma exists_classGroup_rep_not_le_eleven {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 𝔞 = A ∧ ¬ (𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  suffices h : ∀ n : ℕ, ∀ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      Ideal.absNorm 𝔞.1 = n →
      ∃ 𝔟 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
        ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 ∧
          ¬ (𝔟.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) by
    exact h (Ideal.absNorm 𝔞.1) 𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 hn
    by_cases hle : 𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    · obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
      let 𝔟0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have h11_ne : ((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
        intro h0
        have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
        change (((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re = 0 at hre
        rw [QuadraticAlgebra.re_intCast] at hre
        norm_num at hre
      have hmk_eq : ClassGroup.mk0 𝔟0 = ClassGroup.mk0 𝔞 := by
        rw [ClassGroup.mk0_eq_mk0_iff]
        refine ⟨((11 : ℤ) : 𝓞 _), 1, h11_ne, one_ne_zero, ?_⟩
        simp only [Ideal.span_singleton_one, Ideal.top_mul]
        exact h𝔟_eq.symm
      have hnorm_pos : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
      have hnorm11 : 1 < Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
        by_contra hle1
        have hpos : 0 < Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h11_ne))
        have heq1 : Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 1 := by omega
        have htop := Ideal.absNorm_eq_one_iff.mp heq1
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        obtain ⟨α, hα⟩ := htop
        obtain ⟨m, k, hmk⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
        have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (11 : ℚ) • ((m : _) + (k : _) * omegaD D) := by
          have h := congrArg Subtype.val hα
          change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
          rw [h, hmk]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
        have him := congrArg QuadraticAlgebra.im h1
        have hre := congrArg QuadraticAlgebra.re h1
        simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
        rw [him] at hre
        simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
        have hm : (11 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((11 * m : ℤ) : ℚ) = 1)
        omega
      have hlt : Ideal.absNorm 𝔟0.1 < n := by
        rw [← hn, h𝔟_eq, map_mul]
        exact lt_mul_of_one_lt_left hnorm_pos hnorm11
      obtain ⟨𝔠, h𝔠_mk, h𝔠_not⟩ := ih (Ideal.absNorm 𝔟0.1) hlt 𝔟0 rfl
      exact ⟨𝔠, h𝔠_mk.trans hmk_eq, h𝔠_not⟩
    · exact ⟨𝔞, rfl, hle⟩

lemma nrd_O11_int (j : Bool) {y : B11} (hy : y ∈ O11 j) :
    ∃ k : ℤ, nrd y = (k : ℚ) := by
  cases j
  · obtain ⟨v, rfl⟩ := hy
    exact ⟨v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2,
      by simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring⟩
  · obtain ⟨v, rfl⟩ := hy
    exact ⟨v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2,
      by simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring⟩

lemma nrd_unit_O11 (j : Bool) (u : (O11 j)ˣ) : nrd (u.1 : B11) = 1 := by
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have h1 : nrd (u.1 : B11) * nrd (u.inv : B11) = 1 := by
    rw [← nrd_mul_B11, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv]
    simp [nrd]
  obtain ⟨k1, hk1⟩ := nrd_O11_int j u.1.2
  obtain ⟨k2, hk2⟩ := nrd_O11_int j u.inv.2
  have hk1_pos : 0 < k1 := by exact_mod_cast hk1 ▸ nrd_pos_B11 hu_ne
  have hk2_pos : 0 < k2 := by exact_mod_cast hk2 ▸ nrd_pos_B11 (unit_O11_ne_zero j u⁻¹)
  have hk12 : k1 * k2 = 1 := by
    exact_mod_cast (by push_cast; rw [← hk1, ← hk2]; exact h1 : ((k1 * k2 : ℤ) : ℚ) = 1)
  have hk1_eq : k1 = 1 := by nlinarith
  rw [hk1, hk1_eq, Int.cast_one]

lemma nrd_j11Conj (x : B11) : nrd (j11Conj x) = nrd x := by
  rw [j11Conj_eq_conjB11]; change nrd (j11 * x * invB11 j11) = nrd x
  rw [nrd_mul_B11, nrd_mul_B11, nrd_j11, invB11_j11_eq]
  have : nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 := by simp [nrd, j11]; norm_num
  rw [this]; ring

lemma nrd_algHom_B11 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    nrd (φ α) = α.re ^ 2 - (D : ℚ) * α.im ^ 2 := by
  have hδ : φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : B11) := by
    rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) by
      ext <;> simp]
    rw [AlgHom.commutes]
    ext <;> simp
  have hre_δ : (φ ⟨0, 1⟩).re = 0 := by
    have hsq := mul_self_eq (φ ⟨0, 1⟩)
    rw [hδ] at hsq
    have himI := congrArg QuaternionAlgebra.imI hsq
    have himJ := congrArg QuaternionAlgebra.imJ hsq
    have himK := congrArg QuaternionAlgebra.imK hsq
    simp at himI himJ himK
    by_contra hne
    have hI : (φ ⟨0, 1⟩).imI = 0 := himI.resolve_left hne
    have hJ : (φ ⟨0, 1⟩).imJ = 0 := himJ.resolve_left hne
    have hK : (φ ⟨0, 1⟩).imK = 0 := himK.resolve_left hne
    have hre2 := congrArg QuaternionAlgebra.re hδ
    simp [hI, hJ, hK] at hre2
    have hD_q : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg (φ ⟨0, 1⟩).re]
  have hnrd_δ : nrd (φ ⟨0, 1⟩) = -(D : ℚ) := by
    have hmul := mul_star_eq_nrd (φ ⟨0, 1⟩)
    have hst : star (φ ⟨0, 1⟩) = -(φ ⟨0, 1⟩) := by ext <;> simp [hre_δ]
    rw [hst, mul_neg, hδ] at hmul
    have hre := congrArg QuaternionAlgebra.re hmul
    simp at hre; linarith
  have hα_decomp : φ α = (α.re : ℚ) • (1 : B11) + (α.im : ℚ) • φ ⟨0, 1⟩ := by
    have hdec : α = (α.re : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + (α.im : ℚ) • ⟨0, 1⟩ := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, map_one]
  rw [hα_decomp]
  have hnr : nrd ((α.re : ℚ) • (1 : B11) + (α.im : ℚ) • φ ⟨0, 1⟩) =
      α.re ^ 2 + α.im ^ 2 * nrd (φ ⟨0, 1⟩) := by
    simp [nrd, hre_δ]; ring
  rw [hnr, hnrd_δ]; ring

lemma tau11_ne_clKAct11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    tau11 D (clKAct11 hD_neg hD_fund A x) ≠ x := by
  intro hEq
  have hnot_sq : ¬ IsSquare (D : ZMod 11) := not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11
  have hA2 : A * A = 1 := by
    apply clKAct11_free hD_neg hD_fund (x := x)
    rw [clKAct11_mul]
    have hAx : clKAct11 hD_neg hD_fund A x = tau11 D x := by
      conv_rhs => rw [← hEq]
      rw [tau11_invol]
    calc clKAct11 hD_neg hD_fund A (clKAct11 hD_neg hD_fund A x)
        = clKAct11 hD_neg hD_fund A (tau11 D x) := by rw [hAx]
      _ = tau11 D (clKAct11 hD_neg hD_fund A x) := (clKAct11_tau11 hD_neg hD_fund A x).symm
      _ = x := hEq
  obtain ⟨𝔞, rfl, h𝔞_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have h𝔞2_princ : Submodule.IsPrincipal (𝔞.1 * 𝔞.1) := by
    have h1 : ClassGroup.mk0 (𝔞 * 𝔞) = 1 := by rw [map_mul]; exact hA2
    rwa [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨β, hβ_span⟩ := h𝔞2_princ
  have h𝔞2_eq : 𝔞.1 * 𝔞.1 = Ideal.span {β} := by
    simpa only [Ideal.submodule_span_eq] using hβ_span
  have hβ_not11 : β ∉ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro hmem
    have hle : 𝔞.1 * 𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
      rw [h𝔞2_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hp := span_eleven_isPrime hD_neg hD_fund hnot_sq
    rcases hp.mul_le.mp hle with h | h <;> exact h𝔞_not11 h
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0] at hEq
    obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hL_eq hφ'] at hEq
    dsimp only [tau11] at hEq
    have hrel := Quotient.exact hEq
    obtain ⟨hij, u, hu⟩ := hrel
    dsimp only at hij u hu
    subst hij
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
    -- `g ∈ O11 j` (since `idealProd11 φ (R11 j) 𝔞 ≤ R11 j`)
    have hg_O : g ∈ O11 j := by
      rw [← mul_mem_R11_iff j]
      intro a ha
      have hle := idealProd11_le φ
        (fun γ z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ γ) z hz) 𝔞.1
      exact hle (hL_eq ▸ ⟨a, ha, rfl⟩)
    -- `nrd g` is a positive natural number `r`
    obtain ⟨n_g, hn_g⟩ := nrd_O11_int j hg_O
    have hn_g_pos : 0 < n_g := by exact_mod_cast hn_g ▸ nrd_pos_B11 hg
    set r : ℕ := n_g.toNat
    have hr_eq : nrd g = (r : ℚ) := by
      rw [hn_g]; exact_mod_cast (Int.toNat_of_nonneg hn_g_pos.le).symm
    -- `u.1 * j11 * g` commutes with `φ`, so `u.1 * j11 * g = φ α`
    have hcomm : ∀ z, ((u.1 : B11) * j11 * g) * φ z = φ z * ((u.1 : B11) * j11 * g) := by
      intro z
      have hz := hu z
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, j11Conj_eq_conjB11] at hz
      have hz' : φ z = (u.1 : B11) * (j11 * (g * φ z * invB11 g) * invB11 j11) * invB11 (u.1 : B11) := hz
      symm
      calc φ z * ((u.1 : B11) * j11 * g)
          = (u.1 : B11) * (j11 * (g * φ z * invB11 g) * invB11 j11) * (invB11 (u.1 : B11) * (u.1 : B11)) * j11 * g := by
              conv_lhs => rw [hz']
              simp only [mul_assoc]
        _ = (u.1 : B11) * j11 * (g * φ z * invB11 g) * (invB11 j11 * j11) * g := by
              rw [invB11_mul hu_ne, mul_one]; simp only [mul_assoc]
        _ = (u.1 : B11) * j11 * g * φ z * (invB11 g * g) := by
              rw [invB11_mul j11_ne_zero, mul_one]; simp only [mul_assoc]
        _ = ((u.1 : B11) * j11 * g) * φ z := by rw [invB11_mul hg, mul_one]
    obtain ⟨α, hα_eq⟩ := centralizer_K_in_B11 hD_neg φ (hcomm ⟨0, 1⟩)
    -- `nrd (φ α) = 11 * r`
    have hnrd_α : α.re ^ 2 - (D : ℚ) * α.im ^ 2 = 11 * (r : ℚ) := by
      rw [← nrd_algHom_B11 hD_neg φ α, hα_eq, nrd_mul_B11, nrd_mul_B11,
        nrd_unit_O11 j u, nrd_j11, hr_eq, one_mul]
    -- Compute `nrd (φ β) = r ^ 2` by squaring `idealProd11 φ (R11 j) 𝔞`
    have hL2_1 : idealProd11 φ (R11 j) (𝔞.1 * 𝔞.1) = (R11 j).map (AddMonoidHom.mulRight (φ β.1)) := by
      rw [h𝔞2_eq]
      exact idealProd11_span_singleton φ (R11 j)
        (fun γ z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ γ) z hz) β
    have hL2_2 : idealProd11 φ (R11 j) (𝔞.1 * 𝔞.1) =
        (R11 j).map (AddMonoidHom.mulRight (j11Conj (g * (u.1 : B11)) * g)) := by
      let φ1 := (conjB11 hg).toAlgHom.comp φ
      have huinv_ne : (u.inv : B11) ≠ 0 := unit_O11_ne_zero j u⁻¹
      have hφ1_eq : φ1 = j11Conj.toAlgHom.comp ((conjB11 huinv_ne).toAlgHom.comp φ) := by
        apply AlgHom.ext; intro z
        have hz := hu z
        change φ z = (u.1 : B11) * j11Conj (φ1 z) * invB11 (u.1 : B11) at hz
        have h1 : j11Conj (φ1 z) = (u.inv : B11) * φ z * (u.1 : B11) := by
          rw [hz, invB11_unit_O11]
          have hinv1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
          calc j11Conj (φ1 z) = ((u.inv : B11) * (u.1 : B11)) * j11Conj (φ1 z) * ((u.inv : B11) * (u.1 : B11)) := by
                rw [hinv1, one_mul, mul_one]
            _ = (u.inv : B11) * ((u.1 : B11) * j11Conj (φ1 z) * (u.inv : B11)) * (u.1 : B11) := by
                simp only [mul_assoc]
        have h2 := congrArg j11Conj h1
        rw [j11Conj_invol] at h2
        rw [h2]
        change j11Conj ((u.inv : B11) * φ z * (u.1 : B11)) =
          j11Conj ((u.inv : B11) * φ z * invB11 ((u⁻¹).1 : B11))
        rw [invB11_unit_O11 j u⁻¹]; rfl
      have hR_uinv : (R11 j).map (AddMonoidHom.mulRight (u.inv : B11)) = R11 j := by
        ext z; constructor
        · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff j _).mpr u.inv.2 a ha
        · intro hz
          refine ⟨z * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 z hz, ?_⟩
          change z * (u.1 : B11) * (u.inv : B11) = z
          rw [mul_assoc, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv, mul_one]
      have hL_uinv : idealProd11 ((conjB11 huinv_ne).toAlgHom.comp φ) (R11 j) 𝔞.1 =
          (R11 j).map (AddMonoidHom.mulRight (g * (u.1 : B11))) := by
        rw [idealProd11_conjB11, hR_uinv, hL_eq, AddSubgroup.map_map]
        congr 1; ext1 z
        change z * g * invB11 ((u⁻¹).1 : B11) = z * (g * (u.1 : B11))
        rw [invB11_unit_O11 j u⁻¹, mul_assoc]; rfl
      have hL_φ1 : idealProd11 φ1 (R11 j) 𝔞.1 =
          (R11 j).map (AddMonoidHom.mulRight (j11Conj (g * (u.1 : B11)))) := by
        rw [hφ1_eq]
        have h1 : idealProd11 (j11Conj.toAlgHom.comp ((conjB11 huinv_ne).toAlgHom.comp φ)) (R11 j) 𝔞.1 =
            (idealProd11 ((conjB11 huinv_ne).toAlgHom.comp φ) (R11 j) 𝔞.1).map j11Conj.toAddMonoidHom := by
          refine le_antisymm ?_ ?_
          · rw [idealProd11, AddSubgroup.closure_le]
            rintro _ ⟨z, hz, γ, hγ, rfl⟩
            refine ⟨j11Conj z * ((conjB11 huinv_ne).toAlgHom.comp φ) (γ : _),
              AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 j hz, γ, hγ, rfl⟩, ?_⟩
            change j11Conj (j11Conj z * ((conjB11 huinv_ne).toAlgHom.comp φ) (γ : _)) = _
            rw [map_mul, j11Conj_invol]; rfl
          · rintro _ ⟨w, hw, rfl⟩
            induction hw using AddSubgroup.closure_induction with
            | mem _ h =>
              rcases h with ⟨z, hz, γ, hγ, rfl⟩
              refine AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 j hz, γ, hγ, ?_⟩
              exact map_mul j11Conj z _
            | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
            | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
            | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
        rw [h1, hL_uinv]
        ext z; constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨j11Conj a, j11Conj_R11 j ha, (map_mul j11Conj a (g * (u.1 : B11))).symm⟩
        · rintro ⟨a, ha, rfl⟩
          refine ⟨j11Conj a * (g * (u.1 : B11)), ⟨j11Conj a, j11Conj_R11 j ha, rfl⟩, ?_⟩
          change j11Conj (j11Conj a * (g * (u.1 : B11))) = a * j11Conj (g * (u.1 : B11))
          rw [map_mul, j11Conj_invol]
      rw [← idealProd11_mul_ideal, hL_eq]
      have hmap : idealProd11 φ ((R11 j).map (AddMonoidHom.mulRight g)) 𝔞.1 =
          (idealProd11 φ1 (R11 j) 𝔞.1).map (AddMonoidHom.mulRight g) := by
        rw [show φ1 = (conjB11 hg).toAlgHom.comp φ from rfl, idealProd11_conjB11, AddSubgroup.map_map]
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
        constructor
        · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg, mul_one]⟩
        · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg, mul_one]
      rw [hmap, hL_φ1, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z (j11Conj (g * (u.1 : B11))) g
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, Ideal.span_singleton_zero] at h𝔞2_eq
      exact mul_ne_zero h𝔞_ne h𝔞_ne h𝔞2_eq
    have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
      hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
    have hgg_ne : j11Conj (g * (u.1 : B11)) * g ≠ 0 := by
      have hgu : g * (u.1 : B11) ≠ 0 := by
        intro h0
        have := congrArg (· * (u.inv : B11)) h0
        rw [mul_assoc, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv,
          mul_one, zero_mul] at this
        exact hg this
      have hjgu : j11Conj (g * (u.1 : B11)) ≠ 0 := fun h0 ↦ hgu (by rw [← j11Conj_invol (g * (u.1 : B11)), h0, map_zero])
      intro h0
      have := congrArg (· * invB11 g) h0
      rw [mul_assoc, mul_invB11 hg, mul_one, zero_mul] at this
      exact hjgu this
    obtain ⟨_, v, hv⟩ := R11_map_mulRight_eq_iff hφβ_ne hgg_ne (hL2_1.symm.trans hL2_2)
    have hnrd_β : β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 = (r : ℚ) ^ 2 := by
      rw [← nrd_algHom_B11 hD_neg φ β.1, hv, nrd_mul_B11, nrd_mul_B11,
        nrd_unit_O11 j v, nrd_j11Conj, nrd_mul_B11, hr_eq, nrd_unit_O11 j u]; ring
    have hr_not11 : ¬ 11 ∣ r := by
      intro hdvd
      apply hβ_not11
      apply mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq β
      rw [hnrd_β]
      have h4r : (4 * (r : ℚ) ^ 2) = ((4 * (r : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
      rw [h4r, Rat.num_intCast]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hdvd) two_ne_zero) 4
    -- Clear denominator `d` of `α` in `α.re ^ 2 - D * α.im ^ 2 = 11 * r`
    let d : ℕ := α.re.den * α.im.den
    have hd_pos : 0 < d := Nat.mul_pos (Nat.pos_of_ne_zero α.re.den_nz) (Nat.pos_of_ne_zero α.im.den_nz)
    let a : ℤ := α.re.num * (α.im.den : ℤ)
    let b : ℤ := α.im.num * (α.re.den : ℤ)
    have ha : (d : ℚ) * α.re = (a : ℚ) := by
      dsimp only [d, a]; push_cast
      calc ((α.re.den : ℚ) * (α.im.den : ℚ)) * α.re
          = (α.re * (α.re.den : ℚ)) * (α.im.den : ℚ) := by ring
        _ = (α.re.num : ℚ) * (α.im.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have hb : (d : ℚ) * α.im = (b : ℚ) := by
      dsimp only [d, b]; push_cast
      calc ((α.re.den : ℚ) * (α.im.den : ℚ)) * α.im
          = (α.im * (α.im.den : ℚ)) * (α.re.den : ℚ) := by ring
        _ = (α.im.num : ℚ) * (α.re.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have heq_int : a ^ 2 - D * b ^ 2 = 11 * (r : ℤ) * (d : ℤ) ^ 2 := by
      have hq : ((a ^ 2 - D * b ^ 2 : ℤ) : ℚ) = ((11 * (r : ℤ) * (d : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast; rw [← ha, ← hb]
        linear_combination (d : ℚ) ^ 2 * hnrd_α
      exact_mod_cast hq
    exact not_sq_sub_D_mul_sq_eq_eleven_mul hnot_sq r hr_not11 d hd_pos a b heq_int

/-! ### Section 3c: Orbit decomposition `X11 = X11Pos ⊔ tau11(X11Pos)`, fiber counts, and `m = 0` -/

noncomputable def baseX11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) : X11 D :=
  let h := exists_base_emb_11 hD_neg hD_fund hχ11
  Quotient.mk (embSetoid11 D) ⟨h.choose, ⟨h.choose_spec.choose, by
    have hmem := h.choose_spec.choose_spec
    dsimp only [O11]
    split_ifs at hmem ⊢ <;> exact hmem⟩⟩

/-- The positive `Cl(K)`-orbit inside `X11 D` (the orbit of `baseX11`). -/
def X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) : Set (X11 D) :=
  { x | ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11) = x }

noncomputable def clK_equiv_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃ X11Pos hD_neg hD_fund hχ11 :=
  Equiv.ofBijective
    (fun A ↦ ⟨clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11), ⟨A, rfl⟩⟩)
    ⟨fun A₁ A₂ h ↦ by
      have h1 : clKAct11 hD_neg hD_fund A₁ (baseX11 hD_neg hD_fund hχ11) =
          clKAct11 hD_neg hD_fund A₂ (baseX11 hD_neg hD_fund hχ11) := congrArg Subtype.val h
      have h2 : clKAct11 hD_neg hD_fund (A₁ * A₂⁻¹) (baseX11 hD_neg hD_fund hχ11) =
          baseX11 hD_neg hD_fund hχ11 := by
        rw [clKAct11_mul, h1, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
      have h3 := clKAct11_free hD_neg hD_fund h2
      exact eq_of_mul_inv_eq_one h3,
     fun ⟨x, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

noncomputable def X11_equiv_sum_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    X11Pos hD_neg hD_fund hχ11 ⊕ X11Pos hD_neg hD_fund hχ11 ≃ X11 D :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl x => x.1
      | Sum.inr x => tau11 D x.1)
    ⟨by
      rintro (⟨x, A, rfl⟩ | ⟨x, A, rfl⟩) (⟨y, B, rfl⟩ | ⟨y, B, rfl⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso
        change clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11) =
          tau11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)) at h
        have h1 : tau11 D (clKAct11 hD_neg hD_fund (B * A⁻¹) (baseX11 hD_neg hD_fund hχ11)) =
            baseX11 hD_neg hD_fund hχ11 := by
          rw [clKAct11_mul, clKAct11_tau11, ← h, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
        exact tau11_ne_clKAct11 hD_neg hD_fund hχ11 (B * A⁻¹) _ h1
      · exfalso
        change tau11 D (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
          clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11) at h
        have h1 : tau11 D (clKAct11 hD_neg hD_fund (A * B⁻¹) (baseX11 hD_neg hD_fund hχ11)) =
            baseX11 hD_neg hD_fund hχ11 := by
          rw [clKAct11_mul, clKAct11_tau11, h, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
        exact tau11_ne_clKAct11 hD_neg hD_fund hχ11 (A * B⁻¹) _ h1
      · exact congrArg Sum.inr (Subtype.ext (by
          have h' := congrArg (tau11 D) h
          rwa [tau11_invol, tau11_invol] at h')),
     by
      intro y
      obtain ⟨A, hA | hA⟩ :=
        clKAct11_or_tau11_transitive hD_neg hD_fund (baseX11 hD_neg hD_fund hχ11) y
      · exact ⟨Sum.inl ⟨y, A, hA⟩, rfl⟩
      · exact ⟨Sum.inr ⟨tau11 D y, A, by rw [← hA, tau11_invol]⟩, tau11_invol D y⟩⟩

lemma finite_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Finite (X11Pos hD_neg hD_fund hχ11) :=
  Finite.of_equiv _ (clK_equiv_X11Pos hD_neg hD_fund hχ11)

lemma finite_X11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Finite (X11 D) := by
  have := finite_X11Pos hD_neg hD_fund hχ11
  exact Finite.of_equiv _ (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11)

lemma card_X11Pos_eq_classNumber {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Nat.card (X11Pos hD_neg hD_fund hχ11) =
      Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
  (Nat.card_congr (clK_equiv_X11Pos hD_neg hD_fund hχ11)).symm

lemma card_X11_ord_eq_two_mul_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (i : Bool) :
    Nat.card { x : X11 D // x.ord = i } =
      2 * Nat.card { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } := by
  have := finite_X11Pos hD_neg hD_fund hχ11
  let e := X11_equiv_sum_X11Pos hD_neg hD_fund hχ11
  let f : { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } ⊕
      { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } → { x : X11 D // x.ord = i } :=
    fun s ↦ match s with
      | Sum.inl ⟨x, hx⟩ => ⟨x.1, hx⟩
      | Sum.inr ⟨x, hx⟩ => ⟨tau11 D x.1, by rw [tau11_ord]; exact hx⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h
      · have h1 : e (Sum.inl x) = e (Sum.inl y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        have h2 := e.injective h1
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h2))
      · exfalso
        have h1 : e (Sum.inl x) = e (Sum.inr y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        exact Sum.inl_ne_inr (e.injective h1)
      · exfalso
        have h1 : e (Sum.inr x) = e (Sum.inl y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        exact Sum.inr_ne_inl (e.injective h1)
      · have h1 : e (Sum.inr x) = e (Sum.inr y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        have h2 := e.injective h1
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h2))
    · rintro ⟨y, hy⟩
      obtain ⟨s, hx⟩ := e.surjective y
      rcases s with x | x
      · have hx' : x.1 = y := hx
        exact ⟨Sum.inl ⟨x, by rw [hx']; exact hy⟩, Subtype.ext hx'⟩
      · have hx' : tau11 D x.1 = y := hx
        exact ⟨Sum.inr ⟨x, by rw [← tau11_ord D x.1, hx']; exact hy⟩, Subtype.ext hx'⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sum, two_mul]

/-- The stabilizer in `(O11 i)ˣ` of an optimal embedding `φ ∈ Emb11 D i` is isomorphic to `(𝓞 K)ˣ`. -/
lemma card_stab_emb11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Bool) (φ : Emb11 D i) :
    Nat.card { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let f : (𝓞 K)ˣ → { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } :=
    fun ε ↦
      ⟨⟨⟨φ.1 (ε.1 : K), algHom_mem_O11 hD_neg hD_fund i φ.1 φ.2 ε.1⟩,
        ⟨φ.1 (ε.inv : K), algHom_mem_O11 hD_neg hD_fund i φ.1 φ.2 ε.inv⟩,
        Subtype.ext (by
          change φ.1 (ε.1 : K) * φ.1 (ε.inv : K) = 1
          rw [← map_mul, show (ε.1 : K) * (ε.inv : K) = 1 from congrArg (fun x : 𝓞 K ↦ (x : K)) ε.val_inv, map_one]),
        Subtype.ext (by
          change φ.1 (ε.inv : K) * φ.1 (ε.1 : K) = 1
          rw [← map_mul, show (ε.inv : K) * (ε.1 : K) = 1 from congrArg (fun x : 𝓞 K ↦ (x : K)) ε.inv_val, map_one])⟩,
       fun z ↦ by
        have hmul_K : (ε.1 : K) * (ε.inv : K) = 1 := congrArg (fun x : 𝓞 K ↦ (x : K)) ε.val_inv
        have hε_ne : φ.1 (ε.1 : K) ≠ 0 := by
          intro h0
          have h1 : (ε.1 : K) = 0 := RingHom.injective φ.1.toRingHom (h0.trans (map_zero φ.1).symm)
          rw [h1, zero_mul] at hmul_K
          exact zero_ne_one hmul_K
        have hinv : invB11 (φ.1 (ε.1 : K)) = φ.1 (ε.inv : K) := by
          have hmul : φ.1 (ε.1 : K) * φ.1 (ε.inv : K) = 1 := by
            rw [← map_mul, hmul_K, map_one]
          have := congrArg (invB11 (φ.1 (ε.1 : K)) * ·) hmul
          rw [← mul_assoc, invB11_mul hε_ne, one_mul, mul_one] at this
          exact this.symm
        change φ.1 z = φ.1 (ε.1 : K) * φ.1 z * invB11 (φ.1 (ε.1 : K))
        rw [hinv, ← map_mul, ← map_mul, mul_comm (ε.1 : K) z, mul_assoc, hmul_K, mul_one]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ε₁ ε₂ h
      have h1 : φ.1 (ε₁.1 : K) = φ.1 (ε₂.1 : K) := congrArg (fun x ↦ x.1.1.1) h
      exact Units.ext (Subtype.ext (RingHom.injective φ.1.toRingHom h1))
    · rintro ⟨u, hu⟩
      have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero i u
      have hcomm : (u.1 : B11) * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * (u.1 : B11) := by
        have h1 := hu ⟨0, 1⟩
        have h2 := congrArg (· * (u.1 : B11)) h1
        rw [mul_assoc, invB11_mul hu_ne, mul_one] at h2
        exact h2.symm
      obtain ⟨α, hα⟩ := centralizer_K_in_B11 hD_neg φ.1 hcomm
      have hcomm_inv : (u.inv : B11) * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * (u.inv : B11) := by
        have h1 := congrArg (fun x ↦ (u.inv : B11) * x * (u.inv : B11)) hcomm
        have hmul1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
        have hmul2 : (u.1 : B11) * (u.inv : B11) = 1 := congrArg Subtype.val u.val_inv
        simp only [← mul_assoc] at h1
        rw [hmul1, one_mul] at h1
        simp only [mul_assoc] at h1
        rw [hmul2, mul_one] at h1
        exact h1.symm
      obtain ⟨β, hβ⟩ := centralizer_K_in_B11 hD_neg φ.1 hcomm_inv
      have hα_int : IsIntegral ℤ α := by
        have hint : IsIntegral ℤ (φ.1 α) := hα ▸ isIntegral_O11 i u.1.2
        obtain ⟨p, hp_monic, hp_eval⟩ := hint
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ.1.toRingHom α
      have hβ_int : IsIntegral ℤ β := by
        have hint : IsIntegral ℤ (φ.1 β) := hβ ▸ isIntegral_O11 i u.inv.2
        obtain ⟨p, hp_monic, hp_eval⟩ := hint
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ.1.toRingHom β
      let ε : (𝓞 K)ˣ :=
        ⟨⟨α, hα_int⟩, ⟨β, hβ_int⟩,
         Subtype.ext (RingHom.injective φ.1.toRingHom (by
           change φ.1 (α * β) = φ.1 1
           rw [map_mul, map_one, hα, hβ]; exact congrArg Subtype.val u.val_inv)),
         Subtype.ext (RingHom.injective φ.1.toRingHom (by
           change φ.1 (β * α) = φ.1 1
           rw [map_mul, map_one, hα, hβ]; exact congrArg Subtype.val u.inv_val))⟩
      refine ⟨ε, Subtype.ext (Units.ext (Subtype.ext hα))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

/-- Fiber count: `|Emb11 D i| * w_K = |O11 iˣ| * #{x : X11 D | x.ord = i}`. -/
lemma card_Emb11_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (i : Bool) :
    Nat.card (Emb11 D i) * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      Nat.card (O11 i)ˣ * Nat.card { x : X11 D // x.ord = i } := by
  have : Finite (O11 i)ˣ := by
    cases i
    · exact Nat.finite_of_card_ne_zero (by change Nat.card O1ˣ ≠ 0; rw [card_units_O1]; omega)
    · exact Nat.finite_of_card_ne_zero (by change Nat.card O2ˣ ≠ 0; rw [card_units_O2]; omega)
  have : Finite { x : X11 D // x.ord = i } := by
    have := finite_X11 hD_neg hD_fund hχ11; infer_instance
  have hrep : ∀ x : { x : X11 D // x.ord = i }, ∃ φ : Emb11 D i, (⟦⟨i, φ⟩⟧ : X11 D) = x.1 := by
    rintro ⟨x, hx⟩
    induction x using Quotient.ind with
    | _ p =>
      rcases p with ⟨j, φ⟩
      change j = i at hx
      subst hx
      exact ⟨φ, rfl⟩
  let rep : { x : X11 D // x.ord = i } → Emb11 D i := fun x ↦ (hrep x).choose
  have hrep_spec : ∀ x, (⟦⟨i, rep x⟩⟧ : X11 D) = x.1 := fun x ↦ (hrep x).choose_spec
  let act : (O11 i)ˣ → Emb11 D i → Emb11 D i := fun u φ ↦
    ⟨(conjB11 (unit_O11_ne_zero i u)).toAlgHom.comp φ.1, by
      change (u.1 : B11) * φ.1 (omegaD D) * invB11 (u.1 : B11) ∈ O11 i
      rw [invB11_unit_O11]
      exact (O11 i).mul_mem ((O11 i).mul_mem u.1.2 φ.2) u.inv.2⟩
  let F : (O11 i)ˣ × { x : X11 D // x.ord = i } → Emb11 D i := fun p ↦ act p.1 (rep p.2)
  have hF_surj : Function.Surjective F := by
    intro φ
    let x : { x : X11 D // x.ord = i } := ⟨⟦⟨i, φ⟩⟧, rfl⟩
    have hrel : embRel11 D ⟨i, rep x⟩ ⟨i, φ⟩ := Quotient.exact (hrep_spec x)
    obtain ⟨_, u, hu⟩ := hrel
    refine ⟨(u, x), Subtype.ext (AlgHom.ext fun z ↦ (hu z).symm)⟩
  have : Finite (Emb11 D i) := Finite.of_surjective F hF_surj
  have hact_quot : ∀ (u : (O11 i)ˣ) (ψ : Emb11 D i),
      (⟦⟨i, act u ψ⟩⟧ : X11 D) = ⟦⟨i, ψ⟩⟧ := fun u ψ ↦
    Quotient.sound ⟨rfl, u⁻¹, fun z ↦ by
      change ψ.1 z = ((u⁻¹).1 : B11) * ((u.1 : B11) * ψ.1 z * invB11 (u.1 : B11)) *
        invB11 ((u⁻¹).1 : B11)
      rw [invB11_unit_O11, invB11_unit_O11 i u⁻¹]
      have hinv1 : ((u⁻¹).1 : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
      have hinv2 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
      calc ψ.1 z = 1 * ψ.1 z * 1 := by rw [one_mul, mul_one]
        _ = (((u⁻¹).1 : B11) * (u.1 : B11)) * ψ.1 z * ((u.inv : B11) * (u.1 : B11)) := by
            rw [hinv1, hinv2]
        _ = _ := by simp only [mul_assoc]; rfl⟩
  have hfiber : ∀ φ : Emb11 D i,
      Nat.card { p : (O11 i)ˣ × { x : X11 D // x.ord = i } // F p = φ } =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    intro φ
    obtain ⟨⟨u₀, x₀⟩, hF0⟩ := hF_surj φ
    have hx_uniq : ∀ (u : (O11 i)ˣ) (x : { x : X11 D // x.ord = i }), F (u, x) = φ → x = x₀ := by
      intro u x hux
      apply Subtype.ext
      rw [← hrep_spec x, ← hrep_spec x₀, ← hact_quot u (rep x), ← hact_quot u₀ (rep x₀)]
      exact congrArg (fun ψ : Emb11 D i ↦ (⟦⟨i, ψ⟩⟧ : X11 D)) (hux.trans hF0.symm)
    let g : { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } ≃
        { p : (O11 i)ˣ × { x : X11 D // x.ord = i } // F p = φ } :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨(v * u₀, x₀), Subtype.ext (AlgHom.ext fun z ↦ by
          have h0 : (u₀.1 : B11) * (rep x₀).1 z * invB11 (u₀.1 : B11) = φ.1 z :=
            congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) hF0
          change ((v * u₀).1 : B11) * (rep x₀).1 z * invB11 ((v * u₀).1 : B11) = φ.1 z
          rw [invB11_unit_O11] at h0
          rw [invB11_unit_O11]
          have hvu : ((v * u₀).1 : B11) = (v.1 : B11) * (u₀.1 : B11) := rfl
          have hvu_inv : ((v * u₀).inv : B11) = (u₀.inv : B11) * (v.inv : B11) := rfl
          rw [hvu, hvu_inv]
          have hvz := hv z
          rw [invB11_unit_O11] at hvz
          calc ((v.1 : B11) * (u₀.1 : B11)) * (rep x₀).1 z * ((u₀.inv : B11) * (v.inv : B11))
              = (v.1 : B11) * ((u₀.1 : B11) * (rep x₀).1 z * (u₀.inv : B11)) * (v.inv : B11) := by
                simp only [mul_assoc]
            _ = (v.1 : B11) * φ.1 z * (v.inv : B11) := by rw [h0]
            _ = φ.1 z := hvz.symm)⟩
        invFun := fun ⟨⟨u, x⟩, hux⟩ ↦
          have hx_eq : x = x₀ := hx_uniq u x hux
          ⟨u * u₀⁻¹, fun z ↦ by
            have h1 : (u.1 : B11) * (rep x₀).1 z * (u.inv : B11) = φ.1 z := by
              have := congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) (hx_eq ▸ hux)
              change (u.1 : B11) * (rep x₀).1 z * invB11 (u.1 : B11) = φ.1 z at this
              rwa [invB11_unit_O11] at this
            have h0 : (u₀.1 : B11) * (rep x₀).1 z * (u₀.inv : B11) = φ.1 z := by
              have := congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) hF0
              change (u₀.1 : B11) * (rep x₀).1 z * invB11 (u₀.1 : B11) = φ.1 z at this
              rwa [invB11_unit_O11] at this
            rw [invB11_unit_O11]
            have hrep_eq : (rep x₀).1 z = (u₀.inv : B11) * φ.1 z * (u₀.1 : B11) := by
              have hinv1 : (u₀.inv : B11) * (u₀.1 : B11) = 1 := congrArg Subtype.val u₀.inv_val
              rw [← h0]; simp only [← mul_assoc, hinv1, one_mul]; simp only [mul_assoc, hinv1, mul_one]
            change φ.1 z = ((u * u₀⁻¹).1 : B11) * φ.1 z * ((u * u₀⁻¹).inv : B11)
            have hmul1 : ((u * u₀⁻¹).1 : B11) = (u.1 : B11) * (u₀.inv : B11) := rfl
            have hmul2 : ((u * u₀⁻¹).inv : B11) = (u₀.1 : B11) * (u.inv : B11) := rfl
            rw [hmul1, hmul2]
            conv_lhs => rw [← h1, hrep_eq]
            simp only [mul_assoc]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨⟨u, x⟩, hux⟩ ↦ Subtype.ext (by simp [hx_uniq u x hux]) }
    rw [← Nat.card_congr g, card_stab_emb11 hD_neg hD_fund i φ]
  classical
  let _ := Fintype.ofFinite (O11 i)ˣ
  let _ := Fintype.ofFinite { x : X11 D // x.ord = i }
  let _ := Fintype.ofFinite (Emb11 D i)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := F) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod] at hsum
  have hfib_eq : ∀ φ : Emb11 D i,
      (Finset.univ.filter fun p ↦ F p = φ).card =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    intro φ
    rw [← hfiber φ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card (α := Emb11 D i),
    Nat.card_eq_fintype_card (α := (O11 i)ˣ),
    Nat.card_eq_fintype_card (α := { x : X11 D // x.ord = i })]
  linarith

lemma emb1_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.emb1 D * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      4 * Nat.card { x : X11 D // x.ord = false } := by
  have h1 := card_Emb11_mul_units_eq hD_neg hD_fund hχ11 false
  rw [show Nat.card (O11 false)ˣ = 4 from card_units_O1] at h1
  have h2 : TauTrack.GrossZagier.emb1 D = Nat.card (Emb11 D false) := by
    rw [TauTrack.GrossZagier.emb1, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (embSetO1Equiv hD_neg)
  rwa [← h2] at h1

lemma emb2_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.emb2 D * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      6 * Nat.card { x : X11 D // x.ord = true } := by
  have h1 := card_Emb11_mul_units_eq hD_neg hD_fund hχ11 true
  rw [show Nat.card (O11 true)ˣ = 6 from card_units_O2] at h1
  have h2 : TauTrack.GrossZagier.emb2 D = Nat.card (Emb11 D true) := by
    rw [TauTrack.GrossZagier.emb2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (embSetO2Equiv hD_neg)
  rwa [← h2] at h1

lemma emb1_div4_add_emb2_div6 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (TauTrack.GrossZagier.emb1 D : ℚ) / 4 + (TauTrack.GrossZagier.emb2 D : ℚ) / 6 =
      2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℚ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) := by
  have := finite_X11 hD_neg hD_fund hχ11
  have := finite_X11Pos hD_neg hD_fund hχ11
  have hsum_X : Nat.card { x : X11 D // x.ord = false } +
      Nat.card { x : X11 D // x.ord = true } =
      2 * Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
    let f : { x : X11 D // x.ord = false } ⊕ { x : X11 D // x.ord = true } → X11 D :=
      fun s ↦ match s with | Sum.inl x => x.1 | Sum.inr x => x.1
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exfalso; change x = y at h; subst h; rw [hx] at hy; exact Bool.false_ne_true hy
        · exfalso; change x = y at h; subst h; rw [hx] at hy; exact Bool.false_ne_true hy.symm
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro x
        cases h : x.ord
        · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, h⟩, rfl⟩
    rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective f hf),
      ← Nat.card_congr (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11),
      Nat.card_sum, ← two_mul, card_X11Pos_eq_classNumber hD_neg hD_fund hχ11]
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund
    split_ifs at this <;> omega
  have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) ≠ 0 := by
    exact_mod_cast hw_pos.ne'
  have he1 : (TauTrack.GrossZagier.emb1 D : ℚ) *
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) =
      4 * (Nat.card { x : X11 D // x.ord = false } : ℚ) := by
    exact_mod_cast emb1_mul_units_eq hD_neg hD_fund hχ11
  have he2 : (TauTrack.GrossZagier.emb2 D : ℚ) *
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) =
      6 * (Nat.card { x : X11 D // x.ord = true } : ℚ) := by
    exact_mod_cast emb2_mul_units_eq hD_neg hD_fund hχ11
  have hsum_q : (Nat.card { x : X11 D // x.ord = false } : ℚ) +
      (Nat.card { x : X11 D // x.ord = true } : ℚ) =
      2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℚ) := by
    exact_mod_cast hsum_X
  field_simp [hw_ne]
  nlinarith


/-- **Eichler's embedding count formula at level 11 for all negative fundamental discriminants `D`**:
for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`,
`(3 * emb1 D + 2 * emb2 D) * |𝓞_Kˣ| = 24 * h(ℚ(√D))`
(equivalently `emb1 D / 4 + emb2 D / 6 = 2 * h(ℚ(√D)) / |𝓞_Kˣ|`). -/
theorem eichler_count_11_allD {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (3 * TauTrack.GrossZagier.emb1 D + 2 * TauTrack.GrossZagier.emb2 D) *
        Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      24 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  have h := emb1_div4_add_emb2_div6 hD_neg hD_fund hχ11
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund
    split_ifs at this <;> omega
  have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) ≠ 0 := by
    exact_mod_cast hw_pos.ne'
  have hcl : Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) =
      NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  rw [hcl] at h
  have hq : (((3 * TauTrack.GrossZagier.emb1 D + 2 * TauTrack.GrossZagier.emb2 D) *
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℕ) : ℚ) =
      ((24 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℕ) : ℚ) := by
    push_cast
    have hmul := congrArg (fun x : ℚ ↦ x * (12 * (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ))) h
    field_simp [hw_ne] at hmul
    linarith
  exact_mod_cast hq

lemma coeff11_zero_grossTheta11_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.coeff11 0
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      GrossTraceLocal.grossTraceRHS 11 hD_fund 0 := by
  simp only [GrossTraceLocal.grossTraceRHS, ↓reduceIte]
  rw [TauTrack.GrossZagier.grossTheta11, map_add, map_add, map_smul, map_smul, map_smul,
    TauTrack.GrossZagier.coeff11_thetaForm, TauTrack.GrossZagier.coeff11_thetaForm,
    TauTrack.GrossZagier.coeff11_thetaForm]
  have h01 : TauTrack.GrossZagier.gram1.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram1 0 (by norm_num)]; rfl
  have h012 : TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram12 0 (by norm_num)]; rfl
  have h02 : TauTrack.GrossZagier.gram2.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram2 0 (by norm_num)]; rfl
  rw [h01, h012, h02]
  have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
    rw [GrossTraceLocal.thetaKConstTerm]
    have hcl := GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    have hcard : (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) =
        (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) := by
      rw [Nat.card_eq_fintype_card]
    rw [← hcard]
    exact hcl.symm
  rw [htheta]
  have hsum := congrArg (fun q : ℚ ↦ (q : ℂ)) (emb1_div4_add_emb2_div6 hD_neg hD_fund hχ11)
  push_cast at hsum
  simp only [Nat.cast_one, smul_eq_mul, mul_one]
  push_cast
  linear_combination (1 / 2 : ℂ) * ((TauTrack.GrossZagier.emb1 D : ℂ) / 4 +
    (TauTrack.GrossZagier.emb2 D : ℂ) / 6 +
    2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) * hsum


end OptimalEmbeddings11

end TauTrack.GrossZagier.GrossHeightPrime
