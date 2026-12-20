module

public import TauTrack.Corners.Embeddings.EichlerTheorem
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import all TauCeti.NumberTheory.NumberField.Global.Orders.ProperIdeal
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Field
import all TauTrack.Corners.Embeddings.EichlerTransitivity
import all TauTrack.Corners.Embeddings.PicAction
import all TauTrack.Corners.Embeddings.RamifiedPrime
import all TauTrack.Corners.Embeddings.Saturation
import all TauTrack.GrossZagier.Embeddings
import all TauTrack.GrossZagier.GrossHeightTunnellClK
import all TauTrack.MassFormula.ClassList
import all TauTrack.MassFormula.Completeness
import all TauTrack.MassFormula.ResidueAlgebra
import all TauTrack.S54.Gauss32
import all TauTrack.S73.OptimalEmbeddingsPic
import all TauTrack.TernarySplit.Algebra
import all TauTrack.TernarySplit.Quat389Basic

/-!
# Normalized quaternion bimodules and the `Cl(K)`-action on optimal embeddings

For any `C : MassFormula.ClassList p c₁ c₃ h` (`p` odd prime), this module establishes two
uniform foundations for Gross's Proposition 6.4:

1. **Normalized bimodules `bimodN C i j = I_i⁻¹ I_j`:**
   * `bimodN C i j := prodLatt (C.s i) (C.I i) (C.I j)` with `mem_bimodN_iff`:
     `x ∈ bimodN C i j ↔ ∀ y ∈ C.I i, y * x ∈ C.I j`.
   * Multiplicative norm scale `nrdScaleN C i j := (C.nI j : ℚ) / C.nI i` and scaled adjugate
     `adjN C i j c := (nrdScaleN C i j)⁻¹ • star c : bimodN C i j → bimodN C j i`.
   * `n_glue_eq`: `(C.glue i j).n = (glueScale C i j) ^ 2 * nrdScaleN C i j`, proved uniformly
     from Gram determinants, `one_mem_mulStarSubgroup`, and the mod-2 idempotent trace
     `trdZ M.e ≡ 1 (mod 2)` (`MatrixLift.exists_matrixUnitsPow_of_glue`).
   * `bimodN_nrd_nat`, `bimodN_shell_finite`, and `bimodN_shell_ncard_eq_r2`:
     `{b ∈ bimodN C i j | qnrd b = nrdScaleN C i j * m}.ncard = r2 (C.glue i j).L m`.
2. **The `Cl(K)`-action for fundamental discriminants `D < 0`:**
   * `picEquivClassGroup`: `Pic (numberFieldOrder D hd) ≃* ClassGroup (𝓞 K)` via
     `QuadraticOrder.numberFieldOrder_eq_maximal_iff` and `GlobalNumberFields.maximalOrderPicEquiv`.
   * `embIdealMulOK C i φ 𝔞` and `clKAct`: the free `ClassGroup (𝓞 K)`-action on `EmbClass C hd`
     commuting with `alAct`.
   * `qnrd_of_embIdealMulOK_eq_rmul`: if `embIdealMulOK C i φ 𝔞 = rmul (C.I j) g` (`𝔞 ≠ ⊥`), then
     `g ∈ bimodN C j i` and `qnrd g = nrdScaleN C j i * Ideal.absNorm 𝔞`.

Classical (recalled): M. Eichler (1955); B. Gross, *Heights and the special values of L-series*
(1987), §§1–6; J. Voight, *Quaternion Algebras*, §§16–17 and 30. No novelty is claimed.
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
open TauTrack.MassFormula.Residue (IntOrder MatrixUnits nrdZ trdZ)
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

variable {c₁ c₃ : ℚ}

/-! ## Section 1: Normalized bimodules `bimodN`, `nrdScaleN`, `adjN`, and `n_glue_eq` -/

section NormalizedBimodules

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Helper: every symmetric even quaternary Gram matrix evaluates to an even integer on `ℤ⁴`. -/
private theorem two_dvd_qf_of_even {G : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    (he : ∀ i, Even (G i i)) (v : Fin 4 → ℤ) : (2 : ℤ) ∣ qf G (v 0) (v 1) (v 2) (v 3) := by
  obtain ⟨k0, hk0⟩ := he 0
  obtain ⟨k1, hk1⟩ := he 1
  obtain ⟨k2, hk2⟩ := he 2
  obtain ⟨k3, hk3⟩ := he 3
  have s10 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have s20 : G 2 0 = G 0 2 := hsymm.apply 0 2
  have s30 : G 3 0 = G 0 3 := hsymm.apply 0 3
  have s21 : G 2 1 = G 1 2 := hsymm.apply 1 2
  have s31 : G 3 1 = G 1 3 := hsymm.apply 1 3
  have s32 : G 3 2 = G 2 3 := hsymm.apply 2 3
  refine ⟨k0 * v 0 ^ 2 + k1 * v 1 ^ 2 + k2 * v 2 ^ 2 + k3 * v 3 ^ 2 +
      G 0 1 * v 0 * v 1 + G 0 2 * v 0 * v 2 + G 0 3 * v 0 * v 3 +
      G 1 2 * v 1 * v 2 + G 1 3 * v 1 * v 3 + G 2 3 * v 2 * v 3, ?_⟩
  unfold qf
  rw [hk0, hk1, hk2, hk3, s10, s20, s30, s21, s31, s32]
  ring

/-- Helper: `trdZ (-x) = -trdZ x` in an `IntOrder`. -/
private theorem trdZ_neg_order {O : Subring ℍ[ℚ, c₁, 0, c₃]} (hO : IntOrder O) (x : O) :
    trdZ (-x) = -trdZ x := by
  have hq : (trdZ (-x) : ℚ) = (-trdZ x : ℚ) := by
    rw [hO.trdZ_cast, hO.trdZ_cast, NegMemClass.coe_neg, QuaternionAlgebra.re_neg]
    ring
  exact_mod_cast hq

/-- **Normalized `(C.O i, C.O j)`-bimodule** `I_i⁻¹ I_j = s_i • (Ī_i · I_j)`. -/
def bimodN (i j : Fin h) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  prodLatt (C.s i) (C.I i) (C.I j)

/-- **Multiplicative reduced-norm scale** `nrd(I_j) / nrd(I_i)` of `bimodN C i j`. -/
def nrdScaleN (i j : Fin h) : ℚ := (C.nI j : ℚ) / (C.nI i : ℚ)

theorem nrdScaleN_pos (i j : Fin h) : (0 : ℚ) < nrdScaleN C i j :=
  div_pos (C.nI_pos j) (C.nI_pos i)

theorem nrdScaleN_ne_zero (i j : Fin h) : nrdScaleN C i j ≠ 0 :=
  (nrdScaleN_pos C i j).ne'

@[simp] theorem nrdScaleN_self (i : Fin h) : nrdScaleN C i i = 1 :=
  div_self (C.nI_ne i)

theorem nrdScaleN_mul_symm (i j : Fin h) : nrdScaleN C i j * nrdScaleN C j i = 1 := by
  simp only [nrdScaleN]
  have hi := C.nI_ne i
  have hj := C.nI_ne j
  field_simp

theorem nrdScaleN_mul (i j k : Fin h) :
    nrdScaleN C i j * nrdScaleN C j k = nrdScaleN C i k := by
  simp only [nrdScaleN]
  have hi := C.nI_ne i
  have hj := C.nI_ne j
  have hk := C.nI_ne k
  field_simp

theorem nrdScaleN_inv (i j : Fin h) : (nrdScaleN C i j)⁻¹ = nrdScaleN C j i := by
  simp [nrdScaleN]

/-- **Scaled adjugate** `adjN C i j c = (nrdScaleN C i j)⁻¹ • star c` mapping `bimodN C i j` to
`bimodN C j i`. -/
def adjN (i j : Fin h) (c : ℍ[ℚ, c₁, 0, c₃]) : ℍ[ℚ, c₁, 0, c₃] :=
  (nrdScaleN C i j)⁻¹ • star c

/-- **Multiplier characterization of `bimodN C i j`**:
`x ∈ bimodN C i j ↔ ∀ y ∈ C.I i, y * x ∈ C.I j`. -/
theorem mem_bimodN_iff (i j : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ bimodN C i j ↔ ∀ y ∈ C.I i, y * x ∈ C.I j := by
  constructor
  · intro hx y hy
    refine AddSubgroup.closure_induction
      (p := fun z _ ↦ y * z ∈ C.I j) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [Algebra.mul_smul_comm, ← mul_assoc, ← Algebra.smul_mul_assoc]
      exact C.left_mul j _ (C.mul_star i y hy a ha) b hb
    · rw [mul_zero]; exact (C.I j).zero_mem
    · intro u v _ _ hu hv; rw [mul_add]; exact (C.I j).add_mem hu hv
    · intro u _ hu; rw [mul_neg]; exact (C.I j).neg_mem hu
  · intro hmul
    have h1 := C.one_mem i
    have hx1 : (1 : ℍ[ℚ, c₁, 0, c₃]) * x ∈ bimodN C i j := by
      refine AddSubgroup.closure_induction
        (p := fun z _ ↦ z * x ∈ bimodN C i j) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [Algebra.smul_mul_assoc, mul_assoc]
        exact AddSubgroup.subset_closure ⟨a, ha, b * x, hmul b hb, rfl⟩
      · rw [zero_mul]; exact (bimodN C i j).zero_mem
      · intro u v _ _ hu hv; rw [add_mul]; exact (bimodN C i j).add_mem hu hv
      · intro u _ hu; rw [neg_mul]; exact (bimodN C i j).neg_mem hu
    rwa [one_mul] at hx1

theorem bimodN_self (i : Fin h) : bimodN C i i = (C.O i).toAddSubgroup :=
  C.prodLatt_self i

theorem bimodN_mul {i j k : Fin h} {x y : ℍ[ℚ, c₁, 0, c₃]}
    (hx : x ∈ bimodN C i j) (hy : y ∈ bimodN C j k) : x * y ∈ bimodN C i k := by
  rw [mem_bimodN_iff] at hx hy ⊢
  intro w hw
  rw [← mul_assoc]
  exact hy (w * x) (hx w hw)

theorem bimodN_mul_left {i j : Fin h} {o x : ℍ[ℚ, c₁, 0, c₃]}
    (ho : o ∈ C.O i) (hx : x ∈ bimodN C i j) : o * x ∈ bimodN C i j :=
  bimodN_mul C (by rwa [bimodN_self]) hx

theorem bimodN_mul_right {i j : Fin h} {x o : ℍ[ℚ, c₁, 0, c₃]}
    (hx : x ∈ bimodN C i j) (ho : o ∈ C.O j) : x * o ∈ bimodN C i j :=
  bimodN_mul C hx (by rwa [bimodN_self])

theorem star_smul_quat (q : ℚ) (x : ℍ[ℚ, c₁, 0, c₃]) : star (q • x) = q • star x := by
  ext <;> simp

theorem adjN_mem_bimodN {i j : Fin h} {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ bimodN C i j) :
    adjN C i j x ∈ bimodN C j i := by
  have hs : (nrdScaleN C i j)⁻¹ * C.s i = C.s j := by
    have hi := C.s_mul i
    have hj := C.s_mul j
    have hni := C.nI_ne i
    have hnj := C.nI_ne j
    simp only [nrdScaleN, inv_div]
    have hsi : C.s i = 1 / C.nI i := by rw [eq_div_iff hni]; exact hi
    have hsj : C.s j = 1 / C.nI j := by rw [eq_div_iff hnj]; exact hj
    rw [hsi, hsj]; field_simp
  refine AddSubgroup.closure_induction
    (p := fun z _ ↦ adjN C i j z ∈ bimodN C j i) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [adjN, star_smul_quat, star_mul, star_star, smul_smul, hs]
    exact AddSubgroup.subset_closure ⟨b, hb, a, ha, rfl⟩
  · simp only [adjN, star_zero, smul_zero]; exact (bimodN C j i).zero_mem
  · intro u v _ _ hu hv
    simp only [adjN, star_add, smul_add]
    exact (bimodN C j i).add_mem hu hv
  · intro u _ hu
    simp only [adjN, star_neg, smul_neg]
    exact (bimodN C j i).neg_mem hu

theorem adjN_invol (i j : Fin h) (x : ℍ[ℚ, c₁, 0, c₃]) :
    adjN C j i (adjN C i j x) = x := by
  simp only [adjN, star_smul_quat, star_star, smul_smul, nrdScaleN_inv, nrdScaleN_mul_symm, one_smul]

theorem adjN_mul_self (i j : Fin h) (c : ℍ[ℚ, c₁, 0, c₃]) :
    adjN C i j c * c = (qnrd c / nrdScaleN C i j) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
  simp only [adjN, Algebra.smul_mul_assoc, div_eq_inv_mul, ← smul_smul]
  congr 1
  ext <;> simp [qnrd] <;> ring

theorem self_mul_adjN (i j : Fin h) (c : ℍ[ℚ, c₁, 0, c₃]) :
    c * adjN C i j c = (qnrd c / nrdScaleN C i j) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
  simp only [adjN, Algebra.mul_smul_comm, div_eq_inv_mul, ← smul_smul]
  congr 1
  ext <;> simp [qnrd] <;> ring

theorem qnrd_adjN (i j : Fin h) (c : ℍ[ℚ, c₁, 0, c₃]) :
    qnrd (adjN C i j c) = (nrdScaleN C i j)⁻¹ ^ 2 * qnrd c := by
  simp only [adjN, qnrd_smul, qnrd_star]

theorem adjN_mul_eq {i j k : Fin h} (x y : ℍ[ℚ, c₁, 0, c₃]) :
    adjN C i k (x * y) = adjN C j k y * adjN C i j x := by
  simp only [adjN, star_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← nrdScaleN_mul C i j k, _root_.mul_inv_rev]
  rw [mul_comm (nrdScaleN C j k)⁻¹]

theorem adjN_mul_self_of_qnrd {i j : Fin h} {c : ℍ[ℚ, c₁, 0, c₃]} {n : ℕ}
    (hn : qnrd c = nrdScaleN C i j * (n : ℚ)) :
    adjN C i j c * c = (n : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
  rw [adjN_mul_self, hn, mul_div_cancel_left₀ _ (nrdScaleN_ne_zero C i j)]

theorem self_mul_adjN_of_qnrd {i j : Fin h} {c : ℍ[ℚ, c₁, 0, c₃]} {n : ℕ}
    (hn : qnrd c = nrdScaleN C i j * (n : ℚ)) :
    c * adjN C i j c = (n : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
  rw [self_mul_adjN, hn, mul_div_cancel_left₀ _ (nrdScaleN_ne_zero C i j)]

theorem alElem_mem_bimodN (i : Fin h) : alElem C i ∈ bimodN C (alPerm C i) i := by
  rw [mem_bimodN_iff]
  intro y hy
  have h1 : y * alElem C i ∈ rmul (C.I (alPerm C i)) (alElem C i) := mul_mem_rmul hy (alElem C i)
  rw [← dualP_eq_rmul_alElem C i] at h1
  exact dualP_le C i h1

theorem qnrd_alElem_eq (i : Fin h) :
    qnrd (alElem C i) = (p : ℚ) * nrdScaleN C (alPerm C i) i := by
  rw [qnrd_alElem C i, nrdScaleN, mul_div_assoc]

/-- Scaling factor `C.s (min i j) / C.s i` relating `latt (C.glue i j).b` to `bimodN C i j`. -/
def glueScale (i j : Fin h) : ℚ := C.s (min i j) / C.s i

theorem glueScale_pos (i j : Fin h) : (0 : ℚ) < glueScale C i j := by
  have hs_pos : ∀ k : Fin h, 0 < C.s k := fun k ↦ by
    have h1 := C.s_mul k; have h2 := C.nI_pos k; nlinarith
  exact div_pos (hs_pos _) (hs_pos _)

theorem glueScale_ne_zero (i j : Fin h) : glueScale C i j ≠ 0 := (glueScale_pos C i j).ne'

theorem glueScale_self (i : Fin h) : glueScale C i i = 1 := by
  simp [glueScale, C.s_ne i]

/-- **`latt (C.glue i j).b = rmul (bimodN C i j) (glueScale C i j)`**. -/
theorem latt_glue_eq_rmul_bimodN (i j : Fin h) :
    latt (C.glue i j).b = rmul (bimodN C i j) ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  rw [C.latt_glue i j]
  have hsc : ∀ x : ℍ[ℚ, c₁, 0, c₃],
      x * ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = glueScale C i j • x := fun x ↦
    QuaternionAlgebra.mul_coe_eq_smul _ _
  have hmul_s : glueScale C i j * C.s i = C.s (min i j) :=
    div_mul_cancel₀ _ (C.s_ne i)
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_rmul.mpr ⟨C.s i • (star a * b), AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [hsc, smul_smul, hmul_s]
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈
        prodLatt (C.s (min i j)) (C.I i) (C.I j)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [hsc, smul_smul, hmul_s]
      exact AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩
    · rw [zero_mul]; exact (prodLatt _ _ _).zero_mem
    · intro u v _ _ hu hv; rw [add_mul]; exact (prodLatt _ _ _).add_mem hu hv
    · intro u _ hu; rw [neg_mul]; exact (prodLatt _ _ _).neg_mem hu

/-- `1` lies in the additive closure of `bimodN C i j * bimodN C j i`. -/
theorem one_mem_bimodN_mul_symm (i j : Fin h) :
    (1 : ℍ[ℚ, c₁, 0, c₃]) ∈
      AddSubgroup.closure {z | ∃ x ∈ bimodN C i j, ∃ y ∈ bimodN C j i, z = x * y} := by
  set S := AddSubgroup.closure {z : ℍ[ℚ, c₁, 0, c₃] |
    ∃ x ∈ bimodN C i j, ∃ y ∈ bimodN C j i, z = x * y}
  have h1j : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ mulStarSubgroup C j := one_mem_mulStarSubgroup C j
  have h1i : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt (C.s i) (C.I i) (C.I i) := C.one_mem i
  have hstep : ∀ a ∈ C.I i, ∀ b ∈ C.I i, ∀ w ∈ mulStarSubgroup C j,
      C.s i • (star a * w * b) ∈ S := by
    intro a ha b hb w hw
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ C.s i • (star a * w * b) ∈ S) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, y', hy', rfl⟩
      have heq : C.s i • (star a * (C.s j • (y * star y')) * b) =
          (C.s i • (star a * y)) * (C.s j • (star y' * b)) := by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
        rw [mul_comm (C.s i)]
      rw [heq]
      exact AddSubgroup.subset_closure
        ⟨C.s i • (star a * y), AddSubgroup.subset_closure ⟨a, ha, y, hy, rfl⟩,
         C.s j • (star y' * b), AddSubgroup.subset_closure ⟨y', hy', b, hb, rfl⟩, rfl⟩
    · simp only [mul_zero, zero_mul, smul_zero]; exact S.zero_mem
    · intro u v _ _ hu hv
      simp only [mul_add, add_mul, smul_add]; exact S.add_mem hu hv
    · intro u _ hu
      simp only [mul_neg, neg_mul, smul_neg]; exact S.neg_mem hu
  have hfinal : ∀ z ∈ prodLatt (C.s i) (C.I i) (C.I i), z ∈ S := by
    intro z hz
    refine AddSubgroup.closure_induction (p := fun z _ ↦ z ∈ S) ?_ S.zero_mem
      (fun _ _ _ _ hu hv ↦ S.add_mem hu hv) (fun _ _ hu ↦ S.neg_mem hu) hz
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := hstep a ha b hb 1 h1j
    simpa only [mul_one] using this
  exact hfinal 1 h1i

/-- Helper for `n_glue_eq`: the positive rational `a = (C.glue i j).n / ((glueScale C i j)^2 * nrdScaleN C i j)`
has denominator `1`. -/
private theorem n_glue_ratio_den_one (i j : Fin h) :
    ((C.glue i j).n / (glueScale C i j) ^ 2 / nrdScaleN C i j).den = 1 := by
  set Nij : ℚ := (C.glue i j).n / (glueScale C i j) ^ 2
  set a : ℚ := Nij / nrdScaleN C i j
  have hgs_ij : glueScale C i j ≠ 0 := glueScale_ne_zero C i j
  let b_ij : Fin 4 → ℍ[ℚ, c₁, 0, c₃] := fun r ↦ (glueScale C i j)⁻¹ • (C.glue i j).b r
  have hbij_latt : latt b_ij = bimodN C i j := by
    have h1 := latt_glue_eq_rmul_bimodN C i j
    have hsc : b_ij = fun r ↦ (C.glue i j).b r * (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      funext r; exact (QuaternionAlgebra.mul_coe_eq_smul _ _).symm
    have h2 : latt b_ij = rmul (latt (C.glue i j).b) (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [hsc, latt_mul_right]; rfl
    rw [h2, h1, rmul_rmul, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hgs_ij,
      QuaternionAlgebra.coe_one, rmul_one]
  have hofCoord_bij : ∀ v : Fin 4 → ℤ,
      ofCoord b_ij v = (glueScale C i j)⁻¹ • ofCoord (C.glue i j).b v := fun v ↦ by
    simp only [ofCoord, b_ij, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  have hqnrd_bij : ∀ v : Fin 4 → ℤ,
      qnrd (ofCoord b_ij v) = Nij * ((qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) : ℚ) / 2) := by
    intro v
    rw [hofCoord_bij v, qnrd_smul, (C.glue i j).two_qnrd v]
    simp only [Nij]
    have hn0 : (C.glue i j).n ≠ 0 := (C.glue i j).hn
    field_simp [hgs_ij, hn0]
  have ha_mul_int : ∀ v : Fin 4 → ℤ, ∃ k : ℤ,
      a * ((qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) : ℚ) / 2) = (k : ℚ) := by
    intro v
    set x := ofCoord b_ij v
    have hx : x ∈ bimodN C i j := hbij_latt ▸ ⟨v, rfl⟩
    have hx_adj : x * adjN C i j x ∈ C.O i := by
      change x * adjN C i j x ∈ (C.O i).toAddSubgroup
      rw [← bimodN_self C i]
      exact bimodN_mul C hx (adjN_mem_bimodN C hx)
    have hqval : qnrd x / nrdScaleN C i j =
        a * ((qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) : ℚ) / 2) := by
      rw [hqnrd_bij v]; simp only [a]; ring
    have hprod : x * adjN C i j x =
        ((a * ((qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) : ℚ) / 2) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [self_mul_adjN, hqval]
      ext <;> simp
    rw [hprod] at hx_adj
    obtain ⟨k, hk⟩ := (rat_mem_intOrder_iff (classList_intOrder C i) _).mp hx_adj
    exact ⟨k, hk⟩
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hq_dvd_qf : ∀ v : Fin 4 → ℤ,
      (2 * (q : ℤ)) ∣ qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) := by
    intro v
    obtain ⟨k, hk⟩ := ha_mul_int v
    obtain ⟨m, hm⟩ := two_dvd_qf_of_even (C.glue i j).L.symm (C.glue i j).L.even v
    have ha_eq : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    rw [ha_eq, hm, Int.cast_mul, Int.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)] at hk
    have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
    have hZ : a.num * m = (a.den : ℤ) * k := by
      have : ((a.num * m : ℤ) : ℚ) = (((a.den : ℤ) * k : ℤ) : ℚ) := by
        push_cast; field_simp [hden_ne] at hk; linarith
      exact_mod_cast this
    have hcop : IsCoprime (q : ℤ) a.num := by
      have h1 : Nat.Coprime a.num.natAbs q := a.reduced.coprime_dvd_right hq_dvd
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h1.symm)
    have hq_dvd_am : (q : ℤ) ∣ a.num * m := by
      rw [hZ]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hq_dvd) k
    have hq_dvd_m : (q : ℤ) ∣ m := hcop.dvd_of_dvd_mul_left hq_dvd_am
    rw [hm]
    exact mul_dvd_mul_left 2 hq_dvd_m
  have hq_dvd_G : ∀ r s : Fin 4, (q : ℤ) ∣ (C.glue i j).L.G r s := by
    intro r s
    set G := (C.glue i j).L.G
    have hdiag : ∀ t : Fin 4, (2 * (q : ℤ)) ∣ G t t := fun t ↦ by
      let e : Fin 4 → ℤ := Pi.single t 1
      have h := hq_dvd_qf e
      have heq : qf G (e 0) (e 1) (e 2) (e 3) = G t t := by
        fin_cases t <;> simp [e, qf]
      rwa [heq] at h
    by_cases hrs : r = s
    · subst hrs; exact dvd_trans (dvd_mul_left (q : ℤ) 2) (hdiag r)
    · let v : Fin 4 → ℤ := Pi.single r 1 + Pi.single s 1
      have hsum := hq_dvd_qf v
      have hsymm := (C.glue i j).L.symm
      have heq : qf G (v 0) (v 1) (v 2) (v 3) = G r r + G s s + 2 * G r s := by
        have s10 : G 1 0 = G 0 1 := hsymm.apply 0 1
        have s20 : G 2 0 = G 0 2 := hsymm.apply 0 2
        have s30 : G 3 0 = G 0 3 := hsymm.apply 0 3
        have s21 : G 2 1 = G 1 2 := hsymm.apply 1 2
        have s31 : G 3 1 = G 1 3 := hsymm.apply 1 3
        have s32 : G 3 2 = G 2 3 := hsymm.apply 2 3
        fin_cases r <;> fin_cases s <;>
          simp [v, qf, s10, s20, s30, s21, s31, s32] at hrs ⊢ <;> ring
      rw [heq] at hsum
      have h2G : (2 * (q : ℤ)) ∣ 2 * G r s := by
        have : 2 * G r s = (G r r + G s s + 2 * G r s) - G r r - G s s := by ring
        rw [this]
        exact dvd_sub (dvd_sub hsum (hdiag r)) (hdiag s)
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2G
  let G' : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r s ↦ (C.glue i j).L.G r s / (q : ℤ)
  have hG_eq : (C.glue i j).L.G = (q : ℤ) • G' := by
    ext r s
    simp only [G', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hq_dvd_G r s)).symm
  have hdet_dvd : (q : ℤ) ^ 4 ∣ (p : ℤ) ^ 2 := by
    have hd := (C.glue i j).L.det
    rw [hG_eq, Matrix.det_smul, Fintype.card_fin] at hd
    exact ⟨G'.det, hd.symm⟩
  have hdet_nat : q ^ 4 ∣ p ^ 2 := by exact_mod_cast hdet_dvd
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime C)).mp
      (hq_prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by decide : 4 ≠ 0)) hdet_nat))
  subst hqp
  have hle : q ^ 4 ≤ q ^ 2 := Nat.le_of_dvd (pow_pos hq_prime.pos 2) hdet_nat
  have hq2 := hq_prime.two_le
  nlinarith [pow_pos hq_prime.pos 2]

/-- **Exact gluing norm formula**: `(C.glue i j).n = (glueScale C i j) ^ 2 * nrdScaleN C i j`. -/
theorem n_glue_eq (i j : Fin h) :
    (C.glue i j).n = (glueScale C i j) ^ 2 * nrdScaleN C i j := by
  set Nij : ℚ := (C.glue i j).n / (glueScale C i j) ^ 2
  set a : ℚ := Nij / nrdScaleN C i j
  have hgs_ij : glueScale C i j ≠ 0 := glueScale_ne_zero C i j
  have hNij_pos : 0 < Nij := div_pos (C.glue i j).n_pos (sq_pos_of_ne_zero hgs_ij)
  have ha_pos : 0 < a := div_pos hNij_pos (nrdScaleN_pos C i j)
  let b_ij : Fin 4 → ℍ[ℚ, c₁, 0, c₃] := fun r ↦ (glueScale C i j)⁻¹ • (C.glue i j).b r
  have hbij_latt : latt b_ij = bimodN C i j := by
    have h1 := latt_glue_eq_rmul_bimodN C i j
    have hsc : b_ij = fun r ↦ (C.glue i j).b r * (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      funext r; exact (QuaternionAlgebra.mul_coe_eq_smul _ _).symm
    have h2 : latt b_ij = rmul (latt (C.glue i j).b) (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [hsc, latt_mul_right]; rfl
    rw [h2, h1, rmul_rmul, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hgs_ij,
      QuaternionAlgebra.coe_one, rmul_one]
  have hofCoord_bij : ∀ v : Fin 4 → ℤ,
      ofCoord b_ij v = (glueScale C i j)⁻¹ • ofCoord (C.glue i j).b v := fun v ↦ by
    simp only [ofCoord, b_ij, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  have ha_den_one : a.den = 1 := n_glue_ratio_den_one C i j
  have ha_int : ∃ aN : ℕ, 0 < aN ∧ a = (aN : ℚ) := by
    have ha_eq : a = (a.num : ℚ) := by
      have h := (Rat.num_div_den a).symm
      rw [ha_den_one, Nat.cast_one, div_one] at h; exact h
    have hnum_pos : 0 < a.num := by exact_mod_cast ha_eq ▸ ha_pos
    exact ⟨a.num.toNat, by omega, by rw [ha_eq]; exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm⟩
  obtain ⟨aN, haN_pos, haN_eq⟩ := ha_int
  -- Step 2: `aN ∣ trdZ o` for every `o ∈ C.O i` (using `one_mem_bimodN_mul_symm`), forcing `aN = 1`.
  have htr_prod : ∀ (x : ℍ[ℚ, c₁, 0, c₃]) (hx : x ∈ bimodN C i j) (y : ℍ[ℚ, c₁, 0, c₃]) (hy : y ∈ bimodN C j i),
      (aN : ℤ) ∣ trdZ (⟨x * y, by
        change x * y ∈ (C.O i).toAddSubgroup
        rw [← bimodN_self C i]
        exact bimodN_mul C hx hy⟩ : C.O i) := by
    intro x hx y hy
    have hy' : adjN C j i y ∈ bimodN C i j := adjN_mem_bimodN C hy
    have hxl : x ∈ latt b_ij := by rw [hbij_latt]; exact hx
    have hyl : adjN C j i y ∈ latt b_ij := by rw [hbij_latt]; exact hy'
    obtain ⟨vx, hvx⟩ := hxl
    obtain ⟨vy, hvy⟩ := hyl
    have hpolar_int : ∃ k : ℤ, 2 * qpolar x (adjN C j i y) / Nij = (k : ℚ) := by
      have hgx : ofCoord (C.glue i j).b vx = glueScale C i j • x := by
        rw [← hvx, hofCoord_bij vx, smul_smul, mul_inv_cancel₀ hgs_ij, one_smul]
      have hgy : ofCoord (C.glue i j).b vy = glueScale C i j • adjN C j i y := by
        rw [← hvy, hofCoord_bij vy, smul_smul, mul_inv_cancel₀ hgs_ij, one_smul]
      refine ⟨∑ r : Fin 4, ∑ s : Fin 4, vx r * vy s * (C.glue i j).L.G r s, ?_⟩
      have hsum : 2 * qpolar (ofCoord (C.glue i j).b vx) (ofCoord (C.glue i j).b vy) / (C.glue i j).n =
          ((∑ r : Fin 4, ∑ s : Fin 4, vx r * vy s * (C.glue i j).L.G r s : ℤ) : ℚ) := by
        have hlin : 2 * qpolar (ofCoord (C.glue i j).b vx) (ofCoord (C.glue i j).b vy) =
            ∑ r : Fin 4, ∑ s : Fin 4, (vx r : ℚ) * (vy s : ℚ) *
              (2 * qpolar ((C.glue i j).b r) ((C.glue i j).b s)) := by
          simp only [ofCoord, Fin.sum_univ_four, qpolar, QuaternionAlgebra.re_mul,
            QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
            QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
            QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_star,
            QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
            smul_eq_mul]
          ring
        rw [hlin, Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [(C.glue i j).gram r s]
        ring
      rw [← hsum, hgx, hgy]
      have hqp : qpolar (glueScale C i j • x) (glueScale C i j • adjN C j i y) =
          (glueScale C i j) ^ 2 * qpolar x (adjN C j i y) := by
        simp only [qpolar, star_smul_quat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, QuaternionAlgebra.re_smul]; ring
      rw [hqp]; simp only [Nij]; field_simp [hgs_ij, (C.glue i j).hn]
    obtain ⟨k, hk⟩ := hpolar_int
    refine ⟨k, ?_⟩
    have htr_eq : (trdZ (⟨x * y, by
        change x * y ∈ (C.O i).toAddSubgroup
        rw [← bimodN_self C i]
        exact bimodN_mul C hx hy⟩ : C.O i) : ℚ) = ((aN : ℤ) * k : ℚ) := by
      rw [(classList_intOrder C i).trdZ_cast]
      have hre : 2 * (x * y).re = 2 * qpolar x (star y) := by simp [qpolar]
      have hsy : star y = (nrdScaleN C i j)⁻¹ • adjN C j i y := by
        simp only [adjN, nrdScaleN_inv, smul_smul, nrdScaleN_mul_symm, one_smul]
      rw [hre, hsy]
      have hqp2 : qpolar x ((nrdScaleN C i j)⁻¹ • adjN C j i y) =
          (nrdScaleN C i j)⁻¹ * qpolar x (adjN C j i y) := by
        simp only [qpolar, star_smul_quat, Algebra.mul_smul_comm, QuaternionAlgebra.re_smul,
          smul_eq_mul]
      rw [hqp2]
      have ha_rat : (aN : ℚ) = Nij / nrdScaleN C i j := haN_eq.symm
      push_cast
      rw [ha_rat, ← hk]
      have hNne : Nij ≠ 0 := hNij_pos.ne'
      have hns := nrdScaleN_ne_zero C i j
      field_simp [hNne, hns]
    exact_mod_cast htr_eq
  have haN_dvd_all : ∀ o : C.O i, (aN : ℤ) ∣ trdZ o := by
    intro o
    have h1 := one_mem_bimodN_mul_symm C i j
    have hmul_o : ∀ z ∈ AddSubgroup.closure {z : ℍ[ℚ, c₁, 0, c₃] |
        ∃ x ∈ bimodN C i j, ∃ y ∈ bimodN C j i, z = x * y},
        ∃ hz : (o : ℍ[ℚ, c₁, 0, c₃]) * z ∈ C.O i, (aN : ℤ) ∣ trdZ ⟨(o : ℍ[ℚ, c₁, 0, c₃]) * z, hz⟩ := by
      intro z hz
      refine AddSubgroup.closure_induction
        (p := fun z _ ↦ ∃ hz : (o : ℍ[ℚ, c₁, 0, c₃]) * z ∈ C.O i,
          (aN : ℤ) ∣ trdZ ⟨(o : ℍ[ℚ, c₁, 0, c₃]) * z, hz⟩) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        have hox : (o : ℍ[ℚ, c₁, 0, c₃]) * x ∈ bimodN C i j := bimodN_mul_left C o.2 hx
        have hmem : (o : ℍ[ℚ, c₁, 0, c₃]) * (x * y) ∈ C.O i := by
          rw [← mul_assoc]
          change (o : ℍ[ℚ, c₁, 0, c₃]) * x * y ∈ (C.O i).toAddSubgroup
          rw [← bimodN_self C i]
          exact bimodN_mul C hox hy
        refine ⟨hmem, ?_⟩
        have hsub : (⟨(o : ℍ[ℚ, c₁, 0, c₃]) * (x * y), hmem⟩ : C.O i) =
            ⟨(o : ℍ[ℚ, c₁, 0, c₃]) * x * y, by rw [mul_assoc]; exact hmem⟩ :=
          Subtype.ext (mul_assoc _ _ _).symm
        rw [hsub]
        exact htr_prod _ hox y hy
      · refine ⟨by rw [mul_zero]; exact (C.O i).zero_mem, ?_⟩
        have hsub : (⟨(o : ℍ[ℚ, c₁, 0, c₃]) * 0, by rw [mul_zero]; exact (C.O i).zero_mem⟩ : C.O i) = 0 :=
          Subtype.ext (mul_zero _)
        rw [hsub, trdZ_zero_order (classList_intOrder C i)]
        exact dvd_zero _
      · rintro u v _ _ ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨by rw [mul_add]; exact (C.O i).add_mem hu hv, ?_⟩
        have hsub : (⟨(o : ℍ[ℚ, c₁, 0, c₃]) * (u + v), by rw [mul_add]; exact (C.O i).add_mem hu hv⟩ : C.O i) =
            ⟨_, hu⟩ + ⟨_, hv⟩ := Subtype.ext (mul_add _ _ _)
        rw [hsub, trdZ_add_order (classList_intOrder C i)]
        exact dvd_add hdu hdv
      · rintro u _ ⟨hu, hdu⟩
        refine ⟨by rw [mul_neg]; exact (C.O i).neg_mem hu, ?_⟩
        have hsub : (⟨(o : ℍ[ℚ, c₁, 0, c₃]) * (-u), by rw [mul_neg]; exact (C.O i).neg_mem hu⟩ : C.O i) =
            -⟨_, hu⟩ := Subtype.ext (mul_neg _ _)
        rw [hsub, trdZ_neg_order (classList_intOrder C i)]
        exact dvd_neg.mpr hdu
    obtain ⟨hmem, hd⟩ := hmul_o 1 h1
    have hsub : (⟨(o : ℍ[ℚ, c₁, 0, c₃]) * 1, hmem⟩ : C.O i) = o := Subtype.ext (mul_one _)
    rwa [hsub] at hd
  -- Plug in `o = 1` (`aN ∣ 2`) and `o = M.e` at `ℓ = 2` (`¬ 2 ∣ aN`)!
  have haN_dvd_two : (aN : ℤ) ∣ 2 := by
    have h := haN_dvd_all 1
    rwa [(classList_intOrder C i).trdZ_one] at h
  obtain ⟨M2⟩ := exists_matrixUnitsPow_of_glue (C.glue i i) (C.n_glue_diag i)
    (C.latt_glue_diag i) (C.star_mem i) Nat.prime_two (hp_ne_two C).symm 1
  rw [pow_one] at M2
  have htr_e : (2 : ℤ) ∣ trdZ M2.e - 1 :=
    (matrixUnits_dvd_nrdZ_and_trdZ (classList_intOrder C i) (by decide : 0 < 2) M2).2
  have haN_dvd_e : (aN : ℤ) ∣ trdZ M2.e := haN_dvd_all M2.e
  have haN_one : aN = 1 := by
    have hle : aN ≤ 2 := Nat.le_of_dvd (by decide) (by exact_mod_cast haN_dvd_two)
    have hne2 : aN ≠ 2 := by
      intro h2; subst h2
      have h1 : (2 : ℤ) ∣ 1 := by
        have : (1 : ℤ) = trdZ M2.e - (trdZ M2.e - 1) := by ring
        rw [this]; exact dvd_sub haN_dvd_e htr_e
      omega
    omega
  -- Conclude `(C.glue i j).n = (glueScale C i j)^2 * nrdScaleN C i j`.
  have ha1 : a = 1 := by rw [haN_eq, haN_one, Nat.cast_one]
  have hNij_eq : Nij = nrdScaleN C i j := by
    have := congrArg (· * nrdScaleN C i j) ha1
    simpa [a, div_mul_cancel₀ _ (nrdScaleN_ne_zero C i j)] using this
  have := congrArg (· * (glueScale C i j) ^ 2) hNij_eq
  simpa [Nij, div_mul_cancel₀ _ (pow_ne_zero 2 hgs_ij), mul_comm] using this

/-- **Normalized reduced norms in `bimodN C i j` are natural multiples of `nrdScaleN C i j`.** -/
theorem bimodN_nrd_nat {i j : Fin h} {b : ℍ[ℚ, c₁, 0, c₃]} (hb : b ∈ bimodN C i j) :
    ∃ k : ℕ, qnrd b = nrdScaleN C i j * (k : ℚ) := by
  have hsc : b * ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ latt (C.glue i j).b := by
    rw [latt_glue_eq_rmul_bimodN C i j]
    exact mul_mem_rmul hb _
  obtain ⟨v, hv⟩ := hsc
  have h2 := (C.glue i j).two_qnrd v
  have hev : (2 : ℤ) ∣ qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) :=
    two_dvd_qf_of_even (C.glue i j).L.symm (C.glue i j).L.even v
  have hnn : 0 ≤ qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) := by
    have hq_nn : (0 : ℚ) ≤ (qf (C.glue i j).L.G (v 0) (v 1) (v 2) (v 3) : ℚ) := by
      rw [h2]
      have hnr : 0 ≤ qnrd (ofCoord (C.glue i j).b v) := by
        by_cases h0 : ofCoord (C.glue i j).b v = 0
        · rw [h0]; simp [qnrd]
        · exact (MassFormula.qnrd_pos C.hc₁ C.hc₃ h0).le
      exact div_nonneg (by positivity) (C.glue i j).n_pos.le
    exact_mod_cast hq_nn
  obtain ⟨kZ, hkZ⟩ := hev
  have hkZ_nn : 0 ≤ kZ := by omega
  refine ⟨kZ.toNat, ?_⟩
  rw [hv, qnrd_mul, n_glue_eq C i j] at h2
  have hqn_s : qnrd ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (glueScale C i j) ^ 2 := by
    simp [qnrd]
  rw [hqn_s, hkZ] at h2
  have hk_cast : ((kZ.toNat : ℕ) : ℚ) = (kZ : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hkZ_nn
  rw [hk_cast]
  have hgs := glueScale_ne_zero C i j
  have hns := nrdScaleN_ne_zero C i j
  push_cast at h2
  field_simp [hgs, hns] at h2
  linarith

/-- Norm shells of `bimodN C i j` are finite. -/
theorem bimodN_shell_finite (i j : Fin h) (m : ℕ) :
    {b : ℍ[ℚ, c₁, 0, c₃] | b ∈ bimodN C i j ∧ qnrd b = nrdScaleN C i j * (m : ℚ)}.Finite := by
  have hfin := finite_shell_glue (C.glue i j) ((m : ℚ) * (C.glue i j).n)
  let f : ℍ[ℚ, c₁, 0, c₃] → ℍ[ℚ, c₁, 0, c₃] := fun b ↦
    b * ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃])
  have hf_inj : Function.Injective f := mulRight_injective (by
    simp [qnrd, glueScale_ne_zero C i j])
  refine (hfin.image (Subtype.val : latt (C.glue i j).b → ℍ[ℚ, c₁, 0, c₃])
    |>.preimage hf_inj.injOn).subset ?_
  rintro b ⟨hb, hnr⟩
  have hmem : f b ∈ latt (C.glue i j).b := by
    rw [latt_glue_eq_rmul_bimodN C i j]; exact mul_mem_rmul hb _
  refine ⟨⟨f b, hmem⟩, ?_, rfl⟩
  change nrd (f b) = (m : ℚ) * (C.glue i j).n
  rw [nrd_eq_qnrd, qnrd_mul, hnr, n_glue_eq C i j]
  have hqn_s : qnrd ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (glueScale C i j) ^ 2 := by
    simp [qnrd]
  rw [hqn_s]; ring

/-- **The normalized norm shell of `bimodN C i j` has cardinality `r2 (C.glue i j).L m`.** -/
theorem bimodN_shell_ncard_eq_r2 (i j : Fin h) (m : ℕ) :
    {b : ℍ[ℚ, c₁, 0, c₃] | b ∈ bimodN C i j ∧ qnrd b = nrdScaleN C i j * (m : ℚ)}.ncard =
      r2 (C.glue i j).L m := by
  rw [r2, (C.glue i j).rep_eq_ncard m, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have hgs := glueScale_ne_zero C i j
  have hqn_s : qnrd ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (glueScale C i j) ^ 2 := by
    simp [qnrd]
  have hqn_si : qnrd (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((glueScale C i j) ^ 2)⁻¹ := by
    simp [qnrd, inv_pow]
  let e : {b : ℍ[ℚ, c₁, 0, c₃] // b ∈ bimodN C i j ∧ qnrd b = nrdScaleN C i j * (m : ℚ)} ≃
      {x : latt (C.glue i j).b // nrd (x : ℍ[ℚ, c₁, 0, c₃]) = (m : ℚ) * (C.glue i j).n} :=
    { toFun := fun b ↦
        ⟨⟨b.1 * ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]), by
          rw [latt_glue_eq_rmul_bimodN C i j]; exact mul_mem_rmul b.2.1 _⟩, by
          change nrd (b.1 * _) = _
          rw [nrd_eq_qnrd, qnrd_mul, b.2.2, hqn_s, n_glue_eq C i j]; ring⟩
      invFun := fun x ↦
        ⟨(x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]), by
          have hx : (x.1 : ℍ[ℚ, c₁, 0, c₃]) ∈ rmul (bimodN C i j) ((glueScale C i j : ℚ) : ℍ[ℚ, c₁, 0, c₃]) :=
            (latt_glue_eq_rmul_bimodN C i j) ▸ x.1.2
          obtain ⟨b, hb, hbx⟩ := mem_rmul.mp hx
          have hbeq : (x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((glueScale C i j)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = b := by
            rw [← hbx, mul_assoc, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hgs,
              QuaternionAlgebra.coe_one, mul_one]
          refine ⟨hbeq ▸ hb, ?_⟩
          rw [qnrd_mul, hqn_si, ← nrd_eq_qnrd, x.2, n_glue_eq C i j]
          field_simp [hgs]⟩
      left_inv := fun b ↦ Subtype.ext <| by
        simp only [mul_assoc, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hgs,
          QuaternionAlgebra.coe_one, mul_one]
      right_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
        simp only [mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hgs,
          QuaternionAlgebra.coe_one, mul_one] }
  exact Nat.card_congr e

end NormalizedBimodules

/-! ## Section 2: `Cl(K) ≃* Pic(O_D)`, `clKAct`, and `embIdealMulOK` -/

section ClassGroupBridge

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- For a negative fundamental discriminant `D`, `numberFieldOrder D hd = maximalNumberFieldOrder`. -/
theorem numberFieldOrder_eq_maximal {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
    QuadraticOrder.numberFieldOrder D hD_fund.emod_four_eq_zero_or_one =
      maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  exact (QuadraticOrder.numberFieldOrder_eq_maximal_iff D hD_fund.emod_four_eq_zero_or_one).mpr
    hD_fund

def orderRingEquivOfEq {K : Type*} [Field K] [NumberField K]
    {O₁ O₂ : NumberFieldOrder K} (heq : O₁ = O₂) : O₁.toSubalgebra ≃+* O₂.toSubalgebra := by
  subst heq; exact RingEquiv.refl _

noncomputable def picEquivOfEq {K : Type*} [Field K] [NumberField K]
    {O₁ O₂ : NumberFieldOrder K} (heq : O₁ = O₂) : Pic O₁ ≃* Pic O₂ := by
  subst heq; exact MulEquiv.refl _

/-- Ring isomorphism between `O_D.toSubalgebra` and `𝓞 (QuadraticAlgebra ℚ D 0)` for fundamental `D`. -/
noncomputable def orderRingEquivOK {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    letI : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    (QuadraticOrder.numberFieldOrder D hD_fund.emod_four_eq_zero_or_one).toSubalgebra ≃+*
      𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  letI : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  (orderRingEquivOfEq (numberFieldOrder_eq_maximal hD_neg hD_fund)).trans
    (maximalOrderRingEquiv (QuadraticAlgebra ℚ (D : ℚ) 0))

/-- For fundamental `D < 0`, `Pic(O_D) ≃* ClassGroup (𝓞 K)`. -/
noncomputable def picEquivClassGroup {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    letI : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    Pic (QuadraticOrder.numberFieldOrder D hD_fund.emod_four_eq_zero_or_one) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  letI : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  (picEquivOfEq (numberFieldOrder_eq_maximal hD_neg hD_fund)).trans
    (maximalOrderPicEquiv (QuadraticAlgebra ℚ (D : ℚ) 0))

/-- For fundamental `D < 0`, `#(toSubalgebra D hd)ˣ = #(𝓞 K)ˣ`. -/
theorem card_units_toSubalgebra_eq_OK {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    Nat.card (QuadraticOrder.toSubalgebra D hD_fund.emod_four_eq_zero_or_one)ˣ =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  have h1 : (QuadraticOrder.numberFieldOrder D hD_fund.emod_four_eq_zero_or_one).toSubalgebra =
      QuadraticOrder.toSubalgebra D hD_fund.emod_four_eq_zero_or_one :=
    numberFieldOrder_toSubalgebra D hD_fund.emod_four_eq_zero_or_one
  rw [← h1]
  exact Nat.card_congr (Units.mapEquiv (orderRingEquivOK hD_neg hD_fund).toMulEquiv).toEquiv

/-- Membership in `toSubalgebra D hd` equals integrality in `K` for fundamental `D < 0`. -/
theorem mem_toSubalgebra_iff_isIntegral {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    z ∈ QuadraticOrder.toSubalgebra D hD_fund.emod_four_eq_zero_or_one ↔ IsIntegral ℤ z := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  have h := (QuadraticOrder.toSubalgebra_eq_integralClosure_iff D hD_fund.emod_four_eq_zero_or_one).mpr
    hD_fund
  rw [h]; rfl

/-- For `φ : OptEmb (C.O i) D hd` (`D` fundamental), `φ a.1 ∈ C.O i` for every `a : 𝓞 K`. -/
theorem optEmb_apply_OK_mem {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (a : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    φ.1 (a : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ C.O i :=
  (φ.2 _).mpr ((mem_toSubalgebra_iff_isIntegral hD_neg hD_fund _).mpr a.2)

/-- `C.I i · φ(𝔞)` for an integral ideal `𝔞 : Ideal (𝓞 K)`. -/
def embIdealMulOK {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (i : Fin h) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  AddSubgroup.closure {z | ∃ y ∈ C.I i, ∃ a ∈ 𝔞, z = y * φ (algebraMap (𝓞 _) _ a)}

theorem embIdealMulOK_le {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    embIdealMulOK C i φ.1 𝔞 ≤ C.I i := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨y, hy, a, _, rfl⟩
  exact C.right_mul i y hy _ (optEmb_apply_OK_mem C hD_neg hD_fund φ a)

theorem embIdealMulOK_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) :
    embIdealMulOK C i φ.1 ⊤ = C.I i := by
  apply le_antisymm (embIdealMulOK_le C hD_neg hD_fund φ ⊤)
  intro y hy
  exact AddSubgroup.subset_closure ⟨y, hy, 1, Submodule.mem_top, by rw [map_one, map_one, mul_one]⟩

theorem embIdealMulOK_span_singleton {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    embIdealMulOK C i φ.1 (Ideal.span {β}) =
      rmul (C.I i) (φ.1 (algebraMap (𝓞 _) _ β)) := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine mem_rmul.mpr ⟨y * φ.1 (algebraMap (𝓞 _) _ c),
      C.right_mul i y hy _ (optEmb_apply_OK_mem C hD_neg hD_fund φ c), ?_⟩
    rw [map_mul, map_mul, mul_assoc, ← map_mul, mul_comm (algebraMap (𝓞 _) _ c), map_mul]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    exact AddSubgroup.subset_closure ⟨y, hy, β, Ideal.subset_span (Set.mem_singleton β), rfl⟩

theorem embIdealMulOK_mul_right {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ embIdealMulOK C i φ 𝔞)
    (γ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    x * φ (algebraMap (𝓞 _) _ γ) ∈ embIdealMulOK C i φ 𝔞 := by
  refine AddSubgroup.closure_induction
    (p := fun x _ ↦ x * φ (algebraMap (𝓞 _) _ γ) ∈ embIdealMulOK C i φ 𝔞) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, a, ha, rfl⟩
    rw [mul_assoc, ← map_mul, ← map_mul]
    exact AddSubgroup.subset_closure ⟨y, hy, a * γ, Ideal.mul_mem_right γ 𝔞 ha, rfl⟩
  · rw [zero_mul]; exact (embIdealMulOK C i φ 𝔞).zero_mem
  · intro u v _ _ hu hv; rw [add_mul]; exact (embIdealMulOK C i φ 𝔞).add_mem hu hv
  · intro u _ hu; rw [neg_mul]; exact (embIdealMulOK C i φ 𝔞).neg_mem hu

theorem embIdealMulOK_mul {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] {i j : Fin h}
    {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]}
    {𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (hL : embIdealMulOK C i φ 𝔞 = rmul (C.I j) g) :
    embIdealMulOK C i φ (𝔞 * 𝔟) = rmul (embIdealMulOK C j (conjAlgHom g hg φ) 𝔟) g := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, c, hc, rfl⟩
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro a ha b hb
      have hya : y * φ (algebraMap (𝓞 _) _ a) ∈ rmul (C.I j) g :=
        hL ▸ AddSubgroup.subset_closure ⟨y, hy, a, ha, rfl⟩
      obtain ⟨w, hw, hwg⟩ := mem_rmul.mp hya
      refine mem_rmul.mpr ⟨w * conjAlgHom g hg φ (algebraMap (𝓞 _) _ b),
        AddSubgroup.subset_closure ⟨w, hw, b, hb, rfl⟩, ?_⟩
      change w * (g * φ (algebraMap (𝓞 _) _ b) * qinv g) * g =
        y * φ (algebraMap (𝓞 _) _ (a * b))
      calc w * (g * φ (algebraMap (𝓞 _) _ b) * qinv g) * g
          = (w * g) * φ (algebraMap (𝓞 _) _ b) * (qinv g * g) := by simp only [mul_assoc]
        _ = (y * φ (algebraMap (𝓞 _) _ a)) * φ (algebraMap (𝓞 _) _ b) := by
              rw [hwg, qinv_mul hg, mul_one]
        _ = y * φ (algebraMap (𝓞 _) _ (a * b)) := by rw [mul_assoc, ← map_mul, ← map_mul]
    · intro c₁' c₂' h₁ h₂
      rw [map_add, map_add, mul_add]
      exact (rmul _ _).add_mem h₁ h₂
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * g ∈ embIdealMulOK C i φ (𝔞 * 𝔟)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, hu, b, hb, rfl⟩
      have hug : u * g ∈ embIdealMulOK C i φ 𝔞 := hL.symm ▸ mul_mem_rmul hu g
      have heq : u * conjAlgHom g hg φ (algebraMap (𝓞 _) _ b) * g =
          (u * g) * φ (algebraMap (𝓞 _) _ b) := by
        change u * (g * φ (algebraMap (𝓞 _) _ b) * qinv g) * g = u * g * φ (algebraMap (𝓞 _) _ b)
        calc u * (g * φ (algebraMap (𝓞 _) _ b) * qinv g) * g
            = u * g * φ (algebraMap (𝓞 _) _ b) * (qinv g * g) := by simp only [mul_assoc]
          _ = u * g * φ (algebraMap (𝓞 _) _ b) := by rw [qinv_mul hg, mul_one]
      rw [heq]
      refine AddSubgroup.closure_induction
        (p := fun t _ ↦ t * φ (algebraMap (𝓞 _) _ b) ∈ embIdealMulOK C i φ (𝔞 * 𝔟)) ?_ ?_ ?_ ?_ hug
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        rw [mul_assoc, ← map_mul, ← map_mul]
        exact AddSubgroup.subset_closure ⟨y, hy, a * b, Ideal.mul_mem_mul ha hb, rfl⟩
      · rw [zero_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).zero_mem
      · intro s₁ s₂ _ _ hs₁ hs₂; rw [add_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).add_mem hs₁ hs₂
      · intro s _ hs; rw [neg_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).neg_mem hs
    · rw [zero_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).zero_mem
    · intro s₁ s₂ _ _ hs₁ hs₂; rw [add_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).add_mem hs₁ hs₂
    · intro s _ hs; rw [neg_mul]; exact (embIdealMulOK C i φ (𝔞 * 𝔟)).neg_mem hs

/-- Transport a nonzero integral ideal `𝔞` of `𝓞 K` to an invertible fractional ideal of
`QuadraticOrder.numberFieldOrder D hd` with the exact same elements of `K`. -/
noncomputable def idealToFractionalUnit {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    (FractionalIdeal
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD_fund.emod_four_eq_zero_or_one).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ :=
  let hmax := numberFieldOrder_eq_maximal hD_neg hD_fund
  let uMax : (maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0)).invertibleProperFractionalIdeals :=
    (maximalOrderUnitsEquiv (QuadraticAlgebra ℚ (D : ℚ) 0)).symm
      (FractionalIdeal.mk0 (QuadraticAlgebra ℚ (D : ℚ) 0) 𝔞)
  hmax.symm ▸ uMax

theorem mem_idealToFractionalUnit {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    z ∈ (idealToFractionalUnit hD_neg hD_fund 𝔞).1 ↔
      ∃ a ∈ 𝔞.1, algebraMap (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) _ a = z := by
  have hmax := numberFieldOrder_eq_maximal hD_neg hD_fund
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hcast : ∀ (O₁ O₂ : NumberFieldOrder K) (heq : O₁ = O₂)
      (u : O₂.invertibleProperFractionalIdeals),
      z ∈ ((heq.symm ▸ u : O₁.invertibleProperFractionalIdeals).1 : FractionalIdeal O₁.toSubalgebra⁰ K) ↔
        z ∈ (u.1 : FractionalIdeal O₂.toSubalgebra⁰ K) := by
    rintro O₁ _ rfl u; rfl
  rw [idealToFractionalUnit, hcast _ _ hmax]
  rw [← mem_maximalOrderFractionalIdealEquiv, ← coe_maximalOrderUnitsEquiv,
    MulEquiv.apply_symm_apply]
  exact FractionalIdeal.mem_coeIdeal _

theorem picEquivClassGroup_idealToFractionalUnit {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    picEquivClassGroup hD_neg hD_fund
      (ClassGroup.mk (QuadraticAlgebra ℚ (D : ℚ) 0) (idealToFractionalUnit hD_neg hD_fund 𝔞)) =
      ClassGroup.mk0 𝔞 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hmax := numberFieldOrder_eq_maximal hD_neg hD_fund
  have hstep : ∀ (O₁ O₂ : NumberFieldOrder K) (heq : O₁ = O₂)
      (u : O₂.invertibleProperFractionalIdeals),
      (picEquivOfEq heq) (ClassGroup.mk K (heq.symm ▸ u)) =
        (ClassGroup.mk K u : Pic O₂) := by
    rintro O₁ _ rfl u; rfl
  simp only [picEquivClassGroup, MulEquiv.trans_apply, idealToFractionalUnit]
  rw [hstep _ _ hmax]
  change maximalOrderPicEquiv K ((maximalNumberFieldOrder K).mkPic _) = ClassGroup.mk0 𝔞
  rw [maximalOrderPicEquiv_mkPic, MulEquiv.apply_symm_apply]
  exact ClassGroup.mk_mk0 (K := K) 𝔞

theorem embIdealMul_idealToFractionalUnit {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] [Fact (¬ IsSquare (D : ℚ))]
    (i : Fin h) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    embIdealMul C hD_fund.emod_four_eq_zero_or_one i φ (idealToFractionalUnit hD_neg hD_fund 𝔞).1 =
      embIdealMulOK C i φ 𝔞.1 := by
  simp only [embIdealMul, embIdealMulOK]
  congr 1; ext z; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    obtain ⟨a₀, ha₀, rfl⟩ := (mem_idealToFractionalUnit hD_neg hD_fund 𝔞 a).mp ha
    exact ⟨y, hy, a₀, ha₀, rfl⟩
  · rintro ⟨y, hy, a₀, ha₀, rfl⟩
    exact ⟨y, hy, algebraMap (𝓞 _) _ a₀,
      (mem_idealToFractionalUnit hD_neg hD_fund 𝔞 _).mpr ⟨a₀, ha₀, rfl⟩, rfl⟩

/-- **The `ClassGroup (𝓞 K)`-action on `EmbClass C hd`** for a negative fundamental discriminant `D`. -/
noncomputable def clKAct {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) →
      EmbClass C hD_fund.emod_four_eq_zero_or_one →
      EmbClass C hD_fund.emod_four_eq_zero_or_one :=
  letI : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  fun A e ↦ picAct C hD_fund.emod_four_eq_zero_or_one hD_neg
    ((picEquivClassGroup hD_neg hD_fund).symm A) e

theorem clKAct_one {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    clKAct C hD_neg hD_fund 1 e = e := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  simp only [clKAct, map_one]
  exact (picMulAction C hD_fund.emod_four_eq_zero_or_one hD_neg).one_smul e

theorem clKAct_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    clKAct C hD_neg hD_fund (A * B) e = clKAct C hD_neg hD_fund A (clKAct C hD_neg hD_fund B e) := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  simp only [clKAct, map_mul]
  exact (picMulAction C hD_fund.emod_four_eq_zero_or_one hD_neg).mul_smul _ _ e

theorem clKAct_free {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one)
    (hfix : clKAct C hD_neg hD_fund A e = e) : A = 1 := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  have h1 := picAct_free C hD_fund.emod_four_eq_zero_or_one hD_neg
    ((picEquivClassGroup hD_neg hD_fund).symm A) e hfix
  exact (picEquivClassGroup hD_neg hD_fund).symm.injective (h1.trans (map_one _).symm)

theorem alAct_clKAct {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    alAct C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund A e) =
      clKAct C hD_neg hD_fund A (alAct C hD_fund.emod_four_eq_zero_or_one e) := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  exact alAct_picAct C hD_fund.emod_four_eq_zero_or_one hD_neg _ e

theorem exists_embIdealMulOK_eq_rmul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Fin h)
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    ∃ (j : Fin h) (g : ℍ[ℚ, c₁, 0, c₃]),
      qnrd g ≠ 0 ∧ embIdealMulOK C i φ.1 𝔞.1 = rmul (C.I j) g := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  obtain ⟨j, g, hg, heq⟩ := exists_embIdealMul_eq_rmul C hD_fund.emod_four_eq_zero_or_one i hD_neg φ
    (idealToFractionalUnit hD_neg hD_fund 𝔞)
  rw [embIdealMul_idealToFractionalUnit C hD_neg hD_fund] at heq
  exact ⟨j, g, hg, heq⟩

theorem isOptimalEmb_of_embIdealMulOK_eq_rmul {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] {i j : Fin h}
    {φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one}
    {𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))}
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (heq : embIdealMulOK C i φ.1 𝔞.1 = rmul (C.I j) g) :
    IsOptimalEmb (C.O j) D hD_fund.emod_four_eq_zero_or_one (conjAlgHom g hg φ.1) := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  exact isOptimalEmb_of_embIdealMul_eq_rmul C hD_fund.emod_four_eq_zero_or_one hg
    ((embIdealMul_idealToFractionalUnit C hD_neg hD_fund i φ.1 𝔞).trans heq)

theorem clKAct_mk0_eq_of_rmul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] {i j : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (heq : embIdealMulOK C i φ.1 𝔞.1 = rmul (C.I j) g) :
    clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) (mkEmbClass C hD_fund.emod_four_eq_zero_or_one i φ) =
      mkEmbClass C hD_fund.emod_four_eq_zero_or_one j
        ⟨conjAlgHom g hg φ.1, isOptimalEmb_of_embIdealMulOK_eq_rmul C hD_neg hD_fund hg heq⟩ := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  have hpre : (picEquivClassGroup hD_neg hD_fund).symm (ClassGroup.mk0 𝔞) =
      ClassGroup.mk (QuadraticAlgebra ℚ (D : ℚ) 0) (idealToFractionalUnit hD_neg hD_fund 𝔞) := by
    rw [← picEquivClassGroup_idealToFractionalUnit hD_neg hD_fund 𝔞, MulEquiv.symm_apply_apply]
  unfold clKAct
  rw [hpre, picAct_mk, idealAct_mk]
  exact idealActRep_eq_of_rmul C hD_fund.emod_four_eq_zero_or_one hD_neg
    (idealToFractionalUnit hD_neg hD_fund 𝔞) hg
    ((embIdealMul_idealToFractionalUnit C hD_neg hD_fund i φ.1 𝔞).trans heq)

/-- If `embIdealMulOK C i φ 𝔞 = C.I i` (`𝔞 ≠ ⊥`), then `𝔞 = ⊤`. -/
theorem ideal_eq_top_of_embIdealMulOK_eq_self {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥)
    (heq : embIdealMulOK C i φ.1 𝔞 = C.I i) : 𝔞 = ⊤ := by
  let 𝔞₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
    ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞⟩
  have h1ne : qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by simp [qnrd]
  have hfix : clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞₀)
      (mkEmbClass C hD_fund.emod_four_eq_zero_or_one i φ) =
      mkEmbClass C hD_fund.emod_four_eq_zero_or_one i φ := by
    rw [clKAct_mk0_eq_of_rmul C hD_neg hD_fund φ 𝔞₀ (g := 1) h1ne (by rw [rmul_one]; exact heq)]
    congr 1; apply Subtype.ext; exact conjAlgHom_one h1ne φ.1
  have h1 : ClassGroup.mk0 𝔞₀ = 1 := clKAct_free C hD_neg hD_fund _ _ hfix
  rw [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨β, hβ⟩ := h1
  have hspan : 𝔞 = Ideal.span {β} := by simpa only [Ideal.submodule_span_eq] using hβ
  have hβ_ne : β ≠ 0 := by
    rintro rfl; rw [Ideal.span_singleton_zero] at hspan; exact h𝔞 hspan
  have hrmul : rmul (C.I i) (φ.1 (algebraMap (𝓞 _) _ β)) = C.I i := by
    rw [← embIdealMulOK_span_singleton C hD_neg hD_fund φ β, ← hspan, heq]
  have hφβ_ne : φ.1 (algebraMap (𝓞 _) _ β) ≠ 0 := fun h0 ↦
    hβ_ne (Subtype.ext (RingHom.injective φ.1.toRingHom (h0.trans (map_zero φ.1).symm)))
  have hrel1 := C.relIndex_rmul i hφβ_ne (hrmul.le.trans (C.integral i))
  have hrel0 := C.relIndex_rmul i one_ne_zero ((rmul_one (C.I i)).le.trans (C.integral i))
  rw [hrmul] at hrel1
  rw [rmul_one, show qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 by simp [qnrd], one_mul] at hrel0
  have hqn1 : qnrd (φ.1 (algebraMap (𝓞 _) _ β)) = 1 := by
    have hpos := MassFormula.qnrd_pos C.hc₁ C.hc₃ hφβ_ne
    have hsq : (qnrd (φ.1 (algebraMap (𝓞 _) _ β)) * C.nI i) ^ 2 = (C.nI i : ℚ) ^ 2 :=
      hrel1.symm.trans hrel0
    have heq' : qnrd (φ.1 (algebraMap (𝓞 _) _ β)) * C.nI i = C.nI i :=
      (pow_left_inj₀ (mul_nonneg hpos.le (C.nI_pos i).le) (C.nI_pos i).le two_ne_zero).mp hsq
    exact mul_right_cancel₀ (C.nI_ne i) (by linarith)
  have hnorm_K : qnrd (φ.1 (algebraMap (𝓞 _) _ β)) = β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 := by
    set z : QuadraticAlgebra ℚ (D : ℚ) 0 := algebraMap (𝓞 _) _ β
    have htn := trd_nrd_apply_generator hD_neg φ.1
    set δ : ℍ[ℚ, c₁, 0, c₃] := φ.1 ⟨0, 1⟩
    have hδ_eq : δ = (2 : ℚ) • φ.1 (generator D) - ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hω : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
          (2 : ℚ) • generator D - ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by
        ext <;> simp [generator]
        ring
      calc δ = φ.1 ((2 : ℚ) • generator D - ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0)) := by rw [← hω]
        _ = (2 : ℚ) • φ.1 (generator D) - φ.1 (algebraMap ℚ _ (D : ℚ)) := by rw [map_sub, map_smul]; rfl
        _ = (2 : ℚ) • φ.1 (generator D) - ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by rw [φ.1.commutes]; rfl
    have hδ_re : δ.re = 0 := by
      rw [hδ_eq]; simp [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul]; linarith [htn.1]
    have hδ_qnrd : qnrd δ = -(D : ℚ) := by
      have h1 := nrd_two_mul_sub_trd (φ.1 (generator D))
      rw [htn.1, htn.2] at h1
      rw [← MassFormula.nrd_eq_qnrd, hδ_eq, h1]; ring
    have hz_decomp : φ.1 z = ((z.re : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + z.im • δ := by
      have hzd : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re + z.im • (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
        ext <;> simp
      conv_lhs => rw [hzd]
      rw [map_add, map_smul, φ.1.commutes]; rfl
    rw [hz_decomp]
    have hqn : qnrd (((z.re : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + z.im • δ) = z.re ^ 2 + z.im ^ 2 * qnrd δ := by
      simp only [qnrd, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
        QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        smul_eq_mul, hδ_re, mul_zero, add_zero, zero_add]
      ring
    rw [hqn, hδ_qnrd]
    change z.re ^ 2 + z.im ^ 2 * -(D : ℚ) = z.re ^ 2 - (D : ℚ) * z.im ^ 2
    ring
  have habs1 : Ideal.absNorm 𝔞 = 1 := by
    have hq : (Ideal.absNorm 𝔞 : ℚ) = 1 := by
      rw [hspan, absNorm_span_singleton_eq_norm_K hD_neg, ← hnorm_K, hqn1]
    exact_mod_cast hq
  exact Ideal.absNorm_eq_one_iff.mp habs1

/-- **Reduced norm of an ideal-action transition element**: if `embIdealMulOK C i φ 𝔞 = rmul (C.I j) g`
(`𝔞 ≠ ⊥`), then `g ∈ bimodN C j i` and `qnrd g = nrdScaleN C j i * Ideal.absNorm 𝔞`. -/
theorem qnrd_of_embIdealMulOK_eq_rmul {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥)
    {i j : Fin h} {φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one}
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (heq : embIdealMulOK C i φ.1 𝔞 = rmul (C.I j) g) :
    g ∈ bimodN C j i ∧ qnrd g = nrdScaleN C j i * (Ideal.absNorm 𝔞 : ℚ) := by
  have hg_bim : g ∈ bimodN C j i := by
    rw [mem_bimodN_iff]
    intro y hy
    have h1 : y * g ∈ rmul (C.I j) g := mul_mem_rmul hy g
    rw [← heq] at h1
    exact embIdealMulOK_le C hD_neg hD_fund φ 𝔞 h1
  refine ⟨hg_bim, ?_⟩
  have hrat : ∀ {i' j' : Fin h} {φ' : OptEmb (C.O i') D hD_fund.emod_four_eq_zero_or_one}
      {𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (_h𝔟 : 𝔟 ≠ ⊥)
      {g' : ℍ[ℚ, c₁, 0, c₃]} (_hg' : qnrd g' ≠ 0)
      (_heq' : embIdealMulOK C i' φ'.1 𝔟 = rmul (C.I j') g'),
      ∃ r : ℕ, 0 < r ∧ qnrd g' = nrdScaleN C j' i' * (r : ℚ) ∧ (r = 1 ↔ 𝔟 = ⊤) := by
    intro i' j' φ' 𝔟 h𝔟 g' hg' heq'
    have hg'b : g' ∈ bimodN C j' i' := by
      rw [mem_bimodN_iff]; intro y hy
      exact embIdealMulOK_le C hD_neg hD_fund φ' 𝔟 (heq'.symm ▸ mul_mem_rmul hy g')
    obtain ⟨r, hr⟩ := bimodN_nrd_nat C hg'b
    have hg'ne : g' ≠ 0 := fun h0 ↦ hg' (by rw [h0]; simp [qnrd])
    have hr_pos : 0 < r := by
      have hpos := MassFormula.qnrd_pos C.hc₁ C.hc₃ hg'ne
      have hns := nrdScaleN_pos C j' i'
      have : (0 : ℚ) < (r : ℚ) := by nlinarith
      exact_mod_cast this
    refine ⟨r, hr_pos, hr, ?_⟩
    have hidx : ((rmul (C.I j') g').relIndex (C.I i') : ℕ) = r ^ 2 := by
      have hle1 : rmul (C.I j') g' ≤ C.I i' := heq' ▸ embIdealMulOK_le C hD_neg hD_fund φ' 𝔟
      have hmul := AddSubgroup.relIndex_mul_relIndex (rmul (C.I j') g') (C.I i') (C.O 0).toAddSubgroup
        hle1 (C.integral i')
      have hr1 := C.relIndex_rmul j' hg'ne (hle1.trans (C.integral i'))
      have hr2 := C.relIndex_rmul i' one_ne_zero ((rmul_one (C.I i')).le.trans (C.integral i'))
      rw [rmul_one, show qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 by simp [qnrd], one_mul] at hr2
      have hq : (((rmul (C.I j') g').relIndex (C.I i') : ℕ) : ℚ) * (C.nI i' : ℚ) ^ 2 =
          (r : ℚ) ^ 2 * (C.nI i' : ℚ) ^ 2 := by
        calc (((rmul (C.I j') g').relIndex (C.I i') : ℕ) : ℚ) * (C.nI i' : ℚ) ^ 2
            = (((rmul (C.I j') g').relIndex (C.I i') : ℕ) : ℚ) *
                (((C.I i').relIndex (C.O 0).toAddSubgroup : ℕ) : ℚ) := by rw [hr2]
          _ = (((rmul (C.I j') g').relIndex (C.O 0).toAddSubgroup : ℕ) : ℚ) := by
                rw [← Nat.cast_mul, hmul]
          _ = (qnrd g' * (C.nI j' : ℚ)) ^ 2 := hr1
          _ = (r : ℚ) ^ 2 * (C.nI i' : ℚ) ^ 2 := by
                rw [hr, nrdScaleN]
                have hni := C.nI_ne i'; have hnj := C.nI_ne j'
                field_simp [hni, hnj]
      have hq2 := mul_right_cancel₀ (pow_ne_zero 2 (C.nI_ne i')) hq
      exact_mod_cast hq2
    constructor
    · intro hr1
      rw [hr1, one_pow] at hidx
      have hsub_eq : embIdealMulOK C i' φ'.1 𝔟 = C.I i' := by
        rw [heq']
        exact le_antisymm (heq' ▸ embIdealMulOK_le C hD_neg hD_fund φ' 𝔟)
          (AddSubgroup.relIndex_eq_one.mp hidx)
      exact ideal_eq_top_of_embIdealMulOK_eq_self C hD_neg hD_fund φ' h𝔟 hsub_eq
    · rintro rfl
      rw [embIdealMulOK_top C hD_neg hD_fund φ'] at heq'
      rw [← heq', AddSubgroup.relIndex_self] at hidx
      have : r * r = 1 := by simpa [sq] using hidx.symm
      exact (mul_eq_one.mp this).1
  suffices hind : ∀ n : ℕ, ∀ (𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔟 ≠ ⊥ → Ideal.absNorm 𝔟 = n →
      ∀ {i' j' : Fin h} {φ' : OptEmb (C.O i') D hD_fund.emod_four_eq_zero_or_one}
        {g' : ℍ[ℚ, c₁, 0, c₃]} (_hg' : qnrd g' ≠ 0),
        embIdealMulOK C i' φ'.1 𝔟 = rmul (C.I j') g' →
        qnrd g' = nrdScaleN C j' i' * (Ideal.absNorm 𝔟 : ℚ) by
    exact hind (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl hg heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔟 h𝔟 hbn i' j' φ' g' hg' heq'
    by_cases htop : 𝔟 = ⊤
    · subst htop
      obtain ⟨r, _, hr, h1⟩ := hrat h𝔟 hg' heq'
      rw [hr, h1.mpr rfl, Ideal.absNorm_top]
    · obtain ⟨𝔭, h𝔭_max, h𝔟_le⟩ := Ideal.exists_le_maximal 𝔟 htop
      have h𝔭_ne : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔟 (le_bot_iff.mp (h0 ▸ h𝔟_le))
      obtain ⟨𝔠, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr h𝔟_le
      have h𝔠_ne : 𝔠 ≠ ⊥ := fun h0 ↦ h𝔟 (by rw [h𝔟_eq, h0, Ideal.mul_bot])
      let 𝔭₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔭, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭_ne⟩
      let 𝔠₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔠, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔠_ne⟩
      obtain ⟨k, g₁, hg₁, heq₁⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund i' φ' 𝔭₀
      let ψ : OptEmb (C.O k) D hD_fund.emod_four_eq_zero_or_one :=
        ⟨conjAlgHom g₁ hg₁ φ'.1, isOptimalEmb_of_embIdealMulOK_eq_rmul C hD_neg hD_fund hg₁ heq₁⟩
      obtain ⟨j'', g₂, hg₂, heq₂⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund k ψ 𝔠₀
      have heq₁' : embIdealMulOK C i' φ'.1 𝔭 = rmul (C.I k) g₁ := heq₁
      have heq₂' : embIdealMulOK C k ψ.1 𝔠 = rmul (C.I j'') g₂ := heq₂
      have hprod_eq : rmul (C.I j') g' = rmul (C.I j'') (g₂ * g₁) := by
        rw [← heq', h𝔟_eq, embIdealMulOK_mul C hg₁ heq₁', heq₂', rmul_rmul]
      have hg'ne : g' ≠ 0 := fun h0 ↦ hg' (by rw [h0]; simp [qnrd])
      have hg21_ne : g₂ * g₁ ≠ 0 := fun h0 ↦ mul_ne_zero hg₂ hg₁ (by rw [← qnrd_mul, h0]; simp [qnrd])
      have hjj : j' = j'' := C.eq_of_rmul_eq hg'ne hg21_ne hprod_eq
      subst hjj
      have hqn_eq : qnrd g' = qnrd g₂ * qnrd g₁ := by
        have hrel1 := C.relIndex_rmul j' hg'ne (heq' ▸ (embIdealMulOK_le C hD_neg hD_fund φ' 𝔟).trans (C.integral i'))
        have hrel2 := C.relIndex_rmul j' hg21_ne (hprod_eq ▸ heq' ▸ (embIdealMulOK_le C hD_neg hD_fund φ' 𝔟).trans (C.integral i'))
        rw [hprod_eq] at hrel1
        have hsq : (qnrd g' * C.nI j') ^ 2 = (qnrd (g₂ * g₁) * C.nI j') ^ 2 := hrel1.symm.trans hrel2
        have hp1 := MassFormula.qnrd_pos C.hc₁ C.hc₃ hg'ne
        have hp2 := MassFormula.qnrd_pos C.hc₁ C.hc₃ hg21_ne
        have hlin : qnrd g' * C.nI j' = qnrd (g₂ * g₁) * C.nI j' :=
          (pow_left_inj₀ (mul_nonneg hp1.le (C.nI_pos j').le)
            (mul_nonneg hp2.le (C.nI_pos j').le) two_ne_zero).mp hsq
        rw [← qnrd_mul]
        exact mul_right_cancel₀ (C.nI_ne j') hlin
      -- Base case: `qnrd g₁ = nrdScaleN C k i' * Ideal.absNorm 𝔭` for the maximal ideal `𝔭`.
      have h𝔭_norm : qnrd g₁ = nrdScaleN C k i' * (Ideal.absNorm 𝔭 : ℚ) := by
        obtain ⟨r₁, hr₁_pos, hr₁_eq, hr₁_top⟩ := hrat h𝔭_ne hg₁ heq₁'
        have hr₁_gt1 : 1 < r₁ := by
          have : r₁ ≠ 1 := fun h1 ↦ h𝔭_max.ne_top (hr₁_top.mp h1)
          omega
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          have : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hmem_p : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ q₀ : ℕ, q₀.Prime ∧ q₀ ∣ m ∧ ((q₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨q₀, hq₀, hq₀m⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨t, rfl⟩ := hq₀m
                rw [Nat.cast_mul] at hmem
                rcases h𝔭_max.isPrime.mem_or_mem hmem with h1 | h2
                · exact ⟨q₀, hq₀, dvd_mul_right q₀ t, h1⟩
                · have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  obtain ⟨q₁, hq₁, hq₁t, hq₁m⟩ := ihm t (lt_mul_of_one_lt_left ht_pos hq₀.one_lt) ht_pos h2
                  exact ⟨q₁, hq₁, dvd_mul_of_dvd_right hq₁t q₀, hq₁m⟩
          obtain ⟨q₀, hq₀, _, hq₀_mem⟩ := hmem_p (Ideal.absNorm 𝔭) hpos_p hN_mem
          have hnorm_q₀ : Ideal.absNorm (Ideal.span {((q₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q₀ ^ 2 := by
            have hq_norm : (Ideal.absNorm (Ideal.span {((q₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
                (q₀ : ℚ) ^ 2 := by
              rw [absNorm_span_singleton_eq_norm_K hD_neg]
              change (((q₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
                (D : ℚ) * (((q₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (q₀ : ℚ) ^ 2
              rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
            exact_mod_cast hq_norm
          have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq₀_mem))
          rw [hnorm_q₀] at hdvd
          have hqq₀ : q = q₀ :=
            (Nat.prime_dvd_prime_iff_eq hq_prime hq₀).mp
              (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hdvd))
          simpa [hqq₀] using hq₀_mem
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hnorm_q : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          have hq_norm : (Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
              (q : ℚ) ^ 2 := by
            rw [absNorm_span_singleton_eq_norm_K hD_neg]
            change (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
              (D : ℚ) * (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (q : ℚ) ^ 2
            rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; push_cast; ring
          exact_mod_cast hq_norm
        have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦ by
          rw [h0, Ideal.mul_bot] at hq_eq
          have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
            rw [hq_eq, Ideal.absNorm_bot]
          rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
        have hmul_abs : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
          rw [← map_mul, ← hq_eq, hnorm_q]
        have hcast_q : φ'.1 (algebraMap (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) _ ((q : ℤ) : 𝓞 _)) =
            ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
          rw [map_intCast, map_intCast]
          ext <;> simp
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          have hnorm_p_eq : Ideal.absNorm 𝔭 = q ^ 2 := by rw [← hq_eq, hnorm_q]
          have hrmul_q : rmul (C.I k) g₁ = rmul (C.I i') ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            rw [← heq₁', ← hq_eq, embIdealMulOK_span_singleton C hD_neg hD_fund φ', hcast_q]
          have hqne : ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hq_prime.ne_zero] at this
          have hg1ne : g₁ ≠ 0 := fun h0 ↦ hg₁ (by rw [h0]; simp [qnrd])
          have hki : k = i' := C.eq_of_rmul_eq hg1ne hqne hrmul_q
          subst hki
          have hrel1 := C.relIndex_rmul k hg1ne (heq₁' ▸ (embIdealMulOK_le C hD_neg hD_fund φ' 𝔭).trans (C.integral k))
          have hrel2 := C.relIndex_rmul k hqne (hrmul_q ▸ heq₁' ▸ (embIdealMulOK_le C hD_neg hD_fund φ' 𝔭).trans (C.integral k))
          rw [hrmul_q] at hrel1
          have hqnq : qnrd ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (q : ℚ) ^ 2 := by simp [qnrd]
          rw [hqnq] at hrel2
          have hsq : (qnrd g₁ * C.nI k) ^ 2 = ((q : ℚ) ^ 2 * C.nI k) ^ 2 := hrel1.symm.trans hrel2
          have hp1 := MassFormula.qnrd_pos C.hc₁ C.hc₃ hg1ne
          have hlin : qnrd g₁ * C.nI k = (q : ℚ) ^ 2 * C.nI k :=
            (pow_left_inj₀ (mul_nonneg hp1.le (C.nI_pos k).le) (by positivity) two_ne_zero).mp hsq
          have hg1_eq : qnrd g₁ = (q : ℚ) ^ 2 := mul_right_cancel₀ (C.nI_ne k) hlin
          rw [hg1_eq, hnorm_p_eq, nrdScaleN_self, one_mul]; push_cast; rfl
        · let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
            ⟨𝔮, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔮_ne⟩
          obtain ⟨l, g_q, hg_q, heq_q⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund k ψ 𝔮₀
          have heq_q' : embIdealMulOK C k ψ.1 𝔮 = rmul (C.I l) g_q := heq_q
          obtain ⟨r₂, hr₂_pos, hr₂_eq, hr₂_top⟩ := hrat h𝔮_ne hg_q heq_q'
          have hr₂_gt1 : 1 < r₂ := by
            have : r₂ ≠ 1 := fun h1 ↦ h𝔮_top (hr₂_top.mp h1)
            omega
          have hrmul_q : rmul (C.I l) (g_q * g₁) = rmul (C.I i') ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            rw [← rmul_rmul, ← heq_q', ← embIdealMulOK_mul C hg₁ heq₁', ← hq_eq,
              embIdealMulOK_span_singleton C hD_neg hD_fund φ', hcast_q]
          have hqne : ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hq_prime.ne_zero] at this
          have hgq1_ne : g_q * g₁ ≠ 0 := fun h0 ↦ mul_ne_zero hg_q hg₁ (by rw [← qnrd_mul, h0]; simp [qnrd])
          have hli : l = i' := C.eq_of_rmul_eq hgq1_ne hqne hrmul_q
          subst hli
          have hrel1 := C.relIndex_rmul l hgq1_ne (by
            rw [hrmul_q]; intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
            exact C.integral l (C.right_mul l y hy _ (by
              have : ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((q : ℕ) : ℍ[ℚ, c₁, 0, c₃]) := by push_cast; rfl
              rw [this]; exact natCast_mem (C.O l) q)))
          have hrel2 := C.relIndex_rmul l hqne (by
            intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
            exact C.integral l (C.right_mul l y hy _ (by
              have : ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((q : ℕ) : ℍ[ℚ, c₁, 0, c₃]) := by push_cast; rfl
              rw [this]; exact natCast_mem (C.O l) q)))
          rw [hrmul_q] at hrel1
          have hqnq : qnrd ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (q : ℚ) ^ 2 := by simp [qnrd]
          rw [hqnq] at hrel2
          have hsq : (qnrd (g_q * g₁) * C.nI l) ^ 2 = ((q : ℚ) ^ 2 * C.nI l) ^ 2 := hrel1.symm.trans hrel2
          have hp1 := MassFormula.qnrd_pos C.hc₁ C.hc₃ hgq1_ne
          have hlin : qnrd (g_q * g₁) * C.nI l = (q : ℚ) ^ 2 * C.nI l :=
            (pow_left_inj₀ (mul_nonneg hp1.le (C.nI_pos l).le) (by positivity) two_ne_zero).mp hsq
          have hprod_q2 : r₂ * r₁ = q ^ 2 := by
            have h1 : qnrd (g_q * g₁) = (q : ℚ) ^ 2 := mul_right_cancel₀ (C.nI_ne l) hlin
            rw [qnrd_mul, hr₂_eq, hr₁_eq] at h1
            have h2 : (r₂ : ℚ) * (r₁ : ℚ) = (q : ℚ) ^ 2 := by
              have hns := nrdScaleN_mul_symm C l k
              calc (r₂ : ℚ) * (r₁ : ℚ) = (nrdScaleN C l k * nrdScaleN C k l) * ((r₂ : ℚ) * (r₁ : ℚ)) := by
                    rw [hns, one_mul]
                _ = (nrdScaleN C l k * (r₂ : ℚ)) * (nrdScaleN C k l * (r₁ : ℚ)) := by ring
                _ = (q : ℚ) ^ 2 := h1
            exact_mod_cast h2
          have hr₁_eq_q : r₁ = q := by
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨r₂, by rw [mul_comm, hprod_q2]⟩ with ⟨e, he, hre⟩
            interval_cases e
            · simp at hre; omega
            · simpa using hre
            · rw [hre] at hprod_q2
              have : r₂ = 1 := by nlinarith [pow_pos hq_prime.pos 2]
              omega
          have hnp_eq_q : Ideal.absNorm 𝔭 = q := by
            have hnq_gt1 : 1 < Ideal.absNorm 𝔮 := by
              have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
              have : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
              omega
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮, hmul_abs.symm⟩ with ⟨e, he, hpe⟩
            interval_cases e
            · rw [pow_zero] at hpe; omega
            · simpa using hpe
            · rw [hpe] at hmul_abs
              have : Ideal.absNorm 𝔮 = 1 := by nlinarith [pow_pos hq_prime.pos 2]
              omega
          rw [hr₁_eq, hr₁_eq_q, hnp_eq_q]
      have h𝔠_lt : Ideal.absNorm 𝔠 < n := by
        have hpos_c : 0 < Ideal.absNorm 𝔠 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔠_ne)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          have hpos_p : 0 < Ideal.absNorm 𝔭 :=
            Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne)
          have : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          omega
        rw [← hbn, h𝔟_eq, map_mul]
        exact lt_mul_of_one_lt_left hpos_c hgt1_p
      have h𝔠_norm := ih (Ideal.absNorm 𝔠) h𝔠_lt 𝔠 h𝔠_ne rfl hg₂ heq₂'
      rw [hqn_eq, h𝔠_norm, h𝔭_norm, h𝔟_eq, map_mul, Nat.cast_mul, ← nrdScaleN_mul C j' k i']
      ring

end ClassGroupBridge

end TauTrack.Corners.Embeddings
