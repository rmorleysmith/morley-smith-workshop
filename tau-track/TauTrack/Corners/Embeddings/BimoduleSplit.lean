module

public import TauTrack.Corners.Embeddings.BimoduleNorm
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.Ring.Idempotent.Pair
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.Perm.OrbitCount.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RingTheory.Ideal.Norm.AbsNorm
import all TauCeti.Topology.PathComponent
import all TauTrack.Corners.Embeddings.BimoduleNorm
import all TauTrack.Corners.Embeddings.EichlerTransitivity
import all TauTrack.Corners.Embeddings.MatrixLift
import all TauTrack.Corners.Embeddings.PicAction
import all TauTrack.Corners.Embeddings.RamifiedPrime
import all TauTrack.Corners.Embeddings.Saturation
import all TauTrack.GrossZagier.GrossHeightTunnellClK
import all TauTrack.GrossZagier.QuadFieldConj
import all TauTrack.MassFormula.ClassList
import all TauTrack.MassFormula.Completeness
import all TauTrack.MassFormula.ResidueAlgebra
import all TauTrack.S54.Gauss32
import all TauTrack.S73.OptimalEmbeddingsPic
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.PlusSpaceLevelFour
import all TauTrack.TernarySplit.Algebra
import Aesop.Search.Queue

/-!
# Bimodule splitting, intertwiner counts, and genus congruences for `CW`

For any `C : MassFormula.ClassList p c₁ c₃ h` (`p` odd prime) and any negative fundamental
discriminant `D < 0` with `jacobiSym D p = -1` (so `p` is inert in `K = ℚ(√D)`), this module
establishes the uniform quaternion-arithmetic decomposition needed for Gross's Proposition 6.4:

1. **Canonical representatives and complex conjugation (`conjOptEmb`, `conjEmbClass`)**:
   * `embRep C hd e := e.2.out` and `exists_embIdealMulOK_rep_eq_rmul`, absorbing `(C.O j)ˣ` into
     the transition element `g` so `conjAlgHom g _ (embRep e).1 = (embRep e').1` holds on the nose.
   * `conjEmbClass` commutes with `alAct` and inverts `clKAct`:
     `conjEmbClass (clKAct A e) = clKAct A⁻¹ (conjEmbClass e)`.
2. **Inert arithmetic at `p` and the positive `Cl(K)`-orbit `EmbClassPos`**:
   * `exists_coprime_p_rep_of_inert`: every class in `Cl(K)` has a representative with norm
     not divisible by `p` (since `(p)` is prime and principal when `jacobiSym D p = -1`).
   * `mul_qinv_alElem_mem_bimodN_of_p_dvd`: if `b ∈ bimodN C i₁ i₂` has normalized norm divisible
     by `p`, then `b * qinv (alElem C i₂) ∈ bimodN C i₁ (alPerm C i₂)`.
   * `commutator_mem_ramIdeal`: `C.O i / ramIdeal C i` is commutative (`φ(O_K)` surjects onto it).
   * `conjEmbClass_ne_clKAct_of_inert`, hence `alAct ∘ conjEmbClass` preserves `EmbClassPos`,
     defining `CW ∈ Cl(K)` with `alAct (conjEmbClass (clKAct A baseEmb)) = clKAct (CW * A⁻¹) baseEmb`,
     and `2 * #{e ∈ EmbClassPos | e.1 = i} = orbitCount C hd i`.
   * `antiIntertwine_mul_qinv_alElem_mem_bimodN`: every anti-intertwiner `b ∈ bimodN C e₁.1 e₂.1`
     (`e₁, e₂ ∈ EmbClassPos`) factors as `c₂ * alElem C e₂.1` with `c₂ ∈ bimodN C e₁.1 (alPerm C e₂.1)`.
3. **Intertwiner counts and normalized bimodule splitting**:
   * `card_intertwining_eq` and `card_antiIntertwining_eq`: for `e₁ = A • baseEmb`, `e₂ = B • baseEmb`,
     and `0 < k`, intertwiners of norm `k` have cardinality `w(K) * #{I : N(I) = k, [I] = A * B⁻¹}`
     and anti-intertwiners of norm `k` have cardinality `w(K) * #{I : N(I) = k, [I] = A * B * CW⁻¹}`.
   * `bimodN_ncard_eq_boundary_add_interior`: the exact splitting `c₁ = ω₁ b - b ω̄₂`,
     `c₂' = ω₁ b - b ω₂` (`c₁ + c₂' = δ₁ b`) decomposes `{b ∈ bimodN | qnrd b = nrdScaleN * m}`
     into `n₂ = 0`, `n₁ = 0`, and the interior gluing sets `GluingSetN` over `n₁ + p n₂ = m |D|`.
4. **Coordinate-free genus congruences for `CW`**:
   * `traceless_anticomm_det_identity`: for traceless anticommuting `2×2` matrices `W, Z`,
     `b² (-det Z) = (b x - a y)² + det W · y²`.
   * Applied via `MatrixLift.matRepOfMatrixUnits` at `q` (odd) and `4, 8` (even `q = 2`) to
     `z = adjN (alElem i₀) * g ∈ C.O i₀` (`trdZ z = 0`, `nrdZ z = p N(I_W)`, `z δ₀ = -δ₀ z`),
     yielding `cw_odd_prime_isSquare` and `cw_even_prime_congr` with zero coordinate calculations.

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987), §§4–6.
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

variable {c₁ c₃ : ℚ}

/-! ## Section 1: Canonical representatives and complex conjugation `conjOptEmb` / `conjEmbClass` -/

section RepsAndConj

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Canonical chosen representative of an embedding class `e : EmbClass C hd`. -/
noncomputable def embRep {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (e : EmbClass C hd) :
    OptEmb (C.O e.1) d hd :=
  e.2.out

@[simp]
theorem mkEmbClass_embRep {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (e : EmbClass C hd) :
    mkEmbClass C hd e.1 (embRep C hd e) = e := by
  rcases e with ⟨i, q⟩
  exact Sigma.ext rfl (heq_of_eq (Quotient.out_eq q))

/-- Helper: `φ ⟨0, 1⟩ ∈ C.O i` for any `φ : OptEmb (C.O i) d hd`, with `re = 0` and `qnrd = -d`. -/
theorem delta_mem_and_props {d : ℤ} (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    {i : Fin h} (φ : OptEmb (C.O i) d hd) :
    let δ := φ.1 ⟨0, 1⟩
    δ ∈ C.O i ∧ δ.re = 0 ∧ qnrd δ = -(d : ℚ) ∧ star δ = -δ ∧
      δ * δ = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∧ qnrd δ ≠ 0 := by
  set δ := φ.1 ⟨0, 1⟩
  have hω : (⟨0, 1⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) =
      (2 : ℤ) • generator d + (-d : ℤ) • (1 : QuadraticAlgebra ℚ (d : ℚ) 0) := by
    ext <;> simp [generator]
    ring
  have hmem_sub : (⟨0, 1⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ toSubalgebra d hd :=
    (mem_toSubalgebra_iff d hd _).mpr ⟨-d, 2, by rw [hω, add_comm]⟩
  have hmem : δ ∈ C.O i := (φ.2 _).mpr hmem_sub
  have htn := trd_nrd_apply_generator hd_neg φ.1
  have hδ_eq : δ = (2 : ℚ) • φ.1 (generator d) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    have hωq : (⟨0, 1⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) =
        (2 : ℚ) • generator d - algebraMap ℚ _ (d : ℚ) := by
      ext <;> simp [generator]; ring
    calc δ = φ.1 ((2 : ℚ) • generator d - algebraMap ℚ _ (d : ℚ)) := by rw [← hωq]
      _ = (2 : ℚ) • φ.1 (generator d) - φ.1 (algebraMap ℚ _ (d : ℚ)) := by rw [map_sub, map_smul]
      _ = (2 : ℚ) • φ.1 (generator d) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by rw [φ.1.commutes]; rfl
  have hre : δ.re = 0 := by
    rw [hδ_eq]; simp [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul]; linarith [htn.1]
  have hqn : qnrd δ = -(d : ℚ) := by
    have h1 := nrd_two_mul_sub_trd (φ.1 (generator d))
    rw [htn.1, htn.2] at h1
    rw [← MassFormula.nrd_eq_qnrd, hδ_eq, h1]; ring
  have hst : star δ = -δ := by
    ext
    · simp [hre]
    · simp
    · simp
    · simp
  have hsq : δ * δ = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := phi_delta_sq φ.1
  have hqn_ne : qnrd δ ≠ 0 := by
    rw [hqn]
    have : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd_neg
    linarith
  exact ⟨hmem, hre, hqn, hst, hsq, hqn_ne⟩

/-- Helper: `qnrd (φ a.1) = Ideal.absNorm (Ideal.span {a})` for `a : 𝓞 K`. -/
theorem qnrd_optEmb_OK {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] {i : Fin h}
    (φ : OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)
    (a : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    qnrd (φ.1 (algebraMap (𝓞 _) _ a)) = (Ideal.absNorm (Ideal.span {a}) : ℚ) := by
  rw [absNorm_span_singleton_eq_norm_K hD_neg]
  set z : QuadraticAlgebra ℚ (D : ℚ) 0 := algebraMap (𝓞 _) _ a
  obtain ⟨_, hδ_re, hδ_qn, _, _, _⟩ :=
    delta_mem_and_props C hD_neg hD_fund.emod_four_eq_zero_or_one φ
  set δ := φ.1 ⟨0, 1⟩
  have hz_decomp : φ.1 z = ((z.re : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + z.im • δ := by
    have hzd : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
        z.im • (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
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
  rw [hqn, hδ_qn]
  change z.re ^ 2 + z.im ^ 2 * -(D : ℚ) = z.re ^ 2 - (D : ℚ) * z.im ^ 2
  ring

/-- **Exact-representative transition element**: for any `e : EmbClass C hd` and any nonzero
ideal `𝔞` of `𝓞 K`, letting `e' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e`, there exists
`g ∈ bimodN C e'.1 e.1` with `qnrd g = nrdScaleN C e'.1 e.1 * Ideal.absNorm 𝔞.1`,
`embIdealMulOK C e.1 (embRep C _ e).1 𝔞.1 = rmul (C.I e'.1) g`, and
`∀ z, (embRep C _ e').1 z * g = g * (embRep C _ e).1 z`. -/
theorem exists_embIdealMulOK_rep_eq_rmul {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one)
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    let hd := hD_fund.emod_four_eq_zero_or_one
    let e' := clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e
    ∃ g : ℍ[ℚ, c₁, 0, c₃],
      g ∈ bimodN C e'.1 e.1 ∧
      qnrd g = nrdScaleN C e'.1 e.1 * (Ideal.absNorm 𝔞.1 : ℚ) ∧
      qnrd g ≠ 0 ∧
      embIdealMulOK C e.1 (embRep C hd e).1 𝔞.1 = rmul (C.I e'.1) g ∧
      ∀ z : QuadraticAlgebra ℚ (D : ℚ) 0,
        (embRep C hd e').1 z * g = g * (embRep C hd e).1 z := by
  intro hd e'
  obtain ⟨k, g₀, hg₀, hL₀⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund e.1 (embRep C hd e) 𝔞
  have hact : mkEmbClass C hd k
      ⟨conjAlgHom g₀ hg₀ (embRep C hd e).1,
        isOptimalEmb_of_embIdealMulOK_eq_rmul C hD_neg hD_fund hg₀ hL₀⟩ =
      mkEmbClass C hd e'.1 (embRep C hd e') := by
    rw [← clKAct_mk0_eq_of_rmul C hD_neg hD_fund (embRep C hd e) 𝔞 hg₀ hL₀,
      mkEmbClass_embRep, mkEmbClass_embRep]
  have hk : k = e'.1 := congrArg Sigma.fst hact
  subst hk
  obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp hact
  set uH : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O e'.1) : ℍ[ℚ, c₁, 0, c₃])
  have hu_qnrd : qnrd uH ≠ 0 := by rw [C.nrd_unit e'.1 u]; exact one_ne_zero
  set g : ℍ[ℚ, c₁, 0, c₃] := uH * g₀
  have hg_qnrd : qnrd g ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hu_qnrd hg₀
  have hL : embIdealMulOK C e.1 (embRep C hd e).1 𝔞.1 = rmul (C.I e'.1) g := by
    rw [hL₀]
    calc rmul (C.I e'.1) g₀ = rmul (rmul (C.I e'.1) uH) g₀ := by rw [rmul_unit (C.right_order e'.1) u]
      _ = rmul (C.I e'.1) g := rmul_rmul _ _ _
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  obtain ⟨hg_bim, hg_norm⟩ := qnrd_of_embIdealMulOK_eq_rmul C hD_neg hD_fund h𝔞_ne hg_qnrd hL
  refine ⟨g, hg_bim, hg_norm, hg_qnrd, hL, fun z ↦ ?_⟩
  have hz := congrFun (congrArg (fun ψ : OptEmb (C.O e'.1) D hd ↦ (ψ.1 : _ → _)) hu) z
  change uH * (g₀ * (embRep C hd e).1 z * qinv g₀) * qinv uH = (embRep C hd e').1 z at hz
  have hz' : g * (embRep C hd e).1 z * qinv g = (embRep C hd e').1 z := by
    have hmul := congrFun (congrArg DFunLike.coe (conjAlgHom_mul hu_qnrd hg₀ (embRep C hd e).1)) z
    exact hmul.trans hz
  calc (embRep C hd e').1 z * g
      = (g * (embRep C hd e).1 z * qinv g) * g := by rw [hz']
    _ = g * (embRep C hd e).1 z * (qinv g * g) := by simp only [mul_assoc]
    _ = g * (embRep C hd e).1 z := by rw [qinv_mul hg_qnrd, mul_one]

/-- `conjK d` preserves `toSubalgebra d hd`. -/
theorem conjK_mem_toSubalgebra_iff {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)
    (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    conjK d z ∈ toSubalgebra d hd ↔ z ∈ toSubalgebra d hd := by
  have hgen : conjK d (generator d) = (d : ℤ) • (1 : QuadraticAlgebra ℚ (d : ℚ) 0) +
      (-1 : ℤ) • generator d := by
    ext <;> simp [conjK, generator]
    ring
  have hdir : ∀ w, w ∈ toSubalgebra d hd → conjK d w ∈ toSubalgebra d hd := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := (mem_toSubalgebra_iff d hd w).mp hw
    rw [mem_toSubalgebra_iff]
    refine ⟨m + n * d, -n, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, map_one, hgen, smul_add, smul_smul, smul_smul]
    simp only [mul_neg_one, add_smul, mul_comm n d, add_assoc]
  exact ⟨fun h ↦ by simpa [conjK_invol] using hdir _ h, hdir z⟩

/-- Complex conjugation on optimal embeddings: `φ ↦ φ ∘ conjK d`. -/
def conjOptEmb {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (i : Fin h)
    (φ : OptEmb (C.O i) d hd) : OptEmb (C.O i) d hd :=
  ⟨φ.1.comp (conjK d), fun z ↦ by
    simp only [AlgHom.comp_apply, φ.2 (conjK d z), conjK_mem_toSubalgebra_iff hd z]⟩

@[simp]
theorem conjOptEmb_apply {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (i : Fin h)
    (φ : OptEmb (C.O i) d hd) (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    (conjOptEmb C hd i φ).1 z = φ.1 (conjK d z) := rfl

theorem conjOptEmb_involutive {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (i : Fin h) :
    Function.Involutive (conjOptEmb C hd i) := fun φ ↦
  Subtype.ext <| AlgHom.ext fun z ↦ by simp [conjK_invol]

/-- Complex conjugation descends to `EmbClass C hd`. -/
def conjEmbClass {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) : EmbClass C hd → EmbClass C hd :=
  fun ⟨i, q⟩ ↦
    Quotient.liftOn q
      (fun φ ↦ mkEmbClass C hd i (conjOptEmb C hd i φ))
      (fun φ₁ φ₂ hrel ↦ by
        let _ : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) := unitMulAction C hd i
        obtain ⟨u, hu⟩ := hrel
        change conjEmb C hd i u φ₂ = φ₁ at hu
        rw [mkEmbClass_eq_iff]
        refine ⟨u⁻¹, Subtype.ext <| AlgHom.ext fun z ↦ ?_⟩
        have hz := congrFun (congrArg (fun ψ : OptEmb (C.O i) d hd ↦ (ψ.1 : _ → _)) hu.symm) (conjK d z)
        change φ₁.1 (conjK d z) = ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ₂.1 (conjK d z) *
          qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) at hz
        change (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ₁.1 (conjK d z) *
          qinv (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = φ₂.1 (conjK d z)
        rw [hz, qinv_unit (classList_intOrder C i) u, qinv_unit (classList_intOrder C i) u⁻¹, inv_inv]
        have h1 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
        calc (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
              (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ₂.1 (conjK d z) *
                (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
              ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])
            = ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
                φ₂.1 (conjK d z) *
              ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) := by
              simp only [mul_assoc]
          _ = φ₂.1 (conjK d z) := by rw [h1, one_mul, mul_one])

@[simp]
theorem conjEmbClass_mk {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (i : Fin h)
    (φ : OptEmb (C.O i) d hd) :
    conjEmbClass C hd (mkEmbClass C hd i φ) = mkEmbClass C hd i (conjOptEmb C hd i φ) := rfl

theorem conjEmbClass_involutive {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Function.Involutive (conjEmbClass C hd) := by
  intro e
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [conjEmbClass_mk, conjEmbClass_mk, conjOptEmb_involutive]

@[simp]
theorem conjEmbClass_fst {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (e : EmbClass C hd) :
    (conjEmbClass C hd e).1 = e.1 := by
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rfl

theorem alAct_conjEmbClass {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (e : EmbClass C hd) :
    alAct C hd (conjEmbClass C hd e) = conjEmbClass C hd (alAct C hd e) := by
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [conjEmbClass_mk, alAct_mk, alAct_mk, conjEmbClass_mk]
  rfl

/-- **`conjEmbClass` inverts the `Cl(K)`-action**:
`conjEmbClass (clKAct A e) = clKAct A⁻¹ (conjEmbClass e)`. -/
theorem conjEmbClass_clKAct {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    conjEmbClass C hD_fund.emod_four_eq_zero_or_one (clKAct C hD_neg hD_fund A e) =
      clKAct C hD_neg hD_fund A⁻¹ (conjEmbClass C hD_fund.emod_four_eq_zero_or_one e) := by
  let hd := hD_fund.emod_four_eq_zero_or_one
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  obtain ⟨k, g, hg, hL⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund i φ 𝔞
  let 𝔞bar : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
    ⟨conjIdeal 𝔞.1, mem_nonZeroDivisors_iff_ne_zero.mpr
      (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2))⟩
  have hL_bar : embIdealMulOK C i (conjOptEmb C hd i φ).1 𝔞bar.1 = rmul (C.I k) g := by
    rw [← hL]
    simp only [embIdealMulOK, 𝔞bar]
    congr 1; ext z; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      refine ⟨y, hy, conjOK a, (mem_conjIdeal_iff 𝔞.1 a).mp ha, ?_⟩
      rfl
    · rintro ⟨y, hy, a, ha, rfl⟩
      refine ⟨y, hy, conjOK a, (mem_conjIdeal_iff 𝔞.1 (conjOK a)).mpr (by rwa [conjOK_invol]), ?_⟩
      show y * φ.1 (algebraMap (𝓞 _) _ a) = y * φ.1 (conjK D (conjK D (algebraMap (𝓞 _) _ a)))
      rw [conjK_invol]
  rw [clKAct_mk0_eq_of_rmul C hD_neg hD_fund φ 𝔞 hg hL, conjEmbClass_mk, conjEmbClass_mk,
    ← classGroup_mk0_conjIdeal hD_neg 𝔞]
  change _ = clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞bar) (mkEmbClass C hd i (conjOptEmb C hd i φ))
  rw [clKAct_mk0_eq_of_rmul C hD_neg hD_fund (conjOptEmb C hd i φ) 𝔞bar hg hL_bar]
  rfl

end RepsAndConj

/-! ## Section 2: Inert arithmetic at `p`, commutativity mod `ramIdeal`, and `EmbClassPos` -/

section InertArithmetic

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Helper: for an inert prime `p` (`jacobiSym D p = -1`), if `p ∣ 4 * N(m + n ω_D)` then `p ∣ m`
and `p ∣ n`. -/
private theorem p_dvd_coords_of_inert {D : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hjac : jacobiSym D p = -1) (m n : ℤ)
    (hdvd : (p : ℤ) ∣ (2 * m + n * D) ^ 2 - D * n ^ 2) :
    (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (((2 * m + n * D : ℤ) : ZMod p) ^ 2) = (D : ZMod p) * ((n : ZMod p) ^ 2) := by
    have h0 : (((2 * m + n * D) ^ 2 - D * n ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow] at h0
    exact sub_eq_zero.mp h0
  have hn_dvd : (p : ℤ) ∣ n := by
    by_contra hndvd
    have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦
      hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
    have hd_sq : IsSquare (D : ZMod p) := by
      refine ⟨((2 * m + n * D : ℤ) : ZMod p) * (n : ZMod p)⁻¹, ?_⟩
      have h1 : (((2 * m + n * D : ℤ) : ZMod p) * (n : ZMod p)⁻¹) ^ 2 =
          (((2 * m + n * D : ℤ) : ZMod p) ^ 2) * ((n : ZMod p) ^ 2)⁻¹ := by
        rw [mul_pow, inv_pow]
      rw [← sq, h1, hmod, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn0), mul_one]
    have hleg : legendreSym p D = -1 := by rwa [← jacobiSym.legendreSym.to_jacobiSym] at hjac
    exact ((legendreSym.eq_neg_one_iff p).mp hleg) hd_sq
  have hm_dvd : (p : ℤ) ∣ m := by
    have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn_dvd
    rw [hn0, zero_pow two_ne_zero, mul_zero] at hmod
    have h2m0 : ((2 * m + n * D : ℤ) : ZMod p) = 0 := sq_eq_zero_iff.mp hmod
    push_cast at h2m0
    rw [hn0, zero_mul, add_zero] at h2m0
    have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
      have h2d : p ∣ 2 := Int.natCast_dvd_natCast.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
      have := Nat.le_of_dvd (by norm_num) h2d
      have := hp.two_le; omega
    have hm0 : (m : ZMod p) = 0 := (mul_eq_zero.mp h2m0).resolve_left h2_ne
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm0
  exact ⟨hm_dvd, hn_dvd⟩

/-- When `p` is inert in `K = ℚ(√D)` (`jacobiSym D p = -1`), every class in `Cl(K)` is represented
by an integral ideal `𝔞` with `¬ p ∣ Ideal.absNorm 𝔞.1`. -/
theorem exists_coprime_p_rep_of_inert {D : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hjac : jacobiSym D p = -1)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 𝔞 = A ∧ ¬ p ∣ Ideal.absNorm 𝔞.1 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hnorm_p : Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 K)}) = p ^ 2 := by
    have hq : (Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 K)}) : ℚ) = (p : ℚ) ^ 2 := by
      rw [absNorm_span_singleton_eq_norm_K hD_neg]
      change (((p : ℕ) : K)).re ^ 2 - (D : ℚ) * (((p : ℕ) : K)).im ^ 2 = (p : ℚ) ^ 2
      rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
    exact_mod_cast hq
  -- No ideal `𝔮` has `absNorm 𝔮 = p` when `jacobiSym D p = -1`.
  have hno_norm_p : ∀ 𝔮 : Ideal (𝓞 K), Ideal.absNorm 𝔮 ≠ p := by
    intro 𝔮 hq
    have hq_ne : 𝔮 ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hq, h0, Ideal.absNorm_bot])
    have hp_mem : ((p : ℕ) : 𝓞 K) ∈ 𝔮 := by rw [← hq]; exact Ideal.absNorm_mem 𝔮
    have hle : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ 𝔮 :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
    have hlt : Ideal.span {((p : ℕ) : 𝓞 K)} ≠ 𝔮 := by
      intro heq
      have hsq : p ^ 2 = p := by rw [← hnorm_p, heq, hq]
      have := hp.one_lt
      nlinarith
    obtain ⟨α, hα_q, hα_np⟩ : ∃ α ∈ 𝔮, α ∉ Ideal.span {((p : ℕ) : 𝓞 K)} := by
      by_contra hall; push Not at hall
      exact hlt (le_antisymm hle hall)
    have hp_dvd_N : p ∣ Ideal.absNorm (Ideal.span {α}) := by
      rw [← hq]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_q))
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund (α : K)).mp α.2
    have h4N : (4 : ℤ) * (Ideal.absNorm (Ideal.span {α}) : ℤ) = (2 * m + n * D) ^ 2 - D * n ^ 2 := by
      have hq' : (4 : ℚ) * (Ideal.absNorm (Ideal.span {α}) : ℚ) =
          ((2 * m + n * D : ℤ) : ℚ) ^ 2 - (D : ℚ) * (n : ℚ) ^ 2 := by
        rw [absNorm_span_singleton_eq_norm_K hD_neg]
        have hre : (α : K).re = (m : ℚ) + (n : ℚ) * (D : ℚ) / 2 := by
          rw [hmn]; simp [omegaD, QuadraticAlgebra.re_intCast]; ring
        have him : (α : K).im = (n : ℚ) / 2 := by
          rw [hmn]; simp [omegaD, QuadraticAlgebra.im_intCast]; ring
        change (4 : ℚ) * ((α : K).re ^ 2 - (D : ℚ) * (α : K).im ^ 2) = _
        rw [hre, him]; push_cast; ring
      exact_mod_cast hq'
    have hpdvd_quad : (p : ℤ) ∣ (2 * m + n * D) ^ 2 - D * n ^ 2 := by
      rw [← h4N]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_N) 4
    obtain ⟨⟨m', hm'⟩, ⟨n', hn'⟩⟩ := p_dvd_coords_of_inert hp hp2 hjac m n hpdvd_quad
    have hα_div : ∃ β : 𝓞 K, α = ((p : ℕ) : 𝓞 K) * β := by
      have hβ_int : IsIntegral ℤ ((m' : K) + (n' : K) * omegaD D) :=
        (mem_O_K_iff_exists_int hD_neg hD_fund _).mpr ⟨m', n', rfl⟩
      refine ⟨⟨_, hβ_int⟩, Subtype.ext ?_⟩
      change (α : K) = ((p : ℕ) : K) * ((m' : K) + (n' : K) * omegaD D)
      rw [hmn, hm', hn']
      push_cast; ring
    obtain ⟨β, hβ⟩ := hα_div
    exact hα_np (Ideal.mem_span_singleton.mpr ⟨β, hβ⟩)
  -- Strong induction on `Ideal.absNorm 𝔞.1`: if `p ∣ absNorm 𝔞`, factor out `(p)`.
  suffices hind : ∀ n : ℕ, ∀ 𝔞 : nonZeroDivisors (Ideal (𝓞 K)),
      Ideal.absNorm 𝔞.1 = n → ClassGroup.mk0 𝔞 = A →
      ∃ 𝔟 : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 𝔟 = A ∧ ¬ p ∣ Ideal.absNorm 𝔟.1 by
    obtain ⟨𝔞₀, h𝔞₀⟩ := ClassGroup.mk0_surjective A
    exact hind (Ideal.absNorm 𝔞₀.1) 𝔞₀ rfl h𝔞₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 hna hcl
    by_cases hpdvd : p ∣ Ideal.absNorm 𝔞.1
    · have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
      have hprod : (UniqueFactorizationMonoid.normalizedFactors 𝔞.1).prod = 𝔞.1 := by
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors h𝔞_ne
        have hu1 : u = 1 := Subsingleton.elim u 1
        simpa [hu1] using hu
      have hnp : Ideal.absNorm 𝔞.1 =
          ((UniqueFactorizationMonoid.normalizedFactors 𝔞.1).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod, map_multiset_prod]
      rw [hnp] at hpdvd
      have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
          ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
        intro M hM
        induction M using Multiset.induction with
        | empty => simp at hM; exact absurd hM hp.ne_one
        | @cons a M ihM =>
          rw [Multiset.map_cons, Multiset.prod_cons] at hM
          rcases hp.dvd_mul.mp hM with ha | hM'
          · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
          · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
      obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpdvd
      have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
      have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
      have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
      have hp_mem_𝔮 : ((p : ℕ) : 𝓞 K) ∈ 𝔮 := by
        have hpos_q : 0 < Ideal.absNorm 𝔮 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
        have hN_mem : ((Ideal.absNorm 𝔮 : ℕ) : 𝓞 K) ∈ 𝔮 := Ideal.absNorm_mem 𝔮
        have hmem_p : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 K) ∈ 𝔮 →
            ∃ q₀ : ℕ, q₀.Prime ∧ q₀ ∣ m ∧ ((q₀ : ℕ) : 𝓞 K) ∈ 𝔮 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hm hmem
            by_cases hm1 : m = 1
            · subst hm1; exfalso; rw [Nat.cast_one] at hmem
              exact h𝔮_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hmem isUnit_one)
            · obtain ⟨q₀, hq₀, hq₀m⟩ := Nat.exists_prime_and_dvd hm1
              obtain ⟨t, rfl⟩ := hq₀m
              rw [Nat.cast_mul] at hmem
              rcases h𝔮_prime.mem_or_mem hmem with h1 | h2
              · exact ⟨q₀, hq₀, dvd_mul_right q₀ t, h1⟩
              · have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                obtain ⟨q₁, hq₁, hq₁t, hq₁m⟩ := ihm t (lt_mul_of_one_lt_left ht_pos hq₀.one_lt) ht_pos h2
                exact ⟨q₁, hq₁, dvd_mul_of_dvd_right hq₁t q₀, hq₁m⟩
        obtain ⟨q₀, hq₀, _, hq₀_mem⟩ := hmem_p (Ideal.absNorm 𝔮) hpos_q hN_mem
        have hnorm_q₀ : Ideal.absNorm (Ideal.span {((q₀ : ℕ) : 𝓞 K)}) = q₀ ^ 2 := by
          have hq : (Ideal.absNorm (Ideal.span {((q₀ : ℕ) : 𝓞 K)}) : ℚ) = (q₀ : ℚ) ^ 2 := by
            rw [absNorm_span_singleton_eq_norm_K hD_neg]
            change (((q₀ : ℕ) : K)).re ^ 2 - (D : ℚ) * (((q₀ : ℕ) : K)).im ^ 2 = (q₀ : ℚ) ^ 2
            rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
          exact_mod_cast hq
        have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq₀_mem))
        rw [hnorm_q₀] at hdvd
        have hqq₀ : p = q₀ :=
          (Nat.prime_dvd_prime_iff_eq hp hq₀).mp
            (hp.dvd_of_dvd_pow (dvd_trans hpq hdvd))
        simpa [hqq₀] using hq₀_mem
      have h𝔮_eq_p : 𝔮 = Ideal.span {((p : ℕ) : 𝓞 K)} := by
        have hle : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ 𝔮 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
        obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr hle
        have hmul_n : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔠 = p ^ 2 := by
          rw [← map_mul, ← h𝔠, hnorm_p]
        rcases (Nat.dvd_prime_pow hp).mp ⟨Ideal.absNorm 𝔠, hmul_n.symm⟩ with ⟨e, he, hqe⟩
        interval_cases e
        · rw [pow_zero] at hqe; exact absurd (Ideal.absNorm_eq_one_iff.mp hqe) h𝔮_max.ne_top
        · rw [pow_one] at hqe; exact absurd hqe (hno_norm_p 𝔮)
        · rw [hqe] at hmul_n
          have hnc : Ideal.absNorm 𝔠 = 1 :=
            mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by simpa using hmul_n)
          rw [h𝔠, Ideal.absNorm_eq_one_iff.mp hnc, Ideal.mul_top]
      obtain ⟨𝔞', h𝔞'⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
      rw [h𝔮_eq_p] at h𝔞'
      have h𝔞'_ne : 𝔞' ≠ ⊥ := fun h0 ↦ h𝔞_ne (by rw [h𝔞', h0, Ideal.mul_bot])
      let 𝔞'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔞', mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞'_ne⟩
      have hnorm_lt : Ideal.absNorm 𝔞' < n := by
        rw [← hna, h𝔞', map_mul, hnorm_p]
        have hpos' : 0 < Ideal.absNorm 𝔞' :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞'_ne)
        have hp2 : 1 < p ^ 2 := by have := hp.one_lt; nlinarith
        exact lt_mul_of_one_lt_left hpos' hp2
      have hcl' : ClassGroup.mk0 𝔞'₀ = A := by
        rw [← hcl]
        let pI : nonZeroDivisors (Ideal (𝓞 K)) :=
          ⟨Ideal.span {((p : ℕ) : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 ↦ by
            have h1 : Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 K)}) = 0 := by rw [h0, map_zero]
            exact pow_ne_zero 2 hp.ne_zero (hnorm_p.symm.trans h1))⟩
        have hmul_sub : 𝔞 = pI * 𝔞'₀ := Subtype.ext h𝔞'
        have hpI_one : ClassGroup.mk0 pI = 1 := by
          rw [ClassGroup.mk0_eq_one_iff]
          exact ⟨((p : ℕ) : 𝓞 K), rfl⟩
        rw [hmul_sub, map_mul, hpI_one, one_mul]
      exact ih (Ideal.absNorm 𝔞') hnorm_lt 𝔞'₀ rfl hcl'
    · exact ⟨𝔞, hcl, hpdvd⟩

/-- Reduced norm of any element of `C.I i` is a natural multiple of `C.nI i`. -/
theorem qnrd_I_nat (i : Fin h) {y : ℍ[ℚ, c₁, 0, c₃]} (hy : y ∈ C.I i) :
    ∃ k : ℕ, qnrd y = (C.nI i : ℚ) * (k : ℚ) := by
  have hy' : y ∈ bimodN C 0 i := by
    rw [mem_bimodN_iff]; intro o ho
    have ho0 : o ∈ C.O 0 := by
      change o ∈ (C.O 0).toAddSubgroup
      rw [← C.latt_glue_diag 0, C.latt_glue_zero 0]
      exact ho
    exact C.left_mul i o ho0 y hy
  obtain ⟨k, hk⟩ := bimodN_nrd_nat C hy'
  refine ⟨k, ?_⟩
  have h0 : nrdScaleN C 0 i = (C.nI i : ℚ) := by
    simp [nrdScaleN, C.nI_zero]
  rwa [h0] at hk

/-- **Divisibility by `alElem` from `p ∣ k`**: if `b ∈ bimodN C i₁ i₂` has normalized norm
`nrdScaleN C i₁ i₂ * k` with `p ∣ k`, then `b * qinv (alElem C i₂) ∈ bimodN C i₁ (alPerm C i₂)`
with normalized norm `nrdScaleN C i₁ (alPerm C i₂) * (k / p)`. -/
theorem mul_qinv_alElem_mem_bimodN_of_p_dvd {i₁ i₂ : Fin h} {b : ℍ[ℚ, c₁, 0, c₃]}
    (hb : b ∈ bimodN C i₁ i₂) {k : ℕ} (hk : qnrd b = nrdScaleN C i₁ i₂ * (k : ℚ))
    (hpk : p ∣ k) :
    b * qinv (alElem C i₂) ∈ bimodN C i₁ (alPerm C i₂) ∧
      qnrd (b * qinv (alElem C i₂)) = nrdScaleN C i₁ (alPerm C i₂) * ((k / p : ℕ) : ℚ) := by
  have hα_ne := qnrd_alElem_ne_zero C i₂
  have hmem : b * qinv (alElem C i₂) ∈ bimodN C i₁ (alPerm C i₂) := by
    rw [mem_bimodN_iff]
    intro y₁ hy₁
    have hy1b_dual : y₁ * b ∈ dualP C i₂ := by
      have h1 := one_mem_mulStarSubgroup C i₂
      have hstep : ∀ z ∈ mulStarSubgroup C i₂, z * (y₁ * b) ∈ dualP C i₂ := by
        intro z hz
        refine AddSubgroup.closure_induction
          (p := fun z _ ↦ z * (y₁ * b) ∈ dualP C i₂) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨u, hu, v, hv, rfl⟩
          have hreassoc : C.s i₂ • (u * star v) * (y₁ * b) =
              u * (C.s i₂ • (star v * (y₁ * b))) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
          rw [hreassoc]
          have hx_O : C.s i₂ • (star v * (y₁ * b)) ∈ C.O i₂ :=
            C.star_mul i₂ v hv (y₁ * b) ((mem_bimodN_iff C i₁ i₂ b).mp hb y₁ hy₁)
          have hx_ram : C.s i₂ • (star v * (y₁ * b)) ∈ ramIdeal C i₂ := by
            rw [show C.s i₂ • (star v * (y₁ * b)) =
              ((⟨C.s i₂ • (star v * (y₁ * b)), hx_O⟩ : C.O i₂) : ℍ[ℚ, c₁, 0, c₃]) from rfl,
              mem_ramIdeal_iff_p_dvd_nrdZ C i₂]
            obtain ⟨m₁, hm₁⟩ := qnrd_I_nat C i₁ hy₁
            obtain ⟨mv, hmv⟩ := qnrd_I_nat C i₂ hv
            obtain ⟨r, rfl⟩ := hpk
            have hqn_x : qnrd (C.s i₂ • (star v * (y₁ * b))) =
                (((p : ℤ) * ((mv * m₁ * r : ℕ) : ℤ) : ℤ) : ℚ) := by
              rw [qnrd_smul, qnrd_mul, qnrd_star, qnrd_mul, hmv, hm₁, hk]
              have hs : C.s i₂ = (C.nI i₂ : ℚ)⁻¹ := by
                have := C.s_mul i₂; have hn := C.nI_ne i₂; field_simp at this ⊢; linarith
              simp only [nrdScaleN, hs]
              have hni1 := C.nI_ne i₁; have hni2 := C.nI_ne i₂
              push_cast
              field_simp [hni1, hni2]
            have hnr : ((nrdZ (⟨C.s i₂ • (star v * (y₁ * b)), hx_O⟩ : C.O i₂) : ℤ) : ℚ) =
                (((p : ℤ) * ((mv * m₁ * r : ℕ) : ℤ) : ℤ) : ℚ) := by
              rw [(classList_intOrder C i₂).nrdZ_cast]; exact hqn_x
            have hnrZ : nrdZ (⟨C.s i₂ • (star v * (y₁ * b)), hx_O⟩ : C.O i₂) =
                (p : ℤ) * ((mv * m₁ * r : ℕ) : ℤ) := by exact_mod_cast hnr
            rw [hnrZ]
            exact dvd_mul_right (p : ℤ) _
          exact mul_mem_dualP_of_mem_ramIdeal C i₂ hu hx_ram
        · rw [zero_mul]; exact (dualP C i₂).zero_mem
        · intro u v _ _ hu hv; rw [add_mul]; exact (dualP C i₂).add_mem hu hv
        · intro u _ hu; rw [neg_mul]; exact (dualP C i₂).neg_mem hu
      simpa only [one_mul] using hstep 1 h1
    rw [dualP_eq_rmul_alElem C i₂] at hy1b_dual
    obtain ⟨w, hw, hweq⟩ := mem_rmul.mp hy1b_dual
    have heq : y₁ * (b * qinv (alElem C i₂)) = w := by
      rw [← mul_assoc, ← hweq, mul_assoc, mul_qinv hα_ne, mul_one]
    rwa [heq]
  refine ⟨hmem, ?_⟩
  rw [qnrd_mul, qnrd_qinv, hk, qnrd_alElem_eq C i₂]
  have hns : nrdScaleN C i₁ i₂ * (nrdScaleN C (alPerm C i₂) i₂)⁻¹ = nrdScaleN C i₁ (alPerm C i₂) := by
    rw [nrdScaleN_inv, nrdScaleN_mul]
  have hkp : (k : ℚ) = (p : ℚ) * ((k / p : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpk).symm
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
  rw [hkp, mul_inv]
  calc nrdScaleN C i₁ i₂ * ((p : ℚ) * ((k / p : ℕ) : ℚ)) * ((p : ℚ)⁻¹ * (nrdScaleN C (alPerm C i₂) i₂)⁻¹)
      = (nrdScaleN C i₁ i₂ * (nrdScaleN C (alPerm C i₂) i₂)⁻¹) * ((p : ℚ) * (p : ℚ)⁻¹) * ((k / p : ℕ) : ℚ) := by ring
    _ = nrdScaleN C i₁ (alPerm C i₂) * ((k / p : ℕ) : ℚ) := by rw [hns, mul_inv_cancel₀ hp0, mul_one]

/-- **Commutativity modulo `ramIdeal C i`**: when `jacobiSym D p = -1` and `φ : OptEmb (C.O i) D hd`,
`φ(O_D)` surjects onto `C.O i / ramIdeal C i`, so every commutator `x * y - y * x` lies in
`ramIdeal C i`. -/
theorem commutator_mem_ramIdeal {D : ℤ} (hD_neg : D < 0) (hd : D % 4 = 0 ∨ D % 4 = 1)
    (hjac : jacobiSym D p = -1) {i : Fin h} (φ : OptEmb (C.O i) D hd)
    {x y : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ C.O i) (hy : y ∈ C.O i) :
    x * y - y * x ∈ ramIdeal C i := by
  have : Fact p.Prime := ⟨hp_prime C⟩
  have hO := classList_intOrder C i
  let R : AddSubgroup (C.O i) := (ramIdeal C i).addSubgroupOf (C.O i).toAddSubgroup
  let Q := (C.O i) ⧸ R
  have hcardQ : Nat.card Q = p ^ 2 := by
    have h1 : Nat.card Q = (ramIdeal C i).relIndex (C.O i).toAddSubgroup := rfl
    rw [h1, relIndex_ramIdeal C i]
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero 2 (hp_ne_zero C))
  let toQ : ZMod p × ZMod p → Q := fun ab ↦
    QuotientAddGroup.mk ⟨φ.1 ((ab.1.val : ℤ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) +
      (ab.2.val : ℤ) • generator D),
      (φ.2 _).mpr ((mem_toSubalgebra_iff D hd _).mpr ⟨ab.1.val, ab.2.val, rfl⟩)⟩
  have htoQ_inj : Function.Injective toQ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hsub : φ.1 (((a₁.val : ℤ) - (a₂.val : ℤ)) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) +
        ((b₁.val : ℤ) - (b₂.val : ℤ)) • generator D) ∈ ramIdeal C i := by
      have h0 : QuotientAddGroup.mk (s := R)
          (⟨φ.1 ((a₁.val : ℤ) • 1 + (b₁.val : ℤ) • generator D),
            (φ.2 _).mpr ((mem_toSubalgebra_iff D hd _).mpr ⟨a₁.val, b₁.val, rfl⟩)⟩ -
           ⟨φ.1 ((a₂.val : ℤ) • 1 + (b₂.val : ℤ) • generator D),
            (φ.2 _).mpr ((mem_toSubalgebra_iff D hd _).mpr ⟨a₂.val, b₂.val, rfl⟩)⟩) = 0 := by
        dsimp only [toQ] at heq
        rw [QuotientAddGroup.mk_sub, heq, sub_self]
      have hmemR := (QuotientAddGroup.eq_zero_iff _).mp h0
      have hval : φ.1 (((a₁.val : ℤ) - (a₂.val : ℤ)) • 1 + ((b₁.val : ℤ) - (b₂.val : ℤ)) • generator D) =
          φ.1 ((a₁.val : ℤ) • 1 + (b₁.val : ℤ) • generator D) -
            φ.1 ((a₂.val : ℤ) • 1 + (b₂.val : ℤ) • generator D) := by
        rw [← map_sub]; congr 1; simp only [sub_smul]; abel
      rw [hval]; exact hmemR
    set m : ℤ := (a₁.val : ℤ) - (a₂.val : ℤ)
    set n : ℤ := (b₁.val : ℤ) - (b₂.val : ℤ)
    have hmn_O : φ.1 (m • 1 + n • generator D) ∈ C.O i := ramIdeal_le C i hsub
    have hpdvd := (mem_ramIdeal_iff_p_dvd_nrdZ C i ⟨φ.1 (m • 1 + n • generator D), hmn_O⟩).mp hsub
    have htn := trd_nrd_apply_generator hD_neg φ.1
    have h4nrd : 4 * nrdZ (⟨φ.1 (m • 1 + n • generator D), hmn_O⟩ : C.O i) =
        (2 * m + n * D) ^ 2 - D * n ^ 2 := by
      have hq : (4 : ℚ) * ((nrdZ (⟨φ.1 (m • 1 + n • generator D), hmn_O⟩ : C.O i) : ℤ) : ℚ) =
          ((2 * m + n * D : ℤ) : ℚ) ^ 2 - (D : ℚ) * (n : ℚ) ^ 2 := by
        rw [hO.nrdZ_cast]
        change (4 : ℚ) * qnrd (φ.1 (m • 1 + n • generator D)) = _
        have hφ_eq : φ.1 (m • 1 + n • generator D) =
            ((m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + (n : ℚ) • φ.1 (generator D) := by
          rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℚ,
            ← Int.cast_smul_eq_zsmul ℚ, ← QuaternionAlgebra.coe_mul_eq_smul, mul_one]
        rw [hφ_eq]
        have hnrd_lin : qnrd (((m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + (n : ℚ) • φ.1 (generator D)) =
            (m : ℚ) ^ 2 + (m : ℚ) * (n : ℚ) * (2 * (φ.1 (generator D)).re) +
              (n : ℚ) ^ 2 * qnrd (φ.1 (generator D)) := by simp [qnrd]; ring
        rw [hnrd_lin, ← nrd_eq_qnrd, htn.1, htn.2]; push_cast; ring
      exact_mod_cast hq
    obtain ⟨hm_dvd, hn_dvd⟩ := p_dvd_coords_of_inert (hp_prime C) (hp_ne_two C) hjac m n (h4nrd ▸ hpdvd.mul_left 4)
    have ha : a₁ = a₂ := by
      have h0 : ((a₁.val : ℤ) - (a₂.val : ℤ) : ZMod p) = 0 := by
        simpa [m] using (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm_dvd
      have h1 : (a₁.val : ZMod p) = (a₂.val : ZMod p) := sub_eq_zero.mp (by simpa using h0)
      simpa [ZMod.natCast_zmod_val] using h1
    have hb : b₁ = b₂ := by
      have h0 : ((b₁.val : ℤ) - (b₂.val : ℤ) : ZMod p) = 0 := by
        simpa [n] using (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn_dvd
      have h1 : (b₁.val : ZMod p) = (b₂.val : ZMod p) := sub_eq_zero.mp (by simpa using h0)
      simpa [ZMod.natCast_zmod_val] using h1
    exact Prod.ext ha hb
  have htoQ_surj : Function.Surjective toQ := by
    have : Fintype Q := Fintype.ofFinite Q
    have hcard_eq : Fintype.card (ZMod p × ZMod p) = Fintype.card Q := by
      rw [Fintype.card_prod, ZMod.card, ← sq, ← Nat.card_eq_fintype_card, hcardQ]
    exact (Fintype.bijective_iff_injective_and_card toQ).mpr ⟨htoQ_inj, hcard_eq⟩ |>.2
  have hdecomp : ∀ u ∈ C.O i, ∃ a ∈ toSubalgebra D hd, u - φ.1 a ∈ ramIdeal C i := by
    intro u hu
    obtain ⟨⟨a, b⟩, hab⟩ := htoQ_surj (QuotientAddGroup.mk ⟨u, hu⟩)
    set α : QuadraticAlgebra ℚ (D : ℚ) 0 := (a.val : ℤ) • 1 + (b.val : ℤ) • generator D
    have hα : α ∈ toSubalgebra D hd := (mem_toSubalgebra_iff D hd _).mpr ⟨a.val, b.val, rfl⟩
    have h0 : QuotientAddGroup.mk (s := R) (⟨u, hu⟩ - ⟨φ.1 α, (φ.2 _).mpr hα⟩) = 0 := by
      dsimp only [toQ] at hab
      rw [QuotientAddGroup.mk_sub, ← hab, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at h0
    exact ⟨α, hα, h0⟩
  obtain ⟨ax, hax, hrx⟩ := hdecomp x hx
  obtain ⟨ay, hay, hry⟩ := hdecomp y hy
  set rx := x - φ.1 ax
  set ry := y - φ.1 ay
  have hcomm_eq : x * y - y * x =
      (φ.1 ax * ry - ry * φ.1 ax) + (rx * φ.1 ay - φ.1 ay * rx) + (rx * ry - ry * rx) := by
    have hx' : x = φ.1 ax + rx := by simp [rx]
    have hy' : y = φ.1 ay + ry := by simp [ry]
    have hcomm_φ : φ.1 ax * φ.1 ay = φ.1 ay * φ.1 ax := by
      rw [← map_mul, mul_comm, map_mul]
    rw [hx', hy']
    calc (φ.1 ax + rx) * (φ.1 ay + ry) - (φ.1 ay + ry) * (φ.1 ax + rx)
        = (φ.1 ax * φ.1 ay - φ.1 ay * φ.1 ax) +
          (φ.1 ax * ry - ry * φ.1 ax) + (rx * φ.1 ay - φ.1 ay * rx) + (rx * ry - ry * rx) := by
          noncomm_ring
      _ = _ := by rw [hcomm_φ, sub_self, zero_add]
  rw [hcomm_eq]
  have hφax : φ.1 ax ∈ C.O i := (φ.2 _).mpr hax
  have hφay : φ.1 ay ∈ C.O i := (φ.2 _).mpr hay
  have hrxO : rx ∈ C.O i := ramIdeal_le C i hrx
  exact (ramIdeal C i).add_mem
    ((ramIdeal C i).add_mem
      ((ramIdeal C i).sub_mem (ramIdeal_mul_left C i hφax hry) (ramIdeal_mul_right C i hry hφax))
      ((ramIdeal C i).sub_mem (ramIdeal_mul_right C i hrx hφay) (ramIdeal_mul_left C i hφay hrx)))
    ((ramIdeal C i).sub_mem (ramIdeal_mul_left C i hrxO hry) (ramIdeal_mul_right C i hry hrxO))

/-- If `x ∈ C.O i` anticommutes with `φ ⟨0, 1⟩` (`jacobiSym D p = -1`), then `p ∣ nrdZ x`. -/
theorem p_dvd_nrdZ_of_anticomm_inert {D : ℤ} (hD_neg : D < 0) (hd : D % 4 = 0 ∨ D % 4 = 1)
    (hjac : jacobiSym D p = -1) {i : Fin h} (φ : OptEmb (C.O i) D hd)
    (x : C.O i) (hanti : (x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ = -φ.1 ⟨0, 1⟩ * (x : ℍ[ℚ, c₁, 0, c₃])) :
    (p : ℤ) ∣ nrdZ x := by
  have hO := classList_intOrder C i
  obtain ⟨hδ_mem, _, hδ_qn, _, _, _⟩ := delta_mem_and_props C hD_neg hd φ
  set δO : C.O i := ⟨φ.1 ⟨0, 1⟩, hδ_mem⟩
  have hcomm_ram : (x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ - φ.1 ⟨0, 1⟩ * (x : ℍ[ℚ, c₁, 0, c₃]) ∈
      ramIdeal C i :=
    commutator_mem_ramIdeal C hD_neg hd hjac φ x.2 hδ_mem
  have h2xδ : ((2 : C.O i) * x * δO : ℍ[ℚ, c₁, 0, c₃]) ∈ ramIdeal C i := by
    have heq : ((2 : C.O i) * x * δO : ℍ[ℚ, c₁, 0, c₃]) =
        (x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ - φ.1 ⟨0, 1⟩ * (x : ℍ[ℚ, c₁, 0, c₃]) := by
      have h1 : (x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ - φ.1 ⟨0, 1⟩ * (x : ℍ[ℚ, c₁, 0, c₃]) =
          (2 : ℍ[ℚ, c₁, 0, c₃]) * ((x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩) := by
        have hanti' : φ.1 ⟨0, 1⟩ * (x : ℍ[ℚ, c₁, 0, c₃]) = -((x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩) := by
          have := congrArg Neg.neg hanti; simpa [neg_mul] using this.symm
        rw [hanti', sub_neg_eq_add, two_mul]
      rw [h1]
      change ((2 : ℍ[ℚ, c₁, 0, c₃]) * (x : ℍ[ℚ, c₁, 0, c₃])) * φ.1 ⟨0, 1⟩ = _
      rw [mul_assoc]
    rw [heq]; exact hcomm_ram
  have hpdvd := (mem_ramIdeal_iff_p_dvd_nrdZ C i ((2 : C.O i) * x * δO)).mp h2xδ
  have hnr_eq : nrdZ ((2 : C.O i) * x * δO) = 4 * nrdZ x * (-D) := by
    have hq : ((nrdZ ((2 : C.O i) * x * δO) : ℤ) : ℚ) = ((4 * nrdZ x * (-D) : ℤ) : ℚ) := by
      rw [hO.nrdZ_cast]
      change qnrd ((2 : ℍ[ℚ, c₁, 0, c₃]) * (x : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩) = _
      rw [qnrd_mul, qnrd_mul, hδ_qn,
        show qnrd (2 : ℍ[ℚ, c₁, 0, c₃]) = 4 by
          have : (2 : ℍ[ℚ, c₁, 0, c₃]) = ⟨2, 0, 0, 0⟩ := rfl
          rw [this]; simp [qnrd]; norm_num,
        ← hO.nrdZ_cast x]
      push_cast; ring
    exact_mod_cast hq
  rw [hnr_eq] at hpdvd
  have hp_int := hp_int_prime C
  have hp_ndvd4 : ¬ (p : ℤ) ∣ 4 := fun h4 ↦ by
    have := hp_int.dvd_or_dvd (show (p : ℤ) ∣ 2 * 2 from h4)
    rcases this with h2 | h2 <;> exact not_p_dvd_two C h2
  have hp_ndvdD : ¬ (p : ℤ) ∣ -D := fun hD ↦ by
    have : Fact p.Prime := ⟨hp_prime C⟩
    have h0 : jacobiSym D p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr (dvd_neg.mp hD)
    omega
  have h1 := (hp_int.dvd_or_dvd hpdvd).resolve_right hp_ndvdD
  exact (hp_int.dvd_or_dvd h1).resolve_left hp_ndvd4

/-- **Inert orbit-swap by complex conjugation**: when `jacobiSym D p = -1`, `conjEmbClass e` is
never in the `Cl(K)`-orbit of `e`. -/
theorem conjEmbClass_ne_clKAct_of_inert {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hjac : jacobiSym D p = -1)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (e : EmbClass C hD_fund.emod_four_eq_zero_or_one) :
    clKAct C hD_neg hD_fund A e ≠ conjEmbClass C hD_fund.emod_four_eq_zero_or_one e := by
  intro heq
  let hd := hD_fund.emod_four_eq_zero_or_one
  obtain ⟨𝔞, h𝔞_cls, h𝔞_cop⟩ := exists_coprime_p_rep_of_inert (hp_prime C) (hp_ne_two C) hD_neg hD_fund hjac A
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  obtain ⟨k, g, hg, hL⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund i φ 𝔞
  rw [← h𝔞_cls, clKAct_mk0_eq_of_rmul C hD_neg hD_fund φ 𝔞 hg hL, conjEmbClass_mk] at heq
  have hk : k = i := congrArg Sigma.fst heq
  subst hk
  obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp heq
  let uH : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O k) : ℍ[ℚ, c₁, 0, c₃])
  have hu_qnrd : qnrd uH ≠ 0 := by rw [C.nrd_unit k u]; exact one_ne_zero
  let g' : ℍ[ℚ, c₁, 0, c₃] := uH * g
  have hg'_qnrd : qnrd g' ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hu_qnrd hg
  have hL' : embIdealMulOK C k φ.1 𝔞.1 = rmul (C.I k) g' := by
    rw [hL]
    calc rmul (C.I k) g = rmul (rmul (C.I k) uH) g := by rw [rmul_unit (C.right_order k) u]
      _ = rmul (C.I k) g' := rmul_rmul _ _ _
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  obtain ⟨hg'_bim, hg'_norm⟩ := qnrd_of_embIdealMulOK_eq_rmul C hD_neg hD_fund h𝔞_ne hg'_qnrd hL'
  have hg'_O : g' ∈ C.O k := by
    change g' ∈ (C.O k).toAddSubgroup
    rwa [← bimodN_self C k]
  have hanti : g' * φ.1 ⟨0, 1⟩ = -φ.1 ⟨0, 1⟩ * g' := by
    have hz := congrFun (congrArg (fun ψ : OptEmb (C.O k) D hd ↦ (ψ.1 : _ → _)) hu) ⟨0, 1⟩
    change uH * (g * φ.1 ⟨0, 1⟩ * qinv g) * qinv uH = φ.1 (conjK D ⟨0, 1⟩) at hz
    have hconj : conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      ext <;> simp [conjK]
    rw [hconj, map_neg] at hz
    have hmul := congrFun (congrArg DFunLike.coe (conjAlgHom_mul hu_qnrd hg φ.1)) ⟨0, 1⟩
    have hz' : g' * φ.1 ⟨0, 1⟩ * qinv g' = -φ.1 ⟨0, 1⟩ := hmul.trans hz
    calc g' * φ.1 ⟨0, 1⟩
        = (g' * φ.1 ⟨0, 1⟩ * qinv g') * g' := by rw [mul_assoc (g' * _), qinv_mul hg'_qnrd, mul_one]
      _ = -φ.1 ⟨0, 1⟩ * g' := by rw [hz']
  have hpdvd := p_dvd_nrdZ_of_anticomm_inert C hD_neg hd hjac φ ⟨g', hg'_O⟩ hanti
  have hnr_eq : nrdZ (⟨g', hg'_O⟩ : C.O k) = (Ideal.absNorm 𝔞.1 : ℤ) := by
    have hq : ((nrdZ (⟨g', hg'_O⟩ : C.O k) : ℤ) : ℚ) = ((Ideal.absNorm 𝔞.1 : ℤ) : ℚ) := by
      rw [(classList_intOrder C k).nrdZ_cast]
      change qnrd g' = _
      rw [hg'_norm, nrdScaleN_self, one_mul]; push_cast; rfl
    exact_mod_cast hq
  rw [hnr_eq] at hpdvd
  exact h𝔞_cop (Int.natCast_dvd_natCast.mp hpdvd)

/-! ### The positive `Cl(K)`-orbit `EmbClassPos` and the Atkin–Lehner class `CW` -/

section PositiveOrbit

variable {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
variable [Fact (¬ IsSquare (D : ℚ))] (hjac : jacobiSym D p = -1)

/-- Chosen basepoint in `EmbClass C hd` when `jacobiSym D p = -1`. -/
noncomputable def baseEmb : EmbClass C hD_fund.emod_four_eq_zero_or_one :=
  have hnsq : ¬ (p : ℤ) ^ 2 ∣ D := by
    intro hdvd
    have hp_dvd : (p : ℤ) ∣ D := (dvd_pow_self (p : ℤ) two_ne_zero).trans hdvd
    have : Fact p.Prime := ⟨hp_prime C⟩
    have h0 : jacobiSym D p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hp_dvd
    omega
  Classical.choice (nonempty_embClass C hD_neg hD_fund.emod_four_eq_zero_or_one hnsq (by omega))

/-- One of the two `Cl(K)`-orbits in `EmbClass C hd`: `EmbClassPos := Cl(K) • baseEmb`. -/
def EmbClassPos : Set (EmbClass C hD_fund.emod_four_eq_zero_or_one) :=
  {e | ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac) = e}

theorem baseEmb_mem_EmbClassPos :
    baseEmb C hD_neg hD_fund hjac ∈ EmbClassPos C hD_neg hD_fund hjac :=
  ⟨1, clKAct_one C hD_neg hD_fund _⟩

/-- Bijection `Cl(K) ≃ EmbClassPos` via `A ↦ clKAct A baseEmb`. -/
noncomputable def clK_equiv_EmbClassPos :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
      EmbClassPos C hD_neg hD_fund hjac :=
  Equiv.ofBijective
    (fun A ↦ ⟨clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac), ⟨A, rfl⟩⟩)
    ⟨fun A₁ A₂ heq ↦ by
      have h1 : clKAct C hD_neg hD_fund A₁ (baseEmb C hD_neg hD_fund hjac) =
          clKAct C hD_neg hD_fund A₂ (baseEmb C hD_neg hD_fund hjac) := congrArg Subtype.val heq
      have hfix : clKAct C hD_neg hD_fund (A₂⁻¹ * A₁) (baseEmb C hD_neg hD_fund hjac) =
          baseEmb C hD_neg hD_fund hjac := by
        rw [clKAct_mul, h1, ← clKAct_mul, inv_mul_cancel, clKAct_one]
      exact (inv_mul_eq_one.mp (clKAct_free C hD_neg hD_fund _ _ hfix)).symm,
     fun ⟨_, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

/-- **`alAct ∘ conjEmbClass` preserves `EmbClassPos`**: both `alAct` and `conjEmbClass` swap the
two `Cl(K)`-orbits, so their composition maps `EmbClassPos` into itself. -/
theorem alAct_conjEmbClass_mem_EmbClassPos {e : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he : e ∈ EmbClassPos C hD_neg hD_fund hjac) :
    alAct C hD_fund.emod_four_eq_zero_or_one (conjEmbClass C hD_fund.emod_four_eq_zero_or_one e) ∈
      EmbClassPos C hD_neg hD_fund hjac := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
  obtain ⟨A₀, rfl⟩ := he
  rcases exists_picAct_eq_or_alAct C hD_fund.emod_four_eq_zero_or_one hD_neg
      (baseEmb C hD_neg hD_fund hjac)
      (conjEmbClass C hD_fund.emod_four_eq_zero_or_one
        (clKAct C hD_neg hD_fund A₀ (baseEmb C hD_neg hD_fund hjac))) with ⟨c, hc | hc⟩
  · exfalso
    set A := picEquivClassGroup hD_neg hD_fund c
    have h1 : clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac) =
        conjEmbClass C hD_fund.emod_four_eq_zero_or_one
          (clKAct C hD_neg hD_fund A₀ (baseEmb C hD_neg hD_fund hjac)) := by
      simpa [clKAct, A] using hc
    rw [conjEmbClass_clKAct] at h1
    have h2 : clKAct C hD_neg hD_fund (A₀ * A) (baseEmb C hD_neg hD_fund hjac) =
        conjEmbClass C hD_fund.emod_four_eq_zero_or_one (baseEmb C hD_neg hD_fund hjac) := by
      rw [clKAct_mul, h1, ← clKAct_mul, mul_inv_cancel, clKAct_one]
    exact conjEmbClass_ne_clKAct_of_inert C hD_neg hD_fund hjac (A₀ * A) _ h2
  · refine ⟨picEquivClassGroup hD_neg hD_fund c, ?_⟩
    have h1 : alAct C hD_fund.emod_four_eq_zero_or_one
        (clKAct C hD_neg hD_fund (picEquivClassGroup hD_neg hD_fund c)
          (baseEmb C hD_neg hD_fund hjac)) =
        conjEmbClass C hD_fund.emod_four_eq_zero_or_one
          (clKAct C hD_neg hD_fund A₀ (baseEmb C hD_neg hD_fund hjac)) := by
      simpa [clKAct] using hc
    have h2 := congrArg (alAct C hD_fund.emod_four_eq_zero_or_one) h1
    simpa [alAct_involutive C _ _] using h2

/-- The distinguished ideal class `CW ∈ Cl(K)` satisfying
`clKAct CW baseEmb = alAct (conjEmbClass baseEmb)`. -/
noncomputable def CW : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  (clK_equiv_EmbClassPos C hD_neg hD_fund hjac).symm
    ⟨alAct C hD_fund.emod_four_eq_zero_or_one
        (conjEmbClass C hD_fund.emod_four_eq_zero_or_one (baseEmb C hD_neg hD_fund hjac)),
      alAct_conjEmbClass_mem_EmbClassPos C hD_neg hD_fund hjac
        (baseEmb_mem_EmbClassPos C hD_neg hD_fund hjac)⟩

theorem clKAct_CW_baseEmb :
    clKAct C hD_neg hD_fund (CW C hD_neg hD_fund hjac) (baseEmb C hD_neg hD_fund hjac) =
      alAct C hD_fund.emod_four_eq_zero_or_one
        (conjEmbClass C hD_fund.emod_four_eq_zero_or_one (baseEmb C hD_neg hD_fund hjac)) :=
  congrArg Subtype.val ((clK_equiv_EmbClassPos C hD_neg hD_fund hjac).apply_symm_apply _)

theorem alAct_conjEmbClass_clKAct (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    alAct C hD_fund.emod_four_eq_zero_or_one
      (conjEmbClass C hD_fund.emod_four_eq_zero_or_one
        (clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac))) =
      clKAct C hD_neg hD_fund (CW C hD_neg hD_fund hjac * A⁻¹) (baseEmb C hD_neg hD_fund hjac) := by
  rw [conjEmbClass_clKAct, alAct_clKAct, ← clKAct_CW_baseEmb, ← clKAct_mul, mul_comm]

/-- **`EmbClassPos` and `conjEmbClass '' EmbClassPos` partition `EmbClass C hd`**, so each order
`C.O i` has `2 * #{e ∈ EmbClassPos | e.1 = i} = orbitCount C hd i`. -/
theorem two_mul_card_EmbClassPos_ord (i : Fin h) :
    2 * {e : EmbClass C hD_fund.emod_four_eq_zero_or_one |
          e ∈ EmbClassPos C hD_neg hD_fund hjac ∧ e.1 = i}.ncard =
      orbitCount C hD_fund.emod_four_eq_zero_or_one i := by
  let hd := hD_fund.emod_four_eq_zero_or_one
  set Spos : Set (EmbClass C hd) := {e | e ∈ EmbClassPos C hD_neg hD_fund hjac ∧ e.1 = i}
  set Sneg : Set (EmbClass C hd) := {e | e ∉ EmbClassPos C hD_neg hD_fund hjac ∧ e.1 = i}
  have : Finite (EmbClass C hd) := finite_embClass C hd hD_neg
  have hfin_pos : Spos.Finite := Set.toFinite Spos
  have hfin_neg : Sneg.Finite := Set.toFinite Sneg
  have hdisj : Disjoint Spos Sneg :=
    Set.disjoint_left.mpr fun _ hp hn ↦ hn.1 hp.1
  have hunion : Spos ∪ Sneg = {e : EmbClass C hd | e.1 = i} := by
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, Spos, Sneg]; tauto
  have hconj_not_pos : ∀ e ∈ EmbClassPos C hD_neg hD_fund hjac,
      conjEmbClass C hd e ∉ EmbClassPos C hD_neg hD_fund hjac := by
    rintro e ⟨A, rfl⟩ ⟨B, hB⟩
    rw [conjEmbClass_clKAct] at hB
    have hbad : clKAct C hD_neg hD_fund (A * B) (baseEmb C hD_neg hD_fund hjac) =
        conjEmbClass C hd (baseEmb C hD_neg hD_fund hjac) := by
      rw [clKAct_mul, hB, ← clKAct_mul, mul_inv_cancel, clKAct_one]
    exact conjEmbClass_ne_clKAct_of_inert C hD_neg hD_fund hjac (A * B) _ hbad
  have hconj_pos_of_not : ∀ e, e ∉ EmbClassPos C hD_neg hD_fund hjac →
      conjEmbClass C hd e ∈ EmbClassPos C hD_neg hD_fund hjac := by
    intro e hne
    let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hD_neg
    rcases exists_picAct_eq_or_alAct C hd hD_neg (baseEmb C hD_neg hD_fund hjac) e with ⟨c, hc | hc⟩
    · exact absurd ⟨picEquivClassGroup hD_neg hD_fund c, by simpa [clKAct] using hc⟩ hne
    · have h1 : alAct C hd e ∈ EmbClassPos C hD_neg hD_fund hjac := by
        refine ⟨picEquivClassGroup hD_neg hD_fund c, ?_⟩
        have hc' : alAct C hd (clKAct C hD_neg hD_fund (picEquivClassGroup hD_neg hD_fund c)
            (baseEmb C hD_neg hD_fund hjac)) = e := by simpa [clKAct] using hc
        have h2 := congrArg (alAct C hd) hc'
        simpa [alAct_involutive C hd _] using h2
      have h2 := alAct_conjEmbClass_mem_EmbClassPos C hD_neg hD_fund hjac h1
      rwa [alAct_conjEmbClass, alAct_involutive] at h2
  have hcard_eq : Spos.ncard = Sneg.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨conjEmbClass C hd e, hconj_not_pos e he.1, by simp [he.2]⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨conjEmbClass C hd e, hconj_pos_of_not e he.1, by simp [he.2]⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (conjEmbClass_involutive C hd e)
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (conjEmbClass_involutive C hd e) }
  have htot : ({e : EmbClass C hd | e.1 = i}).ncard = orbitCount C hd i := by
    rw [← Nat.card_coe_set_eq, orbitCount]
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ he ▸ e.2
        invFun := fun q ↦ ⟨⟨i, q⟩, rfl⟩
        left_inv := fun ⟨⟨j, q⟩, hj⟩ ↦ by subst hj; rfl
        right_inv := fun _ ↦ rfl }
  have hadd := Set.ncard_union_eq hdisj hfin_pos hfin_neg
  rw [hunion, htot, ← hcard_eq] at hadd
  omega

/-- **Anti-intertwiners between elements of `EmbClassPos` are always divisible by `alElem`**:
if `e₁, e₂ ∈ EmbClassPos` and `b ∈ bimodN C e₁.1 e₂.1` satisfies `δ₁ * b = -b * δ₂`, then
`b * qinv (alElem C e₂.1) ∈ bimodN C e₁.1 (alPerm C e₂.1)`. -/
theorem antiIntertwine_mul_qinv_alElem_mem_bimodN
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {b : ℍ[ℚ, c₁, 0, c₃]} (hb : b ∈ bimodN C e₁.1 e₂.1)
    (hanti : (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 ⟨0, 1⟩ * b =
      -b * (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 ⟨0, 1⟩) :
    b * qinv (alElem C e₂.1) ∈ bimodN C e₁.1 (alPerm C e₂.1) := by
  let hd := hD_fund.emod_four_eq_zero_or_one
  obtain ⟨A₁, rfl⟩ := he₁
  obtain ⟨A₂, rfl⟩ := he₂
  let e₁ := clKAct C hD_neg hD_fund A₁ (baseEmb C hD_neg hD_fund hjac)
  let e₂ := clKAct C hD_neg hD_fund A₂ (baseEmb C hD_neg hD_fund hjac)
  obtain ⟨k, hk⟩ := bimodN_nrd_nat C hb
  suffices hpk : p ∣ k from (mul_qinv_alElem_mem_bimodN_of_p_dvd C hb hk hpk).1
  obtain ⟨𝔞, h𝔞_cls, h𝔞_cop⟩ := exists_coprime_p_rep_of_inert (hp_prime C) (hp_ne_two C) hD_neg hD_fund hjac (A₂ * A₁⁻¹)
  have hact : clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e₂ := by
    rw [h𝔞_cls]; simp only [e₁, e₂, ← clKAct_mul, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨g, hg_bim, hg_norm, _, _, hg_comm⟩ :=
    exists_embIdealMulOK_rep_eq_rmul C hD_neg hD_fund e₁ 𝔞
  have hg_bim' : g ∈ bimodN C e₂.1 e₁.1 := hact ▸ hg_bim
  have hg_norm' : qnrd g = nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ) := hact ▸ hg_norm
  have hg_comm' : (embRep C hd e₂).1 ⟨0, 1⟩ * g = g * (embRep C hd e₁).1 ⟨0, 1⟩ := by
    have h := hg_comm ⟨0, 1⟩
    revert h; generalize clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e' at hact ⊢
    subst hact; exact id
  have hbg_O : b * g ∈ C.O e₁.1 := by
    change b * g ∈ (C.O e₁.1).toAddSubgroup
    rw [← bimodN_self C e₁.1]
    exact bimodN_mul C hb hg_bim'
  have hbg_anti : (b * g) * (embRep C hd e₁).1 ⟨0, 1⟩ =
      -(embRep C hd e₁).1 ⟨0, 1⟩ * (b * g) := by
    calc (b * g) * (embRep C hd e₁).1 ⟨0, 1⟩
        = b * (g * (embRep C hd e₁).1 ⟨0, 1⟩) := by rw [mul_assoc]
      _ = b * ((embRep C hd e₂).1 ⟨0, 1⟩ * g) := by rw [← hg_comm']
      _ = (b * (embRep C hd e₂).1 ⟨0, 1⟩) * g := by rw [← mul_assoc]
      _ = (-(embRep C hd e₁).1 ⟨0, 1⟩ * b) * g := by
            have : b * (embRep C hd e₂).1 ⟨0, 1⟩ = -(embRep C hd e₁).1 ⟨0, 1⟩ * b := by
              have h := congrArg Neg.neg hanti
              simpa [neg_mul] using h.symm
            rw [this]
      _ = -(embRep C hd e₁).1 ⟨0, 1⟩ * (b * g) := by rw [mul_assoc]
  have hpdvd := p_dvd_nrdZ_of_anticomm_inert C hD_neg hd hjac (embRep C hd e₁) ⟨b * g, hbg_O⟩ hbg_anti
  have hnr_eq : nrdZ (⟨b * g, hbg_O⟩ : C.O e₁.1) = ((k * Ideal.absNorm 𝔞.1 : ℕ) : ℤ) := by
    have hq : ((nrdZ (⟨b * g, hbg_O⟩ : C.O e₁.1) : ℤ) : ℚ) = ((k * Ideal.absNorm 𝔞.1 : ℕ) : ℚ) := by
      rw [(classList_intOrder C e₁.1).nrdZ_cast]
      change qnrd (b * g) = _
      rw [qnrd_mul, hk, hg_norm']
      calc nrdScaleN C e₁.1 e₂.1 * (k : ℚ) * (nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ))
          = (nrdScaleN C e₁.1 e₂.1 * nrdScaleN C e₂.1 e₁.1) * ((k : ℚ) * (Ideal.absNorm 𝔞.1 : ℚ)) := by ring
        _ = ((k * Ideal.absNorm 𝔞.1 : ℕ) : ℚ) := by rw [nrdScaleN_mul_symm, one_mul, Nat.cast_mul]
    exact_mod_cast hq
  rw [hnr_eq] at hpdvd
  have hnat : p ∣ k * Ideal.absNorm 𝔞.1 := Int.natCast_dvd_natCast.mp hpdvd
  exact ((hp_prime C).dvd_mul.mp hnat).resolve_right h𝔞_cop

end PositiveOrbit

end InertArithmetic

/-! ## Section 3: Intertwiner counts and normalized bimodule splitting -/

section IntertwiningAndSplitting

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
variable {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
variable [Fact (¬ IsSquare (D : ℚ))]

/-- Intertwiners in `bimodN C e₁.1 e₂.1` of normalized norm `k`. -/
def IntertwineSet (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (k : ℕ) :
    Set ℍ[ℚ, c₁, 0, c₃] :=
  {c | c ∈ bimodN C e₁.1 e₂.1 ∧
       (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 ⟨0, 1⟩ * c =
         c * (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 ⟨0, 1⟩ ∧
       qnrd c = nrdScaleN C e₁.1 e₂.1 * (k : ℚ)}

/-- Factored anti-intertwiners `c₂ ∈ bimodN C e₁.1 (alPerm C e₂.1)` of normalized norm `k`
(`c₂ * alElem C e₂.1` anti-intertwines `e₁` and `e₂`). -/
def AntiIntertwineSet (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (k : ℕ) :
    Set ℍ[ℚ, c₁, 0, c₃] :=
  {c₂ | c₂ ∈ bimodN C e₁.1 (alPerm C e₂.1) ∧
        (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 ⟨0, 1⟩ * (c₂ * alElem C e₂.1) =
          -(c₂ * alElem C e₂.1) * (embRep C hD_fund.emod_four_eq_zero_or_one e₂).1 ⟨0, 1⟩ ∧
        qnrd c₂ = nrdScaleN C e₁.1 (alPerm C e₂.1) * (k : ℚ)}

/-- The gluing set for interior terms `n₁ + p n₂ = m |D|`. -/
def GluingSetN (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (n₁ n₂ : ℕ) :
    Set (ℍ[ℚ, c₁, 0, c₃] × ℍ[ℚ, c₁, 0, c₃]) :=
  {pair | pair.1 ∈ IntertwineSet C hD_fund e₁ e₂ n₁ ∧
          pair.2 ∈ AntiIntertwineSet C hD_fund e₁ e₂ n₂ ∧
          (embRep C hD_fund.emod_four_eq_zero_or_one e₁).1 ⟨0, 1⟩ *
            (pair.1 + pair.2 * alElem C e₂.1) ∈
            rmul (bimodN C e₁.1 e₂.1) ((D.natAbs : ℚ) : ℍ[ℚ, c₁, 0, c₃])}

omit [Fact (¬ IsSquare (D : ℚ))] in
theorem intertwineSet_finite (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (k : ℕ) :
    (IntertwineSet C hD_fund e₁ e₂ k).Finite :=
  (bimodN_shell_finite C e₁.1 e₂.1 k).subset fun _ hc ↦ ⟨hc.1, hc.2.2⟩

omit [Fact (¬ IsSquare (D : ℚ))] in
theorem antiIntertwineSet_finite (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (k : ℕ) :
    (AntiIntertwineSet C hD_fund e₁ e₂ k).Finite :=
  (bimodN_shell_finite C e₁.1 (alPerm C e₂.1) k).subset fun _ hc ↦ ⟨hc.1, hc.2.2⟩

omit [Fact (¬ IsSquare (D : ℚ))] in
theorem gluingSetN_finite (e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one) (n₁ n₂ : ℕ) :
    (GluingSetN C hD_fund e₁ e₂ n₁ n₂).Finite :=
  ((intertwineSet_finite C hD_fund e₁ e₂ n₁).prod
    (antiIntertwineSet_finite C hD_fund e₁ e₂ n₂)).subset fun _ h ↦ ⟨h.1, h.2.1⟩

open Classical in
/-- **Exact intertwiner count**: for `e₁ = clKAct A baseEmb`, `e₂ = clKAct B baseEmb`, and `0 < k`,
`#(IntertwineSet e₁ e₂ k) = w(K) * #{I : absNorm I = k, ClassGroup.mk0 I = A * B⁻¹}`. -/
theorem card_intertwining_eq (hjac : jacobiSym D p = -1)
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) {k : ℕ} (hk : 0 < k) :
    let e₁ := clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac)
    let e₂ := clKAct C hD_neg hD_fund B (baseEmb C hD_neg hD_fund hjac)
    (IntertwineSet C hD_fund e₁ e₂ k).ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ *
        ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) k).filter
          (fun I ↦ ClassGroup.mk0 I = A * B⁻¹)).card := by
  intro e₁ e₂
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  -- Pick `𝔞` in class `B * A⁻¹` so `clKAct [𝔞] e₁ = e₂`, with transition element `g ∈ bimodN e₂.1 e₁.1`.
  obtain ⟨𝔞, h𝔞_cls⟩ := ClassGroup.mk0_surjective (B * A⁻¹)
  have hact : clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e₂ := by
    rw [h𝔞_cls]; simp only [e₁, e₂, ← clKAct_mul, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨g, hg_bim0, hg_norm0, hg_qnrd, hL0, hg_comm0⟩ :=
    exists_embIdealMulOK_rep_eq_rmul C hD_neg hD_fund e₁ 𝔞
  have hg_bim : g ∈ bimodN C e₂.1 e₁.1 := hact ▸ hg_bim0
  have hg_norm : qnrd g = nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ) := hact ▸ hg_norm0
  have hL : embIdealMulOK C e₁.1 φ₁.1 𝔞.1 = rmul (C.I e₂.1) g := hact ▸ hL0
  have hg_comm : ∀ z : K, φ₂.1 z * g = g * φ₁.1 z := fun z ↦ by
    have h := hg_comm0 z
    revert h; generalize clKAct C hD_neg hD_fund (ClassGroup.mk0 𝔞) e₁ = e' at hact ⊢
    subst hact; exact id
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have h𝔞_norm_pos : 0 < Ideal.absNorm 𝔞.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞_ne)
  -- Helper: every `c ∈ IntertwineSet e₁ e₂ k` has `c * g = φ₁ α` with `α ∈ 𝔞.1`, `α ≠ 0`.
  have hcg_α : ∀ c ∈ IntertwineSet C hD_fund e₁ e₂ k,
      ∃ α : 𝓞 K, α ≠ 0 ∧ α ∈ 𝔞.1 ∧ φ₁.1 (algebraMap (𝓞 K) K α) = c * g ∧
        Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞.1 * k := by
    intro c ⟨hc_bim, hc_comm, hc_nrd⟩
    have hcomm : (c * g) * φ₁.1 ⟨0, 1⟩ = φ₁.1 ⟨0, 1⟩ * (c * g) := by
      calc (c * g) * φ₁.1 ⟨0, 1⟩ = c * (g * φ₁.1 ⟨0, 1⟩) := by rw [mul_assoc]
        _ = c * (φ₂.1 ⟨0, 1⟩ * g) := by rw [← hg_comm ⟨0, 1⟩]
        _ = (c * φ₂.1 ⟨0, 1⟩) * g := by rw [← mul_assoc]
        _ = (φ₁.1 ⟨0, 1⟩ * c) * g := by rw [← hc_comm]
        _ = φ₁.1 ⟨0, 1⟩ * (c * g) := by rw [mul_assoc]
    obtain ⟨αK, hαK⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hD_neg φ₁.1 hcomm
    have hcg_O : c * g ∈ C.O e₁.1 := by
      change c * g ∈ (C.O e₁.1).toAddSubgroup
      rw [← bimodN_self C e₁.1]
      exact bimodN_mul C hc_bim hg_bim
    have hα_int : IsIntegral ℤ αK :=
      (mem_toSubalgebra_iff_isIntegral hD_neg hD_fund αK).mp ((φ₁.2 αK).mp (hαK.symm ▸ hcg_O))
    let α : 𝓞 K := ⟨αK, hα_int⟩
    have hα_eq : φ₁.1 (algebraMap (𝓞 K) K α) = c * g := hαK
    have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞.1 * k := by
      have hq : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞.1 * k : ℕ) : ℚ) := by
        rw [← qnrd_optEmb_OK C hD_neg hD_fund φ₁ α, hα_eq, qnrd_mul, hc_nrd, hg_norm]
        calc nrdScaleN C e₁.1 e₂.1 * (k : ℚ) * (nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ))
            = (nrdScaleN C e₁.1 e₂.1 * nrdScaleN C e₂.1 e₁.1) * ((Ideal.absNorm 𝔞.1 : ℚ) * (k : ℚ)) := by ring
          _ = ((Ideal.absNorm 𝔞.1 * k : ℕ) : ℚ) := by rw [nrdScaleN_mul_symm, one_mul, Nat.cast_mul]
      exact_mod_cast hq
    have hα_ne : α ≠ 0 := by
      intro hα0
      rw [hα0, Ideal.span_singleton_zero, Ideal.absNorm_bot] at hα_norm
      have := Nat.mul_pos h𝔞_norm_pos hk
      omega
    -- Show `α ∈ 𝔞.1`, i.e., `Ideal.span {α} ≤ 𝔞.1`, by showing `embIdealMulOK (𝔞 + (α)) = embIdealMulOK 𝔞`!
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
      have hconj_eq : conjAlgHom g hg_qnrd φ₁.1 = φ₂.1 := AlgHom.ext fun z ↦ by
        simp only [conjAlgHom_apply, ← hg_comm z, mul_assoc, mul_qinv hg_qnrd, mul_one]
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
            have : u = w := mulRight_injective hg_qnrd hug
            rwa [← this]
        exact ideal_eq_top_of_embIdealMulOK_eq_self C hD_neg hD_fund φ₂ h𝔠_ne hself
      have h𝔧_eq_𝔞 : 𝔧 = 𝔞.1 := by rw [h𝔠, h𝔠_top, Ideal.mul_top]
      exact h𝔧_eq_𝔞 ▸ (le_sup_right (a := 𝔞.1) (Ideal.subset_span (Set.mem_singleton α)))
    exact ⟨α, hα_ne, hα_mem_𝔞, hα_eq, hα_norm⟩
  -- Define the map `toIdeal : IntertwineSet e₁ e₂ k → targetFinset` and show every fiber has size `#(𝓞 K)ˣ`.
  set S_I := (Ideal.absNormFiber (𝓞 K) k).filter (fun I ↦ ClassGroup.mk0 I = A * B⁻¹)
  set S_c := (intertwineSet_finite C hD_fund e₁ e₂ k).toFinset
  have hncard_Sc : (IntertwineSet C hD_fund e₁ e₂ k).ncard = S_c.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hncard_Sc]
  -- Extract `(α, 𝔟)` for each `c ∈ S_c` via `Classical.choose`.
  have hfactor : ∀ c ∈ IntertwineSet C hD_fund e₁ e₂ k,
      ∃ 𝔟 : nonZeroDivisors (Ideal (𝓞 K)), 𝔟 ∈ S_I ∧
        ∃ α : 𝓞 K, φ₁.1 (algebraMap (𝓞 K) K α) = c * g ∧ Ideal.span {α} = 𝔞.1 * 𝔟.1 := by
    intro c hc
    obtain ⟨α, hα_ne, hα_mem, hα_eq, hα_norm⟩ := hcg_α c hc
    obtain ⟨𝔟, h𝔟⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem))
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ hα_ne (by
      rw [h0, Ideal.mul_bot] at h𝔟
      exact Ideal.span_singleton_eq_bot.mp h𝔟)
    let 𝔟₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
    have h𝔟_norm : Ideal.absNorm 𝔟 = k := by
      have h1 : Ideal.absNorm 𝔞.1 * Ideal.absNorm 𝔟 = Ideal.absNorm 𝔞.1 * k := by
        rw [← map_mul, ← h𝔟, hα_norm]
      exact mul_left_cancel₀ h𝔞_norm_pos.ne' h1
    have h𝔟_cls : ClassGroup.mk0 𝔟₀ = A * B⁻¹ := by
      have hprod1 : ClassGroup.mk0 𝔞 * ClassGroup.mk0 𝔟₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, by simpa [Ideal.submodule_span_eq] using h𝔟.symm⟩
      rw [h𝔞_cls] at hprod1
      calc ClassGroup.mk0 𝔟₀ = (B * A⁻¹)⁻¹ * ((B * A⁻¹) * ClassGroup.mk0 𝔟₀) := by group
        _ = (B * A⁻¹)⁻¹ * 1 := by rw [hprod1]
        _ = A * B⁻¹ := by group
    exact ⟨𝔟₀, Finset.mem_filter.mpr ⟨Ideal.mem_absNormFiber.mpr h𝔟_norm, h𝔟_cls⟩, α, hα_eq, h𝔟⟩
  -- Define `f : ℍ → nonZeroDivisors (Ideal (𝓞 K))` mapping `S_c` to `S_I`.
  let f : ℍ[ℚ, c₁, 0, c₃] → nonZeroDivisors (Ideal (𝓞 K)) := fun c ↦
    if hc : c ∈ IntertwineSet C hD_fund e₁ e₂ k then (hfactor c hc).choose else 𝔞
  have hf_mem : ∀ c ∈ S_c, f c ∈ S_I := fun c hc ↦ by
    have hc' : c ∈ IntertwineSet C hD_fund e₁ e₂ k := (Set.Finite.mem_toFinset _).mp hc
    simp only [f, dite_eq_left hc']
    exact (hfactor c hc').choose_spec.1
  have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := f) (s := S_c) (t := S_I) hf_mem
  rw [hfib_sum]
  -- Every fiber over `𝔟 ∈ S_I` has cardinality `Nat.card (𝓞 K)ˣ`.
  have hfib_card : ∀ 𝔟 ∈ S_I, (S_c.filter (fun c ↦ f c = 𝔟)).card = Nat.card (𝓞 K)ˣ := by
    intro 𝔟 h𝔟
    have h𝔟_norm : Ideal.absNorm 𝔟.1 = k := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp h𝔟).1
    have h𝔟_cls : ClassGroup.mk0 𝔟 = A * B⁻¹ := (Finset.mem_filter.mp h𝔟).2
    have hprinc : Submodule.IsPrincipal (𝔞.1 * 𝔟.1) :=
      (ClassGroup.mk0_eq_one_iff (I := (𝔞 * 𝔟).1) (𝔞 * 𝔟).2).mp
        (by rw [show (⟨(𝔞 * 𝔟).1, (𝔞 * 𝔟).2⟩ : (Ideal (𝓞 K))⁰) = 𝔞 * 𝔟 from rfl,
          map_mul, h𝔞_cls, h𝔟_cls]; group)
    obtain ⟨α₀, hα₀⟩ := hprinc
    have hα₀_eq : Ideal.span {α₀} = 𝔞.1 * 𝔟.1 := by
      simpa only [Ideal.submodule_span_eq] using hα₀.symm
    have hα₀_ne : α₀ ≠ 0 := by
      rintro rfl; rw [Ideal.span_singleton_zero] at hα₀_eq
      exact (mem_nonZeroDivisors_iff_ne_zero.mp (𝔞 * 𝔟).2) hα₀_eq.symm
    let c₀ : ℍ[ℚ, c₁, 0, c₃] := φ₁.1 (algebraMap (𝓞 K) K α₀) * qinv g
    -- Show `u ↦ φ₁ u * c₀` bijects `(𝓞 K)ˣ` onto `S_c.filter (fun c ↦ f c = 𝔟)`.
    have hmem_fib : ∀ u : (𝓞 K)ˣ, φ₁.1 (algebraMap (𝓞 K) K u.1) * c₀ ∈ S_c.filter (fun c ↦ f c = 𝔟) := by
      intro u
      set cu := φ₁.1 (algebraMap (𝓞 K) K u.1) * c₀
      have hcu_mul_g : cu * g = φ₁.1 (algebraMap (𝓞 K) K (u.1 * α₀)) := by
        simp only [cu, c₀, mul_assoc, qinv_mul hg_qnrd, mul_one, map_mul]
      have hcu_span : Ideal.span {u.1 * α₀} = 𝔞.1 * 𝔟.1 := by
        rw [Ideal.span_singleton_mul_left_unit u.isUnit, hα₀_eq]
      have hcu_in : cu ∈ IntertwineSet C hD_fund e₁ e₂ k := by
        refine ⟨?_, ?_, ?_⟩
        · rw [mem_bimodN_iff]
          intro y hy
          have hycg : y * (cu * g) ∈ rmul (C.I e₂.1) g := by
            rw [hcu_mul_g, ← hL]
            have hmem_a : u.1 * α₀ ∈ 𝔞.1 :=
              Ideal.mul_le_left (hcu_span ▸ Ideal.subset_span (Set.mem_singleton (u.1 * α₀)))
            exact AddSubgroup.subset_closure ⟨y, hy, u.1 * α₀, hmem_a, rfl⟩
          obtain ⟨w, hw, hwg⟩ := mem_rmul.mp hycg
          have : y * cu = w := by
            calc y * cu = y * (cu * g) * qinv g := by simp only [mul_assoc, mul_qinv hg_qnrd, mul_one]
              _ = w * g * qinv g := by rw [← hwg]
              _ = w := by rw [mul_assoc, mul_qinv hg_qnrd, mul_one]
          rwa [this]
        · have h1 : φ₁.1 ⟨0, 1⟩ * (cu * g) = (cu * g) * φ₁.1 ⟨0, 1⟩ := by
            rw [hcu_mul_g, ← map_mul, mul_comm, map_mul]
          calc φ₁.1 ⟨0, 1⟩ * cu = (φ₁.1 ⟨0, 1⟩ * (cu * g)) * qinv g := by
                simp only [mul_assoc, mul_qinv hg_qnrd, mul_one]
            _ = ((cu * g) * φ₁.1 ⟨0, 1⟩) * qinv g := by rw [h1]
            _ = (cu * (φ₂.1 ⟨0, 1⟩ * g)) * qinv g := by rw [mul_assoc cu, ← hg_comm ⟨0, 1⟩]
            _ = cu * φ₂.1 ⟨0, 1⟩ := by simp only [mul_assoc, mul_qinv hg_qnrd, mul_one]
        · have hqn_prod : qnrd (cu * g) = (Ideal.absNorm 𝔞.1 : ℚ) * (k : ℚ) := by
            rw [hcu_mul_g, qnrd_optEmb_OK C hD_neg hD_fund φ₁, hcu_span, map_mul, h𝔟_norm, Nat.cast_mul]
          rw [qnrd_mul, hg_norm] at hqn_prod
          have hna : (Ideal.absNorm 𝔞.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h𝔞_norm_pos.ne'
          have hns := nrdScaleN_ne_zero C e₂.1 e₁.1
          calc qnrd cu = (qnrd cu * (nrdScaleN C e₂.1 e₁.1 * (Ideal.absNorm 𝔞.1 : ℚ))) *
                (nrdScaleN C e₁.1 e₂.1 * (Ideal.absNorm 𝔞.1 : ℚ)⁻¹) := by
                have hsym := nrdScaleN_mul_symm C e₁.1 e₂.1
                field_simp [hna, hns]
                linear_combination -(qnrd cu) * hsym
            _ = ((Ideal.absNorm 𝔞.1 : ℚ) * (k : ℚ)) * (nrdScaleN C e₁.1 e₂.1 * (Ideal.absNorm 𝔞.1 : ℚ)⁻¹) := by
                rw [hqn_prod]
            _ = nrdScaleN C e₁.1 e₂.1 * (k : ℚ) := by field_simp [hna]
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hcu_in, ?_⟩
      simp only [f, dite_eq_left hcu_in]
      obtain ⟨_, α', hα'_eq, hα'_span⟩ := (hfactor cu hcu_in).choose_spec
      have hα'_eq2 : α' = u.1 * α₀ := Subtype.ext <|
        RingHom.injective φ₁.1.toRingHom (hα'_eq.trans hcu_mul_g)
      rw [hα'_eq2, hcu_span] at hα'_span
      exact Subtype.ext (mul_left_cancel₀ h𝔞_ne hα'_span.symm)
    have hcard_fib : (S_c.filter (fun c ↦ f c = 𝔟)).card =
        Nat.card {c : ℍ[ℚ, c₁, 0, c₃] // c ∈ S_c.filter (fun c ↦ f c = 𝔟)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcard_fib]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun u : (𝓞 K)ˣ ↦ (⟨φ₁.1 (algebraMap (𝓞 K) K u.1) * c₀, hmem_fib u⟩ :
        {c : ℍ[ℚ, c₁, 0, c₃] // c ∈ S_c.filter (fun c ↦ f c = 𝔟)})) ?_)).symm
    constructor
    · intro u₁ u₂ heq
      have hval : φ₁.1 (algebraMap (𝓞 K) K u₁.1) * c₀ = φ₁.1 (algebraMap (𝓞 K) K u₂.1) * c₀ :=
        congrArg Subtype.val heq
      have hmul : φ₁.1 (algebraMap (𝓞 K) K (u₁.1 * α₀)) = φ₁.1 (algebraMap (𝓞 K) K (u₂.1 * α₀)) := by
        have h1 := congrArg (· * g) hval
        simpa only [c₀, mul_assoc, qinv_mul hg_qnrd, mul_one, map_mul] using h1
      have h2 : u₁.1 * α₀ = u₂.1 * α₀ :=
        Subtype.ext (RingHom.injective φ₁.1.toRingHom hmul)
      exact Units.ext (mul_right_cancel₀ hα₀_ne h2)
    · rintro ⟨c, hc⟩
      obtain ⟨hcS, hfc⟩ := Finset.mem_filter.mp hc
      have hc_in : c ∈ IntertwineSet C hD_fund e₁ e₂ k := (Set.Finite.mem_toFinset _).mp hcS
      simp only [f, dite_eq_left hc_in] at hfc
      obtain ⟨_, α, hα_eq, hα_span⟩ := (hfactor c hc_in).choose_spec
      rw [hfc, ← hα₀_eq] at hα_span
      have hassoc : Associated α₀ α := Ideal.span_singleton_eq_span_singleton.mp hα_span.symm
      obtain ⟨u, hu⟩ := hassoc
      refine ⟨u, Subtype.ext ?_⟩
      change φ₁.1 (algebraMap (𝓞 K) K u.1) * (φ₁.1 (algebraMap (𝓞 K) K α₀) * qinv g) = c
      rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm u.1 α₀, hu, hα_eq, mul_assoc, mul_qinv hg_qnrd, mul_one]
  calc ∑ 𝔟 ∈ S_I, (S_c.filter (fun c ↦ f c = 𝔟)).card
      = ∑ _𝔟 ∈ S_I, Nat.card (𝓞 K)ˣ := Finset.sum_congr rfl hfib_card
    _ = Nat.card (𝓞 K)ˣ * S_I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **Exact anti-intertwiner count**: for `e₁ = clKAct A baseEmb`, `e₂ = clKAct B baseEmb`, and `0 < k`,
`#(AntiIntertwineSet e₁ e₂ k) = w(K) * #{I : absNorm I = k, ClassGroup.mk0 I = A * B * CW⁻¹}`. -/
theorem card_antiIntertwining_eq (hjac : jacobiSym D p = -1)
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) {k : ℕ} (hk : 0 < k) :
    let e₁ := clKAct C hD_neg hD_fund A (baseEmb C hD_neg hD_fund hjac)
    let e₂ := clKAct C hD_neg hD_fund B (baseEmb C hD_neg hD_fund hjac)
    (AntiIntertwineSet C hD_fund e₁ e₂ k).ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ *
        ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) k).filter
          (fun I ↦ ClassGroup.mk0 I = A * B * (CW C hD_neg hD_fund hjac)⁻¹)).card := by
  intro e₁ e₂
  let hd := hD_fund.emod_four_eq_zero_or_one
  let e₂' := clKAct C hD_neg hD_fund (CW C hD_neg hD_fund hjac * B⁻¹) (baseEmb C hD_neg hD_fund hjac)
  have he₂'_eq : mkEmbClass C hd (alPerm C e₂.1) (conjOptEmb C hd (alPerm C e₂.1) (alEmb C hd e₂.1 (embRep C hd e₂))) =
      mkEmbClass C hd e₂'.1 (embRep C hd e₂') := by
    rw [← conjEmbClass_mk, ← alAct_mk, mkEmbClass_embRep, ← alAct_conjEmbClass,
      alAct_conjEmbClass_clKAct, mkEmbClass_embRep]
  have hj : alPerm C e₂.1 = e₂'.1 := congrArg Sigma.fst he₂'_eq
  have hex_u : ∀ (k' : Fin h) (hj' : alPerm C e₂.1 = k') (ψ : OptEmb (C.O k') D hd),
      mkEmbClass C hd (alPerm C e₂.1) (conjOptEmb C hd (alPerm C e₂.1) (alEmb C hd e₂.1 (embRep C hd e₂))) =
        mkEmbClass C hd k' ψ →
      ∃ u : (C.O (alPerm C e₂.1))ˣ,
        ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃]) *
          (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) *
          qinv ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃]) = ψ.1 ⟨0, 1⟩ := by
    rintro k' rfl ψ hmk
    obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp hmk
    refine ⟨u, ?_⟩
    have hz := congrFun (congrArg (fun τ : OptEmb (C.O (alPerm C e₂.1)) D hd ↦ (τ.1 : _ → _)) hu) ⟨0, 1⟩
    have hconj : conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp [conjK]
    change ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃]) *
        (alElem C e₂.1 * (embRep C hd e₂).1 (conjK D ⟨0, 1⟩) * qinv (alElem C e₂.1)) *
        qinv ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃]) = ψ.1 ⟨0, 1⟩ at hz
    rw [hconj, map_neg, mul_neg, neg_mul] at hz
    exact hz
  obtain ⟨u, hu⟩ := hex_u e₂'.1 hj (embRep C hd e₂') he₂'_eq
  set uH : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃])
  set uiH : ℍ[ℚ, c₁, 0, c₃] := (((u⁻¹ : (C.O (alPerm C e₂.1))ˣ) : C.O (alPerm C e₂.1)) : ℍ[ℚ, c₁, 0, c₃])
  have hu_qnrd : qnrd uH = 1 := C.nrd_unit (alPerm C e₂.1) u
  have hui_qnrd : qnrd uiH = 1 := C.nrd_unit (alPerm C e₂.1) u⁻¹
  have hqi_u : qinv uH = uiH := qinv_unit (classList_intOrder C (alPerm C e₂.1)) u
  have hu_ui : uH * uiH = 1 := by rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have hui_u : uiH * uH = 1 := by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
  have hα_ne := qnrd_alElem_ne_zero C e₂.1
  have hbij : (AntiIntertwineSet C hD_fund e₁ e₂ k).ncard = (IntertwineSet C hD_fund e₁ e₂' k).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun ⟨c₂, hc₂⟩ ↦ ⟨c₂ * uiH, ?_⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c * uH, ?_⟩
        left_inv := fun ⟨c₂, _⟩ ↦ Subtype.ext (by dsimp only; rw [mul_assoc, hui_u, mul_one])
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by dsimp only; rw [mul_assoc, hu_ui, mul_one]) }
    · refine ⟨hj ▸ bimodN_mul_right C hc₂.1 ((u⁻¹ : (C.O (alPerm C e₂.1))ˣ) : C.O (alPerm C e₂.1)).2, ?_, ?_⟩
      · have hcomm_c2 : (embRep C hd e₁).1 ⟨0, 1⟩ * c₂ =
            c₂ * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) := by
          have h1 := congrArg (· * qinv (alElem C e₂.1)) hc₂.2.1
          simpa only [mul_assoc, mul_qinv hα_ne, mul_one, neg_mul, mul_neg] using h1
        rw [← mul_assoc, hcomm_c2, mul_assoc, ← hu, hqi_u]
        calc c₂ * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * uiH)
            = c₂ * (uiH * uH) * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) * uiH := by
              rw [hui_u, mul_one]; simp only [mul_assoc]
          _ = c₂ * uiH * (uH * -(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * uiH) := by
              simp only [mul_assoc]
      · rw [qnrd_mul, hc₂.2.2, hui_qnrd, mul_one, ← hj]
    · refine ⟨bimodN_mul_right C (hj.symm ▸ hc.1) (u : C.O (alPerm C e₂.1)).2, ?_, ?_⟩
      · have h1 : (embRep C hd e₁).1 ⟨0, 1⟩ * (c * uH) =
            (c * uH) * (-(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1))) := by
          rw [← mul_assoc, hc.2.1, ← hu, hqi_u]
          calc c * (uH * -(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * uiH) * uH
              = c * uH * -(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) * (uiH * uH) := by
                simp only [mul_assoc]
            _ = (c * uH) * -(alElem C e₂.1 * (embRep C hd e₂).1 ⟨0, 1⟩ * qinv (alElem C e₂.1)) := by
                rw [hui_u, mul_one]
        have h2 := congrArg (· * alElem C e₂.1) h1
        simpa only [mul_assoc, qinv_mul hα_ne, mul_one, mul_neg, neg_mul] using h2
      · rw [qnrd_mul, hc.2.2, hu_qnrd, mul_one, hj]
  rw [hbij, card_intertwining_eq C hD_neg hD_fund hjac A (CW C hD_neg hD_fund hjac * B⁻¹) hk]
  have hcls_eq : A * (CW C hD_neg hD_fund hjac * B⁻¹)⁻¹ = A * B * (CW C hD_neg hD_fund hjac)⁻¹ := by
    group
  simp only [hcls_eq]

/-- **Normalized bimodule splitting**: for `e₁, e₂ ∈ EmbClassPos` and `0 < m`,
`#{b ∈ bimodN e₁.1 e₂.1 | qnrd b = nrdScaleN * m}` splits into `n₂ = 0` (`IntertwineSet m`),
`n₁ = 0` (`AntiIntertwineSet (m/p)` when `p ∣ m`), and the interior sum over `GluingSetN n₁ n₂`
with `n₁ + p n₂ = m |D|`. -/
theorem bimodN_ncard_eq_boundary_add_interior (hjac : jacobiSym D p = -1)
    {e₁ e₂ : EmbClass C hD_fund.emod_four_eq_zero_or_one}
    (he₁ : e₁ ∈ EmbClassPos C hD_neg hD_fund hjac)
    (he₂ : e₂ ∈ EmbClassPos C hD_neg hD_fund hjac)
    {m : ℕ} (hm : 0 < m) :
    {b : ℍ[ℚ, c₁, 0, c₃] | b ∈ bimodN C e₁.1 e₂.1 ∧
      qnrd b = nrdScaleN C e₁.1 e₂.1 * (m : ℚ)}.ncard =
    (IntertwineSet C hD_fund e₁ e₂ m).ncard +
    (if p ∣ m then (AntiIntertwineSet C hD_fund e₁ e₂ (m / p)).ncard else 0) +
    ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
      (GluingSetN C hD_fund e₁ e₂ n₁ ((m * D.natAbs - n₁) / p)).ncard := by
  classical
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₁ := embRep C hd e₁
  let φ₂ := embRep C hd e₂
  let δ₁ := φ₁.1 ⟨0, 1⟩
  let δ₂ := φ₂.1 ⟨0, 1⟩
  let ω₁ := φ₁.1 (generator D)
  let ω₂ := φ₂.1 (generator D)
  let α₂ := alElem C e₂.1
  have hα₂_ne := qnrd_alElem_ne_zero C e₂.1
  obtain ⟨_, hδ₁_re, hδ₁_qn, hδ₁_st, hδ₁_sq, hδ₁_ne⟩ := delta_mem_and_props C hD_neg hd φ₁
  obtain ⟨_, hδ₂_re, hδ₂_qn, hδ₂_st, hδ₂_sq, _⟩ := delta_mem_and_props C hD_neg hd φ₂
  have hω₁_mem : ω₁ ∈ C.O e₁.1 := (φ₁.2 _).mpr ((mem_toSubalgebra_iff D hd _).mpr ⟨0, 1, by simp⟩)
  have hω₂_mem : ω₂ ∈ C.O e₂.1 := (φ₂.2 _).mpr ((mem_toSubalgebra_iff D hd _).mpr ⟨0, 1, by simp⟩)
  have hω₂_st_mem : star ω₂ ∈ C.O e₂.1 := C.star_mem e₂.1 ω₂ hω₂_mem
  have h2ω₁ : (2 : ℚ) • ω₁ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₁ := by
    have h : (2 : ℚ) • generator D = algebraMap ℚ _ (D : ℚ) + (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      ext
      · simp [generator]; ring
      · simp [generator]
    calc (2 : ℚ) • ω₁ = φ₁.1 ((2 : ℚ) • generator D) := (map_smul φ₁.1 (2 : ℚ) _).symm
      _ = φ₁.1 (algebraMap ℚ _ (D : ℚ) + ⟨0, 1⟩) := by rw [h]
      _ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₁ := by rw [map_add, φ₁.1.commutes]; rfl
  have h2ω₂ : (2 : ℚ) • ω₂ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₂ := by
    have h : (2 : ℚ) • generator D = algebraMap ℚ _ (D : ℚ) + (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      ext
      · simp [generator]; ring
      · simp [generator]
    calc (2 : ℚ) • ω₂ = φ₂.1 ((2 : ℚ) • generator D) := (map_smul φ₂.1 (2 : ℚ) _).symm
      _ = φ₂.1 (algebraMap ℚ _ (D : ℚ) + ⟨0, 1⟩) := by rw [h]
      _ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₂ := by rw [map_add, φ₂.1.commutes]; rfl
  have h2ω₂_st : (2 : ℚ) • star ω₂ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) - δ₂ := by
    rw [← star_smul_quat, h2ω₂, star_add, QuaternionAlgebra.star_coe, hδ₂_st, sub_eq_add_neg]
  have hD_natAbs : (D.natAbs : ℚ) = -(D : ℚ) := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hD_neg.le, Int.cast_neg]
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  -- For any `b`, define `split1 b := ω₁ * b - b * star ω₂` and `split2' b := ω₁ * b - b * ω₂`.
  let split1 : ℍ[ℚ, c₁, 0, c₃] → ℍ[ℚ, c₁, 0, c₃] := fun b ↦ ω₁ * b - b * star ω₂
  let split2' : ℍ[ℚ, c₁, 0, c₃] → ℍ[ℚ, c₁, 0, c₃] := fun b ↦ ω₁ * b - b * ω₂
  have h2s1 : ∀ b, (2 : ℚ) • split1 b = δ₁ * b + b * δ₂ := fun b ↦ by
    have hD_comm : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * b = b * ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
    calc (2 : ℚ) • split1 b = ((2 : ℚ) • ω₁) * b - b * ((2 : ℚ) • star ω₂) := by
          simp only [split1, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₁) * b - b * (((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) - δ₂) := by
          rw [h2ω₁, h2ω₂_st]
      _ = δ₁ * b + b * δ₂ := by rw [add_mul, mul_sub, hD_comm]; abel
  have h2s2 : ∀ b, (2 : ℚ) • split2' b = δ₁ * b - b * δ₂ := fun b ↦ by
    have hD_comm : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * b = b * ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
    calc (2 : ℚ) • split2' b = ((2 : ℚ) • ω₁) * b - b * ((2 : ℚ) • ω₂) := by
          simp only [split2', smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₁) * b - b * (((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₂) := by
          rw [h2ω₁, h2ω₂]
      _ = δ₁ * b - b * δ₂ := by rw [add_mul, mul_add, hD_comm]; abel
  have hsum_split : ∀ b, split1 b + split2' b = δ₁ * b := fun b ↦ by
    have h2 : (2 : ℚ) • (split1 b + split2' b) = (2 : ℚ) • (δ₁ * b) := by
      rw [smul_add, h2s1, h2s2, two_smul]; abel
    have := congrArg ((2 : ℚ)⁻¹ • ·) h2
    simpa [smul_smul] using this
  have hcomm_s1 : ∀ b, δ₁ * split1 b = split1 b * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * split1 b) = (2 : ℚ) • (split1 b * δ₂) := by
      rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, h2s1]
      calc δ₁ * (δ₁ * b + b * δ₂) = (δ₁ * δ₁) * b + δ₁ * b * δ₂ := by noncomm_ring
        _ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * b + δ₁ * b * δ₂ := by rw [hδ₁_sq]
        _ = b * ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + δ₁ * b * δ₂ := by
              rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
        _ = b * (δ₂ * δ₂) + δ₁ * b * δ₂ := by rw [← hδ₂_sq]
        _ = (δ₁ * b + b * δ₂) * δ₂ := by noncomm_ring
    have := congrArg ((2 : ℚ)⁻¹ • ·) h2
    simpa [smul_smul] using this
  have hanti_s2 : ∀ b, δ₁ * split2' b = -split2' b * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * split2' b) = (2 : ℚ) • (-split2' b * δ₂) := by
      rw [← Algebra.mul_smul_comm, neg_mul, smul_neg, ← Algebra.smul_mul_assoc, h2s2]
      calc δ₁ * (δ₁ * b - b * δ₂) = (δ₁ * δ₁) * b - δ₁ * b * δ₂ := by noncomm_ring
        _ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * b - δ₁ * b * δ₂ := by rw [hδ₁_sq]
        _ = b * ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) - δ₁ * b * δ₂ := by
              rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
        _ = b * (δ₂ * δ₂) - δ₁ * b * δ₂ := by rw [← hδ₂_sq]
        _ = -((δ₁ * b - b * δ₂) * δ₂) := by noncomm_ring
    have := congrArg ((2 : ℚ)⁻¹ • ·) h2
    simpa [smul_smul] using this
  -- Orthogonality: `qnrd (split1 b) + qnrd (split2' b) = |D| * qnrd b`.
  have horth : ∀ b, qnrd (split1 b) + qnrd (split2' b) = (D.natAbs : ℚ) * qnrd b := fun b ↦ by
    have hqp0 : qpolar (split1 b) (split2' b) = 0 := by
      have h1 : qnrd δ₁ * qpolar (split1 b) (split2' b) = -qnrd δ₂ * qpolar (split1 b) (split2' b) := by
        calc qnrd δ₁ * qpolar (split1 b) (split2' b)
            = qpolar (δ₁ * split1 b) (δ₁ * split2' b) := (qpolar_mul_left δ₁ _ _).symm
          _ = qpolar (split1 b * δ₂) (-(split2' b * δ₂)) := by rw [hcomm_s1, hanti_s2, neg_mul]
          _ = -qpolar (split1 b * δ₂) (split2' b * δ₂) := by
                simp only [qpolar, star_neg, mul_neg, QuaternionAlgebra.re_neg]
          _ = -qnrd δ₂ * qpolar (split1 b) (split2' b) := by rw [qpolar_mul_right]; ring
      rw [hδ₁_qn, hδ₂_qn] at h1
      have hDne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
      have h2 : (-2 * (D : ℚ)) * qpolar (split1 b) (split2' b) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hDne)
    have hadd : qnrd (split1 b + split2' b) =
        qnrd (split1 b) + 2 * qpolar (split1 b) (split2' b) + qnrd (split2' b) := by
      simp only [qnrd, qpolar_eq, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; ring
    rw [hsum_split, qnrd_mul, hδ₁_qn, ← hD_natAbs] at hadd
    linarith
  -- Partition `Shell := {b ∈ bimodN e₁.1 e₂.1 | qnrd b = nrdScaleN * m}` by `split1`'s normalized norm `n₁`.
  set Shell : Finset ℍ[ℚ, c₁, 0, c₃] := (bimodN_shell_finite C e₁.1 e₂.1 m).toFinset
  have hShell_card : {b : ℍ[ℚ, c₁, 0, c₃] | b ∈ bimodN C e₁.1 e₂.1 ∧
      qnrd b = nrdScaleN C e₁.1 e₂.1 * (m : ℚ)}.ncard = Shell.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hShell_card]
  have hs1_mem : ∀ b ∈ bimodN C e₁.1 e₂.1, split1 b ∈ bimodN C e₁.1 e₂.1 := fun b hb ↦
    (bimodN C e₁.1 e₂.1).sub_mem (bimodN_mul_left C hω₁_mem hb) (bimodN_mul_right C hb hω₂_st_mem)
  have hs2_mem : ∀ b ∈ bimodN C e₁.1 e₂.1, split2' b ∈ bimodN C e₁.1 e₂.1 := fun b hb ↦
    (bimodN C e₁.1 e₂.1).sub_mem (bimodN_mul_left C hω₁_mem hb) (bimodN_mul_right C hb hω₂_mem)
  -- For each `b ∈ Shell`, `n₁(b)` and `n₂(b)` satisfy `n₁ + p * n₂ = m * |D|`.
  have hnorms : ∀ b ∈ Shell, ∃ n₁ n₂ : ℕ,
      qnrd (split1 b) = nrdScaleN C e₁.1 e₂.1 * (n₁ : ℚ) ∧
      split2' b * qinv α₂ ∈ bimodN C e₁.1 (alPerm C e₂.1) ∧
      qnrd (split2' b * qinv α₂) = nrdScaleN C e₁.1 (alPerm C e₂.1) * (n₂ : ℚ) ∧
      n₁ + p * n₂ = m * D.natAbs := by
    intro b hb
    obtain ⟨hb_bim, hb_nrd⟩ := (Set.Finite.mem_toFinset _).mp hb
    obtain ⟨n₁, hn₁⟩ := bimodN_nrd_nat C (hs1_mem b hb_bim)
    have hc2_mem : split2' b * qinv α₂ ∈ bimodN C e₁.1 (alPerm C e₂.1) :=
      antiIntertwine_mul_qinv_alElem_mem_bimodN C hD_neg hD_fund hjac he₁ he₂ (hs2_mem b hb_bim)
        (hanti_s2 b)
    obtain ⟨n₂, hn₂⟩ := bimodN_nrd_nat C hc2_mem
    have hs2_nrd : qnrd (split2' b) = nrdScaleN C e₁.1 e₂.1 * ((p * n₂ : ℕ) : ℚ) := by
      have heq : split2' b = (split2' b * qinv α₂) * α₂ := by
        rw [mul_assoc, qinv_mul hα₂_ne, mul_one]
      conv_lhs => rw [heq]
      rw [qnrd_mul, hn₂, qnrd_alElem_eq C e₂.1, Nat.cast_mul]
      calc nrdScaleN C e₁.1 (alPerm C e₂.1) * (n₂ : ℚ) * ((p : ℚ) * nrdScaleN C (alPerm C e₂.1) e₂.1)
          = (nrdScaleN C e₁.1 (alPerm C e₂.1) * nrdScaleN C (alPerm C e₂.1) e₂.1) * ((p : ℚ) * (n₂ : ℚ)) := by ring
        _ = nrdScaleN C e₁.1 e₂.1 * ((p : ℚ) * (n₂ : ℚ)) := by rw [nrdScaleN_mul]
    have hsum_nat : n₁ + p * n₂ = m * D.natAbs := by
      have hq := horth b
      rw [hn₁, hs2_nrd, hb_nrd] at hq
      have hns := nrdScaleN_ne_zero C e₁.1 e₂.1
      have hq' : nrdScaleN C e₁.1 e₂.1 * ((n₁ + p * n₂ : ℕ) : ℚ) =
          nrdScaleN C e₁.1 e₂.1 * ((m * D.natAbs : ℕ) : ℚ) := by
        push_cast at hq ⊢; linear_combination hq
      exact_mod_cast mul_left_cancel₀ hns hq'
    exact ⟨n₁, n₂, hn₁, hc2_mem, hn₂, hsum_nat⟩
  -- Define `n1Of b : ℕ` for `b ∈ Shell`.
  let n1Of : ℍ[ℚ, c₁, 0, c₃] → ℕ := fun b ↦
    if hb : b ∈ Shell then (hnorms b hb).choose else 0
  have hn1_spec : ∀ b (hb : b ∈ Shell),
      qnrd (split1 b) = nrdScaleN C e₁.1 e₂.1 * (n1Of b : ℚ) ∧
      n1Of b ≤ m * D.natAbs ∧ p ∣ m * D.natAbs - n1Of b := by
    intro b hb
    simp only [n1Of, dite_eq_left hb]
    obtain ⟨n₂, hn₁, _, _, hsum⟩ := (hnorms b hb).choose_spec
    exact ⟨hn₁, by omega, ⟨n₂, by omega⟩⟩
  have hmap_Icc : ∀ b ∈ Shell, n1Of b ∈ Finset.Icc 0 (m * D.natAbs) := fun b hb ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hn1_spec b hb).2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap_Icc]
  have hmD_pos : 0 < m * D.natAbs := Nat.mul_pos hm hD_pos
  -- Split `Icc 0 (m |D|)` into `0`, `m |D|`, and `Icc 1 (m |D| - 1)`.
  have hIcc_split : ∑ n₁ ∈ Finset.Icc 0 (m * D.natAbs), (Shell.filter (fun b ↦ n1Of b = n₁)).card =
      (Shell.filter (fun b ↦ n1Of b = m * D.natAbs)).card +
      (Shell.filter (fun b ↦ n1Of b = 0)).card +
      ∑ n₁ ∈ Finset.Icc 1 (m * D.natAbs - 1), (Shell.filter (fun b ↦ n1Of b = n₁)).card := by
    have h1 : Finset.Icc 0 (m * D.natAbs) = insert 0 (Finset.Icc 1 (m * D.natAbs)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m * D.natAbs) = insert (m * D.natAbs) (Finset.Icc 1 (m * D.natAbs - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp; omega)]
    ring
  rw [hIcc_split]
  -- Drop terms in `Icc 1 (m |D| - 1)` where `¬ p ∣ m |D| - n₁` (empty fibers!).
  have hfilt_drop : ∑ n₁ ∈ Finset.Icc 1 (m * D.natAbs - 1), (Shell.filter (fun b ↦ n1Of b = n₁)).card =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
        (Shell.filter (fun b ↦ n1Of b = n₁)).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    split_ifs with hpdiv
    · rfl
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb heq
      exact hpdiv (heq ▸ (hn1_spec b hb).2.2)
  rw [hfilt_drop]
  -- Fiber `n₁ = m |D|` equals `IntertwineSet m`.
  have hfib_top : (Shell.filter (fun b ↦ n1Of b = m * D.natAbs)).card =
      (IntertwineSet C hD_fund e₁ e₂ m).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext b
    simp only [Finset.mem_coe, Finset.mem_filter, Shell, Set.Finite.mem_toFinset, IntertwineSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hb_bim, hb_nrd⟩, hn1_eq⟩
      have hbS : b ∈ Shell := (Set.Finite.mem_toFinset _).mpr ⟨hb_bim, hb_nrd⟩
      have hs1_nrd : qnrd (split1 b) = nrdScaleN C e₁.1 e₂.1 * ((m * D.natAbs : ℕ) : ℚ) := by
        rw [← hn1_eq]; exact (hn1_spec b hbS).1
      have hs2_qn0 : qnrd (split2' b) = 0 := by
        have hq := horth b; rw [hs1_nrd, hb_nrd, Nat.cast_mul] at hq; linarith
      have hs2_0 : split2' b = 0 := by
        by_contra hne; exact (MassFormula.qnrd_pos C.hc₁ C.hc₃ hne).ne' hs2_qn0
      have hcomm : δ₁ * b = b * δ₂ := by
        have h := h2s2 b; rw [hs2_0, smul_zero] at h; exact sub_eq_zero.mp h.symm
      exact ⟨hb_bim, hcomm, hb_nrd⟩
    · rintro ⟨hb_bim, hcomm, hb_nrd⟩
      have hbS : b ∈ Shell := (Set.Finite.mem_toFinset _).mpr ⟨hb_bim, hb_nrd⟩
      refine ⟨⟨hb_bim, hb_nrd⟩, ?_⟩
      have hs1_eq : split1 b = δ₁ * b := by
        have h := h2s1 b; rw [← hcomm, ← two_smul ℚ] at h
        have h' := congrArg ((2 : ℚ)⁻¹ • ·) h
        simpa [smul_smul] using h'
      have h1 := (hn1_spec b hbS).1
      rw [hs1_eq, qnrd_mul, hδ₁_qn, ← hD_natAbs, hb_nrd] at h1
      have hns := nrdScaleN_ne_zero C e₁.1 e₂.1
      have h2 : nrdScaleN C e₁.1 e₂.1 * ((m * D.natAbs : ℕ) : ℚ) =
          nrdScaleN C e₁.1 e₂.1 * (n1Of b : ℚ) := by push_cast; linarith
      exact_mod_cast (mul_left_cancel₀ hns h2).symm
  -- Fiber `n₁ = 0` equals `if p ∣ m then AntiIntertwineSet (m / p) else 0`.
  have hfib_zero : (Shell.filter (fun b ↦ n1Of b = 0)).card =
      if p ∣ m then (AntiIntertwineSet C hD_fund e₁ e₂ (m / p)).ncard else 0 := by
    by_cases hpm : p ∣ m
    · rw [ite_eq_left hpm, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun ⟨b, hb⟩ ↦
            ⟨b * qinv α₂, ?_⟩
          invFun := fun ⟨c₂, hc₂⟩ ↦
            ⟨c₂ * α₂, ?_⟩
          left_inv := fun ⟨b, _⟩ ↦ Subtype.ext (by dsimp only; rw [mul_assoc, qinv_mul hα₂_ne, mul_one])
          right_inv := fun ⟨c₂, _⟩ ↦ Subtype.ext (by dsimp only; rw [mul_assoc, mul_qinv hα₂_ne, mul_one]) }
      · simp only [Finset.mem_coe, Finset.mem_filter, Shell, Set.Finite.mem_toFinset] at hb
        obtain ⟨⟨hb_bim, hb_nrd⟩, hn1_eq⟩ := hb
        have hbS : b ∈ Shell := (Set.Finite.mem_toFinset _).mpr ⟨hb_bim, hb_nrd⟩
        have hs1_qn0 : qnrd (split1 b) = 0 := by
          rw [(hn1_spec b hbS).1, hn1_eq, Nat.cast_zero, mul_zero]
        have hs1_0 : split1 b = 0 := by
          by_contra hne; exact (MassFormula.qnrd_pos C.hc₁ C.hc₃ hne).ne' hs1_qn0
        have hanti : δ₁ * b = -b * δ₂ := by
          have h := h2s1 b; rw [hs1_0, smul_zero] at h
          have : δ₁ * b = -(b * δ₂) := eq_neg_of_add_eq_zero_left h.symm
          simpa [neg_mul] using this
        obtain ⟨hm1, hm2⟩ := mul_qinv_alElem_mem_bimodN_of_p_dvd C hb_bim hb_nrd hpm
        refine ⟨hm1, ?_, hm2⟩
        rw [mul_assoc, qinv_mul hα₂_ne, mul_one]; exact hanti
      · simp only [Finset.mem_coe, Finset.mem_filter, Shell, Set.Finite.mem_toFinset]
        obtain ⟨hc₂_bim, hc₂_anti, hc₂_nrd⟩ := hc₂
        have hb_bim : c₂ * α₂ ∈ bimodN C e₁.1 e₂.1 := bimodN_mul C hc₂_bim (alElem_mem_bimodN C e₂.1)
        have hb_nrd : qnrd (c₂ * α₂) = nrdScaleN C e₁.1 e₂.1 * (m : ℚ) := by
          rw [qnrd_mul, hc₂_nrd, qnrd_alElem_eq C e₂.1]
          have hmp : ((p : ℚ) * ((m / p : ℕ) : ℚ)) = (m : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' hpm
          calc nrdScaleN C e₁.1 (alPerm C e₂.1) * ((m / p : ℕ) : ℚ) *
                ((p : ℚ) * nrdScaleN C (alPerm C e₂.1) e₂.1)
              = (nrdScaleN C e₁.1 (alPerm C e₂.1) * nrdScaleN C (alPerm C e₂.1) e₂.1) *
                  ((p : ℚ) * ((m / p : ℕ) : ℚ)) := by ring
            _ = nrdScaleN C e₁.1 e₂.1 * (m : ℚ) := by rw [nrdScaleN_mul, hmp]
        have hbS : c₂ * α₂ ∈ Shell := (Set.Finite.mem_toFinset _).mpr ⟨hb_bim, hb_nrd⟩
        refine ⟨⟨hb_bim, hb_nrd⟩, ?_⟩
        have hs1_0 : split1 (c₂ * α₂) = 0 := by
          have h := h2s1 (c₂ * α₂)
          rw [hc₂_anti, neg_mul, neg_add_cancel] at h
          have h' := congrArg ((2 : ℚ)⁻¹ • ·) h
          simpa [smul_smul] using h'
        have h1 := (hn1_spec (c₂ * α₂) hbS).1
        rw [hs1_0, show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at h1
        have h0 : (n1Of (c₂ * α₂) : ℚ) = 0 :=
          (mul_eq_zero.mp h1.symm).resolve_left (nrdScaleN_ne_zero C e₁.1 e₂.1)
        exact_mod_cast h0
    · rw [ite_eq_right hpm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hn1_eq
      have hpdvd := (hn1_spec b hb).2.2
      rw [hn1_eq, Nat.sub_zero] at hpdvd
      rcases (hp_prime C).dvd_mul.mp hpdvd with h | h
      · exact hpm h
      · have : Fact p.Prime := ⟨hp_prime C⟩
        have hpD : (p : ℤ) ∣ D := by
          have := Int.natCast_dvd_natCast.mpr h
          exact Int.dvd_natAbs.mp this
        have h0 : jacobiSym D p = 0 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hpD
        omega
  -- Shared inverse recovery helper for interior pairs `(x₁, x₂)`.
  have hinv_recover : ∀ (x₁ x₂ : ℍ[ℚ, c₁, 0, c₃]),
      δ₁ * x₁ = x₁ * δ₂ → δ₁ * (x₂ * α₂) = -(x₂ * α₂) * δ₂ →
      let b := -(((D.natAbs : ℚ)⁻¹ : ℚ) • (δ₁ * (x₁ + x₂ * α₂)))
      split1 b = x₁ ∧ split2' b = x₂ * α₂ := by
    intro x₁ x₂ hx₁_comm hx₂_anti b
    have hδ₁b : δ₁ * b = x₁ + x₂ * α₂ := by
      dsimp only [b]
      rw [mul_neg, Algebra.mul_smul_comm, ← mul_assoc, hδ₁_sq,
        QuaternionAlgebra.coe_mul_eq_smul, smul_smul, hD_natAbs]
      have hDne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
      have h1 : (-(D : ℚ))⁻¹ * (D : ℚ) = -1 := by field_simp [hDne]
      rw [h1, neg_one_smul, neg_neg]
    have hbδ₂ : b * δ₂ = x₁ - x₂ * α₂ := by
      have h3 : (x₂ * α₂) * δ₂ = -(δ₁ * (x₂ * α₂)) := by
        have := congrArg Neg.neg hx₂_anti; simpa [neg_mul] using this.symm
      have h1 : δ₁ * (b * δ₂) = δ₁ * (x₁ - x₂ * α₂) := by
        calc δ₁ * (b * δ₂) = (δ₁ * b) * δ₂ := by rw [mul_assoc]
          _ = (x₁ + x₂ * α₂) * δ₂ := by rw [hδ₁b]
          _ = x₁ * δ₂ + (x₂ * α₂) * δ₂ := add_mul _ _ _
          _ = δ₁ * x₁ + -(δ₁ * (x₂ * α₂)) := by rw [← hx₁_comm, h3]
          _ = δ₁ * (x₁ - x₂ * α₂) := by rw [mul_sub, sub_eq_add_neg]
      have h2 := congrArg (qinv δ₁ * ·) h1
      have hqδ : qinv δ₁ * δ₁ = 1 := qinv_mul hδ₁_ne
      calc b * δ₂ = (qinv δ₁ * δ₁) * (b * δ₂) := by rw [hqδ, one_mul]
        _ = qinv δ₁ * (δ₁ * (b * δ₂)) := by rw [mul_assoc]
        _ = qinv δ₁ * (δ₁ * (x₁ - x₂ * α₂)) := h2
        _ = (qinv δ₁ * δ₁) * (x₁ - x₂ * α₂) := by rw [← mul_assoc]
        _ = x₁ - x₂ * α₂ := by rw [hqδ, one_mul]
    refine ⟨?_, ?_⟩
    · have h := h2s1 b; rw [hδ₁b, hbδ₂] at h
      have h' : (2 : ℚ) • split1 b = (2 : ℚ) • x₁ := by rw [h, two_smul]; abel
      have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'
      simpa [smul_smul] using h''
    · have h := h2s2 b; rw [hδ₁b, hbδ₂] at h
      have h' : (2 : ℚ) • split2' b = (2 : ℚ) • (x₂ * α₂) := by rw [h, two_smul]; abel
      have h'' := congrArg ((2 : ℚ)⁻¹ • ·) h'
      simpa [smul_smul] using h''
  -- Interior fibers `n₁ ∈ Icc 1 (m |D| - 1)` with `p ∣ m |D| - n₁` biject onto `GluingSetN n₁ n₂`.
  have hfib_int : ∀ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
      (Shell.filter (fun b ↦ n1Of b = n₁)).card =
        (GluingSetN C hD_fund e₁ e₂ n₁ ((m * D.natAbs - n₁) / p)).ncard := by
    intro n₁ hn₁
    obtain ⟨hn₁_Icc, hpdvd⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hn₁_lo, hn₁_hi⟩ := Finset.mem_Icc.mp hn₁_Icc
    let n₂ := (m * D.natAbs - n₁) / p
    have hn12 : n₁ + p * n₂ = m * D.natAbs := by
      have hmul : p * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hpdvd
      omega
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨(split1 b, split2' b * qinv α₂), ?_⟩
        invFun := fun ⟨⟨c₁, c₂⟩, hpair⟩ ↦
          ⟨-(((D.natAbs : ℚ)⁻¹ : ℚ) • (δ₁ * (c₁ + c₂ * α₂))), ?_⟩
        left_inv := fun ⟨b, _⟩ ↦ Subtype.ext <| by
          dsimp only
          rw [mul_assoc, qinv_mul hα₂_ne, mul_one, hsum_split, ← mul_assoc, hδ₁_sq,
            QuaternionAlgebra.coe_mul_eq_smul, smul_smul, hD_natAbs]
          have hDne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
          have h1 : (-(D : ℚ))⁻¹ * (D : ℚ) = -1 := by field_simp [hDne]
          rw [h1, neg_one_smul, neg_neg]
        right_inv := fun ⟨⟨c₁, c₂⟩, ⟨hc₁, hc₂, _⟩⟩ ↦ Subtype.ext <| by
          dsimp only
          obtain ⟨hs1, hs2⟩ := hinv_recover c₁ c₂ hc₁.2.1 hc₂.2.1
          exact Prod.ext hs1 (by rw [hs2, mul_assoc, mul_qinv hα₂_ne, mul_one]) }
    · -- `toFun` lands in `GluingSetN n₁ n₂`
      simp only [Finset.mem_coe, Finset.mem_filter] at hb
      obtain ⟨hbS, hn1_eq⟩ := hb
      obtain ⟨hb_bim, hb_nrd⟩ := (Set.Finite.mem_toFinset _).mp hbS
      obtain ⟨n₁', n₂', hn₁', hc₂_mem, hn₂', hsum'⟩ := hnorms b hbS
      have hn₁_eq' : n₁' = n₁ := by
        have h1 := (hn1_spec b hbS).1
        rw [hn1_eq] at h1
        have h2 := hn₁'.symm.trans h1
        exact_mod_cast mul_left_cancel₀ (nrdScaleN_ne_zero C e₁.1 e₂.1) h2
      have hn₂_eq' : n₂' = n₂ := by
        subst hn₁_eq'
        have : p * n₂' = p * n₂ := by omega
        exact mul_left_cancel₀ (hp_ne_zero C) this
      refine ⟨⟨hs1_mem b hb_bim, hcomm_s1 b, hn₁_eq' ▸ hn₁'⟩,
        ⟨hc₂_mem, ?_, by rwa [hn₂_eq'] at hn₂'⟩, ?_⟩
      · rw [mul_assoc, qinv_mul hα₂_ne, mul_one]; exact hanti_s2 b
      · rw [mul_assoc, qinv_mul hα₂_ne, mul_one, hsum_split, ← mul_assoc, hδ₁_sq]
        refine mem_rmul.mpr ⟨-b, (bimodN C e₁.1 e₂.1).neg_mem hb_bim, ?_⟩
        rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul, hD_natAbs,
          neg_smul, smul_neg, neg_neg]
    · -- `invFun` lands in `Shell.filter (n1Of = n₁)`
      obtain ⟨hc₁, hc₂, hglue⟩ := hpair
      let b := -(((D.natAbs : ℚ)⁻¹ : ℚ) • (δ₁ * (c₁ + c₂ * α₂)))
      obtain ⟨b', hb'_bim, hb'_eq⟩ := mem_rmul.mp hglue
      have hb_eq : b = -b' := by
        dsimp only [b]
        rw [← hb'_eq, QuaternionAlgebra.mul_coe_eq_smul, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne'), one_smul]
      have hb_bim : b ∈ bimodN C e₁.1 e₂.1 := hb_eq ▸ (bimodN C e₁.1 e₂.1).neg_mem hb'_bim
      obtain ⟨hs1_b, hs2_b⟩ := hinv_recover c₁ c₂ hc₁.2.1 hc₂.2.1
      have hb_nrd : qnrd b = nrdScaleN C e₁.1 e₂.1 * (m : ℚ) := by
        have hq := horth b
        rw [hs1_b, hs2_b, hc₁.2.2, qnrd_mul, hc₂.2.2, qnrd_alElem_eq C e₂.1] at hq
        have hDne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
        have hrhs : nrdScaleN C e₁.1 e₂.1 * (n₁ : ℚ) +
            nrdScaleN C e₁.1 (alPerm C e₂.1) * (n₂ : ℚ) * ((p : ℚ) * nrdScaleN C (alPerm C e₂.1) e₂.1) =
            (D.natAbs : ℚ) * (nrdScaleN C e₁.1 e₂.1 * (m : ℚ)) := by
          have h1 : nrdScaleN C e₁.1 (alPerm C e₂.1) * (n₂ : ℚ) *
              ((p : ℚ) * nrdScaleN C (alPerm C e₂.1) e₂.1) =
              nrdScaleN C e₁.1 e₂.1 * ((p : ℚ) * (n₂ : ℚ)) := by
            calc _ = (nrdScaleN C e₁.1 (alPerm C e₂.1) * nrdScaleN C (alPerm C e₂.1) e₂.1) *
                  ((p : ℚ) * (n₂ : ℚ)) := by ring
              _ = _ := by rw [nrdScaleN_mul]
          rw [h1]
          have h12q : (n₁ : ℚ) + (p : ℚ) * (n₂ : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by
            exact_mod_cast hn12
          calc nrdScaleN C e₁.1 e₂.1 * (n₁ : ℚ) + nrdScaleN C e₁.1 e₂.1 * ((p : ℚ) * (n₂ : ℚ))
              = nrdScaleN C e₁.1 e₂.1 * ((n₁ : ℚ) + (p : ℚ) * (n₂ : ℚ)) := by ring
            _ = nrdScaleN C e₁.1 e₂.1 * ((m : ℚ) * (D.natAbs : ℚ)) := by rw [h12q]
            _ = (D.natAbs : ℚ) * (nrdScaleN C e₁.1 e₂.1 * (m : ℚ)) := by ring
        exact mul_left_cancel₀ hDne (hq.symm.trans hrhs)
      have hbS : b ∈ Shell := (Set.Finite.mem_toFinset _).mpr ⟨hb_bim, hb_nrd⟩
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      have h1 := (hn1_spec b hbS).1
      rw [hs1_b, hc₁.2.2] at h1
      exact_mod_cast (mul_left_cancel₀ (nrdScaleN_ne_zero C e₁.1 e₂.1) h1).symm
  rw [hfib_top, hfib_zero, Finset.sum_congr rfl hfib_int]

end IntertwiningAndSplitting

/-! ## Section 4: Coordinate-free genus congruences for `CW` -/

section CWGenusCongruences

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- **Universal determinant identity for traceless anticommuting `2×2` matrices**:
if `W = !![a, b; c, -a]` and `Z = !![x, y; w, -x]` satisfy `2 a x + b w + c y = 0`
(the `(0, 0)` entry of `W Z + Z W = 0`), then
`b² (-det Z) = (b x - a y)² + (det W) y²` and `c² (-det Z) = (c x - a w)² + (det W) w²`. -/
theorem traceless_anticomm_det_identity {R : Type*} [CommRing R] (a b c x y w : R)
    (hanti : 2 * a * x + b * w + c * y = 0) :
    b ^ 2 * (x ^ 2 + y * w) = (b * x - a * y) ^ 2 + (-a ^ 2 - b * c) * y ^ 2 ∧
    c ^ 2 * (x ^ 2 + y * w) = (c * x - a * w) ^ 2 + (-a ^ 2 - b * c) * w ^ 2 := by
  constructor
  · linear_combination b * y * hanti
  · linear_combination c * w * hanti

/-- Extract traceless-anticommutation hypotheses from `W.trace = 0`, `Z.trace = 0`, `W * Z + Z * W = 0`. -/
theorem traceless_anticomm_entries {R : Type*} [CommRing R]
    (W Z : Matrix (Fin 2) (Fin 2) R)
    (hWtr : W.trace = 0) (hZtr : Z.trace = 0) (hWZ : W * Z + Z * W = 0) :
    W.det = -(W 0 0) ^ 2 - W 0 1 * W 1 0 ∧
    Z.det = -(Z 0 0) ^ 2 - Z 0 1 * Z 1 0 ∧
    2 * W 0 0 * Z 0 0 + W 0 1 * Z 1 0 + W 1 0 * Z 0 1 = 0 := by
  have hW11 : W 1 1 = -W 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hWtr)
  have hZ11 : Z 1 1 = -Z 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hZtr)
  have h00 := congrFun (congrFun hWZ 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two, hW11]; ring
  · rw [Matrix.det_fin_two, hZ11]; ring
  · linear_combination h00

/-- For any representative `I_W` of `CW`, there exists `z ∈ C.O i₀` (`i₀ = baseEmb.1`) with
`trdZ z = 0`, `nrdZ z = p * Ideal.absNorm I_W.1`, and `z * δ₀ = -δ₀ * z`. -/
theorem exists_traceless_anticomm_for_CW {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hjac : jacobiSym D p = -1)
    (I_W : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hIW : ClassGroup.mk0 I_W = CW C hD_neg hD_fund hjac) :
    let e₀ := baseEmb C hD_neg hD_fund hjac
    let δ₀ := (embRep C hD_fund.emod_four_eq_zero_or_one e₀).1 ⟨0, 1⟩
    ∃ z : C.O e₀.1, trdZ z = 0 ∧
      nrdZ z = (p : ℤ) * (Ideal.absNorm I_W.1 : ℤ) ∧
      (z : ℍ[ℚ, c₁, 0, c₃]) * δ₀ = -δ₀ * (z : ℍ[ℚ, c₁, 0, c₃]) := by
  intro e₀ δ₀
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₀ := embRep C hd e₀
  obtain ⟨k, g₀, hg₀, hL₀⟩ := exists_embIdealMulOK_eq_rmul C hD_neg hD_fund e₀.1 φ₀ I_W
  have hact : mkEmbClass C hd k
      ⟨conjAlgHom g₀ hg₀ φ₀.1,
        isOptimalEmb_of_embIdealMulOK_eq_rmul C hD_neg hD_fund hg₀ hL₀⟩ =
      mkEmbClass C hd (alPerm C e₀.1) (conjOptEmb C hd (alPerm C e₀.1) (alEmb C hd e₀.1 φ₀)) := by
    rw [← clKAct_mk0_eq_of_rmul C hD_neg hD_fund φ₀ I_W hg₀ hL₀, hIW, mkEmbClass_embRep]
    dsimp only [e₀, hd, φ₀]
    rw [clKAct_CW_baseEmb, alAct_conjEmbClass, ← conjEmbClass_mk, ← alAct_mk, mkEmbClass_embRep]
  have hk : k = alPerm C e₀.1 := congrArg Sigma.fst hact
  subst hk
  obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp hact
  set uH : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O (alPerm C e₀.1)) : ℍ[ℚ, c₁, 0, c₃])
  have hu_qnrd : qnrd uH ≠ 0 := by rw [C.nrd_unit (alPerm C e₀.1) u]; exact one_ne_zero
  set g : ℍ[ℚ, c₁, 0, c₃] := uH * g₀
  have hg_qnrd : qnrd g ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hu_qnrd hg₀
  have hL : embIdealMulOK C e₀.1 φ₀.1 I_W.1 = rmul (C.I (alPerm C e₀.1)) g := by
    rw [hL₀]
    calc rmul (C.I (alPerm C e₀.1)) g₀
        = rmul (rmul (C.I (alPerm C e₀.1)) uH) g₀ := by rw [rmul_unit (C.right_order (alPerm C e₀.1)) u]
      _ = rmul (C.I (alPerm C e₀.1)) g := rmul_rmul _ _ _
  have hIW_ne : I_W.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I_W.2
  obtain ⟨hg_bim, hg_norm⟩ := qnrd_of_embIdealMulOK_eq_rmul C hD_neg hD_fund hIW_ne hg_qnrd hL
  let α := alElem C e₀.1
  have hα_ne := qnrd_alElem_ne_zero C e₀.1
  set zH : ℍ[ℚ, c₁, 0, c₃] := adjN C (alPerm C e₀.1) e₀.1 α * g
  have hz_O : zH ∈ C.O e₀.1 := by
    change zH ∈ (C.O e₀.1).toAddSubgroup
    rw [← bimodN_self C e₀.1]
    exact bimodN_mul C (adjN_mem_bimodN C (alElem_mem_bimodN C e₀.1)) hg_bim
  -- `adjN α = p • qinv α`, so `zH` conjugates `δ₀` to `-δ₀`.
  have hadj_eq : adjN C (alPerm C e₀.1) e₀.1 α = (p : ℚ) • qinv α := by
    simp only [adjN, qinv, smul_smul]
    rw [qnrd_alElem_eq C e₀.1]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
    have hns := nrdScaleN_ne_zero C (alPerm C e₀.1) e₀.1
    congr 1; field_simp [hp0, hns]
  have hconj_g : g * δ₀ * qinv g = -(α * δ₀ * qinv α) := by
    have hz := congrFun (congrArg (fun ψ : OptEmb (C.O (alPerm C e₀.1)) D hd ↦ (ψ.1 : _ → _)) hu) ⟨0, 1⟩
    have hconj : conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp [conjK]
    have hmul := congrFun (congrArg DFunLike.coe (conjAlgHom_mul hu_qnrd hg₀ φ₀.1)) ⟨0, 1⟩
    change uH * (g₀ * δ₀ * qinv g₀) * qinv uH = α * φ₀.1 (conjK D ⟨0, 1⟩) * qinv α at hz
    have hz' : g * δ₀ * qinv g = α * φ₀.1 (conjK D ⟨0, 1⟩) * qinv α := hmul.trans hz
    rw [hconj, map_neg, mul_neg, neg_mul] at hz'
    exact hz'
  have hz_anti : zH * δ₀ = -δ₀ * zH := by
    have h1 : (qinv α * g) * δ₀ = -δ₀ * (qinv α * g) := by
      calc (qinv α * g) * δ₀
          = qinv α * (g * δ₀ * qinv g) * g := by simp only [mul_assoc, qinv_mul hg_qnrd, mul_one]
        _ = qinv α * (-(α * δ₀ * qinv α)) * g := by rw [hconj_g]
        _ = -(qinv α * α) * δ₀ * (qinv α * g) := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = -δ₀ * (qinv α * g) := by rw [qinv_mul hα_ne, neg_one_mul]
    simp only [zH, hadj_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1]
  -- Anticommutation with nonzero pure-imaginary `δ₀` forces `zH.re = 0`.
  have hz_re : zH.re = 0 := by
    obtain ⟨_, hδ_re, _, _, _, hδ_ne⟩ := delta_mem_and_props C hD_neg hd φ₀
    change δ₀.re = 0 at hδ_re
    change qnrd δ₀ ≠ 0 at hδ_ne
    have h0 : zH * δ₀ + δ₀ * zH = 0 := by rw [hz_anti]; simp
    have hI := congrArg QuaternionAlgebra.imI h0
    have hJ := congrArg QuaternionAlgebra.imJ h0
    have hK := congrArg QuaternionAlgebra.imK h0
    simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero,
      hδ_re] at hI hJ hK
    have hI' : (2 * zH.re) * δ₀.imI = 0 := by linarith
    have hJ' : (2 * zH.re) * δ₀.imJ = 0 := by linarith
    have hK' : (2 * zH.re) * δ₀.imK = 0 := by linarith
    have him_ne : δ₀.imI ≠ 0 ∨ δ₀.imJ ≠ 0 ∨ δ₀.imK ≠ 0 := by
      by_contra hall; push Not at hall
      have hδ0 : δ₀ = 0 := by ext <;> simp [hδ_re, hall.1, hall.2.1, hall.2.2]
      exact hδ_ne (by rw [hδ0]; simp [qnrd])
    have h2re : 2 * zH.re = 0 := by
      rcases him_ne with h | h | h
      · exact (mul_eq_zero.mp hI').resolve_right h
      · exact (mul_eq_zero.mp hJ').resolve_right h
      · exact (mul_eq_zero.mp hK').resolve_right h
    linarith
  have hz_trd : trdZ (⟨zH, hz_O⟩ : C.O e₀.1) = 0 := by
    have hq : ((trdZ (⟨zH, hz_O⟩ : C.O e₀.1) : ℤ) : ℚ) = 0 := by
      rw [(classList_intOrder C e₀.1).trdZ_cast]; change 2 * zH.re = 0; rw [hz_re]; ring
    exact_mod_cast hq
  have hz_nrd : nrdZ (⟨zH, hz_O⟩ : C.O e₀.1) = (p : ℤ) * (Ideal.absNorm I_W.1 : ℤ) := by
    have hq : ((nrdZ (⟨zH, hz_O⟩ : C.O e₀.1) : ℤ) : ℚ) = ((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ) : ℚ) := by
      rw [(classList_intOrder C e₀.1).nrdZ_cast]
      change qnrd (adjN C (alPerm C e₀.1) e₀.1 α * g) = _
      rw [qnrd_mul, qnrd_adjN, qnrd_alElem_eq C e₀.1, hg_norm]
      have hns := nrdScaleN_ne_zero C (alPerm C e₀.1) e₀.1
      push_cast; field_simp [hns]
    exact_mod_cast hq
  exact ⟨⟨zH, hz_O⟩, hz_trd, hz_nrd, hz_anti⟩

/-- **Odd-prime genus congruence for `CW`**: for every odd prime `q ≠ p` with `q ∣ D.natAbs` and
`¬ q² ∣ D.natAbs`, and every `I_W` in class `CW`, `-(p * Ideal.absNorm I_W.1)` is a square mod `q`. -/
theorem cw_odd_prime_isSquare {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hjac : jacobiSym D p = -1)
    {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqD : q ∣ D.natAbs) (hq2D : ¬ q ^ 2 ∣ D.natAbs)
    (I_W : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hIW : ClassGroup.mk0 I_W = CW C hD_neg hD_fund hjac) :
    IsSquare (-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  let e₀ := baseEmb C hD_neg hD_fund hjac
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₀ := embRep C hd e₀
  have hO := classList_intOrder C e₀.1
  obtain ⟨z, hz_tr, hz_nr, hz_anti⟩ := exists_traceless_anticomm_for_CW C hD_neg hD_fund hjac I_W hIW
  obtain ⟨hδ_mem, hδ_re, hδ_qn, _, _, _⟩ := delta_mem_and_props C hD_neg hd φ₀
  let δO : C.O e₀.1 := ⟨φ₀.1 ⟨0, 1⟩, hδ_mem⟩
  have hδ_tr : trdZ δO = 0 := by
    have hq' : ((trdZ δO : ℤ) : ℚ) = 0 := by
      rw [hO.trdZ_cast]; change 2 * (φ₀.1 ⟨0, 1⟩).re = 0; rw [hδ_re]; ring
    exact_mod_cast hq'
  have hδ_nr : nrdZ δO = -D := by
    have hq' : ((nrdZ δO : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by
      rw [hO.nrdZ_cast]; change qnrd (φ₀.1 ⟨0, 1⟩) = _; rw [hδ_qn]; push_cast; rfl
    exact_mod_cast hq'
  obtain ⟨Mq⟩ := exists_matrixUnitsPow_of_glue (C.glue e₀.1 e₀.1) (C.n_glue_diag e₀.1)
    (C.latt_glue_diag e₀.1) (C.star_mem e₀.1) hq hqp 1
  rw [pow_one] at Mq
  let ρ := matRepOfMatrixUnits hO hq.pos Mq
  set W := ρ δO
  set Z := ρ z
  have hWtr : W.trace = 0 := by
    rw [trace_matRepOfMatrixUnits, hδ_tr, Int.cast_zero]
  have hZtr : Z.trace = 0 := by
    rw [trace_matRepOfMatrixUnits, hz_tr, Int.cast_zero]
  have hWZ : W * Z + Z * W = 0 := by
    rw [← map_mul, ← map_mul, ← map_add]
    have h0 : δO * z + z * δO = 0 := Subtype.ext <| by
      change φ₀.1 ⟨0, 1⟩ * (z : ℍ[ℚ, c₁, 0, c₃]) + (z : ℍ[ℚ, c₁, 0, c₃]) * φ₀.1 ⟨0, 1⟩ = 0
      rw [hz_anti, neg_mul]; exact add_neg_cancel _
    rw [h0, map_zero]
  have hWdet : W.det = 0 := by
    rw [det_matRepOfMatrixUnits, hδ_nr, Int.cast_neg, neg_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqD)
  have hZdet : Z.det = ((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ) : ZMod q) := by
    rw [det_matRepOfMatrixUnits, hz_nr]; push_cast; rfl
  obtain ⟨hWd, hZd, hanti_e⟩ := traceless_anticomm_entries W Z hWtr hZtr hWZ
  obtain ⟨hid_b, hid_c⟩ := traceless_anticomm_det_identity
    (W 0 0) (W 0 1) (W 1 0) (Z 0 0) (Z 0 1) (Z 1 0) hanti_e
  have hnegZ : Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = -((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ) : ZMod q) := by
    rw [← hZdet, hZd]; ring
  have hWdet' : -(W 0 0) ^ 2 - W 0 1 * W 1 0 = 0 := hWd.symm.trans hWdet
  rw [hnegZ, hWdet', zero_mul, add_zero] at hid_b hid_c
  -- `W 0 1 ≠ 0 ∨ W 1 0 ≠ 0`, since otherwise `W = 0`, contradicting `¬ q² ∣ D.natAbs`.
  have hne : W 0 1 ≠ 0 ∨ W 1 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have ha0 : W 0 0 = 0 := by
      rw [hall.1, zero_mul, sub_zero, neg_eq_zero] at hWdet'
      exact sq_eq_zero_iff.mp hWdet'
    have hW11 : W 1 1 = 0 := by
      have : W 0 0 + W 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hWtr
      rw [ha0, zero_add] at this; exact this
    have hW0 : W = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [ha0, hall.1, hall.2, hW11]
    have hres0 : toRes (C.O e₀.1) q δO = 0 := (matRepOfMatrixUnits_eq_zero_iff hO hq.pos Mq δO).mp hW0
    obtain ⟨w, hw⟩ := toRes_eq_zero_iff.mp hres0
    have hq2_dvd : (q : ℤ) ^ 2 ∣ -D := by
      rw [← hδ_nr, hw]
      have hnr_w : nrdZ ((q : C.O e₀.1) * w) = (q : ℤ) ^ 2 * nrdZ w := by
        have h1 : ((nrdZ ((q : C.O e₀.1) * w) : ℤ) : ℚ) = (((q : ℤ) ^ 2 * nrdZ w : ℤ) : ℚ) := by
          rw [hO.nrdZ_cast, Subring.coe_mul, Subring.coe_natCast, qnrd_mul, ← hO.nrdZ_cast w,
            show qnrd ((q : ℕ) : ℍ[ℚ, c₁, 0, c₃]) = (q : ℚ) ^ 2 by simp [qnrd]]
          push_cast; ring
        exact_mod_cast h1
      rw [hnr_w]; exact dvd_mul_right _ _
    have hnat : q ^ 2 ∣ D.natAbs := by
      have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (-D).natAbs := Int.dvd_natAbs.mpr (by simpa using hq2_dvd)
      rw [Int.natAbs_neg] at h1
      exact Int.natCast_dvd_natCast.mp h1
    exact hq2D hnat
  rcases hne with hb | hc
  · refine ⟨(W 0 1 * Z 0 0 - W 0 0 * Z 0 1) * (W 0 1)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, ← hid_b]
    field_simp [hb]
  · refine ⟨(W 1 0 * Z 0 0 - W 0 0 * Z 1 0) * (W 1 0)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, ← hid_c]
    field_simp [hc]

/-- **Even-prime genus congruence for `CW`**: for `P ∈ {-4, 8, -8}` with `D = P * D'`, `D' % 4 = 1`,
and `I_W` in class `CW` of odd norm, `a := p * Ideal.absNorm I_W.1` satisfies the exact congruence
mod 4 or mod 8 (`a ≡ 3 (4)` for `P = -4`; `a ≡ 1, 7 (8)` for `P = 8`; `a ≡ 5, 7 (8)` for `P = -8`). -/
theorem cw_even_prime_congr {D P D' : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hjac : jacobiSym D p = -1)
    (hP_cases : P = -4 ∨ P = 8 ∨ P = -8) (hPD' : D = P * D') (hD'_mod4 : D' % 4 = 1)
    (I_W : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hIW : ClassGroup.mk0 I_W = CW C hD_neg hD_fund hjac)
    (hIW_odd : Odd (Ideal.absNorm I_W.1)) :
    let a : ℤ := (p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)
    (P = -4 → a % 4 = 3) ∧
    (P = 8 → a % 8 = 1 ∨ a % 8 = 7) ∧
    (P = -8 → a % 8 = 5 ∨ a % 8 = 7) := by
  intro a
  let e₀ := baseEmb C hD_neg hD_fund hjac
  let hd := hD_fund.emod_four_eq_zero_or_one
  let φ₀ := embRep C hd e₀
  have hO := classList_intOrder C e₀.1
  obtain ⟨z, hz_tr, hz_nr, hz_anti⟩ := exists_traceless_anticomm_for_CW C hD_neg hD_fund hjac I_W hIW
  -- Since `4 ∣ D`, `δ' := φ₀ ⟨0, 1/2⟩` lies in `C.O e₀.1` with `trdZ δ' = 0`, `nrdZ δ' = -(D / 4)`.
  have h4D : (4 : ℤ) ∣ D := by
    rw [hPD']
    rcases hP_cases with rfl | rfl | rfl <;> [exact ⟨-D', by ring⟩; exact ⟨2 * D', by ring⟩; exact ⟨-2 * D', by ring⟩]
  obtain ⟨d₀, hd₀⟩ := h4D
  have hhalf_sub : (⟨0, (1 / 2 : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ toSubalgebra D hd := by
    rw [mem_toSubalgebra_iff]
    refine ⟨-2 * d₀, 1, ?_⟩
    have hDq : (D : ℚ) = 4 * (d₀ : ℚ) := by exact_mod_cast hd₀
    rw [← Int.cast_smul_eq_zsmul ℚ, one_zsmul]
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
        generator_re, smul_eq_mul, mul_one]; push_cast; linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
        generator_im, smul_eq_mul, mul_zero, zero_add]
  let δ'O : C.O e₀.1 := ⟨φ₀.1 ⟨0, 1 / 2⟩, (φ₀.2 _).mpr hhalf_sub⟩
  have h2δ' : (2 : ℚ) • (δ'O : ℍ[ℚ, c₁, 0, c₃]) = φ₀.1 ⟨0, 1⟩ := by
    rw [← map_smul]; congr 1; ext <;> simp
  have hδ'_tr : trdZ δ'O = 0 := by
    obtain ⟨_, hδ_re, _, _, _, _⟩ := delta_mem_and_props C hD_neg hd φ₀
    have hq' : ((trdZ δ'O : ℤ) : ℚ) = 0 := by
      rw [hO.trdZ_cast]
      have hre : 2 * (δ'O : ℍ[ℚ, c₁, 0, c₃]).re = (φ₀.1 ⟨0, 1⟩).re := by
        simpa [QuaternionAlgebra.re_smul] using congrArg QuaternionAlgebra.re h2δ'
      rw [hre, hδ_re]
    exact_mod_cast hq'
  have hδ'_nr : nrdZ δ'O = -d₀ := by
    obtain ⟨_, _, hδ_qn, _, _, _⟩ := delta_mem_and_props C hD_neg hd φ₀
    have hDq : (D : ℚ) = 4 * (d₀ : ℚ) := by exact_mod_cast hd₀
    have hq' : ((nrdZ δ'O : ℤ) : ℚ) = ((-d₀ : ℤ) : ℚ) := by
      rw [hO.nrdZ_cast]
      have h4 := congrArg qnrd h2δ'
      rw [qnrd_smul, hδ_qn] at h4
      push_cast; linarith
    exact_mod_cast hq'
  have hδ'_anti : δ'O * z + z * δ'O = 0 := Subtype.ext <| by
    change (δ'O : ℍ[ℚ, c₁, 0, c₃]) * (z : ℍ[ℚ, c₁, 0, c₃]) +
      (z : ℍ[ℚ, c₁, 0, c₃]) * (δ'O : ℍ[ℚ, c₁, 0, c₃]) = 0
    have h2 : (2 : ℚ) • ((δ'O : ℍ[ℚ, c₁, 0, c₃]) * (z : ℍ[ℚ, c₁, 0, c₃]) +
        (z : ℍ[ℚ, c₁, 0, c₃]) * (δ'O : ℍ[ℚ, c₁, 0, c₃])) = 0 := by
      rw [smul_add, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, h2δ']
      change φ₀.1 ⟨0, 1⟩ * (z : ℍ[ℚ, c₁, 0, c₃]) + (z : ℍ[ℚ, c₁, 0, c₃]) * φ₀.1 ⟨0, 1⟩ = 0
      rw [hz_anti, neg_mul]; exact add_neg_cancel _
    have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
    simpa [smul_smul] using h3
  -- Obtain matrix units mod `8 = 2^3` (using `p ≠ 2`).
  obtain ⟨M8⟩ := exists_matrixUnitsPow_of_glue (C.glue e₀.1 e₀.1) (C.n_glue_diag e₀.1)
    (C.latt_glue_diag e₀.1) (C.star_mem e₀.1) Nat.prime_two (hp_ne_two C).symm 3
  rw [show (2 : ℕ) ^ 3 = 8 by decide] at M8
  let ρ := matRepOfMatrixUnits hO (by decide : 0 < 8) M8
  set W := ρ δ'O
  set Z := ρ z
  have hWtr : W.trace = 0 := by rw [trace_matRepOfMatrixUnits, hδ'_tr, Int.cast_zero]
  have hZtr : Z.trace = 0 := by rw [trace_matRepOfMatrixUnits, hz_tr, Int.cast_zero]
  have hWZ : W * Z + Z * W = 0 := by rw [← map_mul, ← map_mul, ← map_add, hδ'_anti, map_zero]
  have hWdet : W.det = ((-d₀ : ℤ) : ZMod 8) := by rw [det_matRepOfMatrixUnits, hδ'_nr]
  have hZdet : Z.det = (a : ZMod 8) := by rw [det_matRepOfMatrixUnits, hz_nr]
  obtain ⟨hWd, hZd, hanti_e⟩ := traceless_anticomm_entries W Z hWtr hZtr hWZ
  obtain ⟨hid_b, hid_c⟩ := traceless_anticomm_det_identity
    (W 0 0) (W 0 1) (W 1 0) (Z 0 0) (Z 0 1) (Z 1 0) hanti_e
  have hnegZ : Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = -(a : ZMod 8) := by rw [← hZdet, hZd]; ring
  have hWdet' : -(W 0 0) ^ 2 - W 0 1 * W 1 0 = ((-d₀ : ℤ) : ZMod 8) := hWd.symm.trans hWdet
  rw [hnegZ, hWdet'] at hid_b hid_c
  -- Tiny 1-variable `ZMod 8` lemmas (8 cases each — zero kernel bloat!).
  have hodd_a : Odd a := by
    obtain ⟨kp, hkp⟩ := (hp_prime C).odd_of_ne_two (hp_ne_two C)
    obtain ⟨kI, hkI⟩ := hIW_odd
    refine ⟨2 * (kp : ℤ) * (kI : ℤ) + (kp : ℤ) + (kI : ℤ), ?_⟩
    simp only [a, hkp, hkI]; push_cast; ring
  have ha_zmod8_odd : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
    have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      obtain ⟨r, hr⟩ := hodd_a; omega
    rw [← ZMod.intCast_mod a 8]
    rcases hmod with h | h | h | h <;> rw [show a % (8 : ℕ) = _ from h] <;> decide
  have hsq8 : ∀ x : ZMod 8, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide
  have hodd_or_even8 : ∀ x : ZMod 8, x ^ 2 = 1 ∨ (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6) := by decide
  have heven_mul8 : ∀ x y : ZMod 8,
      (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6) → (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) →
      x * y = 0 ∨ x * y = 4 := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hcheck1 : ∀ (d₈ a₈ s t : ZMod 8), -a₈ = s ^ 2 + d₈ * t ^ 2 →
      (a₈ = 1 ∨ a₈ = 3 ∨ a₈ = 5 ∨ a₈ = 7) →
      ((d₈ = 1 ∨ d₈ = 5) → a₈ = 3 ∨ a₈ = 7) ∧
      (d₈ = 6 → a₈ = 1 ∨ a₈ = 7) ∧
      (d₈ = 2 → a₈ = 5 ∨ a₈ = 7) := by
    intro d₈ a₈ s t heq ha_o
    have hs := hsq8 s; have ht := hsq8 t
    refine ⟨fun hd8 ↦ ?_, fun hd8 ↦ ?_, fun hd8 ↦ ?_⟩
    · rcases hd8 with rfl | rfl <;> rcases ha_o with rfl | rfl | rfl | rfl <;>
        rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;>
        (rw [hs, ht] at heq; first | exact absurd heq (by decide) | decide)
    · subst hd8; rcases ha_o with rfl | rfl | rfl | rfl <;>
        rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;>
        (rw [hs, ht] at heq; first | exact absurd heq (by decide) | decide)
    · subst hd8; rcases ha_o with rfl | rfl | rfl | rfl <;>
        rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;>
        (rw [hs, ht] at heq; first | exact absurd heq (by decide) | decide)
  have hmain : (((-d₀ : ℤ) : ZMod 8) = 1 ∨ ((-d₀ : ℤ) : ZMod 8) = 5 → (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 7) ∧
      (((-d₀ : ℤ) : ZMod 8) = 6 → (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 7) ∧
      (((-d₀ : ℤ) : ZMod 8) = 2 → (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7) := by
    rcases hodd_or_even8 (W 0 1) with hb1 | hbe
    · rw [hb1, one_mul] at hid_b; exact hcheck1 _ _ _ _ hid_b ha_zmod8_odd
    · rcases hodd_or_even8 (W 1 0) with hc1 | hce
      · rw [hc1, one_mul] at hid_c; exact hcheck1 _ _ _ _ hid_c ha_zmod8_odd
      · have hbc := heven_mul8 _ _ hbe hce
        have hu := hsq8 (W 0 0)
        have hbad : ((-d₀ : ℤ) : ZMod 8) ≠ 1 ∧ ((-d₀ : ℤ) : ZMod 8) ≠ 5 ∧
            ((-d₀ : ℤ) : ZMod 8) ≠ 6 ∧ ((-d₀ : ℤ) : ZMod 8) ≠ 2 := by
          rcases hu with hu | hu | hu <;> rcases hbc with hbc | hbc <;>
            (rw [hu, hbc] at hWdet'; rw [← hWdet']; decide)
        exact ⟨fun h ↦ by rcases h with h | h; exact absurd h hbad.1; exact absurd h hbad.2.1,
               fun h ↦ absurd h hbad.2.2.1, fun h ↦ absurd h hbad.2.2.2⟩
  have hcast_eq : ∀ r : ℤ, (a : ZMod 8) = (r : ZMod 8) → a % 8 = r % 8 := fun r h ↦
    (ZMod.intCast_eq_intCast_iff a r 8).mp h
  refine ⟨?_, ?_, ?_⟩
  · intro hP4
    have hd0_eq : -d₀ = D' := by rw [hP4] at hPD'; linarith
    have hd8 : ((-d₀ : ℤ) : ZMod 8) = 1 ∨ ((-d₀ : ℤ) : ZMod 8) = 5 := by
      have hm : (-d₀) % 8 = 1 ∨ (-d₀) % 8 = 5 := by omega
      rw [← ZMod.intCast_mod (-d₀) 8]
      rcases hm with h | h <;> rw [show (-d₀) % (8 : ℕ) = _ from h] <;> decide
    rcases hmain.1 hd8 with h3 | h7
    · have := hcast_eq 3 h3; omega
    · have := hcast_eq 7 h7; omega
  · intro hP8
    have hd0_eq : -d₀ = -2 * D' := by rw [hP8] at hPD'; linarith
    have hd8 : ((-d₀ : ℤ) : ZMod 8) = 6 := by
      have hm : (-d₀) % 8 = 6 := by omega
      rw [← ZMod.intCast_mod (-d₀) 8, show (-d₀) % (8 : ℕ) = 6 from hm]; decide
    rcases hmain.2.1 hd8 with h1 | h7
    · left; exact hcast_eq 1 h1
    · right; exact hcast_eq 7 h7
  · intro hPm8
    have hd0_eq : -d₀ = 2 * D' := by rw [hPm8] at hPD'; linarith
    have hd8 : ((-d₀ : ℤ) : ZMod 8) = 2 := by
      have hm : (-d₀) % 8 = 2 := by omega
      rw [← ZMod.intCast_mod (-d₀) 8, show (-d₀) % (8 : ℕ) = 2 from hm]; decide
    rcases hmain.2.2 hd8 with h5 | h7
    · left; exact hcast_eq 5 h5
    · right; exact hcast_eq 7 h7

end CWGenusCongruences

end TauTrack.Corners.Embeddings
