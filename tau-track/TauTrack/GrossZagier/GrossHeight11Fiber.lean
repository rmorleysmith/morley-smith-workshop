module

public import TauTrack.GrossZagier.GrossHeight11ClK
public import TauTrack.GrossZagier.GrossGenusTheory
import all Mathlib.LinearAlgebra.StdBasis
import all TauCeti.Algebra.DirectSum.Internal
import all TauCeti.Algebra.Module.ZLattice.Shell
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Norm
import all TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import all TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.Ideal.Norm.AbsNorm
import all TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import all TauTrack.Cohomology.Presentation
import all TauTrack.GrossZagier.Brandt11
import all TauTrack.GrossZagier.Embeddings
import all TauTrack.GrossZagier.GramPrime
import all TauTrack.GrossZagier.GrossGenus
import all TauTrack.GrossZagier.GrossHeight11ClK
import all TauTrack.GrossZagier.GrossHeight11Orders
import all TauTrack.GrossZagier.GrossPoints11
import all TauTrack.GrossZagier.GrossTraceLocal
import all TauTrack.GrossZagier.Orders11
import all TauTrack.GrossZagier.QuadFieldConj
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.LevelEleven.Hecke
import all TauTrack.S54.Gauss32
import all TauTrack.S75.TwistFricke
import all TauTrack.Siegel.Hecke
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight37Orders

/-!
# Bimodules, Orthogonal Splitting, Boundary Sums, and Genus Theory at Level 11

Part 3 of the level-11 Gross Proposition 6.4 proof (`GrossHeightPrime`):
defines the connecting bimodules `bimod11 i j`, proves `coeff11_eq_sum_X11Pos`,
establishes the intertwining ideal bijection `card_intertwining_11_eq`, defines the
Atkin–Lehner conjugation class `CW11`, computes both boundary sums
(`sum_boundary_n2_zero_11`, `sum_boundary_n1_zero_11`), and proves the level-11
genus character formula `genusChar_CW11_eq_chiD_neg11` and class-pair decomposition
`grossTraceInterior_11_eq_sum_classPairs` (delegating level-independent genus theory
to `GrossGenusTheory` and quadratic-field conjugation to `QuadFieldConj`).
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeightPrime

open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace Quaternion
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossGenusTheory
open scoped NumberField TensorProduct

section OptimalEmbeddings11

/-! ## Section 4: Bimodules, `coeff11_eq_sum_X11Pos`, and Orthogonal Splitting -/

/-- The connecting `(O11 i, O11 j)`-bimodule inside `B11`. -/
def bimod11 : Bool → Bool → AddSubgroup B11
  | false, false => O1.toAddSubgroup
  | false, true  => I12_11
  | true,  false => I12_11.map (starAddEquiv : B11 ≃+ B11).toAddMonoidHom
  | true,  true  => O2.toAddSubgroup

/-- The norm scale of `bimod11 i j`: `1` if `i = j`, `2` if `i ≠ j`. -/
def nrdScale11 (i j : Bool) : ℚ := if i = j then 1 else 2

lemma repNum_eq_ncard_of_basis11 (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)
    (bas : Fin 4 → B11) (S : Set B11) (c : ℚ) (hc : c ≠ 0)
    (hrange : Set.range (ofCoord bas) = S) (hinj : Function.Injective (ofCoord bas))
    (hnorm : ∀ x : Fin 4 → ℤ,
      ((2 / c) * nrd (ofCoord bas x) : ℚ) = ((dotProduct (Matrix.vecMul x G) x : ℤ) : ℚ))
    (m : ℕ) :
    (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).representationNumber
      (2 * m) = {b ∈ S | nrd b = c * (m : ℚ)}.ncard := by
  let L := TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG
  rw [TauCeti.IntegralLattice.representationNumber_def]
  let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv G hG
  refine Set.ncard_congr (fun v _ ↦ ofCoord bas (e.symm v)) ?_ ?_ ?_
  · intro v hv
    let x := e.symm v
    have hx_eq : (v : Fin 4 → ℚ) = fun j ↦ (x j : ℚ) := by
      have hve := congrArg (fun z : L ↦ (z : Fin 4 → ℚ)) (e.apply_symm_apply v)
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply] at hve
      exact hve.symm
    have hnv : L.norm (v : Fin 4 → ℚ) = 2 * (m : ℚ) := hv
    rw [show L.norm (v : Fin 4 → ℚ) = ((2 / c) * nrd (ofCoord bas x) : ℚ) by
      change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).norm
        (v : Fin 4 → ℚ) = _
      rw [hx_eq, TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x]] at hnv
    refine ⟨?_, ?_⟩
    · rw [← hrange]; exact ⟨x, rfl⟩
    · have : nrd (ofCoord bas x) = c * (m : ℚ) := by
        have hmul := congrArg (c / 2 * ·) hnv
        field_simp [hc] at hmul
        linarith
      exact this
  · intro v₁ v₂ _ _ h
    have hx := hinj h
    have hx' := congrArg e hx
    simp only [e.apply_symm_apply] at hx'
    exact hx'
  · rintro b ⟨hbS, hnb⟩
    rw [← hrange] at hbS
    obtain ⟨x, rfl⟩ := hbS
    refine ⟨e x, ?_, by simp [e]⟩
    change L.norm (e x : Fin 4 → ℚ) = 2 * (m : ℚ)
    rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
      TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x, hnb]
    field_simp [hc]

lemma gram1_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram1.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 false false : Set B11) | nrd b = nrdScale11 false false * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram1.G TauTrack.GrossZagier.gram1.symm
    TauTrack.GrossZagier.basisO1 (bimod11 false false : Set B11) 1 one_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact fun x y h ↦ coordO1Equiv.injective (Subtype.ext h)
  · intro x
    rw [div_one]
    simp [nrd, TauTrack.GrossZagier.ofCoord_O1, TauTrack.GrossZagier.gram1, dotProduct,
      Matrix.vecMul, Fin.sum_univ_four]
    ring

lemma gram2_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram2.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 true true : Set B11) | nrd b = nrdScale11 true true * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram2.G TauTrack.GrossZagier.gram2.symm
    TauTrack.GrossZagier.basisO2 (bimod11 true true : Set B11) 1 one_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact fun x y h ↦ coordO2Equiv.symm.injective (Subtype.ext h)
  · intro x
    rw [div_one]
    simp [nrd, TauTrack.GrossZagier.ofCoord_O2, TauTrack.GrossZagier.gram2, dotProduct,
      Matrix.vecMul, Fin.sum_univ_four]
    ring

lemma gram12_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram12.G TauTrack.GrossZagier.gram12.symm
    basisI12_11 (bimod11 false true : Set B11) 2 two_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact ofCoord_I12_11_injective
  · intro x
    rw [div_self two_ne_zero, one_mul]
    simp [nrd, ofCoord_I12_11, TauTrack.GrossZagier.gram12, dotProduct, Matrix.vecMul,
      Fin.sum_univ_four]
    ring

lemma gram12_repNum_eq_symm (m : ℕ) :
    TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 true false : Set B11) | nrd b = nrdScale11 true false * (m : ℚ)}.ncard := by
  rw [gram12_repNum_eq m]
  refine Set.ncard_congr (fun b _ ↦ star b) ?_ ?_ ?_
  · rintro b ⟨hb, hnb⟩
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    have hst : nrd (star b) = nrd b := by simp [nrd]
    rw [hst, hnb]; rfl
  · intro b₁ b₂ _ _ h; exact star_injective h
  · rintro _ ⟨⟨b, hb, rfl⟩, hnb⟩
    have hst : nrd (star b) = nrd b := by simp [nrd]
    change nrd (star b) = nrdScale11 true false * (m : ℚ) at hnb
    rw [hst] at hnb
    exact ⟨b, ⟨hb, by rw [hnb]; rfl⟩, rfl⟩

/-- `coeff11 m (grossTheta11 (e₁/4) (e₂/6))` equals `(2 / w_K²)` times the double sum over
`X11Pos × X11Pos` of representation numbers of `bimod11 x₁.ord x₂.ord`. -/
lemma coeff11_eq_sum_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
          ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
            nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  rw [TauTrack.GrossZagier.grossTheta11, map_add, map_add, map_smul, map_smul, map_smul,
    TauTrack.GrossZagier.coeff11_thetaForm, TauTrack.GrossZagier.coeff11_thetaForm,
    TauTrack.GrossZagier.coeff11_thetaForm]
  set r00 : ℂ := ({b ∈ (bimod11 false false : Set B11) | nrd b = nrdScale11 false false * (m : ℚ)}.ncard : ℂ)
  set r01 : ℂ := ({b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.ncard : ℂ)
  set r10 : ℂ := ({b ∈ (bimod11 true false : Set B11) | nrd b = nrdScale11 true false * (m : ℚ)}.ncard : ℂ)
  set r11 : ℂ := ({b ∈ (bimod11 true true : Set B11) | nrd b = nrdScale11 true true * (m : ℚ)}.ncard : ℂ)
  have hr01_10 : r10 = r01 := by
    dsimp only [r10, r01]
    exact_mod_cast (gram12_repNum_eq_symm m).symm.trans (gram12_repNum_eq m)
  rw [gram1_repNum_eq m, gram12_repNum_eq m, gram2_repNum_eq m]
  set wK : ℕ := Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ
  have hwK_pos : 0 < wK := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund
    split_ifs at this <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  set c0 : ℕ := (Finset.univ.filter fun x : X11Pos hD_neg hD_fund hχ11 ↦ x.1.ord = false).card
  set c1 : ℕ := (Finset.univ.filter fun x : X11Pos hD_neg hD_fund hχ11 ↦ x.1.ord = true).card
  have hc0 : (TauTrack.GrossZagier.emb1 D : ℂ) / 4 = 2 * (c0 : ℂ) / (wK : ℂ) := by
    have h1 := emb1_mul_units_eq hD_neg hD_fund hχ11
    rw [card_X11_ord_eq_two_mul_X11Pos hD_neg hD_fund hχ11 false,
      Nat.card_eq_fintype_card (α := { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = false }),
      Fintype.card_subtype] at h1
    have h1c : (TauTrack.GrossZagier.emb1 D : ℂ) * (wK : ℂ) = 4 * (2 * (c0 : ℂ)) := by
      exact_mod_cast h1
    field_simp [hwK_ne]
    linear_combination h1c
  have hc1 : (TauTrack.GrossZagier.emb2 D : ℂ) / 6 = 2 * (c1 : ℂ) / (wK : ℂ) := by
    have h1 := emb2_mul_units_eq hD_neg hD_fund hχ11
    rw [card_X11_ord_eq_two_mul_X11Pos hD_neg hD_fund hχ11 true,
      Nat.card_eq_fintype_card (α := { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = true }),
      Fintype.card_subtype] at h1
    have h1c : (TauTrack.GrossZagier.emb2 D : ℂ) * (wK : ℂ) = 6 * (2 * (c1 : ℂ)) := by
      exact_mod_cast h1
    field_simp [hwK_ne]
    linear_combination h1c
  have hsum_split :
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
          nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) =
      (c0 : ℂ) ^ 2 * r00 + 2 * (c0 : ℂ) * (c1 : ℂ) * r01 + (c1 : ℂ) ^ 2 * r11 := by
    let f : X11Pos hD_neg hD_fund hχ11 → X11Pos hD_neg hD_fund hχ11 → ℂ := fun x₁ x₂ ↦
      ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
        nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ)
    have hinner : ∀ x₁ : X11Pos hD_neg hD_fund hχ11,
        ∑ x₂ : X11Pos hD_neg hD_fund hχ11, f x₁ x₂ =
          if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01
          else (c0 : ℂ) * r10 + (c1 : ℂ) * r11 := by
      intro x₁
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false)]
      have hnot : (Finset.univ.filter fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ ¬ x₂.1.ord = false) =
          (Finset.univ.filter fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true) := by
        ext x₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x₂.1.ord <;> simp
      rw [hnot]
      cases hx₁ : x₁.1.ord
      · simp only [↓reduceIte]
        have h1 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false),
            f x₁ x₂ = (c0 : ℂ) * r00 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r00 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r00]), Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true),
            f x₁ x₂ = (c1 : ℂ) * r01 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r01 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r01]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have h1 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false),
            f x₁ x₂ = (c0 : ℂ) * r10 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r10 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r10]), Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true),
            f x₁ x₂ = (c1 : ℂ) * r11 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r11 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r11]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
    change ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11, f x₁ x₂ = _
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = false)]
    have hnot : (Finset.univ.filter fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ ¬ x₁.1.ord = false) =
        (Finset.univ.filter fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = true) := by
      ext x₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x₁.1.ord <;> simp
    rw [hnot]
    have h1 : ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = false),
        (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
        (c0 : ℂ) * ((c0 : ℂ) * r00 + (c1 : ℂ) * r01) := by
      rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦
        show (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
          (c0 : ℂ) * r00 + (c1 : ℂ) * r01 by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; simp [hx₁]),
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = true),
        (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
        (c1 : ℂ) * ((c0 : ℂ) * r10 + (c1 : ℂ) * r11) := by
      rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦
        show (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
          (c0 : ℂ) * r10 + (c1 : ℂ) * r11 by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; simp [hx₁]),
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hr01_10]; ring
  rw [hsum_split]
  simp only [smul_eq_mul]
  push_cast
  rw [hc0, hc1]
  ring

/-! ### Section 4a: Bimodule multiplication, 11-adic `j11` divisibility, and orthogonal splitting -/

lemma star_mem_O11 (i : Bool) {a : B11} (ha : a ∈ O11 i) : star a ∈ O11 i := by
  cases i
  · exact star_mem_O1 ha
  · exact star_mem_O2 ha

lemma star_mem_bimod11 (i j : Bool) {b : B11} (hb : b ∈ bimod11 i j) :
    star b ∈ bimod11 j i := by
  cases i <;> cases j
  · exact star_mem_O11 false hb
  · exact ⟨b, hb, rfl⟩
  · rcases hb with ⟨x, hx, rfl⟩
    change star (star x) ∈ I12_11
    rwa [star_star]
  · exact star_mem_O11 true hb

lemma O11_mul_bimod11 (i j : Bool) {a b : B11} (ha : a ∈ O11 i) (hb : b ∈ bimod11 i j) :
    a * b ∈ bimod11 i j := by
  cases i <;> cases j
  · exact O1.mul_mem ha hb
  · exact O1_mul_mem_I12_11 ha hb
  · rcases hb with ⟨x, hx, rfl⟩
    refine ⟨x * star a, I12_11_mul_O2 hx (star_mem_O11 true ha), ?_⟩
    change star (x * star a) = a * star x
    rw [star_mul, star_star]
  · exact O2.mul_mem ha hb

lemma bimod11_mul_O11 (i j : Bool) {b a : B11} (hb : b ∈ bimod11 i j) (ha : a ∈ O11 j) :
    b * a ∈ bimod11 i j := by
  have h := O11_mul_bimod11 j i (star_mem_O11 j ha) (star_mem_bimod11 i j hb)
  have h2 := star_mem_bimod11 j i h
  rwa [star_mul, star_star, star_star] at h2

lemma two_smul_O1_le_I12_11 {x : B11} (hx : x ∈ O1) : (2 : ℚ) • x ∈ I12_11 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0 + v 2 + v 3, -2 * v 2, -2 * v 3, v 1 + v 2 + v 3], ?_⟩
  ext <;> simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1] <;> ring

lemma j11_mem_O11 (i : Bool) : j11 ∈ O11 i := by
  cases i
  · exact ⟨![-1, 0, 2, 0], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1]⟩
  · exact ⟨![0, -1, 1, 1], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O2] <;> ring⟩

lemma nrd_bimod11_int (i j : Bool) {b : B11} (hb : b ∈ bimod11 i j) :
    ∃ k : ℤ, nrd b = nrdScale11 i j * (k : ℚ) := by
  cases i <;> cases j
  · obtain ⟨k, hk⟩ := nrd_O11_int false hb
    exact ⟨k, by rw [hk]; simp [nrdScale11]⟩
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
        v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
    simp [nrd, ofCoord_I12_11, nrdScale11]; ring
  · rcases hb with ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := hx
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
        v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
    change nrd (star (ofCoord basisI12_11 v)) = _
    simp [nrd, ofCoord_I12_11, nrdScale11]; ring
  · obtain ⟨k, hk⟩ := nrd_O11_int true hb
    exact ⟨k, by rw [hk]; simp [nrdScale11]⟩

lemma commutator_mul_invB11_j11_mem_O11 (i : Bool) {x y : B11}
    (hx : x ∈ O11 i) (hy : y ∈ O11 i) :
    (x * y - y * x) * invB11 j11 ∈ O11 i := by
  cases i
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    refine ⟨![u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1, 0, u 3 * v 2 - u 2 * v 3], ?_⟩
    rw [invB11_j11_eq]
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, j11] <;> ring
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    refine ⟨![u 1 * v 3 - u 3 * v 1 + u 2 * v 3 - u 3 * v 2,
      (u 1 + u 3) * (v 2 + v 3) - (u 2 + u 3) * (v 1 + v 3) - (u 3 * v 2 - u 2 * v 3),
      u 2 * v 3 - u 3 * v 2, u 3 * v 2 - u 2 * v 3], ?_⟩
    rw [invB11_j11_eq]
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O2, j11] <;> ring

private lemma dvd11_of_sq_add_sq {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have hz : ((a : ZMod 11) ^ 2 + (b : ZMod 11) ^ 2) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have h0 : ∀ x y : ZMod 11, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := h0 (a : ZMod 11) (b : ZMod 11) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb⟩

private lemma dvd11_of_sq_add_mul_add_sq {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 + a * b + b ^ 2) :
    (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have hz : ((a : ZMod 11) ^ 2 + (a : ZMod 11) * (b : ZMod 11) + (b : ZMod 11) ^ 2) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_add, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have h0 : ∀ x y : ZMod 11, x ^ 2 + x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := h0 (a : ZMod 11) (b : ZMod 11) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb⟩

private lemma mul_invB11_j11_mem_O1_of_dvd {x : B11} (hx : x ∈ O1)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ O1 := by
  obtain ⟨v, rfl⟩ := hx
  have hk_eq : k = v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 := by
    have hq : (k : ℚ) = ((v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 +
        v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 : ℤ) : ℚ) := by
      rw [← hk]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    exact_mod_cast hq
  have hsq : (11 : ℤ) ∣ (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 := by
    have : (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 = 4 * k - 11 * (v 2 ^ 2 + v 3 ^ 2) := by
      rw [hk_eq]; ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h11 4) (dvd_mul_right 11 _)
  obtain ⟨⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ := dvd11_of_sq_add_sq hsq
  have hq0 : (11 : ℤ) ∣ v 0 + 6 * v 2 := ⟨6 * q2 - v 0, by linarith⟩
  have hq1 : (11 : ℤ) ∣ v 1 + 6 * v 3 := ⟨6 * q3 - v 1, by linarith⟩
  obtain ⟨p0, hp0⟩ := hq0
  obtain ⟨p1, hp1⟩ := hq1
  refine ⟨![p0, p1, -q2, -q3], ?_⟩
  have hp0q : (p0 : ℚ) = ((v 0 : ℚ) + 6 * (v 2 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p0 : ℚ) = (v 0 : ℚ) + 6 * (v 2 : ℚ) := by exact_mod_cast hp0.symm
    linarith
  have hp1q : (p1 : ℚ) = ((v 1 : ℚ) + 6 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p1 : ℚ) = (v 1 : ℚ) + 6 * (v 3 : ℚ) := by exact_mod_cast hp1.symm
    linarith
  have hq2q : (q2 : ℚ) = (2 * (v 0 : ℚ) + (v 2 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q2 : ℚ) = 2 * (v 0 : ℚ) + (v 2 : ℚ) := by exact_mod_cast hq2.symm
    linarith
  have hq3q : (q3 : ℚ) = (2 * (v 1 : ℚ) + (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q3 : ℚ) = 2 * (v 1 : ℚ) + (v 3 : ℚ) := by exact_mod_cast hq3.symm
    linarith
  rw [invB11_j11_eq]
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, j11, hp0q, hp1q, hq2q, hq3q] <;> ring

private lemma mul_invB11_j11_mem_O2_of_dvd {x : B11} (hx : x ∈ O2)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ O2 := by
  obtain ⟨v, rfl⟩ := hx
  have hk_eq : k = v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2 := by
    have hq : (k : ℚ) = ((v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
        4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2 : ℤ) : ℚ) := by
      rw [← hk]; simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
    exact_mod_cast hq
  set w2 : ℤ := -v 0 - v 1 - v 3
  set w3 : ℤ := -v 0 + 2 * v 1 + v 2 + v 3
  have hcong : (11 : ℤ) ∣ 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) - k := by
    refine ⟨v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3, ?_⟩
    dsimp only [w2, w3]; rw [hk_eq]; ring
  have h4dvd : (11 : ℤ) ∣ 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) := by
    have : 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) = (4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) - k) + k := by ring
    rw [this]; exact dvd_add hcong h11
  have hdvd : (11 : ℤ) ∣ w2 ^ 2 + w2 * w3 + w3 ^ 2 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 11 4 = 1)).dvd_of_dvd_mul_left h4dvd
  obtain ⟨⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ := dvd11_of_sq_add_mul_add_sq hdvd
  have hq0 : (11 : ℤ) ∣ -v 1 + 7 * v 2 + 3 * v 3 :=
    ⟨7 * q3 + 4 * q2 + v 0 - v 1, by dsimp only [w2, w3] at hq2 hq3; linarith⟩
  have hq1 : (11 : ℤ) ∣ v 0 - v 1 + 3 * v 2 - 4 * v 3 :=
    ⟨3 * q3 - 4 * q2 - v 1 - v 3, by dsimp only [w2, w3] at hq2 hq3; linarith⟩
  obtain ⟨p0, hp0⟩ := hq0
  obtain ⟨p1, hp1⟩ := hq1
  refine ⟨![p0, p1, q2, q3], ?_⟩
  have hp0q : (p0 : ℚ) = (-(v 1 : ℚ) + 7 * (v 2 : ℚ) + 3 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p0 : ℚ) = -(v 1 : ℚ) + 7 * (v 2 : ℚ) + 3 * (v 3 : ℚ) := by
      exact_mod_cast hp0.symm
    linarith
  have hp1q : (p1 : ℚ) = ((v 0 : ℚ) - (v 1 : ℚ) + 3 * (v 2 : ℚ) - 4 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p1 : ℚ) = (v 0 : ℚ) - (v 1 : ℚ) + 3 * (v 2 : ℚ) - 4 * (v 3 : ℚ) := by
      exact_mod_cast hp1.symm
    linarith
  have hq2q : (q2 : ℚ) = (-(v 0 : ℚ) - (v 1 : ℚ) - (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q2 : ℚ) = -(v 0 : ℚ) - (v 1 : ℚ) - (v 3 : ℚ) := by
      exact_mod_cast hq2.symm
    linarith
  have hq3q : (q3 : ℚ) = (-(v 0 : ℚ) + 2 * (v 1 : ℚ) + (v 2 : ℚ) + (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q3 : ℚ) = -(v 0 : ℚ) + 2 * (v 1 : ℚ) + (v 2 : ℚ) + (v 3 : ℚ) := by
      exact_mod_cast hq3.symm
    linarith
  rw [invB11_j11_eq]
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O2, j11, hp0q, hp1q, hq2q, hq3q] <;> ring

lemma mul_invB11_j11_mem_bimod11_of_dvd (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j)
    {k : ℤ} (hk : nrd x = nrdScale11 i j * (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ bimod11 i j := by
  cases i <;> cases j
  · simp only [nrdScale11, ↓reduceIte, one_mul] at hk
    exact mul_invB11_j11_mem_O1_of_dvd hx hk h11
  · simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hk
    have hyO1 : x * invB11 j11 ∈ O1 :=
      mul_invB11_j11_mem_O1_of_dvd (I12_11_le_O1 hx) (k := 2 * k) (by push_cast; linarith)
        (dvd_mul_of_dvd_right h11 2)
    have h11y : (11 : ℚ) • (x * invB11 j11) ∈ I12_11 := by
      have heq : (11 : ℚ) • (x * invB11 j11) = -(x * j11) := by
        rw [invB11_j11_eq, Algebra.mul_smul_comm, smul_smul]; norm_num
      rw [heq]
      exact I12_11.neg_mem (I12_11_mul_O2 hx (j11_mem_O11 true))
    have h2y : (2 : ℚ) • (x * invB11 j11) ∈ I12_11 := two_smul_O1_le_I12_11 hyO1
    have h1 : x * invB11 j11 = (11 : ℚ) • (x * invB11 j11) - (5 : ℤ) • ((2 : ℚ) • (x * invB11 j11)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 5]; ext <;> simp <;> ring
    rw [h1]
    exact I12_11.sub_mem h11y (I12_11.zsmul_mem h2y 5)
  · rcases hx with ⟨z, hz, rfl⟩
    simp only [nrdScale11, Bool.true_eq_false, ↓reduceIte] at hk
    have hnz : nrd z = 2 * (k : ℚ) := by
      have hst : nrd (star z) = nrd z := by simp [nrd]
      exact hst.symm.trans hk
    have hz_j : z * invB11 j11 ∈ I12_11 := by
      have hyO1 : z * invB11 j11 ∈ O1 :=
        mul_invB11_j11_mem_O1_of_dvd (I12_11_le_O1 hz) (k := 2 * k) (by push_cast; linarith)
          (dvd_mul_of_dvd_right h11 2)
      have h11y : (11 : ℚ) • (z * invB11 j11) ∈ I12_11 := by
        have heq : (11 : ℚ) • (z * invB11 j11) = -(z * j11) := by
          rw [invB11_j11_eq, Algebra.mul_smul_comm, smul_smul]; norm_num
        rw [heq]
        exact I12_11.neg_mem (I12_11_mul_O2 hz (j11_mem_O11 true))
      have h2y : (2 : ℚ) • (z * invB11 j11) ∈ I12_11 := two_smul_O1_le_I12_11 hyO1
      have h1 : z * invB11 j11 = (11 : ℚ) • (z * invB11 j11) - (5 : ℤ) • ((2 : ℚ) • (z * invB11 j11)) := by
        rw [← Int.cast_smul_eq_zsmul ℚ 5]; ext <;> simp <;> ring
      rw [h1]
      exact I12_11.sub_mem h11y (I12_11.zsmul_mem h2y 5)
    have hjz : j11Conj (z * invB11 j11) ∈ I12_11 :=
      j11Conj_R11 true (show z * invB11 j11 ∈ R11 true from hz_j)
    refine ⟨-j11Conj (z * invB11 j11), I12_11.neg_mem hjz, ?_⟩
    change star (-j11Conj (z * invB11 j11)) = star z * invB11 j11
    rw [j11Conj_eq_conjB11]
    change star (-(j11 * (z * invB11 j11) * invB11 j11)) = star z * invB11 j11
    rw [invB11_j11_eq]
    ext <;> simp [j11] <;> ring
  · simp only [nrdScale11, ↓reduceIte, one_mul] at hk
    exact mul_invB11_j11_mem_O2_of_dvd hx hk h11

lemma bimod11_mul_bimod11_le (i j k : Bool) {a b : B11}
    (ha : a ∈ bimod11 i j) (hb : b ∈ bimod11 j k) : a * b ∈ bimod11 i k := by
  cases i <;> cases j <;> cases k
  · exact O1.mul_mem ha hb
  · exact O1_mul_mem_I12_11 ha hb
  · rcases hb with ⟨y, hy, rfl⟩
    have h := I12_11_mul_star_I12_11_div2 ha hy
    have h2 : a * star y = (2 : ℤ) • ((1 / 2 : ℚ) • (a * star y)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 2]; ext <;> simp
    change a * star y ∈ O1
    rw [h2]; exact O1.zsmul_mem h 2
  · exact I12_11_mul_O2 ha hb
  · exact bimod11_mul_O11 true false ha hb
  · rcases ha with ⟨x, hx, rfl⟩
    change star x * b ∈ O2
    rw [← mul_mem_I12_11_iff_mem_O2]
    intro w hw
    have h1 := I12_11_mul_star_I12_11_div2 hw hx
    have h2 : w * (star x * b) = ((1 / 2 : ℚ) • (w * star x)) * ((2 : ℚ) • b) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num; rw [mul_assoc]
    rw [h2]
    exact O1_mul_mem_I12_11 h1 (two_smul_O1_le_I12_11 (I12_11_le_O1 hb))
  · exact O11_mul_bimod11 true false ha hb
  · exact O2.mul_mem ha hb

lemma two_smul_mem_bimod11_of_R11_mul_le (i j : Bool) {g : B11}
    (h : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i) :
    (2 : ℚ) • g ∈ bimod11 j i := by
  cases i <;> cases j
  · have hg : g ∈ O1 := h ⟨1, O1.one_mem, one_mul g⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact O1.zsmul_mem hg 2
  · let e1 : B11 := ofCoord basisI12_11 ![0, 1, 0, 0]
    let e2 : B11 := ofCoord basisI12_11 ![0, 0, 1, 0]
    have he1 : e1 ∈ I12_11 := ⟨![0, 1, 0, 0], rfl⟩
    have he2 : e2 ∈ I12_11 := ⟨![0, 0, 1, 0], rfl⟩
    have h1 : e1 * g ∈ O1 := h ⟨e1, he1, rfl⟩
    have h12 : (e1 - e2) * g ∈ O1 := h ⟨e1 - e2, I12_11.sub_mem he1 he2, rfl⟩
    have hmul : star (e1 - e2) * ((e1 - e2) * g) - star e1 * (e1 * g) = (2 : ℚ) • g := by
      have hs : star (e1 - e2) * (e1 - e2) - star e1 * e1 = (⟨2, 0, 0, 0⟩ : B11) := by
        ext <;> simp [e1, e2, ofCoord_I12_11] <;> norm_num
      calc star (e1 - e2) * ((e1 - e2) * g) - star e1 * (e1 * g)
          = (star (e1 - e2) * (e1 - e2) - star e1 * e1) * g := by
            rw [← mul_assoc, ← mul_assoc, ← sub_mul]
        _ = (⟨2, 0, 0, 0⟩ : B11) * g := by rw [hs]
        _ = (2 : ℚ) • g := by ext <;> simp
    rw [← hmul]
    exact (bimod11 true false).sub_mem
      (bimod11_mul_O11 true false (star_mem_bimod11 false true (I12_11.sub_mem he1 he2)) h12)
      (bimod11_mul_O11 true false (star_mem_bimod11 false true he1) h1)
  · have hg : g ∈ I12_11 := h ⟨1, O1.one_mem, one_mul g⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact I12_11.zsmul_mem hg 2
  · have hg : g ∈ O2 := (mul_mem_I12_11_iff_mem_O2 g).mp fun a ha ↦ h ⟨a, ha, rfl⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact O2.zsmul_mem hg 2

lemma not_dvd11_nrd_two_smul_of_idealProd11 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 11))
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔞_not11 : ¬ (𝔞 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}))
    {g : B11} (hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)) :
    ∀ k : ℤ, nrd ((2 : ℚ) • g) = nrdScale11 j i * (k : ℚ) → ¬ (11 : ℤ) ∣ k := by
  intro k hk h11
  have hL_le : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i := by
    rw [← hL_eq]
    exact idealProd11_le φ
      (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have h2g : (2 : ℚ) • g ∈ bimod11 j i := two_smul_mem_bimod11_of_R11_mul_le i j hL_le
  have h2g_j : ((2 : ℚ) • g) * invB11 j11 ∈ bimod11 j i :=
    mul_invB11_j11_mem_bimod11_of_dvd j i h2g hk h11
  apply h𝔞_not11
  intro γ hγ
  apply mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq γ
  let z : B11 := if i then (⟨2, 0, 0, 0⟩ : B11) else 1
  have hz_mem : z ∈ R11 i := by
    cases i
    · exact O1.one_mem
    · exact ⟨![1, 0, 0, 0], by ext <;> simp [z, ofCoord_I12_11]⟩
  have hzγ_mem : z * φ γ.1 ∈ (R11 j).map (AddMonoidHom.mulRight g) := by
    rw [← hL_eq]
    exact AddSubgroup.subset_closure ⟨z, hz_mem, γ, hγ, rfl⟩
  rcases hzγ_mem with ⟨a, ha, ha_eq⟩
  have h2zγ_j : (2 : ℚ) • (z * φ γ.1) * invB11 j11 ∈ bimod11 false i := by
    have ha_eq' : a * g = z * φ γ.1 := ha_eq
    have heq : (2 : ℚ) • (z * φ γ.1) * invB11 j11 = a * (((2 : ℚ) • g) * invB11 j11) := by
      rw [← ha_eq', ← Algebra.mul_smul_comm, mul_assoc]
    rw [heq]
    have ha_bim : a ∈ bimod11 false j := by cases j <;> exact ha
    exact bimod11_mul_bimod11_le false j i ha_bim h2g_j
  obtain ⟨m, hm⟩ := nrd_bimod11_int false i h2zγ_j
  have hnr_eq : nrd ((2 : ℚ) • (z * φ γ.1) * invB11 j11) =
      (4 * nrd z / 11) * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) := by
    rw [nrd_mul_B11, show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd z * nrd (φ γ.1) by
      rw [show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd (z * φ γ.1) by simp [nrd]; ring, nrd_mul_B11]; ring]
    rw [nrd_algHom_B11 hD_neg φ γ.1, invB11_j11_eq,
      show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
    ring
  have h4γ_int : ∃ t : ℤ, 4 * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) = (t : ℚ) := by
    obtain ⟨u, v, huv⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund γ.1).mp γ.2
    exact ⟨(2 * u + v * D) ^ 2 - D * v ^ 2, by rw [huv]; simp [omegaD]; ring⟩
  obtain ⟨t, ht⟩ := h4γ_int
  rw [ht, Rat.num_intCast]
  cases i
  · simp only [z, Bool.false_eq_true, ↓reduceIte, nrdScale11] at hnr_eq hm
    have hnz1 : nrd (1 : B11) = 1 := by simp [nrd]
    rw [hnz1, mul_one] at hnr_eq
    have hq : ((t : ℤ) : ℚ) = ((11 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : t = 11 * m := by exact_mod_cast hq
    exact ⟨m, hz_eq⟩
  · simp only [z, ↓reduceIte, nrdScale11, Bool.false_eq_true] at hnr_eq hm
    have hnz2 : nrd (⟨2, 0, 0, 0⟩ : B11) = 4 := by simp [nrd]; norm_num
    rw [hnz2] at hnr_eq
    have hq : ((4 * t : ℤ) : ℚ) = ((22 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : 4 * t = 22 * m := by exact_mod_cast hq
    have h11_4t : (11 : ℤ) ∣ 4 * t := ⟨2 * m, by linarith⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 11 4 = 1)).dvd_of_dvd_mul_left h11_4t

/-- For any two optimal embeddings in the SAME `Cl(K)`-orbit `X11Pos` and any `b ∈ bimod11 i₁ i₂`,
the anti-intertwining part `c₂' = φ₁(ω) * b - b * φ₂(ω)` is divisible on the right by `j11`
inside `bimod11 i₁ i₂`. -/
lemma antiIntertwine_mul_invB11_j11_mem_bimod11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (hx₁ : (⟦⟨i₁, φ₁⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    (hx₂ : (⟦⟨i₂, φ₂⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    {b : B11} (hb : b ∈ bimod11 i₁ i₂) :
    (φ₁.1 (omegaD D) * b - b * φ₂.1 (omegaD D)) * invB11 j11 ∈ bimod11 i₁ i₂ := by
  have hnot_sq : ¬ IsSquare (D : ZMod 11) := not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11
  set c2' := φ₁.1 (omegaD D) * b - b * φ₂.1 (omegaD D)
  have hc2'_mem : c2' ∈ bimod11 i₁ i₂ :=
    (bimod11 i₁ i₂).sub_mem
      (O11_mul_bimod11 i₁ i₂ φ₁.2 hb)
      (bimod11_mul_O11 i₁ i₂ hb φ₂.2)
  obtain ⟨k, hk⟩ := nrd_bimod11_int i₁ i₂ hc2'_mem
  suffices h11 : (11 : ℤ) ∣ k from mul_invB11_j11_mem_bimod11_of_dvd i₁ i₂ hc2'_mem hk h11
  obtain ⟨A₁, hA₁⟩ := hx₁
  obtain ⟨A₂, hA₂⟩ := hx₂
  obtain ⟨𝔞₁, rfl, h𝔞₁_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A₁
  obtain ⟨𝔞₂, rfl, h𝔞₂_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A₂
  have h𝔞₁_ne : 𝔞₁.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₁.2
  have h𝔞₂_ne : 𝔞₂.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₂.2
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (baseX11 hD_neg hD_fund hχ11)
  rcases p₀ with ⟨i₀, φ₀⟩
  rw [← hp₀, clKAct11_mk0] at hA₁ hA₂
  obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁'⟩ := idealProd11_rep hD_neg hD_fund i₀ φ₀.1 φ₀.2 𝔞₁.1 h𝔞₁_ne
  obtain ⟨j₂, g₂, hg₂, hL₂, hφ₂'⟩ := idealProd11_rep hD_neg hD_fund i₀ φ₀.1 φ₀.2 𝔞₂.1 h𝔞₂_ne
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞₁.1 h𝔞₁_ne φ₀.2 hg₁ hL₁ hφ₁'] at hA₁
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞₂.1 h𝔞₂_ne φ₀.2 hg₂ hL₂ hφ₂'] at hA₂
  obtain ⟨hj₁, u₁, hu₁⟩ := Quotient.exact hA₁
  obtain ⟨hj₂, u₂, hu₂⟩ := Quotient.exact hA₂
  dsimp only at hj₁ hj₂ u₁ u₂ hu₁ hu₂
  subst hj₁; subst hj₂
  let h₁ : B11 := (u₁.1 : B11) * g₁
  let h₂ : B11 := (u₂.1 : B11) * g₂
  have hu₁_ne : (u₁.1 : B11) ≠ 0 := unit_O11_ne_zero j₁ u₁
  have hu₂_ne : (u₂.1 : B11) ≠ 0 := unit_O11_ne_zero j₂ u₂
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hg₁ (by
    have := congrArg (invB11 (u₁.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu₁_ne, one_mul, mul_zero] at this)
  have hh₂_ne : h₂ ≠ 0 := fun h0 ↦ hg₂ (by
    have := congrArg (invB11 (u₂.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu₂_ne, one_mul, mul_zero] at this)
  have hφ₁_eq : φ₁.1 (omegaD D) = h₁ * φ₀.1 (omegaD D) * invB11 h₁ := by
    have hz := hu₁ (omegaD D)
    change φ₁.1 (omegaD D) = (u₁.1 : B11) * (g₁ * φ₀.1 (omegaD D) * invB11 g₁) * invB11 (u₁.1 : B11) at hz
    have hinv : invB11 h₁ = invB11 g₁ * invB11 (u₁.1 : B11) := by
      have hmul : h₁ * (invB11 g₁ * invB11 (u₁.1 : B11)) = 1 := by
        dsimp only [h₁]
        rw [mul_assoc, ← mul_assoc g₁, mul_invB11 hg₁, one_mul, mul_invB11 hu₁_ne]
      have := congrArg (invB11 h₁ * ·) hmul
      rw [← mul_assoc, invB11_mul hh₁_ne, one_mul, mul_one] at this
      exact this.symm
    rw [hz, hinv]; dsimp only [h₁]; simp only [mul_assoc]
  have hφ₂_eq : φ₂.1 (omegaD D) = h₂ * φ₀.1 (omegaD D) * invB11 h₂ := by
    have hz := hu₂ (omegaD D)
    change φ₂.1 (omegaD D) = (u₂.1 : B11) * (g₂ * φ₀.1 (omegaD D) * invB11 g₂) * invB11 (u₂.1 : B11) at hz
    have hinv : invB11 h₂ = invB11 g₂ * invB11 (u₂.1 : B11) := by
      have hmul : h₂ * (invB11 g₂ * invB11 (u₂.1 : B11)) = 1 := by
        dsimp only [h₂]
        rw [mul_assoc, ← mul_assoc g₂, mul_invB11 hg₂, one_mul, mul_invB11 hu₂_ne]
      have := congrArg (invB11 h₂ * ·) hmul
      rw [← mul_assoc, invB11_mul hh₂_ne, one_mul, mul_one] at this
      exact this.symm
    rw [hz, hinv]; dsimp only [h₂]; simp only [mul_assoc]
  have hL₁_le : (R11 j₁).map (AddMonoidHom.mulRight g₁) ≤ R11 i₀ := by
    rw [← hL₁]; exact idealProd11_le φ₀.1
      (fun γ z hz ↦ (mul_mem_R11_iff i₀ _).mpr (algHom_mem_O11 hD_neg hD_fund i₀ φ₀.1 φ₀.2 γ) z hz) 𝔞₁.1
  have hL₂_le : (R11 j₂).map (AddMonoidHom.mulRight g₂) ≤ R11 i₀ := by
    rw [← hL₂]; exact idealProd11_le φ₀.1
      (fun γ z hz ↦ (mul_mem_R11_iff i₀ _).mpr (algHom_mem_O11 hD_neg hD_fund i₀ φ₀.1 φ₀.2 γ) z hz) 𝔞₂.1
  have h2h₁ : (2 : ℚ) • h₁ ∈ bimod11 j₁ i₀ := by
    rw [show (2 : ℚ) • h₁ = (u₁.1 : B11) * ((2 : ℚ) • g₁) by
      dsimp only [h₁]; rw [Algebra.mul_smul_comm]]
    exact O11_mul_bimod11 j₁ i₀ u₁.1.2 (two_smul_mem_bimod11_of_R11_mul_le i₀ j₁ hL₁_le)
  have h2h₂ : (2 : ℚ) • h₂ ∈ bimod11 j₂ i₀ := by
    rw [show (2 : ℚ) • h₂ = (u₂.1 : B11) * ((2 : ℚ) • g₂) by
      dsimp only [h₂]; rw [Algebra.mul_smul_comm]]
    exact O11_mul_bimod11 j₂ i₀ u₂.1.2 (two_smul_mem_bimod11_of_R11_mul_le i₀ j₂ hL₂_le)
  obtain ⟨k₁, hk₁⟩ := nrd_bimod11_int j₁ i₀ h2h₁
  obtain ⟨k₂, hk₂⟩ := nrd_bimod11_int j₂ i₀ h2h₂
  have hk₁_not11 : ¬ (11 : ℤ) ∣ k₁ := by
    apply not_dvd11_nrd_two_smul_of_idealProd11 hD_neg hD_fund hnot_sq φ₀.2 h𝔞₁_not11 hL₁ k₁
    have : nrd ((2 : ℚ) • h₁) = nrd ((2 : ℚ) • g₁) := by
      dsimp only [h₁]
      rw [← Algebra.mul_smul_comm, nrd_mul_B11, nrd_unit_O11 j₁ u₁, one_mul]
    rw [← this, hk₁]
  have hk₂_not11 : ¬ (11 : ℤ) ∣ k₂ := by
    apply not_dvd11_nrd_two_smul_of_idealProd11 hD_neg hD_fund hnot_sq φ₀.2 h𝔞₂_not11 hL₂ k₂
    have : nrd ((2 : ℚ) • h₂) = nrd ((2 : ℚ) • g₂) := by
      dsimp only [h₂]
      rw [← Algebra.mul_smul_comm, nrd_mul_B11, nrd_unit_O11 j₂ u₂, one_mul]
    rw [← this, hk₂]
  let y : B11 := star ((2 : ℚ) • h₁) * b * ((2 : ℚ) • h₂)
  have hy_O : y ∈ O11 i₀ := by
    have hy_bim : y ∈ bimod11 i₀ i₀ :=
      bimod11_mul_bimod11_le i₀ j₂ i₀
        (bimod11_mul_bimod11_le i₀ j₁ j₂ (star_mem_bimod11 j₁ i₀ h2h₁) hb) h2h₂
    cases i₀ <;> exact hy_bim
  have hcomm_j : (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) * invB11 j11 ∈ O11 i₀ :=
    commutator_mul_invB11_j11_mem_O11 i₀ φ₀.2 hy_O
  obtain ⟨m, hm⟩ := nrd_O11_int i₀ hcomm_j
  have hident : star ((2 : ℚ) • h₁) * c2' * ((2 : ℚ) • h₂) =
      φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D) := by
    have hst₁ : star h₁ = nrd h₁ • invB11 h₁ := by
      rw [invB11, QuadFieldConj.invQuat, smul_smul, mul_inv_cancel₀ (nrd_pos_B11 hh₁_ne).ne', one_smul]
    have h1 : star h₁ * φ₁.1 (omegaD D) = φ₀.1 (omegaD D) * star h₁ := by
      rw [hφ₁_eq, hst₁, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      rw [← mul_assoc, ← mul_assoc, invB11_mul hh₁_ne, one_mul]
    have h2 : φ₂.1 (omegaD D) * h₂ = h₂ * φ₀.1 (omegaD D) := by
      rw [hφ₂_eq, mul_assoc, invB11_mul hh₂_ne, mul_one]
    have hst2 : star ((2 : ℚ) • h₁) = (2 : ℚ) • star h₁ := by ext <;> simp
    dsimp only [c2', y]
    rw [mul_sub, sub_mul, hst2]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    · congr 2; rw [← mul_assoc (star h₁), h1, mul_assoc, mul_assoc, mul_assoc]
    · congr 2; rw [mul_assoc (star h₁), mul_assoc b, h2, ← mul_assoc, ← mul_assoc]
  have hnrd_ident : nrd ((2 : ℚ) • h₁) * nrd c2' * nrd ((2 : ℚ) • h₂) = 11 * (m : ℚ) := by
    have h1 : nrd (star ((2 : ℚ) • h₁) * c2' * ((2 : ℚ) • h₂)) =
        nrd (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) := congrArg nrd hident
    rw [nrd_mul_B11, nrd_mul_B11, show nrd (star ((2 : ℚ) • h₁)) = nrd ((2 : ℚ) • h₁) by simp [nrd]] at h1
    have h2 : nrd ((φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) * invB11 j11) =
        nrd (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) / 11 := by
      rw [nrd_mul_B11, invB11_j11_eq,
        show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
      ring
    linarith
  rw [hk₁, hk₂, hk] at hnrd_ident
  set s : ℤ := (if j₁ = i₀ then 1 else 2) * (if j₁ = j₂ then 1 else 2) * (if j₂ = i₀ then 1 else 2)
  have hs_eq : (s : ℚ) = nrdScale11 j₁ i₀ * nrdScale11 j₁ j₂ * nrdScale11 j₂ i₀ := by
    dsimp only [s, nrdScale11]; cases j₁ <;> cases i₀ <;> cases j₂ <;> norm_num
  have hprod_z : s * k₁ * k * k₂ = 11 * m := by
    have hq : ((s * k₁ * k * k₂ : ℤ) : ℚ) = ((11 * m : ℤ) : ℚ) := by
      push_cast; rw [hs_eq]; linarith
    exact_mod_cast hq
  have h11_dvd : (11 : ℤ) ∣ s * k₁ * k * k₂ := ⟨m, hprod_z⟩
  have hp11 : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
  have hs_not11 : ¬ (11 : ℤ) ∣ s := by
    dsimp only [s]; cases j₁ <;> cases i₀ <;> cases j₂ <;> decide
  rcases hp11.dvd_mul.mp h11_dvd with h1 | h2
  · rcases hp11.dvd_mul.mp h1 with h3 | h4
    · rcases hp11.dvd_mul.mp h3 with h5 | h6
      · exact absurd h5 hs_not11
      · exact absurd h6 hk₁_not11
    · exact h4
  · exact absurd h2 hk₂_not11

/-- `tau11 (conjX11 baseX11)` lies in the positive orbit `X11Pos`. -/
lemma tau11_conjX11_mem_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)) ∈ X11Pos hD_neg hD_fund hχ11 := by
  set x₀ := baseX11 hD_neg hD_fund hχ11
  obtain ⟨s, hs⟩ := (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11).surjective (conjX11 D x₀)
  rcases s with x | x
  · exfalso
    have hconj_pos : conjX11 D x₀ ∈ X11Pos hD_neg hD_fund hχ11 := by
      have : x.1 = conjX11 D x₀ := hs
      rw [← this]; exact x.2
    have hx₀_pos : x₀ ∈ X11Pos hD_neg hD_fund hχ11 := ⟨1, clKAct11_one hD_neg hD_fund x₀⟩
    obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep x₀
    rcases p₀ with ⟨i₀, φ₀⟩
    rw [← hp₀] at hx₀_pos hconj_pos
    have h1_mem : (1 : B11) ∈ bimod11 i₀ i₀ := by cases i₀; exact O1.one_mem; exact O2.one_mem
    have hanti := antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₀_pos
      (show (⟦⟨i₀, ⟨φ₀.1.comp (conjK D), _⟩⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11 from hconj_pos)
      h1_mem
    have hdiff : φ₀.1 (omegaD D) * 1 - 1 * (φ₀.1.comp (conjK D)) (omegaD D) = φ₀.1 ⟨0, 1⟩ := by
      rw [mul_one, one_mul, AlgHom.comp_apply, conjK_omegaD, ← map_sub]
      congr 1; ext <;> simp [omegaD] <;> ring
    rw [hdiff] at hanti
    have hδ_O : φ₀.1 ⟨0, 1⟩ * invB11 j11 ∈ O11 i₀ := by cases i₀ <;> exact hanti
    obtain ⟨m, hm⟩ := nrd_O11_int i₀ hδ_O
    have hnrd_δ : nrd (φ₀.1 ⟨0, 1⟩) = -(D : ℚ) := by
      rw [nrd_algHom_B11 hD_neg φ₀.1 ⟨0, 1⟩]; simp
    have hq : (-(D : ℚ)) / 11 = (m : ℚ) := by
      rw [← hm, nrd_mul_B11, hnrd_δ, invB11_j11_eq,
        show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
      ring
    have hD_dvd : (11 : ℤ) ∣ D := ⟨-m, by exact_mod_cast (by push_cast; linarith : (D : ℚ) = ((11 * (-m) : ℤ) : ℚ))⟩
    have h11_zero : (D : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 11).mpr hD_dvd
    exact not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11 (h11_zero ▸ ⟨0, by simp⟩)
  · have hx_eq : tau11 D x.1 = conjX11 D x₀ := hs
    rw [← hx_eq, tau11_invol]
    exact x.2

/-! ### Section 4b: Norm of `idealProd11_rep` and the intertwining ideal bijection -/

lemma idealProd11_mono {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) {𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h : 𝔞 ≤ 𝔟) :
    idealProd11 φ L 𝔞 ≤ idealProd11 φ L 𝔟 := by
  rw [idealProd11, AddSubgroup.closure_le]
  rintro _ ⟨z, hz, γ, hγ, rfl⟩
  exact AddSubgroup.subset_closure ⟨z, hz, γ, h hγ, rfl⟩

lemma idealProd11_mul_right {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {x : B11} (hx : x ∈ idealProd11 φ L 𝔞) (γ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    x * φ γ.1 ∈ idealProd11 φ L 𝔞 := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    rw [mul_assoc, ← map_mul]
    exact AddSubgroup.subset_closure ⟨z, hz, α * γ, Ideal.mul_mem_right γ 𝔞 hα, rfl⟩
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha

lemma mem_ideal_iff_R11_mul_le_idealProd11 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (∀ z ∈ R11 i, z * φ α.1 ∈ idealProd11 φ (R11 i) 𝔞) ↔ α ∈ 𝔞 := by
  constructor
  · intro hle
    by_contra hnot
    let 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := 𝔞 ⊔ Ideal.span {α}
    have h𝔞_le_𝔟 : 𝔞 ≤ 𝔟 := le_sup_left
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔟))
    have hL_eq : idealProd11 φ (R11 i) 𝔟 = idealProd11 φ (R11 i) 𝔞 := by
      refine le_antisymm ?_ (idealProd11_mono φ (R11 i) h𝔞_le_𝔟)
      rw [idealProd11, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, γ, hγ, rfl⟩
      rw [Submodule.mem_sup] at hγ
      rcases hγ with ⟨a, ha, b, hb, rfl⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      have h1 : z * φ (a.1 + α.1 * c.1) = z * φ a.1 + (z * φ α.1) * φ c.1 := by
        rw [map_add, map_mul, mul_add, mul_assoc]
      change z * φ (a.1 + α.1 * c.1) ∈ idealProd11 φ (R11 i) 𝔞
      rw [h1]
      refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨z, hz, a, ha, rfl⟩) ?_
      have hzα : z * φ α.1 ∈ idealProd11 φ (R11 i) 𝔞 := hle z hz
      exact idealProd11_mul_right φ (R11 i) 𝔞 hzα c
    -- Pick a nonzero ideal `𝔠` such that `𝔟 * 𝔠 = Ideal.span {β}` is principal.
    let 𝔟0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
      ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
    obtain ⟨𝔠0, h𝔠0⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 𝔟0)⁻¹
    have hprinc : Submodule.IsPrincipal (𝔟 * 𝔠0.1) := by
      have h1 : ClassGroup.mk0 (𝔟0 * 𝔠0) = 1 := by rw [map_mul, h𝔠0, mul_inv_cancel]
      rwa [ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨β, hβ⟩ := hprinc
    have h𝔟𝔠_eq : 𝔟 * 𝔠0.1 = Ideal.span {β} := by simpa only [Ideal.submodule_span_eq] using hβ
    have h𝔠_ne : 𝔠0.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔠0.2
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, Ideal.span_singleton_zero] at h𝔟𝔠_eq
      exact mul_ne_zero h𝔟_ne h𝔠_ne h𝔟𝔠_eq
    have hle_β : 𝔞 * 𝔠0.1 ≤ Ideal.span {β} := by
      rw [← h𝔟𝔠_eq]; exact Ideal.mul_mono_left h𝔞_le_𝔟
    obtain ⟨𝔡, h𝔡_eq⟩ := Ideal.dvd_iff_le.mpr hle_β
    have hL_𝔡 : idealProd11 φ (R11 i) 𝔡 = R11 i := by
      have h1 : idealProd11 φ (R11 i) (𝔞 * 𝔠0.1) = idealProd11 φ (R11 i) (𝔟 * 𝔠0.1) := by
        rw [← idealProd11_mul_ideal, ← idealProd11_mul_ideal, hL_eq]
      rw [h𝔡_eq, h𝔟𝔠_eq, mul_comm (Ideal.span {β}) 𝔡, ← idealProd11_mul_ideal,
        idealProd11_span_singleton φ (R11 i)
          (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) β,
        idealProd11_span_singleton φ (idealProd11 φ (R11 i) 𝔡)
          (fun γ z hz ↦ idealProd11_mul_right φ (R11 i) 𝔡 hz γ) β] at h1
      have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
        hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
      ext z
      have hiff := congrArg (fun S : AddSubgroup B11 ↦ z * φ β.1 ∈ S) h1
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight] at hiff
      constructor
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mp ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB11 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB11 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mpr ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB11 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB11 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
    have h𝔡_ne : 𝔡 ≠ ⊥ := fun h0 ↦
      (Ideal.mul_eq_bot.mp (by rw [h𝔡_eq, h0, Ideal.mul_bot])).elim h𝔞 h𝔠_ne
    have h𝔡_top : 𝔡 = ⊤ := idealProd11_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔡 h𝔡_ne hL_𝔡
    rw [h𝔡_top, Ideal.mul_top, ← h𝔟𝔠_eq] at h𝔡_eq
    have h𝔞_eq_𝔟 : 𝔞 = 𝔟 := mul_right_cancel₀ h𝔠_ne h𝔡_eq
    exact hnot (h𝔞_eq_𝔟 ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton α)))
  · intro hα z hz
    exact AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩

lemma nrd_idealProd11_rep_nat {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    {g : B11} (hg : g ≠ 0)
    (hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)) :
    ∃ r : ℕ, 0 < r ∧
      nrd g * (if j then (2 : ℚ) else 1) = (r : ℚ) * (if i then (2 : ℚ) else 1) ∧
      (r = 1 ↔ 𝔞 = ⊤) := by
  have hL_le : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i := by
    rw [← hL_eq]
    exact idealProd11_le φ
      (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have hng_pos : 0 < nrd g := nrd_pos_B11 hg
  have htop_iff : (∀ z, z ∈ (R11 j).map (AddMonoidHom.mulRight g) ↔ z ∈ R11 i) ↔ 𝔞 = ⊤ := by
    constructor
    · intro hiff
      by_cases h𝔞0 : 𝔞 = ⊥
      · exfalso
        have h1 : (R11 j).map (AddMonoidHom.mulRight g) = ⊥ := by
          rw [← hL_eq, h𝔞0, idealProd11]
          rw [eq_bot_iff, AddSubgroup.closure_le]
          rintro _ ⟨z, _, γ, hγ, rfl⟩
          rw [Ideal.mem_bot] at hγ
          simp [hγ]
        have h1_mem : (1 : B11) ∈ O1 := O1.one_mem
        have hmem_bot : (if i then (⟨2, 0, 0, 0⟩ : B11) else 1) ∈ (⊥ : AddSubgroup B11) := by
          rw [← h1, hiff]
          cases i
          · exact O1.one_mem
          · exact ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I12_11]⟩
        rw [AddSubgroup.mem_bot] at hmem_bot
        cases i <;> simp at hmem_bot
        have := congrArg QuaternionAlgebra.re hmem_bot; norm_num at this
      · exact idealProd11_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔞 h𝔞0 (hL_eq.trans (AddSubgroup.ext hiff))
    · intro htop z
      rw [← hL_eq, htop]
      have htop_eq : idealProd11 φ (R11 i) ⊤ = R11 i := by
        refine le_antisymm (idealProd11_le φ
          (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) ⊤) ?_
        intro w hw
        exact AddSubgroup.subset_closure ⟨w, hw, 1, Submodule.mem_top, by simp⟩
      rw [htop_eq]
  cases i <;> cases j
  · have hgO1 : g ∈ O1 := hL_le ⟨1, O1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_O11_int false hgO1
    have hk_pos : 0 < k := by exact_mod_cast hk ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        have hk1 : k = 1 := by omega
        have hng1 : nrd g = 1 := by rw [hk, hk1, Int.cast_one]
        have hst : star g * g = 1 := by
          have := mul_star_eq_nrd (star g)
          rw [star_star, show nrd (star g) = nrd g by simp [nrd], hng1] at this
          simpa using this
        have hgst : g * star g = 1 := by
          have := mul_star_eq_nrd g; rw [hng1] at this; simpa using this
        intro z
        refine ⟨fun hz ↦ hL_le hz, fun hz ↦ ⟨z * star g, O1.mul_mem hz (star_mem_O11 false hgO1), ?_⟩⟩
        change z * star g * g = z; rw [mul_assoc, hst, mul_one]
      · intro hiff
        have h1mem : (1 : B11) ∈ (R11 false).map (AddMonoidHom.mulRight g) :=
          (hiff 1).mpr O1.one_mem
        rcases h1mem with ⟨a, ha, ha_eq⟩
        change a * g = 1 at ha_eq
        obtain ⟨ka, hka⟩ := nrd_O11_int false ha
        have hprod : nrd a * nrd g = 1 := by rw [← nrd_mul_B11, ha_eq]; simp [nrd]
        have hka_pos : 0 < ka := by
          have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at ha_eq; exact zero_ne_one ha_eq
          exact_mod_cast hka ▸ nrd_pos_B11 ha_ne
        have hkak : ka * k = 1 := by
          exact_mod_cast (by push_cast; rw [← hka, ← hk]; exact hprod : ((ka * k : ℤ) : ℚ) = 1)
        have hk1 : k = 1 := by nlinarith
        omega
  · have h2g : (2 : ℚ) • g ∈ bimod11 true false := two_smul_mem_bimod11_of_R11_mul_le false true hL_le
    obtain ⟨k, hk⟩ := nrd_bimod11_int true false h2g
    simp only [nrdScale11, Bool.true_eq_false, ↓reduceIte] at hk
    have h4g : nrd ((2 : ℚ) • g) = 4 * nrd g := by simp [nrd]; ring
    have h2ng : 2 * nrd g = (k : ℚ) := by linarith
    have hk_pos : 0 < k := by exact_mod_cast h2ng ▸ mul_pos (by norm_num : (0 : ℚ) < 2) hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [↓reduceIte, Bool.false_eq_true, mul_one]
      rw [mul_comm, h2ng]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        exfalso
        have hk1 : k = 1 := by omega
        rcases h2g with ⟨x, hx, hx_eq⟩
        have hnx : nrd x = 2 := by
          have : nrd (star x) = nrd x := by simp [nrd]
          rw [← this, show star x = (2 : ℚ) • g from hx_eq, hk, hk1]; norm_num
        exact nrd_I12_11_ne_two hx hnx
      · intro hiff
        exfalso
        have h1 : (R11 true).map (AddMonoidHom.mulRight g) = R11 false := AddSubgroup.ext hiff
        have h1' : (R11 false).map (AddMonoidHom.mulRight (1 : B11)) = (R11 true).map (AddMonoidHom.mulRight g) := by
          rw [h1]; ext z; simp
        obtain ⟨hft, _, _⟩ := R11_map_mulRight_eq_iff (i₁ := false) (i₂ := true) one_ne_zero hg h1'
        exact Bool.false_ne_true hft
  · have hgI12 : g ∈ I12_11 := hL_le ⟨1, O1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_bimod11_int false true hgI12
    simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hk, mul_comm]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        exfalso
        have hk1 : k = 1 := by omega
        exact nrd_I12_11_ne_two hgI12 (by rw [hk, hk1]; norm_num)
      · intro hiff
        exfalso
        have h1 : (R11 false).map (AddMonoidHom.mulRight g) = R11 true := AddSubgroup.ext hiff
        have h1' : (R11 true).map (AddMonoidHom.mulRight (1 : B11)) = (R11 false).map (AddMonoidHom.mulRight g) := by
          rw [h1]; ext z; simp
        obtain ⟨htf, _, _⟩ := R11_map_mulRight_eq_iff (i₁ := true) (i₂ := false) one_ne_zero hg h1'
        exact Bool.false_ne_true htf.symm
  · have hgO2 : g ∈ O2 := (mul_mem_I12_11_iff_mem_O2 g).mp fun a ha ↦ hL_le ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := nrd_O11_int true hgO2
    have hk_pos : 0 < k := by exact_mod_cast hk ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [hk]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        have hk1 : k = 1 := by omega
        have hng1 : nrd g = 1 := by rw [hk, hk1, Int.cast_one]
        have hst : star g * g = 1 := by
          have := mul_star_eq_nrd (star g)
          rw [star_star, show nrd (star g) = nrd g by simp [nrd], hng1] at this
          simpa using this
        intro z
        refine ⟨fun hz ↦ hL_le hz, fun hz ↦ ⟨z * star g, I12_11_mul_O2 hz (star_mem_O11 true hgO2), ?_⟩⟩
        change z * star g * g = z; rw [mul_assoc, hst, mul_one]
      · intro hiff
        have h1 : (R11 true).map (AddMonoidHom.mulRight (1 : B11)) = (R11 true).map (AddMonoidHom.mulRight g) := by
          rw [AddSubgroup.ext hiff]; ext z; simp
        obtain ⟨_, u, hu⟩ := R11_map_mulRight_eq_iff (i₁ := true) (i₂ := true) one_ne_zero hg h1
        have hng1 : nrd g = 1 := by
          have h1' : nrd (1 : B11) = nrd (u.1 : B11) * nrd g := by rw [← nrd_mul_B11, ← hu]
          rw [nrd_unit_O11 true u, one_mul, show nrd (1 : B11) = 1 by simp [nrd]] at h1'
          exact h1'.symm
        have hk1 : k = 1 := by exact_mod_cast (hk.symm.trans hng1)
        omega

/-- For any nonzero ideal `𝔞` of `𝓞 K` and `idealProd11 φ (R11 i) 𝔞 = (R11 j).map (mulRight g)`,
`nrd g * (if j then 2 else 1) = Ideal.absNorm 𝔞 * (if i then 2 else 1)`. -/
lemma nrd_idealProd11_rep {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∀ {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (_hφ : φ (omegaD D) ∈ O11 i)
      {g : B11} (_hg : g ≠ 0)
      (_hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)),
      nrd g * (if j then (2 : ℚ) else 1) =
        (Ideal.absNorm 𝔞 : ℚ) * (if i then (2 : ℚ) else 1) := by
  -- Strong induction on `Ideal.absNorm 𝔞`.
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n →
      ∀ {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (_hφ : φ (omegaD D) ∈ O11 i)
        {g : B11} (_hg : g ≠ 0)
        (_hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)),
        nrd g * (if j then (2 : ℚ) else 1) =
          (Ideal.absNorm 𝔞 : ℚ) * (if i then (2 : ℚ) else 1) by
    intro i j φ hφ g hg hL_eq
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl hφ hg hL_eq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 h𝔞 hn i j φ hφ g hg hL_eq
    by_cases htop : 𝔞 = ⊤
    · subst htop
      obtain ⟨r, _, hr_eq, hr_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ hg hL_eq
      rw [hr_top.mpr rfl] at hr_eq
      rw [Ideal.absNorm_top]
      simpa using hr_eq
    · -- Pick a maximal (hence prime) ideal `𝔭 ≥ 𝔞`, write `𝔞 = 𝔭 * 𝔟`.
      obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      -- First prove the formula for `𝔭`!
      have h𝔭_formula : ∀ {i' j' : Bool} {φ' : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11}
          (_hφ' : φ' (omegaD D) ∈ O11 i') {g' : B11} (_hg' : g' ≠ 0)
          (_hL' : idealProd11 φ' (R11 i') 𝔭 = (R11 j').map (AddMonoidHom.mulRight g')),
          nrd g' * (if j' then (2 : ℚ) else 1) =
            (Ideal.absNorm 𝔭 : ℚ) * (if i' then (2 : ℚ) else 1) := by
        intro i' j' φ' hφ' g' hg' hL'
        -- Find the rational prime `q` lying below `𝔭`.
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          by_contra hle1
          have heq1 : Ideal.absNorm 𝔭 = 1 := by omega
          exact h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp heq1)
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hchar : ∀ (a b : ℕ), ((a * b : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ((a : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∨
              ((b : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := fun a b hab ↦ by
            rw [Nat.cast_mul] at hab; exact h𝔭_prime.mem_or_mem hab
          -- Since `𝔭` is prime, every prime divisor of `Ideal.absNorm 𝔭` is unique, hence `q ∈ 𝔭`.
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨k, rfl⟩ := hpm
                rcases hchar p k hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k hk_lt hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp₀_mem)
          have hdvd_norm : Ideal.absNorm 𝔭 ∣ Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
            Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          have hnorm_p₀ : Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p₀ ^ 2 := by
            rw [Ideal.absNorm_span_singleton]
            have h1 : Algebra.norm ℤ ((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = (p₀ : ℤ) ^ 2 := by
              have hfin : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = 2 := by
                have := NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ (D : ℚ) 0)
                have h2 : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
                  QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
                omega
              rw [show ((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ _ (p₀ : ℤ) by simp,
                Algebra.norm_algebraMap, hfin]
            rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
          rw [hnorm_p₀] at hdvd_norm
          have hq_dvd_p₀ : q ∣ p₀ ^ 2 := dvd_trans hq_dvd hdvd_norm
          have hq_eq : q = p₀ := (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp (hq_prime.dvd_of_dvd_pow hq_dvd_p₀)
          rw [hq_eq]; exact_mod_cast hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        have hnorm_q : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have h1 : Algebra.norm ℤ ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = (q : ℤ) ^ 2 := by
            have hfin : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = 2 := by
              have := NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ (D : ℚ) 0)
              have h2 : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
                QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
              omega
            rw [show ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ _ (q : ℤ) by simp,
              Algebra.norm_algebraMap, hfin]
          rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        obtain ⟨r₁, hr₁_pos, hr₁_eq, hr₁_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ' hg' hL'
        have hr₁_gt1 : 1 < r₁ := by
          have : r₁ ≠ 1 := fun h1 ↦ h𝔭_ne_top (hr₁_top.mp h1)
          omega
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          have hL_q : idealProd11 φ' (R11 i') 𝔭 = (R11 i').map (AddMonoidHom.mulRight ((q : ℚ) : B11)) := by
            rw [← hq_eq]
            have hsp := idealProd11_span_singleton φ' (R11 i')
              (fun γ z hz ↦ (mul_mem_R11_iff i' _).mpr (algHom_mem_O11 hD_neg hD_fund i' φ' hφ' γ) z hz)
              ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
            have hφq : φ' (((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11) := by
              change φ' ((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11)
              rw [map_intCast]; ext <;> simp
            rwa [hφq] at hsp
          have hq_ne_B : ((q : ℚ) : B11) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0
            simp at this; exact hq_prime.ne_zero this
          obtain ⟨hij', u, hu⟩ := R11_map_mulRight_eq_iff hq_ne_B hg' (hL_q.symm.trans hL')
          subst hij'
          have hng' : nrd g' = (q : ℚ) ^ 2 := by
            have h1 : nrd ((q : ℚ) : B11) = nrd (u.1 : B11) * nrd g' := by
              rw [← nrd_mul_B11, ← hu]
            rw [nrd_unit_O11 i' u, one_mul, show nrd ((q : ℚ) : B11) = (q : ℚ) ^ 2 by simp [nrd]] at h1
            exact h1.symm
          rw [hng', ← hq_eq, hnorm_q]; push_cast; ring
        · have h𝔮_ne : 𝔮 ≠ ⊥ := by
            intro h0; rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          set φ'' := (conjB11 hg').toAlgHom.comp φ'
          have hφ'' : φ'' (omegaD D) ∈ O11 j' := by
            rw [← mul_mem_R11_iff j']
            intro a ha
            have ha' : a * g' ∈ idealProd11 φ' (R11 i') 𝔭 := hL' ▸ ⟨a, ha, rfl⟩
            have hmul : (a * g') * φ' (omegaD D) ∈ idealProd11 φ' (R11 i') 𝔭 :=
              idealProd11_mul_right φ' (R11 i') 𝔭 ha' ⟨omegaD D, omegaD_isIntegral hD_fund⟩
            rw [hL'] at hmul
            rcases hmul with ⟨b, hb, hb_eq⟩
            have hbeq : a * φ'' (omegaD D) = b := by
              change a * (g' * φ' (omegaD D) * invB11 g') = b
              have hb_eq' : b * g' = a * g' * φ' (omegaD D) := hb_eq
              have := congrArg (· * invB11 g') hb_eq'
              rw [mul_assoc b, mul_invB11 hg', mul_one] at this
              rw [this]; simp only [mul_assoc]
            rwa [hbeq]
          obtain ⟨k', g'', hg'', hL'', _⟩ := idealProd11_rep hD_neg hD_fund j' φ'' hφ'' 𝔮 h𝔮_ne
          obtain ⟨r₂, hr₂_pos, hr₂_eq, hr₂_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ'' hg'' hL''
          have hr₂_gt1 : 1 < r₂ := by
            have : r₂ ≠ 1 := fun h1 ↦ h𝔮_top (hr₂_top.mp h1)
            omega
          -- Combine `hL'` and `hL''` to get `idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 k').map (mulRight (g'' * g'))`.
          have hL_prod : idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 k').map (AddMonoidHom.mulRight (g'' * g')) := by
            rw [← idealProd11_mul_ideal, hL']
            have hmap : idealProd11 φ' ((R11 j').map (AddMonoidHom.mulRight g')) 𝔮 =
                (idealProd11 φ'' (R11 j') 𝔮).map (AddMonoidHom.mulRight g') := by
              rw [show φ'' = (conjB11 hg').toAlgHom.comp φ' from rfl, idealProd11_conjB11, AddSubgroup.map_map]
              ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
              constructor
              · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg', mul_one]⟩
              · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg', mul_one]
            rw [hmap, hL'', AddSubgroup.map_map]
            congr 1; ext1 z; exact mul_assoc z g'' g'
          have hL_q : idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 i').map (AddMonoidHom.mulRight ((q : ℚ) : B11)) := by
            rw [← hq_eq]
            have hsp := idealProd11_span_singleton φ' (R11 i')
              (fun γ z hz ↦ (mul_mem_R11_iff i' _).mpr (algHom_mem_O11 hD_neg hD_fund i' φ' hφ' γ) z hz)
              ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
            have hφq : φ' (((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11) := by
              change φ' ((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11)
              rw [map_intCast]; ext <;> simp
            rwa [hφq] at hsp
          have hq_ne_B : ((q : ℚ) : B11) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0
            simp at this; exact hq_prime.ne_zero this
          have hgg_ne : g'' * g' ≠ 0 := fun h0 ↦ hg'' (by
            have := congrArg (· * invB11 g') h0
            rwa [mul_assoc, mul_invB11 hg', mul_one, zero_mul] at this)
          obtain ⟨hik', u, hu⟩ := R11_map_mulRight_eq_iff hq_ne_B hgg_ne (hL_q.symm.trans hL_prod)
          subst hik'
          have hnrd_prod : nrd g'' * nrd g' = (q : ℚ) ^ 2 := by
            have h1 : nrd ((q : ℚ) : B11) = nrd (u.1 : B11) * (nrd g'' * nrd g') := by
              rw [← nrd_mul_B11, ← nrd_mul_B11, ← hu]
            rw [nrd_unit_O11 i' u, one_mul, show nrd ((q : ℚ) : B11) = (q : ℚ) ^ 2 by simp [nrd]] at h1
            exact h1.symm
          have hr12_q : ((r₁ * r₂ : ℕ) : ℚ) = ((q ^ 2 : ℕ) : ℚ) := by
            have hsi : (if i' then (2 : ℚ) else 1) ≠ 0 := by cases i' <;> norm_num
            have hsj : (if j' then (2 : ℚ) else 1) ≠ 0 := by cases j' <;> norm_num
            have hmul : (nrd g' * (if j' then (2 : ℚ) else 1)) * (nrd g'' * (if i' then (2 : ℚ) else 1)) =
                ((r₁ : ℚ) * (if i' then (2 : ℚ) else 1)) * ((r₂ : ℚ) * (if j' then (2 : ℚ) else 1)) := by
              rw [hr₁_eq, hr₂_eq]
            have hmul2 : (nrd g'' * nrd g') * ((if i' then (2 : ℚ) else 1) * (if j' then (2 : ℚ) else 1)) =
                ((r₁ : ℚ) * (r₂ : ℚ)) * ((if i' then (2 : ℚ) else 1) * (if j' then (2 : ℚ) else 1)) := by
              linarith
            have hcancel := mul_right_cancel₀ (mul_ne_zero hsi hsj) hmul2
            push_cast; linarith
          have hr12 : r₁ * r₂ = q ^ 2 := by exact_mod_cast hr12_q
          have hr₁_eq_q : r₁ = q := by
            have hdvd1 : r₁ ∣ q ^ 2 := ⟨r₂, hr12.symm⟩
            rcases (Nat.dvd_prime_pow hq_prime).mp hdvd1 with ⟨e, he_le, rfl⟩
            have he1 : e = 1 := by
              by_contra hne
              interval_cases e
              · simp at hr₁_gt1
              · exact hne rfl
              · rw [pow_two] at hr12
                have : r₂ = 1 := by nlinarith [hq_prime.pos]
                omega
            simp [he1]
          have hnorm_p_eq_q : Ideal.absNorm 𝔭 = q := by
            have hmul_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
              rw [← map_mul, ← hq_eq, hnorm_q]
            have h𝔮_gt1 : 1 < Ideal.absNorm 𝔮 := by
              have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
              have hne1 : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
              omega
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮, hmul_norm.symm⟩ with ⟨e, he_le, heq⟩
            rw [heq] at hmul_norm hgt1_p ⊢
            have he1 : e = 1 := by
              by_contra hne
              interval_cases e
              · simp at hgt1_p
              · exact hne rfl
              · rw [pow_two] at hmul_norm
                have : Ideal.absNorm 𝔮 = 1 := by nlinarith [hq_prime.pos]
                omega
            simp [he1]
          rw [hr₁_eq, hr₁_eq_q, hnorm_p_eq_q]
      -- Now apply `h𝔭_formula` and `ih` to `𝔞 = 𝔭 * 𝔟`!
      obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔭 h𝔭_ne_bot
      obtain ⟨j₂, g₂, hg₂, hL₂, _⟩ := idealProd11_rep hD_neg hD_fund j₁ ((conjB11 hg₁).toAlgHom.comp φ) hφ₁ 𝔟 h𝔟_ne
      have hL_prod : idealProd11 φ (R11 i) 𝔞 = (R11 j₂).map (AddMonoidHom.mulRight (g₂ * g₁)) := by
        rw [h𝔞_eq, ← idealProd11_mul_ideal, hL₁]
        have hmap : idealProd11 φ ((R11 j₁).map (AddMonoidHom.mulRight g₁)) 𝔟 =
            (idealProd11 ((conjB11 hg₁).toAlgHom.comp φ) (R11 j₁) 𝔟).map (AddMonoidHom.mulRight g₁) := by
          rw [idealProd11_conjB11, AddSubgroup.map_map]
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
          constructor
          · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg₁, mul_one]⟩
          · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg₁, mul_one]
        rw [hmap, hL₂, AddSubgroup.map_map]
        congr 1; ext1 z; exact mul_assoc z g₂ g₁
      have hgg_ne : g₂ * g₁ ≠ 0 := fun h0 ↦ hg₂ (by
        have := congrArg (· * invB11 g₁) h0
        rwa [mul_assoc, mul_invB11 hg₁, mul_one, zero_mul] at this)
      obtain ⟨hjj₂, u, hu⟩ := R11_map_mulRight_eq_iff hg hgg_ne (hL_eq.symm.trans hL_prod)
      subst hjj₂
      have hng_eq : nrd g = nrd g₂ * nrd g₁ := by
        rw [hu, nrd_mul_B11, nrd_unit_O11 j u, one_mul, nrd_mul_B11]
      have h1 := h𝔭_formula hφ hg₁ hL₁
      have h𝔟_lt : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]
        have hpos_b : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
        have hpos_p : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact lt_mul_of_one_lt_left hpos_b (by omega)
      have h2 := ih (Ideal.absNorm 𝔟) h𝔟_lt 𝔟 h𝔟_ne rfl hφ₁ hg₂ hL₂
      rw [hng_eq, h𝔞_eq, map_mul, Nat.cast_mul]
      have hsj₁ : (if j₁ then (2 : ℚ) else 1) ≠ 0 := by cases j₁ <;> norm_num
      apply mul_right_cancel₀ hsj₁
      calc (nrd g₂ * nrd g₁) * (if j then (2 : ℚ) else 1) * (if j₁ then (2 : ℚ) else 1)
          = (nrd g₂ * (if j then (2 : ℚ) else 1)) * (nrd g₁ * (if j₁ then (2 : ℚ) else 1)) := by ring
        _ = ((Ideal.absNorm 𝔟 : ℚ) * (if j₁ then (2 : ℚ) else 1)) *
              ((Ideal.absNorm 𝔭 : ℚ) * (if i then (2 : ℚ) else 1)) := by rw [h2, h1]
        _ = (Ideal.absNorm 𝔭 : ℚ) * (Ideal.absNorm 𝔟 : ℚ) * (if i then (2 : ℚ) else 1) *
              (if j₁ then (2 : ℚ) else 1) := by ring

lemma card_intertwining_11_eq {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (hC : clKAct11 hD_neg hD_fund C (⟦⟨i₁, φ₁⟩⟧ : X11 D) = ⟦⟨i₂, φ₂⟩⟧)
    {k : ℕ} (hk : 0 < k) :
    {c ∈ (bimod11 i₁ i₂ : Set B11) |
      φ₁.1 ⟨0, 1⟩ * c = c * φ₂.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ i₂ * (k : ℚ)}.ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ *
        GrossGenus.idealClassCount C⁻¹ k := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective C
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  rw [clKAct11_mk0] at hC
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i₁ φ₁.1 φ₁.2 𝔞.1 h𝔞_ne
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne φ₁.2 hg hL_eq hφ'] at hC
  obtain ⟨hj, u, hu⟩ := Quotient.exact hC
  dsimp only at hj u hu
  subst hj
  let h : B11 := (u.1 : B11) * g
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have hh_ne : h ≠ 0 := fun h0 ↦ hg (by
    have := congrArg (invB11 (u.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu_ne, one_mul, mul_zero] at this)
  have hinv_h : invB11 h = invB11 g * invB11 (u.1 : B11) := by
    have hmul : h * (invB11 g * invB11 (u.1 : B11)) = 1 := by
      dsimp only [h]; rw [mul_assoc, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hu_ne]
    have := congrArg (invB11 h * ·) hmul
    rw [← mul_assoc, invB11_mul hh_ne, one_mul, mul_one] at this
    exact this.symm
  have hφ₂_eq : ∀ z, φ₂.1 z = h * φ₁.1 z * invB11 h := fun z ↦ by
    have hz := hu z
    change φ₂.1 z = (u.1 : B11) * (g * φ₁.1 z * invB11 g) * invB11 (u.1 : B11) at hz
    rw [hz, hinv_h]; dsimp only [h]; simp only [mul_assoc]
  have hL_h : idealProd11 φ₁.1 (R11 i₁) 𝔞.1 = (R11 j).map (AddMonoidHom.mulRight h) := by
    rw [hL_eq]
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 a ha, ?_⟩
      change a * (u.inv : B11) * ((u.1 : B11) * g) = a * g
      rw [← mul_assoc, mul_assoc a, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val,
        mul_one]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 a ha, mul_assoc a (u.1 : B11) g⟩
  have hnrd_h : nrd h * (if j then (2 : ℚ) else 1) =
      (Ideal.absNorm 𝔞.1 : ℚ) * (if i₁ then (2 : ℚ) else 1) :=
    nrd_idealProd11_rep hD_neg hD_fund 𝔞.1 h𝔞_ne φ₁.2 hh_ne hL_h
  -- Define `𝔞'`: `Ideal.span {2} * 𝔞` if `i₁ = true ∧ j = false`, else `𝔞`.
  have h2_ne_OK : ((2 : ℤ) : 𝓞 K) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : 𝓞 K ↦ (x : K).re) h0
    change (((2 : ℤ) : K)).re = 0 at hre
    rw [QuadraticAlgebra.re_intCast] at hre; norm_num at hre
  let ideal2 : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨Ideal.span {((2 : ℤ) : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.span_singleton_eq_bot.mp h2_ne_OK)⟩
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 K)) := if i₁ && !j then ideal2 * 𝔞 else 𝔞
  have h𝔞'_ne : 𝔞'.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞'.2
  have h𝔞'_cls : ClassGroup.mk0 𝔞' = ClassGroup.mk0 𝔞 := by
    dsimp only [𝔞']
    split_ifs
    · rw [map_mul, show ClassGroup.mk0 ideal2 = 1 from by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨((2 : ℤ) : 𝓞 K), by simp [Ideal.submodule_span_eq]⟩,
        one_mul]
    · rfl
  have hnorm2 : Ideal.absNorm ideal2.1 = 4 := by
    have hq : (Ideal.absNorm ideal2.1 : ℚ) = 4 := by
      rw [show ideal2.1 = Ideal.span {((2 : ℤ) : 𝓞 K)} from rfl,
        absNorm_span_singleton_eq_norm_K hD_neg]
      change (((2 : ℤ) : K)).re ^ 2 - (D : ℚ) * (((2 : ℤ) : K)).im ^ 2 = 4
      rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; norm_num
    exact_mod_cast hq
  have hnrd_scale_h : nrdScale11 i₁ j * nrd h = (Ideal.absNorm 𝔞'.1 : ℚ) := by
    dsimp only [𝔞', nrdScale11]
    cases i₁ <;> cases j
    · simp at hnrd_h ⊢; linarith
    · simp at hnrd_h ⊢; linarith
    · simp at hnrd_h
      change 2 * nrd h = (Ideal.absNorm (ideal2.1 * 𝔞.1) : ℚ)
      rw [map_mul, hnorm2, Nat.cast_mul]; push_cast; linarith
    · simp at hnrd_h ⊢; linarith
  have hL_𝔞' : idealProd11 φ₁.1 (R11 i₁) 𝔞'.1 =
      (R11 j).map (AddMonoidHom.mulRight ((if i₁ && !j then (2 : ℚ) else 1) • h)) := by
    dsimp only [𝔞']
    split_ifs with htf
    · change idealProd11 φ₁.1 (R11 i₁) (Ideal.span {((2 : ℤ) : 𝓞 K)} * 𝔞.1) = _
      rw [mul_comm, ← idealProd11_mul_ideal, hL_h,
        idealProd11_span_singleton φ₁.1 ((R11 j).map (AddMonoidHom.mulRight h))
          (fun γ z hz ↦ by
            rw [← hL_h] at hz ⊢
            exact idealProd11_mul_right φ₁.1 (R11 i₁) 𝔞.1 hz γ)
          ((2 : ℤ) : 𝓞 K),
        AddSubgroup.map_map]
      congr 1; ext1 z
      change z * h * φ₁.1 ((2 : ℤ) : K) = z * ((2 : ℚ) • h)
      have h2K : ((2 : ℤ) : K) = (2 : ℚ) • (1 : K) := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h2K, map_smul, map_one, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
    · rw [one_smul]; exact hL_h
  -- Characterization of the intertwining set in terms of `α ∈ 𝔞'.1`.
  let Sα : Set (𝓞 K) := { α : 𝓞 K | α ∈ 𝔞'.1 ∧ Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k }
  have hbij_α : {c ∈ (bimod11 i₁ j : Set B11) |
      φ₁.1 ⟨0, 1⟩ * c = c * φ₂.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ j * (k : ℚ)}.ncard = Sα.ncard := by
    symm
    refine Set.ncard_congr (fun α _ ↦ φ₁.1 α.1 * invB11 h) ?_ ?_ ?_
    · rintro α ⟨hα_mem, hα_norm⟩
      have hcomm : φ₁.1 ⟨0, 1⟩ * (φ₁.1 α.1 * invB11 h) = (φ₁.1 α.1 * invB11 h) * φ₂.1 ⟨0, 1⟩ := by
        rw [hφ₂_eq ⟨0, 1⟩]
        calc φ₁.1 ⟨0, 1⟩ * (φ₁.1 α.1 * invB11 h)
            = φ₁.1 (⟨0, 1⟩ * α.1) * invB11 h := by rw [map_mul, mul_assoc]
          _ = φ₁.1 (α.1 * ⟨0, 1⟩) * invB11 h := by rw [mul_comm]
          _ = φ₁.1 α.1 * (invB11 h * h) * φ₁.1 ⟨0, 1⟩ * invB11 h := by
              rw [invB11_mul hh_ne, mul_one, map_mul, mul_assoc]
          _ = (φ₁.1 α.1 * invB11 h) * (h * φ₁.1 ⟨0, 1⟩ * invB11 h) := by simp only [mul_assoc]
      have hnrd_c : nrd (φ₁.1 α.1 * invB11 h) = nrdScale11 i₁ j * (k : ℚ) := by
        have hnh_pos : 0 < nrd h := nrd_pos_B11 hh_ne
        have hinv_nrd : nrd (invB11 h) = (nrd h)⁻¹ := by
          have h1 : nrd h * nrd (invB11 h) = 1 := by
            rw [← nrd_mul_B11, mul_invB11 hh_ne]; simp [nrd]
          exact eq_inv_of_mul_eq_one_right h1
        rw [nrd_mul_B11, hinv_nrd, nrd_algHom_B11 hD_neg φ₁.1 α.1,
          ← absNorm_span_singleton_eq_norm_K hD_neg α, hα_norm, Nat.cast_mul, ← hnrd_scale_h]
        field_simp [hnh_pos.ne']
      have hc_bim : φ₁.1 α.1 * invB11 h ∈ bimod11 i₁ j := by
        have hle : ∀ z ∈ R11 i₁, z * φ₁.1 α.1 ∈ (R11 j).map (AddMonoidHom.mulRight ((if i₁ && !j then (2 : ℚ) else 1) • h)) := by
          intro z hz
          rw [← hL_𝔞']
          exact AddSubgroup.subset_closure ⟨z, hz, α, hα_mem, rfl⟩
        cases i₁ <;> cases j
        · obtain ⟨a, ha, ha_eq⟩ := hle 1 O1.one_mem
          change a * ((1 : ℚ) • h) = 1 * φ₁.1 α.1 at ha_eq
          rw [one_smul, one_mul] at ha_eq
          have hca : φ₁.1 α.1 * invB11 h = a := by
            rw [← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [hca]
        · obtain ⟨a, ha, ha_eq⟩ := hle 1 O1.one_mem
          change a * ((1 : ℚ) • h) = 1 * φ₁.1 α.1 at ha_eq
          rw [one_smul, one_mul] at ha_eq
          have hca : φ₁.1 α.1 * invB11 h = a := by
            rw [← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [hca]
        · have hmap : (R11 true).map (AddMonoidHom.mulRight ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h))) ≤ R11 false := by
            rintro _ ⟨z, hz, rfl⟩
            obtain ⟨a, ha, ha_eq⟩ := hle z hz
            change a * ((2 : ℚ) • h) = z * φ₁.1 α.1 at ha_eq
            have heq : z * ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h)) = a := by
              rw [Algebra.mul_smul_comm, ← mul_assoc, ← ha_eq, Algebra.mul_smul_comm,
                Algebra.smul_mul_assoc, mul_assoc, mul_invB11 hh_ne, mul_one, smul_smul]
              norm_num
            change z * ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h)) ∈ R11 false
            rwa [heq]
          have h2 := two_smul_mem_bimod11_of_R11_mul_le false true hmap
          rwa [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul] at h2
        · change φ₁.1 α.1 * invB11 h ∈ O2
          rw [← mul_mem_I12_11_iff_mem_O2]
          intro z hz
          obtain ⟨a, ha, ha_eq⟩ := hle z hz
          change a * ((1 : ℚ) • h) = z * φ₁.1 α.1 at ha_eq
          rw [one_smul] at ha_eq
          have heq : z * (φ₁.1 α.1 * invB11 h) = a := by
            rw [← mul_assoc, ← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [heq]
      exact ⟨hc_bim, hcomm, hnrd_c⟩
    · intro α₁ α₂ _ _ heq
      have h1 := congrArg (· * h) heq
      rw [mul_assoc, mul_assoc, invB11_mul hh_ne, mul_one, mul_one] at h1
      exact Subtype.ext (RingHom.injective φ₁.1.toRingHom h1)
    · rintro c ⟨hc_bim, hcomm, hnrd_c⟩
      have hch_comm : (c * h) * φ₁.1 ⟨0, 1⟩ = φ₁.1 ⟨0, 1⟩ * (c * h) := by
        have h1 : h * φ₁.1 ⟨0, 1⟩ = φ₂.1 ⟨0, 1⟩ * h := by
          rw [hφ₂_eq ⟨0, 1⟩, mul_assoc (h * _), invB11_mul hh_ne, mul_one]
        rw [mul_assoc, h1, ← mul_assoc, ← hcomm, mul_assoc]
      obtain ⟨αK, hαK⟩ := centralizer_K_in_B11 hD_neg φ₁.1 hch_comm
      have hle_𝔞' : ∀ z ∈ R11 i₁, z * φ₁.1 αK ∈ idealProd11 φ₁.1 (R11 i₁) 𝔞'.1 := by
        intro z hz
        rw [hL_𝔞', hαK, ← mul_assoc]
        cases i₁ <;> cases j
        · exact ⟨z * c, O1.mul_mem hz hc_bim, by simp⟩
        · exact ⟨z * c, O1_mul_mem_I12_11 hz hc_bim, by simp⟩
        · rcases hc_bim with ⟨y, hy, rfl⟩
          refine ⟨(1 / 2 : ℚ) • (z * star y), I12_11_mul_star_I12_11_div2 hz hy, ?_⟩
          change ((1 / 2 : ℚ) • (z * star y)) * ((2 : ℚ) • h) = (z * star y) * h
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
        · exact ⟨z * c, I12_11_mul_O2 hz hc_bim, by simp⟩
      have hφ_O : φ₁.1 αK ∈ O11 i₁ := by
        rw [← mul_mem_R11_iff i₁]
        intro z hz
        exact idealProd11_le φ₁.1
          (fun γ w hw ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁.1 φ₁.2 γ) w hw)
          𝔞'.1 (hle_𝔞' z hz)
      have hα_int : IsIntegral ℤ αK := by
        obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_O11 i₁ hφ_O
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ₁.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ₁.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ₁.1.toRingHom αK
      let α : 𝓞 K := ⟨αK, hα_int⟩
      have hα_mem : α ∈ 𝔞'.1 :=
        (mem_ideal_iff_R11_mul_le_idealProd11 hD_neg hD_fund φ₁.2 h𝔞'_ne α).mp hle_𝔞'
      have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k := by
        have hq : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞'.1 * k : ℕ) : ℚ) := by
          rw [absNorm_span_singleton_eq_norm_K hD_neg α, ← nrd_algHom_B11 hD_neg φ₁.1 α.1,
            show φ₁.1 α.1 = c * h from hαK, nrd_mul_B11, hnrd_c, Nat.cast_mul, ← hnrd_scale_h]
          ring
        exact_mod_cast hq
      refine ⟨α, ⟨hα_mem, hα_norm⟩, ?_⟩
      rw [show φ₁.1 α.1 = c * h from hαK, mul_assoc, mul_invB11 hh_ne, mul_one]
  rw [hbij_α]
  -- Now count `Sα.ncard = Nat.card (𝓞 K)ˣ * GrossGenus.idealClassCount (ClassGroup.mk0 𝔞)⁻¹ k`.
  let SI : Finset (nonZeroDivisors (Ideal (𝓞 K))) :=
    (Ideal.absNormFiber (𝓞 K) k).filter (fun I ↦ ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹)
  change Sα.ncard = Nat.card (𝓞 K)ˣ * SI.card
  -- For each `I ∈ SI`, `𝔞' * I` is principal of norm `Ideal.absNorm 𝔞' * k`, with `w_K` generators.
  have hgen : ∀ I ∈ SI, ∃ α : 𝓞 K, Ideal.span {α} = 𝔞'.1 * I.1 := by
    intro I hI
    simp only [SI, Finset.mem_filter] at hI
    have h1 : ClassGroup.mk0 (𝔞' * I) = 1 := by
      rw [map_mul, h𝔞'_cls, hI.2, mul_inv_cancel]
    rw [ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨α, hα⟩ := h1
    exact ⟨α, by simpa only [Ideal.submodule_span_eq, Submonoid.coe_mul] using hα.symm⟩
  let fib : nonZeroDivisors (Ideal (𝓞 K)) → Set (𝓞 K) :=
    fun I ↦ { α : 𝓞 K | Ideal.span {α} = 𝔞'.1 * I.1 }
  have hSα_eq : Sα = ⋃ I ∈ (SI : Set (nonZeroDivisors (Ideal (𝓞 K)))), fib I := by
    ext α
    simp only [Sα, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, fib, SI,
      Finset.mem_filter, Ideal.mem_absNormFiber]
    constructor
    · rintro ⟨hα_mem, hα_norm⟩
      have hle : Ideal.span {α} ≤ 𝔞'.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
      obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔞'_pos : 0 < Ideal.absNorm 𝔞'.1 :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞'_ne)
      have h𝔟_norm : Ideal.absNorm 𝔟 = k := by
        have hmul : Ideal.absNorm 𝔞'.1 * Ideal.absNorm 𝔟 = Ideal.absNorm 𝔞'.1 * k := by
          rw [← map_mul, ← h𝔟_eq, hα_norm]
        exact mul_left_cancel₀ h𝔞'_pos.ne' hmul
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ by rw [h0, Ideal.absNorm_bot] at h𝔟_norm; omega
      let I : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have hI_cls : ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← h𝔞'_cls, ← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, by simpa only [Ideal.submodule_span_eq, Submonoid.coe_mul] using h𝔟_eq.symm⟩
      exact ⟨I, ⟨h𝔟_norm, hI_cls⟩, h𝔟_eq⟩
    · rintro ⟨I, ⟨hI_norm, _⟩, hα_eq⟩
      refine ⟨?_, ?_⟩
      · have hle : Ideal.span {α} ≤ 𝔞'.1 := by rw [hα_eq]; exact Ideal.mul_le_left
        exact hle (Ideal.subset_span (Set.mem_singleton α))
      · rw [hα_eq, map_mul, hI_norm]
  have hdisj : Set.PairwiseDisjoint (SI : Set (nonZeroDivisors (Ideal (𝓞 K)))) fib := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α h1 h2
    have heq : 𝔞'.1 * I₁.1 = 𝔞'.1 * I₂.1 := h1.symm.trans h2
    exact hne (Subtype.ext (mul_left_cancel₀ h𝔞'_ne heq))
  have hfib_card : ∀ I ∈ SI, (fib I).Finite ∧ (fib I).ncard = Nat.card (𝓞 K)ˣ := by
    intro I hI
    obtain ⟨α₀, hα₀⟩ := hgen I hI
    have hI_ne : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Ideal.span_singleton_zero] at hα₀
      exact (Ideal.mul_eq_bot.mp hα₀.symm).elim h𝔞'_ne hI_ne
    have hfib_eq : fib I = Set.range (fun ε : (𝓞 K)ˣ ↦ (ε : 𝓞 K) * α₀) := by
      ext α; simp only [fib, Set.mem_ofPred_eq, Set.mem_range]
      rw [← hα₀, Ideal.span_singleton_eq_span_singleton]
      constructor
      · rintro ⟨ε, hε⟩
        exact ⟨ε⁻¹, by
          have := congrArg (fun x : 𝓞 K ↦ (ε⁻¹ : (𝓞 K)ˣ) * x) hε
          simpa [mul_comm α, ← mul_assoc] using this.symm⟩
      · rintro ⟨ε, rfl⟩
        exact ⟨ε⁻¹, by rw [mul_comm (ε : 𝓞 K) α₀, mul_assoc, Units.mul_inv, mul_one]⟩
    have hinj : Function.Injective (fun ε : (𝓞 K)ˣ ↦ (ε : 𝓞 K) * α₀) :=
      fun ε₁ ε₂ heq ↦ Units.ext (mul_right_cancel₀ hα₀_ne heq)
    have hfin_u : Finite (𝓞 K)ˣ := by
      apply Nat.finite_of_card_ne_zero
      dsimp only [K]
      have := GrossGenus.card_units_O_D hD_neg hD_fund
      split_ifs at this <;> omega
    rw [hfib_eq]
    refine ⟨Set.finite_range _, ?_⟩
    rw [Set.ncard_range_of_injective hinj]
  rw [hSα_eq]
  have hbi : ∀ (s : Finset (nonZeroDivisors (Ideal (𝓞 K)))),
      Set.PairwiseDisjoint (s : Set (nonZeroDivisors (Ideal (𝓞 K)))) fib →
      (∀ I ∈ s, (fib I).Finite ∧ (fib I).ncard = Nat.card (𝓞 K)ˣ) →
      (⋃ I ∈ (s : Set (nonZeroDivisors (Ideal (𝓞 K)))), fib I).ncard = Nat.card (𝓞 K)ˣ * s.card := by
    intro s
    induction s using Finset.induction with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro hd hf
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.card_insert_of_notMem ha,
        Set.ncard_union_eq
          (by
            rw [Set.disjoint_iUnion₂_right]
            intro I hI
            exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hI) (fun h ↦ ha (h ▸ hI)))
          (hf a (Finset.mem_insert_self a s)).1
          (s.finite_toSet.biUnion fun I hI ↦ (hf I (Finset.mem_insert_of_mem hI)).1)]
      rw [ih (hd.subset (Finset.subset_insert a s))
          (fun I hI ↦ hf I (Finset.mem_insert_of_mem hI)),
        (hf a (Finset.mem_insert_self a s)).2]
      ring
  exact hbi SI hdisj hfib_card

/-! ### Section 4c: Conjugation on `Cl(K)`, `CW11`, and the two boundary sums -/

lemma conjX11_clKAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    conjX11 D (clKAct11 hD_neg hD_fund A x) = clKAct11 hD_neg hD_fund A⁻¹ (conjX11 D x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have hconj_ne : conjIdeal 𝔞.1 ≠ ⊥ := by
    intro h0
    obtain ⟨γ, hγ, hγ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞_ne
    have : conjOK γ ∈ (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
      rw [← h0, mem_conjIdeal_iff, conjOK_invol]; exact hγ
    rw [Ideal.mem_bot] at this
    exact hγ0 (by rw [← conjOK_invol γ, this, map_zero])
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
    ⟨conjIdeal 𝔞.1, mem_nonZeroDivisors_iff_ne_zero.mpr hconj_ne⟩
  rw [← classGroup_mk0_conjIdeal hD_neg 𝔞]
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0, clKAct11_mk0]
    obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hL_eq hφ']
    have hL_conj : idealProd11 (φ.comp (conjK D)) (R11 i) 𝔞'.1 = (R11 j).map (AddMonoidHom.mulRight g) := by
      rw [← hL_eq]
      refine le_antisymm ?_ ?_
      · rw [idealProd11, AddSubgroup.closure_le]
        rintro _ ⟨z, hz, γ, hγ, rfl⟩
        rw [mem_conjIdeal_iff] at hγ
        exact AddSubgroup.subset_closure ⟨z, hz, conjOK γ, hγ, rfl⟩
      · rw [idealProd11, AddSubgroup.closure_le]
        rintro _ ⟨z, hz, γ, hγ, rfl⟩
        have hγ' : conjOK γ ∈ 𝔞'.1 := by
          change conjOK γ ∈ conjIdeal 𝔞.1
          rw [mem_conjIdeal_iff, conjOK_invol]; exact hγ
        refine AddSubgroup.subset_closure ⟨z, hz, conjOK γ, hγ', ?_⟩
        change z * φ γ.1 = z * φ (conjK D (conjK D γ.1))
        have hinv : conjK D (conjK D γ.1) = γ.1 := by ext <;> simp [conjK]
        rw [hinv]
    have hφ_conj : (φ.comp (conjK D)) (omegaD D) ∈ O11 i := by
      rw [AlgHom.comp_apply, conjK_omegaD, map_sub, map_intCast]
      exact (O11 i).sub_mem (intCast_mem (O11 i) D) hφ
    have hφ'_conj : ((conjB11 hg).toAlgHom.comp (φ.comp (conjK D))) (omegaD D) ∈ O11 j := by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, conjK_omegaD, map_sub, map_intCast, map_sub, map_intCast]
      exact (O11 j).sub_mem (intCast_mem (O11 j) D) hφ'
    change conjX11 D ⟦⟨j, ⟨(conjB11 hg).toAlgHom.comp φ, hφ'⟩⟩⟧ =
      idealAct11 hD_neg hD_fund 𝔞'.1 hconj_ne ⟦⟨i, ⟨φ.comp (conjK D), hφ_conj⟩⟩⟧
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞'.1 hconj_ne hφ_conj hg hL_conj hφ'_conj]
    rfl

/-- The canonical class `C_W ∈ Cl(K)` with `clKAct11 C_W baseX11 = tau11 (conjX11 baseX11)`. -/
noncomputable def CW11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  (clK_equiv_X11Pos hD_neg hD_fund hχ11).symm
    ⟨tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)),
      tau11_conjX11_mem_X11Pos hD_neg hD_fund hχ11⟩

lemma clKAct11_CW11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    clKAct11 hD_neg hD_fund (CW11 hD_neg hD_fund hχ11) (baseX11 hD_neg hD_fund hχ11) =
      tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)) :=
  congrArg Subtype.val ((clK_equiv_X11Pos hD_neg hD_fund hχ11).apply_symm_apply _)

lemma tau11_conjX11_clKAct11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    (B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    tau11 D (conjX11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11))) =
      clKAct11 hD_neg hD_fund (CW11 hD_neg hD_fund hχ11 * B⁻¹) (baseX11 hD_neg hD_fund hχ11) := by
  rw [conjX11_clKAct11, clKAct11_tau11, ← clKAct11_CW11, ← clKAct11_mul]

/-! ### Section 4d: Orthogonal splitting partition and the two boundary sums -/

/-- The gluing set of pairs `(c₁, c₂)` of intertwiners of norms `(n₁, n₂)` that glue to an
element `b ∈ bimod11 i₁ i₂` via `δ₁ * b = c₁ + c₂ * j11`. -/
def GluingSet11 {D : ℤ} {i₁ i₂ : Bool} (φ₁ : Emb11 D i₁) (φ₂ : Emb11 D i₂)
    (n₁ n₂ : ℕ) : Set (B11 × B11) :=
  { p | p.1 ∈ bimod11 i₁ i₂ ∧ p.2 ∈ bimod11 i₁ i₂ ∧
    φ₁.1 ⟨0, 1⟩ * p.1 = p.1 * φ₂.1 ⟨0, 1⟩ ∧
    φ₁.1 ⟨0, 1⟩ * (p.2 * j11) = -(p.2 * j11) * φ₂.1 ⟨0, 1⟩ ∧
    nrd p.1 = nrdScale11 i₁ i₂ * (n₁ : ℚ) ∧
    nrd p.2 = nrdScale11 i₁ i₂ * (n₂ : ℚ) ∧
    ∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = p.1 + p.2 * j11 }

lemma bimod11_shell_finite (i₁ i₂ : Bool) (m : ℕ) :
    {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.Finite := by
  -- Use `gram.lattice.vectorsOfNorm` finiteness via our coordinate bijections.
  have hfin_O1 : ∀ k : ℕ, {b ∈ (O1 : Set B11) | nrd b = (k : ℚ)}.Finite := fun k ↦ by
    have h1 := TauTrack.GrossZagier.gram1.isPosDef_lattice.finite_vectorsOfNorm (2 * (k : ℚ))
    let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv
      TauTrack.GrossZagier.gram1.G TauTrack.GrossZagier.gram1.symm
    have hsub : {b ∈ (O1 : Set B11) | nrd b = (k : ℚ)} ⊆
        (fun v : TauTrack.GrossZagier.gram1.lattice ↦ ofCoord TauTrack.GrossZagier.basisO1 (e.symm v)) ''
          (TauTrack.GrossZagier.gram1.lattice.vectorsOfNorm (2 * (k : ℚ))) := by
      rintro b ⟨⟨x, rfl⟩, hnb⟩
      refine ⟨e x, ?_, by simp [e]⟩
      change TauTrack.GrossZagier.gram1.lattice.norm (e x : Fin 4 → ℚ) = 2 * (k : ℚ)
      dsimp only [TauTrack.GrossZagier.GramPrime.lattice]
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
        TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast]
      have hq : ((dotProduct (Matrix.vecMul x TauTrack.GrossZagier.gram1.G) x : ℤ) : ℚ) =
          2 * nrd (ofCoord TauTrack.GrossZagier.basisO1 x) := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1, TauTrack.GrossZagier.gram1,
          dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
      rw [hq, hnb]
    exact (h1.image _).subset hsub
  have hfin_O2 : ∀ k : ℕ, {b ∈ (O2 : Set B11) | nrd b = (k : ℚ)}.Finite := fun k ↦ by
    have h1 := TauTrack.GrossZagier.gram2.isPosDef_lattice.finite_vectorsOfNorm (2 * (k : ℚ))
    let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv
      TauTrack.GrossZagier.gram2.G TauTrack.GrossZagier.gram2.symm
    have hsub : {b ∈ (O2 : Set B11) | nrd b = (k : ℚ)} ⊆
        (fun v : TauTrack.GrossZagier.gram2.lattice ↦ ofCoord TauTrack.GrossZagier.basisO2 (e.symm v)) ''
          (TauTrack.GrossZagier.gram2.lattice.vectorsOfNorm (2 * (k : ℚ))) := by
      rintro b ⟨⟨x, rfl⟩, hnb⟩
      refine ⟨e x, ?_, by simp [e]⟩
      change TauTrack.GrossZagier.gram2.lattice.norm (e x : Fin 4 → ℚ) = 2 * (k : ℚ)
      dsimp only [TauTrack.GrossZagier.GramPrime.lattice]
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
        TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast]
      have hq : ((dotProduct (Matrix.vecMul x TauTrack.GrossZagier.gram2.G) x : ℤ) : ℚ) =
          2 * nrd (ofCoord TauTrack.GrossZagier.basisO2 x) := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2, TauTrack.GrossZagier.gram2,
          dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
      rw [hq, hnb]
    exact (h1.image _).subset hsub
  cases i₁ <;> cases i₂
  · simpa [bimod11, nrdScale11] using hfin_O1 m
  · exact (hfin_O1 (2 * m)).subset fun b ⟨hb, hnb⟩ ↦
      ⟨I12_11_le_O1 hb, by simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hnb; push_cast; exact hnb⟩
  · have h1 : {b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.Finite :=
      (hfin_O1 (2 * m)).subset fun b ⟨hb, hnb⟩ ↦
        ⟨I12_11_le_O1 hb, by simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hnb; push_cast; exact hnb⟩
    refine (h1.image star).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hnb⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hst : nrd (star x) = nrd x := by simp [nrd]
    change nrd (star x) = nrdScale11 true false * (m : ℚ) at hnb
    rw [hst] at hnb; simpa [nrdScale11] using hnb
  · simpa [bimod11, nrdScale11] using hfin_O2 m

/-- Orthogonal splitting of the shell `{b ∈ bimod11 i₁ i₂ | nrd b = nrdScale11 * m}` for `m > 0`
into Boundary 1 (`c₂ = 0`), Boundary 2 (`c₁ = 0`), and the interior gluing sum. -/
lemma bimod11_ncard_eq_boundary_add_interior {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (hx₁ : (⟦⟨i₁, φ₁⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    (hx₂ : (⟦⟨i₂, φ₂⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    {m : ℕ} (hm : 0 < m) :
    {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard =
      {b ∈ (bimod11 i₁ i₂ : Set B11) |
        φ₁.1 ⟨0, 1⟩ * b = b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard +
      {b ∈ (bimod11 i₁ i₂ : Set B11) |
        φ₁.1 ⟨0, 1⟩ * b = -b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard +
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        (GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)).ncard := by
  classical
  set δ₁ := φ₁.1 ⟨0, 1⟩
  set δ₂ := φ₂.1 ⟨0, 1⟩
  set ω₁ := φ₁.1 (omegaD D)
  set ω₂ := φ₂.1 (omegaD D)
  have h2ω₁ : (2 : ℚ) • ω₁ - ((D : ℚ) : B11) = δ₁ := by
    have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₁.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
      change φ₁.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
      rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have h2ω₂ : (2 : ℚ) • ω₂ - ((D : ℚ) : B11) = δ₂ := by
    have := congrArg φ₂.1 (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₂.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
      change φ₂.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
      rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have hδ₁_sq : δ₁ * δ₁ = ((D : ℚ) : B11) := phi_delta_sq φ₁.1
  have hδ₂_sq : δ₂ * δ₂ = ((D : ℚ) : B11) := phi_delta_sq φ₂.1
  have hnrd_δ₁ : nrd δ₁ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₁.1 ⟨0, 1⟩]; simp
    have : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
    exact_mod_cast this
  have hnrd_δ₂ : nrd δ₂ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₂.1 ⟨0, 1⟩]; simp
    have : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
    exact_mod_cast this
  let c1 : B11 → B11 := fun b ↦ ω₁ * b + b * ω₂ - (D : ℚ) • b
  let c2 : B11 → B11 := fun b ↦ (ω₁ * b - b * ω₂) * invB11 j11
  have hc1_eq : ∀ b : B11, (2 : ℚ) • c1 b = δ₁ * b + b * δ₂ := fun b ↦ by
    dsimp only [c1]
    have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hc2j_eq : ∀ b : B11, (2 : ℚ) • (c2 b * j11) = δ₁ * b - b * δ₂ := fun b ↦ by
    dsimp only [c2]
    rw [mul_assoc, invB11_mul j11_ne_zero, mul_one]
    have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hsum_c : ∀ b : B11, c1 b + c2 b * j11 = δ₁ * b := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· + ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_add, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) + (δ₁ * b - b * δ₂)) = δ₁ * b := by
      ext <;> simp <;> ring
    rw [h1, h2]
  have hsub_c : ∀ b : B11, c1 b - c2 b * j11 = b * δ₂ := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· - ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_sub, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) - (δ₁ * b - b * δ₂)) = b * δ₂ := by
      ext <;> simp <;> ring
    rw [h1, h2]
  have hnrd_split : ∀ b : B11, nrd (c1 b) + 11 * nrd (c2 b) = (D.natAbs : ℚ) * nrd b := fun b ↦ by
    have hpara : ∀ x y : B11, nrd (x + y) + nrd (x - y) = 2 * (nrd x + nrd y) := fun x y ↦ by
      simp [nrd]; ring
    have h1 := hpara (c1 b) (c2 b * j11)
    rw [hsum_c b, hsub_c b, nrd_mul_B11, nrd_mul_B11, hnrd_δ₁, hnrd_δ₂,
      nrd_mul_B11, nrd_j11] at h1
    linarith
  have hc1_comm : ∀ b : B11, δ₁ * c1 b = c1 b * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * c1 b) = (2 : ℚ) • (c1 b * δ₂) := by
      rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, hc1_eq b, mul_add, add_mul,
        ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq, mul_assoc]
      have hD_comm : ((D : ℚ) : B11) * b = b * ((D : ℚ) : B11) := by ext <;> simp <;> ring
      rw [hD_comm, add_comm]
    have h3 := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using h3
  have hc2j_anti : ∀ b : B11, δ₁ * (c2 b * j11) = -(c2 b * j11) * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * (c2 b * j11)) = (2 : ℚ) • (-(c2 b * j11) * δ₂) := by
      rw [← Algebra.mul_smul_comm, hc2j_eq b, neg_mul, smul_neg, ← Algebra.smul_mul_assoc, hc2j_eq b,
        mul_sub, sub_mul, ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq, mul_assoc]
      have hD_comm : ((D : ℚ) : B11) * b = b * ((D : ℚ) : B11) := by ext <;> simp <;> ring
      rw [hD_comm]; abel
    have h3 := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using h3
  -- Partition `S := {b ∈ bimod11 i₁ i₂ | nrd b = nrdScale11 * m}` into `B1`, `B2`, and `IntSet n₁`.
  set S : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set B1 : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | δ₁ * b = b * δ₂ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set B2 : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | δ₁ * b = -b * δ₂ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set idxSet : Finset ℕ := (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁)
  let IntSet : ℕ → Set B11 := fun n₁ ↦
    {b ∈ S | nrd (c1 b) = nrdScale11 i₁ i₂ * (n₁ : ℚ)}
  have hfin_S : S.Finite := bimod11_shell_finite i₁ i₂ m
  have hB1_sub : B1 ⊆ S := fun b ⟨hb, _, hnb⟩ ↦ ⟨hb, hnb⟩
  have hB2_sub : B2 ⊆ S := fun b ⟨hb, _, hnb⟩ ↦ ⟨hb, hnb⟩
  have hB1_iff : ∀ b ∈ S, b ∈ B1 ↔ c2 b = 0 := fun b hb ↦ by
    constructor
    · rintro ⟨_, hcomm, _⟩
      have h1 : (2 : ℚ) • (c2 b * j11) = 0 := by rw [hc2j_eq b, hcomm, sub_self]
      have h2 : c2 b * j11 = 0 := by
        have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
      have h3 := congrArg (· * invB11 j11) h2
      rwa [mul_assoc, mul_invB11 j11_ne_zero, mul_one, zero_mul] at h3
    · intro h0
      refine ⟨hb.1, ?_, hb.2⟩
      have h1 := hc2j_eq b
      rw [h0, zero_mul, smul_zero] at h1
      exact sub_eq_zero.mp h1.symm
  have hB2_iff : ∀ b ∈ S, b ∈ B2 ↔ c1 b = 0 := fun b hb ↦ by
    constructor
    · rintro ⟨_, hanti, _⟩
      have h1 : (2 : ℚ) • c1 b = 0 := by rw [hc1_eq b, hanti, neg_mul, neg_add_cancel]
      have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
    · intro h0
      refine ⟨hb.1, ?_, hb.2⟩
      have h1 := hc1_eq b
      rw [h0, smul_zero] at h1
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h1.symm
  have hdisj_B12 : Disjoint B1 B2 := by
    rw [Set.disjoint_left]
    rintro b hb1 hb2
    have h1 := (hB1_iff b (hB1_sub hb1)).mp hb1
    have h2 := (hB2_iff b (hB2_sub hb2)).mp hb2
    have hn := hnrd_split b
    rw [h1, h2, show nrd (0 : B11) = 0 by simp [nrd], mul_zero, add_zero, hb1.2.2] at hn
    have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
    have hD_pos : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    nlinarith [mul_pos hD_pos (mul_pos hsc_pos hm_pos)]
  have hS_union : S = B1 ∪ B2 ∪ (⋃ n₁ ∈ (idxSet : Set ℕ), IntSet n₁) := by
    ext b; constructor
    · intro hb
      by_cases h1 : c2 b = 0
      · exact Or.inl (Or.inl ((hB1_iff b hb).mpr h1))
      · by_cases h2 : c1 b = 0
        · exact Or.inl (Or.inr ((hB2_iff b hb).mpr h2))
        · right
          have hc1_mem : c1 b ∈ bimod11 i₁ i₂ := by
            have hD_z : (D : ℚ) • b = (D : ℤ) • b := by
              rw [← Int.cast_smul_eq_zsmul ℚ D]
            dsimp only [c1]; rw [hD_z]
            exact (bimod11 i₁ i₂).sub_mem
              ((bimod11 i₁ i₂).add_mem (O11_mul_bimod11 i₁ i₂ φ₁.2 hb.1)
                (bimod11_mul_O11 i₁ i₂ hb.1 φ₂.2))
              ((bimod11 i₁ i₂).zsmul_mem hb.1 D)
          have hc2_mem : c2 b ∈ bimod11 i₁ i₂ :=
            antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₁ hx₂ hb.1
          obtain ⟨k1, hk1⟩ := nrd_bimod11_int i₁ i₂ hc1_mem
          obtain ⟨k2, hk2⟩ := nrd_bimod11_int i₁ i₂ hc2_mem
          have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
          have hk1_pos : 0 < k1 := by
            have := nrd_pos_B11 h2; rw [hk1] at this
            have : (0 : ℚ) < (k1 : ℚ) := by nlinarith
            exact_mod_cast this
          have hk2_pos : 0 < k2 := by
            have := nrd_pos_B11 h1; rw [hk2] at this
            have : (0 : ℚ) < (k2 : ℚ) := by nlinarith
            exact_mod_cast this
          have hsum_k : k1 + 11 * k2 = (m : ℤ) * (D.natAbs : ℤ) := by
            have hn := hnrd_split b
            rw [hk1, hk2, hb.2] at hn
            have hq : (k1 : ℚ) + 11 * (k2 : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by
              apply mul_left_cancel₀ hsc_pos.ne'
              linear_combination hn
            have hq' : ((k1 + 11 * k2 : ℤ) : ℚ) = (((m : ℤ) * (D.natAbs : ℤ) : ℤ) : ℚ) := by
              rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast,
                Int.cast_natCast]
              exact hq
            exact_mod_cast hq'
          set n₁ : ℕ := k1.toNat
          have hn₁_eq : (n₁ : ℤ) = k1 := Int.toNat_of_nonneg hk1_pos.le
          have hn₁_mem : n₁ ∈ idxSet := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ⟨k2.toNat, by omega⟩⟩
          rw [Set.mem_iUnion₂]
          exact ⟨n₁, hn₁_mem, hb, by rw [hk1, ← hn₁_eq, Int.cast_natCast]⟩
    · rintro ((hb1 | hb2) | hbi)
      · exact hB1_sub hb1
      · exact hB2_sub hb2
      · rw [Set.mem_iUnion₂] at hbi
        rcases hbi with ⟨_, _, hb, _⟩; exact hb
  have hdisj_B_Int : Disjoint (B1 ∪ B2) (⋃ n₁ ∈ (idxSet : Set ℕ), IntSet n₁) := by
    rw [Set.disjoint_left]
    rintro b (hb1 | hb2) hbi
    · rw [Set.mem_iUnion₂] at hbi
      rcases hbi with ⟨n₁, hn₁, _, hnc1⟩
      simp only [Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
      have h0 := (hB1_iff b (hB1_sub hb1)).mp hb1
      have hn := hnrd_split b
      rw [h0, show nrd (0 : B11) = 0 by simp [nrd], mul_zero, add_zero, hnc1, hb1.2.2] at hn
      have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : (n₁ : ℚ) = (m * D.natAbs : ℕ) := by
        push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linear_combination hn
      have : n₁ = m * D.natAbs := by exact_mod_cast hq
      have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
      have : 0 < m * D.natAbs := Nat.mul_pos hm hD_pos
      omega
    · rw [Set.mem_iUnion₂] at hbi
      rcases hbi with ⟨n₁, hn₁, _, hnc1⟩
      simp only [Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
      have h0 := (hB2_iff b (hB2_sub hb2)).mp hb2
      rw [h0, show nrd (0 : B11) = 0 by simp [nrd]] at hnc1
      have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
      have : (n₁ : ℚ) = 0 := by nlinarith
      have : n₁ = 0 := by exact_mod_cast this
      omega
  have hdisj_Int : Set.PairwiseDisjoint (idxSet : Set ℕ) IntSet := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro b ⟨_, h1⟩ ⟨_, h2⟩
    have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
    have : (n₁ : ℚ) = (n₂ : ℚ) := mul_left_cancel₀ hsc_pos.ne' (h1.symm.trans h2)
    exact hne (by exact_mod_cast this)
  -- Each `IntSet n₁` is in bijection with `GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)`.
  have hInt_eq : ∀ n₁ ∈ idxSet,
      (IntSet n₁).ncard = (GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)).ncard := by
    intro n₁ hn₁
    simp only [idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
    set n₂ := (m * D.natAbs - n₁) / 11
    have hn12 : n₁ + 11 * n₂ = m * D.natAbs := by
      have := Nat.mul_div_cancel' hn₁.2; omega
    refine Set.ncard_congr (fun b _ ↦ (c1 b, c2 b)) ?_ ?_ ?_
    · rintro b ⟨hb, hnc1⟩
      have hc1_mem : c1 b ∈ bimod11 i₁ i₂ := by
        have hD_z : (D : ℚ) • b = (D : ℤ) • b := by rw [← Int.cast_smul_eq_zsmul ℚ D]
        dsimp only [c1]; rw [hD_z]
        exact (bimod11 i₁ i₂).sub_mem
          ((bimod11 i₁ i₂).add_mem (O11_mul_bimod11 i₁ i₂ φ₁.2 hb.1)
            (bimod11_mul_O11 i₁ i₂ hb.1 φ₂.2))
          ((bimod11 i₁ i₂).zsmul_mem hb.1 D)
      have hc2_mem : c2 b ∈ bimod11 i₁ i₂ :=
        antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₁ hx₂ hb.1
      have hnc2 : nrd (c2 b) = nrdScale11 i₁ i₂ * (n₂ : ℚ) := by
        have hn := hnrd_split b
        rw [hnc1, hb.2] at hn
        have hn12q : (n₁ : ℚ) + 11 * (n₂ : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by exact_mod_cast hn12
        linarith [show (D.natAbs : ℚ) * (nrdScale11 i₁ i₂ * (m : ℚ)) =
          nrdScale11 i₁ i₂ * ((n₁ : ℚ) + 11 * (n₂ : ℚ)) by rw [hn12q]; ring]
      exact ⟨hc1_mem, hc2_mem, hc1_comm b, hc2j_anti b, hnc1, hnc2, b, hb.1, (hsum_c b).symm⟩
    · intro b₁ b₂ _ _ heq
      have hf : c1 b₁ = c1 b₂ := congrArg Prod.fst heq
      have hs : c2 b₁ = c2 b₂ := congrArg Prod.snd heq
      have h1 : δ₁ * b₁ = δ₁ * b₂ := by
        rw [← hsum_c b₁, ← hsum_c b₂, hf, hs]
      have h2 := congrArg (δ₁ * ·) h1
      rw [← mul_assoc, ← mul_assoc, hδ₁_sq] at h2
      have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
      have h3 := congrArg ((D : ℚ)⁻¹ • ·) h2
      have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
      rw [hD_mul, hD_mul, smul_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h3
      exact h3
    · rintro ⟨p1, p2⟩ ⟨hp1_mem, hp2_mem, hp1_comm, hp2_anti, hnp1, hnp2, b, hb_bim, hglue⟩
      have hp1_eq : c1 b = p1 := by
        have h1 : (2 : ℚ) • c1 b = (2 : ℚ) • p1 := by
          rw [hc1_eq b, hglue]
          have hbδ₂ : b * δ₂ = p1 - p2 * j11 := by
            have h4 : δ₁ * (p1 - p2 * j11) = (p1 + p2 * j11) * δ₂ := by
              rw [mul_sub, add_mul, hp1_comm, hp2_anti, neg_mul, sub_neg_eq_add]
            have h5 : δ₁ * (b * δ₂) = δ₁ * (p1 - p2 * j11) := by
              rw [← mul_assoc, hglue, h4]
            have h6 := congrArg (δ₁ * ·) h5
            rw [← mul_assoc δ₁ δ₁, ← mul_assoc δ₁ δ₁, hδ₁_sq] at h6
            have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
            have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
            have h7 := congrArg ((D : ℚ)⁻¹ • ·) h6
            rw [hD_mul, hD_mul, smul_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h7
            exact h7
          rw [hbδ₂]; ext <;> simp <;> ring
        have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
      have hp2_eq : c2 b = p2 := by
        have h1 : c2 b * j11 = p2 * j11 := by
          have := hsum_c b; rw [hp1_eq, hglue] at this; exact add_left_cancel this
        have h2 := congrArg (· * invB11 j11) h1
        rw [mul_assoc (c2 b), mul_assoc p2, mul_invB11 j11_ne_zero, mul_one, mul_one] at h2
        exact h2
      have hnb : nrd b = nrdScale11 i₁ i₂ * (m : ℚ) := by
        have hn := hnrd_split b
        rw [hp1_eq, hp2_eq, hnp1, hnp2] at hn
        have hn12q : (n₁ : ℚ) + 11 * (n₂ : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by exact_mod_cast hn12
        have hD_pos : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
        apply mul_left_cancel₀ hD_pos.ne'
        rw [← hn]
        linear_combination nrdScale11 i₁ i₂ * hn12q
      exact ⟨b, ⟨⟨hb_bim, hnb⟩, hp1_eq.symm ▸ hnp1⟩, Prod.ext hp1_eq hp2_eq⟩
  -- Combine the `ncard` of the disjoint union.
  have hfin_Int : ∀ n₁ ∈ idxSet, (IntSet n₁).Finite := fun n₁ _ ↦ hfin_S.subset fun _ h ↦ h.1
  have hbi : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) IntSet →
      (∀ n₁ ∈ s, (IntSet n₁).Finite) →
      (⋃ n₁ ∈ (s : Set ℕ), IntSet n₁).ncard = ∑ n₁ ∈ s, (IntSet n₁).ncard := by
    intro s
    induction s using Finset.induction with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro hd hf
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha,
        Set.ncard_union_eq
          (by rw [Set.disjoint_iUnion₂_right]; intro x hx; exact hd (Finset.mem_insert_self a s)
                (Finset.mem_insert_of_mem hx) (fun h ↦ ha (h ▸ hx)))
          (hf a (Finset.mem_insert_self a s))
          (s.finite_toSet.biUnion fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
        ih (hd.subset (Finset.subset_insert a s)) (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]
  change S.ncard = B1.ncard + B2.ncard + _
  rw [hS_union,
    Set.ncard_union_eq hdisj_B_Int ((hfin_S.subset hB1_sub).union (hfin_S.subset hB2_sub))
      (idxSet.finite_toSet.biUnion hfin_Int),
    Set.ncard_union_eq hdisj_B12 (hfin_S.subset hB1_sub) (hfin_S.subset hB2_sub),
    hbi idxSet hdisj_Int hfin_Int,
    Finset.sum_congr rfl hInt_eq]

/-- Boundary 1 sum (`c₂ = 0`): equals `2 * thetaKConstTerm * rK m`. -/
lemma sum_boundary_n2_zero_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) =
      2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ({b ∈ (bimod11 (e A).1.out.1 (e B).1.out.1 : Set B11) |
        (e A).1.out.2.1 ⟨0, 1⟩ * b = b * (e B).1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 (e A).1.out.1 (e B).1.out.1 * (m : ℚ)}.ncard : ℂ) =
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) *
        (GrossGenus.idealClassCount (B⁻¹ * A) m : ℂ) := by
    intro A B
    have hC : clKAct11 hD_neg hD_fund (A⁻¹ * B) (⟦(e A).1.out⟧ : X11 D) = ⟦(e B).1.out⟧ := by
      rw [Quotient.out_eq, Quotient.out_eq]
      change clKAct11 hD_neg hD_fund (A⁻¹ * B) (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
        clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)
      rw [← clKAct11_mul, mul_inv_cancel_left]
    have hcard := card_intertwining_11_eq hD_neg hD_fund (A⁻¹ * B) hC hm
    rw [mul_inv_rev, inv_inv] at hcard
    exact_mod_cast hcard
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount (B⁻¹ * A) m : ℂ) =
      RankinSelbergOne.rK hD_fund m := by
    intro A
    let eqv : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
        ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
      (Equiv.inv _).trans (Equiv.mulRight A)
    have h1 := Equiv.sum_comp eqv (fun C ↦ (GrossGenus.idealClassCount C m : ℂ))
    change ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (GrossGenus.idealClassCount (eqv B) m : ℂ) = _
    rw [h1]
    exact sum_idealClassCount_eq_rK hD_neg hD_fund hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
      (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
    rw [GrossTraceLocal.thetaKConstTerm]
    exact (GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund).symm
  rw [htheta]
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hw_pos.ne'
  field_simp [hw_ne]

/-- Boundary 2 sum (`c₁ = 0`): equals `if 11 ∣ m then 2 * thetaKConstTerm * rK (m / 11) else 0`. -/
lemma sum_boundary_n1_zero_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) =
      if 11 ∣ m then
        2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / 11)
      else 0 := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  -- For each `(x₁, x₂)` and `b` with `δ₁ * b = -b * δ₂`, `b * invB11 j11 ∈ bimod11`!
  have hb_div11 : ∀ (x₁ x₂ : X11Pos hD_neg hD_fund hχ11) (b : B11),
      b ∈ bimod11 x₁.1.out.1 x₂.1.out.1 →
      x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ →
      b * invB11 j11 ∈ bimod11 x₁.1.out.1 x₂.1.out.1 := by
    intro x₁ x₂ b hb hanti
    have hanti_j := antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11
      (by rw [Quotient.out_eq]; exact x₁.2) (by rw [Quotient.out_eq]; exact x₂.2) hb
    have h1 : x₁.1.out.2.1 (omegaD D) * b - b * x₂.1.out.2.1 (omegaD D) = x₁.1.out.2.1 ⟨0, 1⟩ * b := by
      have h2ω₁ : (2 : ℚ) • x₁.1.out.2.1 (omegaD D) - ((D : ℚ) : B11) = x₁.1.out.2.1 ⟨0, 1⟩ := by
        have := congrArg x₁.1.out.2.1 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₁.1.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
          change x₁.1.out.2.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
          rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have h2ω₂ : (2 : ℚ) • x₂.1.out.2.1 (omegaD D) - ((D : ℚ) : B11) = x₂.1.out.2.1 ⟨0, 1⟩ := by
        have := congrArg x₂.1.out.2.1 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₂.1.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
          change x₂.1.out.2.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
          rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
      have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
      have h2 : (2 : ℚ) • (x₁.1.out.2.1 (omegaD D) * b - b * x₂.1.out.2.1 (omegaD D)) =
          (2 : ℚ) • (x₁.1.out.2.1 ⟨0, 1⟩ * b) := by
        rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
        have h3 : (2 : ℚ) • x₁.1.out.2.1 (omegaD D) * b - b * (2 : ℚ) • x₂.1.out.2.1 (omegaD D) =
            x₁.1.out.2.1 ⟨0, 1⟩ * b - b * x₂.1.out.2.1 ⟨0, 1⟩ := by
          rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, hD_mul, hmul_D]; ext <;> simp
        rw [h3, show b * x₂.1.out.2.1 ⟨0, 1⟩ = -(x₁.1.out.2.1 ⟨0, 1⟩ * b) by rw [hanti]; simp]
        ext <;> simp <;> ring
      have h3 := congrArg ((1 / 2 : ℚ) • ·) h2; simpa [smul_smul] using h3
    rw [h1] at hanti_j
    -- Now `nrd (δ₁ * b * invB11 j11) = (-D) * nrd b / 11` is in `nrdScale11 * ℤ`, and `11 ∤ D`!
    obtain ⟨k, hk⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hb
    obtain ⟨k', hk'⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hanti_j
    have hD_not11 : ¬ (11 : ℤ) ∣ D := by
      intro hdvd
      have h0 : (D : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 11).mpr hdvd
      exact not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11 (h0 ▸ ⟨0, by simp⟩)
    have hnrd_δ₁ : nrd (x₁.1.out.2.1 ⟨0, 1⟩) = -(D : ℚ) := by
      rw [nrd_algHom_B11 hD_neg x₁.1.out.2.1 ⟨0, 1⟩]; simp
    have h11_Dk : (-D) * k = 11 * k' := by
      have hsc_pos : (0 : ℚ) < nrdScale11 x₁.1.out.1 x₂.1.out.1 := by
        dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : nrd (x₁.1.out.2.1 ⟨0, 1⟩ * b * invB11 j11) =
          (-(D : ℚ)) * (nrdScale11 x₁.1.out.1 x₂.1.out.1 * (k : ℚ)) / 11 := by
        rw [nrd_mul_B11, nrd_mul_B11, hnrd_δ₁, hk, invB11_j11_eq,
          show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]; ring
      rw [hk'] at hq
      have hq2 : (((-D) * k : ℤ) : ℚ) = ((11 * k' : ℤ) : ℚ) := by
        push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
      exact_mod_cast hq2
    have h11_k : (11 : ℤ) ∣ k := by
      have hp11 : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
      rcases hp11.dvd_mul.mp ⟨k', h11_Dk⟩ with h | h
      · exact absurd (dvd_neg.mp h) hD_not11
      · exact h
    exact mul_invB11_j11_mem_bimod11_of_dvd x₁.1.out.1 x₂.1.out.1 hb hk h11_k
  split_ifs with h11m
  · -- `11 ∣ m`: `b ↦ b * invB11 j11` maps onto intertwiners for `(x₁, tau11 (conjX11 x₂))` of norm `m / 11`!
    have hm11_pos : 0 < m / 11 := Nat.div_pos (Nat.le_of_dvd hm h11m) (by norm_num)
    let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ({b ∈ (bimod11 (e A).1.out.1 (e B).1.out.1 : Set B11) |
          (e A).1.out.2.1 ⟨0, 1⟩ * b = -b * (e B).1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 (e A).1.out.1 (e B).1.out.1 * (m : ℚ)}.ncard : ℂ) =
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) *
          (GrossGenus.idealClassCount ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) (m / 11) : ℂ) := by
      intro A B
      set x₁ := e A
      set x₂ := e B
      set i₁ := x₁.1.out.1
      set i₂ := x₂.1.out.1
      set φ₁ := x₁.1.out.2
      set φ₂ := x₂.1.out.2
      let φ₂' : Emb11 D i₂ := ⟨j11Conj.toAlgHom.comp (φ₂.1.comp (conjK D)), by
        change j11Conj (φ₂.1 (conjK D (omegaD D))) ∈ O11 i₂
        rw [conjK_omegaD, map_sub, map_intCast]
        have hsub : ((D : ℤ) : B11) - φ₂.1 (omegaD D) ∈ O11 i₂ :=
          (O11 i₂).sub_mem (intCast_mem (O11 i₂) D) φ₂.2
        rw [← mul_mem_R11_iff i₂]
        intro z hz
        have h1 : z * j11Conj (((D : ℤ) : B11) - φ₂.1 (omegaD D)) =
            j11Conj (j11Conj z * (((D : ℤ) : B11) - φ₂.1 (omegaD D))) := by
          rw [map_mul, j11Conj_invol]
        rw [h1]
        exact j11Conj_R11 i₂ ((mul_mem_R11_iff i₂ _).mpr hsub (j11Conj z) (j11Conj_R11 i₂ hz))⟩
      have hφ₂'_δ : φ₂'.1 ⟨0, 1⟩ = j11Conj (-(φ₂.1 ⟨0, 1⟩)) := by
        change j11Conj (φ₂.1 (conjK D ⟨0, 1⟩)) = j11Conj (-(φ₂.1 ⟨0, 1⟩))
        rw [show conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) by ext <;> simp [conjK],
          map_neg]
      have hbij : {b ∈ (bimod11 i₁ i₂ : Set B11) |
          φ₁.1 ⟨0, 1⟩ * b = -b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard =
        {c ∈ (bimod11 i₁ i₂ : Set B11) |
          φ₁.1 ⟨0, 1⟩ * c = c * φ₂'.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ i₂ * ((m / 11 : ℕ) : ℚ)}.ncard := by
        refine Set.ncard_congr (fun b _ ↦ b * invB11 j11) ?_ ?_ ?_
        · rintro b ⟨hb, hanti, hnb⟩
          refine ⟨hb_div11 x₁ x₂ b hb hanti, ?_, ?_⟩
          · rw [hφ₂'_δ, j11Conj_eq_conjB11]
            change φ₁.1 ⟨0, 1⟩ * (b * invB11 j11) = (b * invB11 j11) * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11)
            rw [← mul_assoc (φ₁.1 ⟨0, 1⟩), hanti]
            simp only [mul_assoc, ← mul_assoc (invB11 j11) j11, invB11_mul j11_ne_zero, one_mul,
              neg_mul, mul_neg]
          · rw [nrd_mul_B11, hnb, invB11_j11_eq,
              show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
            have hm11q : ((m / 11 : ℕ) : ℚ) * 11 = (m : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel h11m
            linarith [show nrdScale11 i₁ i₂ * (m : ℚ) * (1 / 11) =
              nrdScale11 i₁ i₂ * (((m / 11 : ℕ) : ℚ) * 11) * (1 / 11) by rw [hm11q]]
        · intro b₁ b₂ _ _ heq
          have := congrArg (· * j11) heq
          rwa [mul_assoc, mul_assoc, invB11_mul j11_ne_zero, mul_one, mul_one] at this
        · rintro c ⟨hc, hcomm, hnc⟩
          refine ⟨c * j11, ⟨bimod11_mul_O11 i₁ i₂ hc (j11_mem_O11 i₂), ?_, ?_⟩, ?_⟩
          · have h1 := congrArg (· * j11) hcomm
            rw [hφ₂'_δ, j11Conj_eq_conjB11] at h1
            change φ₁.1 ⟨0, 1⟩ * c * j11 = c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11 at h1
            have h2 : c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11 = -(c * j11) * φ₂.1 ⟨0, 1⟩ := by
              calc c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11
                  = c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * (invB11 j11 * j11)) := by simp only [mul_assoc]
                _ = -(c * j11) * φ₂.1 ⟨0, 1⟩ := by
                    rw [invB11_mul j11_ne_zero, mul_one, mul_neg, mul_neg, neg_mul, mul_assoc]
            rw [h2, mul_assoc] at h1
            exact h1
          · rw [nrd_mul_B11, hnc, nrd_j11]
            have hm11q : ((m / 11 : ℕ) : ℚ) * 11 = (m : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel h11m
            rw [mul_assoc, hm11q]
          · rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one]
      have hC : clKAct11 hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹))
          (⟦⟨i₁, φ₁⟩⟧ : X11 D) = ⟦⟨i₂, φ₂'⟩⟧ := by
        have h1 : (⟦⟨i₁, φ₁⟩⟧ : X11 D) = x₁.1 := Quotient.out_eq x₁.1
        have h2 : (⟦⟨i₂, φ₂'⟩⟧ : X11 D) = tau11 D (conjX11 D x₂.1) := by
          conv_rhs => rw [← Quotient.out_eq x₂.1]
          rfl
        rw [h1, h2]
        change clKAct11 hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹))
            (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
          tau11 D (conjX11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)))
        rw [← clKAct11_mul, mul_inv_cancel_left, tau11_conjX11_clKAct11]
      have hcard := card_intertwining_11_eq hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹)) hC hm11_pos
      rw [mul_inv_rev, inv_inv] at hcard
      rw [hbij]; exact_mod_cast hcard
    simp_rw [hterm, ← Finset.mul_sum]
    have hinner : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          (GrossGenus.idealClassCount ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) (m / 11) : ℂ) =
        RankinSelbergOne.rK hD_fund (m / 11) := by
      intro A
      let eqv : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
          ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
        Equiv.mulRight ((CW11 hD_neg hD_fund hχ11)⁻¹ * A)
      have h1 := Equiv.sum_comp eqv (fun C ↦ (GrossGenus.idealClassCount C (m / 11) : ℂ))
      have h2 : ∀ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) = eqv B := fun B ↦ by
        rw [mul_inv_rev, inv_inv, mul_assoc]; rfl
      simp_rw [h2]
      rw [h1]
      exact sum_idealClassCount_eq_rK hD_neg hD_fund hm11_pos
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
        (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
          (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
      rw [GrossTraceLocal.thetaKConstTerm]
      exact (GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund).symm
    rw [htheta]
    have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
      have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
    have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hw_pos.ne'
    field_simp [hw_ne]
  · -- `¬ 11 ∣ m`: every summand is empty!
    have hempty : ∀ x₁ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) = 0 := by
      intro x₁ x₂
      suffices h : {b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)} = ∅ by
        rw [h, Set.ncard_empty, Nat.cast_zero]
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨hb, hanti, hnb⟩
      have hbj := hb_div11 x₁ x₂ b hb hanti
      obtain ⟨k, hk⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hbj
      have hsc_pos : (0 : ℚ) < nrdScale11 x₁.1.out.1 x₂.1.out.1 := by
        dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : nrd (b * invB11 j11) = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ) / 11 := by
        rw [nrd_mul_B11, hnb, invB11_j11_eq,
          show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]; ring
      rw [hk] at hq
      have hmz : (m : ℤ) = 11 * k := by
        have : ((m : ℤ) : ℚ) = ((11 * k : ℤ) : ℚ) := by
          push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
        exact_mod_cast this
      have hk_nonneg : 0 ≤ k := by omega
      exact h11m ⟨k.toNat, by omega⟩
    simp_rw [hempty, Finset.sum_const_zero, mul_zero]

/-! ### Section 5a: Genus theory for Level 11 (odd and even prime discriminants) -/

set_option maxHeartbeats 1000000 in
lemma genusChar_CW11_eq_chiD_neg11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (CW11 hD_neg hD_fund hχ11) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
  intro hP_fund
  classical
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  obtain ⟨hp_prime, ⟨kP, hkP1, hkP_eq⟩, hP_dvd_D, hp_dvd_D, hcop_P_iff, hp_ne11⟩ :=
    primeDiscrsOf_props 11 hD_neg hD_fund hχ11 hP
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  set C_W := CW11 hD_neg hD_fund hχ11
  obtain ⟨I_W, hIW_cls, hIW_cop⟩ := coprime_rep_of_classGroup hD_neg hD_fund hP C_W
  -- Get an intertwiner `c ∈ O11 i₀` of norm `Ideal.absNorm I_W.1` between `baseX11` and `tau11 (conjX11 baseX11)`!
  set x₀ := baseX11 hD_neg hD_fund hχ11
  set i₀ := x₀.out.1
  set φ₀ := x₀.out.2
  have hx₀_out : (⟦⟨i₀, φ₀⟩⟧ : X11 D) = x₀ := Quotient.out_eq x₀
  have htau_eq : tau11 D (conjX11 D x₀) = clKAct11 hD_neg hD_fund C_W x₀ := by
    have h1 := ((clK_equiv_X11Pos hD_neg hD_fund hχ11).apply_symm_apply
      ⟨tau11 D (conjX11 D x₀), tau11_conjX11_mem_X11Pos hD_neg hD_fund hχ11⟩).symm
    exact congrArg Subtype.val h1
  have hI_pos : 0 < Ideal.absNorm I_W.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I_W.2))
  have hcnt_pos : 0 < GrossGenus.idealClassCount (D := D) C_W⁻¹ (Ideal.absNorm I_W.1) := by
    have hconj_mem : ⟨conjIdeal I_W.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb
        have h1 : I_W.1 = conjIdeal (conjIdeal I_W.1) := by
          ext x
          have hmem : x ∈ conjIdeal (conjIdeal I_W.1) ↔ x ∈ I_W.1 := by
            rw [mem_conjIdeal_iff, mem_conjIdeal_iff, conjOK_invol]
          exact hmem.symm
        rw [hb] at h1
        have h2 : I_W.1 = ⊥ := by
          rw [eq_bot_iff]; intro x hx; rw [h1, mem_conjIdeal_iff] at hx
          have : conjOK x = 0 := Ideal.mem_bot.mp hx
          have : x = 0 := by rw [← conjOK_invol x, this, map_zero]
          exact Ideal.mem_bot.mpr this
        exact nonZeroDivisors.ne_zero I_W.2 h2)⟩ ∈
        (Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (Ideal.absNorm I_W.1)).filter
          (fun L ↦ ClassGroup.mk0 L = C_W⁻¹) := by
      rw [Finset.mem_filter, Ideal.mem_absNormFiber]
      refine ⟨?_, ?_⟩
      · have heq : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ conjIdeal I_W.1) ≃+*
            (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ I_W.1) :=
          Ideal.quotientEquiv (conjIdeal I_W.1) I_W.1 conjOK (by
            symm
            refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (mem_conjIdeal_iff _ _).mp hy)
              (fun x hx ↦ ?_)
            rw [← conjOK_invol x]
            exact Ideal.mem_map_of_mem _ ((mem_conjIdeal_iff _ _).mpr (by rwa [conjOK_invol])))
        rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
        exact Nat.card_congr heq.toEquiv
      · rw [classGroup_mk0_conjIdeal hD_neg, hIW_cls]
    exact Finset.card_pos.mpr ⟨_, hconj_mem⟩
  let conjAlg : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 :=
    { toFun := fun z ↦ ⟨z.re, -z.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y ↦ by ext <;> simp; ring
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp; ring
      commutes' := fun r ↦ by ext <;> simp }
  let φW : Emb11 D i₀ :=
    ⟨j11Conj.toAlgHom.comp (φ₀.1.comp conjAlg), by
      have hconj_ω : conjAlg (omegaD D) = ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
        ext <;> simp [conjAlg, omegaD]; ring
      change j11Conj (φ₀.1 (conjAlg (omegaD D))) ∈ O11 i₀
      rw [hconj_ω, map_sub]
      have hD_map : φ₀.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
        change φ₀.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rw [hD_map]
      have hsub : (D : B11) - φ₀.1 (omegaD D) ∈ O11 i₀ := (O11 i₀).sub_mem (intCast_mem (O11 i₀) D) φ₀.2
      cases hi₀ : i₀
      · rw [hi₀] at hsub; exact j11Conj_O1 hsub
      · rw [hi₀] at hsub; exact j11Conj_O2 hsub⟩
  have hcard_int := card_intertwining_11_eq hD_neg hD_fund (φ₁ := φ₀) (φ₂ := φW) C_W (by
      rw [hx₀_out]
      have htau_mk : (⟦⟨i₀, φW⟩⟧ : X11 D) = tau11 D (conjX11 D x₀) := by
        conv_rhs => rw [← hx₀_out]
        apply Quotient.sound
        refine ⟨rfl, 1, fun z ↦ ?_⟩
        show j11Conj (φ₀.1 (conjK D z)) = (1 : B11) * φW.1 z * invB11 (1 : B11)
        have hinv1 : invB11 (1 : B11) = 1 := by simp [invB11, QuadFieldConj.invQuat, nrd]
        rw [hinv1, one_mul, mul_one]
        show j11Conj (φ₀.1 (conjK D z)) = j11Conj (φ₀.1 (conjAlg z))
        rfl
      rw [htau_mk, htau_eq]) hI_pos
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hset_ne : {b ∈ (bimod11 i₀ i₀ : Set B11) |
      φ₀.1 ⟨0, 1⟩ * b = b * φW.1 ⟨0, 1⟩ ∧
      nrd b = nrdScale11 i₀ i₀ * (Ideal.absNorm I_W.1 : ℚ)}.Nonempty := by
    have hpos : 0 < {b ∈ (bimod11 i₀ i₀ : Set B11) |
        φ₀.1 ⟨0, 1⟩ * b = b * φW.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 i₀ i₀ * (Ideal.absNorm I_W.1 : ℚ)}.ncard := by
      rw [hcard_int]; exact Nat.mul_pos hw_pos hcnt_pos
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨c, hc_mem, hc_comm, hc_nrd⟩ := hset_ne
  have hsc1 : nrdScale11 i₀ i₀ = 1 := by simp [nrdScale11]
  rw [hsc1, one_mul] at hc_nrd
  have hc_O11 : c ∈ O11 i₀ := by
    cases hi₀ : i₀ <;> (rw [hi₀] at hc_mem; simpa [bimod11, O11] using hc_mem)
  set δ₀ := φ₀.1 ⟨0, 1⟩
  set z := c * j11
  have hz_O11 : z ∈ O11 i₀ := (O11 i₀).mul_mem hc_O11 (j11_mem_O11 i₀)
  have hδ₀_O11 : δ₀ ∈ O11 i₀ := by
    have h2ω : (2 : ℚ) • φ₀.1 (omegaD D) - ((D : ℚ) : B11) = δ₀ := by
      have := congrArg φ₀.1 (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : φ₀.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
        change φ₀.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rwa [hD_map] at this
    rw [← h2ω]
    have h2 : (2 : ℚ) • φ₀.1 (omegaD D) = (2 : ℤ) • φ₀.1 (omegaD D) := by norm_cast
    have hD_mem : ((D : ℚ) : B11) ∈ O11 i₀ := by
      have : ((D : ℚ) : B11) = (D : B11) := by norm_cast
      rw [this]; exact intCast_mem (O11 i₀) D
    rw [h2]; exact (O11 i₀).sub_mem ((O11 i₀).zsmul_mem φ₀.2 2) hD_mem
  have hδ₀_re : δ₀.re = 0 := by
    have hsq := phi_delta_sq φ₀.1
    have hre := congrArg QuaternionAlgebra.re hsq
    have hi := congrArg QuaternionAlgebra.imI hsq
    have hj := congrArg QuaternionAlgebra.imJ hsq
    have hk := congrArg QuaternionAlgebra.imK hsq
    simp at hre hi hj hk
    by_contra hne
    have h1 : δ₀.imI = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imI = 0)).resolve_left hne
    have h2 : δ₀.imJ = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imJ = 0)).resolve_left hne
    have h3 : δ₀.imK = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imK = 0)).resolve_left hne
    rw [h1, h2, h3] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg δ₀.re]
  have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2
  have hδ₀_nrd : nrd δ₀ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₀.1 ⟨0, 1⟩]; simp [hD_abs_q]
  have hz_nrd : nrd z = 11 * (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B11, hc_nrd, nrd_j11]; ring
  have hδ₀_z_anti : δ₀ * z = -(z * δ₀) := by
    have htau_δ : φW.1 ⟨0, 1⟩ = j11Conj (-δ₀) := by
      show j11Conj (φ₀.1 ⟨0, -1⟩) = j11Conj (-δ₀)
      have hneg : (⟨0, -1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by ext <;> simp
      rw [hneg, map_neg]
    rw [htau_δ] at hc_comm
    have hj_conj : ∀ x : B11, j11Conj x * j11 = j11 * x := fun x ↦ by
      change ((-1 / 11 : ℚ) • (j11 * x * j11)) * j11 = j11 * x
      rw [Algebra.smul_mul_assoc, mul_assoc (j11 * x), j11_sq]
      have h1 : (j11 * x) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * x) := by ext <;> simp <;> ring
      rw [h1, smul_smul]; norm_num
    calc δ₀ * z = (δ₀ * c) * j11 := (mul_assoc _ _ _).symm
      _ = c * (j11Conj (-δ₀) * j11) := by rw [hc_comm, mul_assoc]
      _ = c * (j11 * (-δ₀)) := by rw [hj_conj]
      _ = -(z * δ₀) := by simp only [z, mul_neg, mul_assoc]
  have hz_re : z.re = 0 := by
    have hsum0 : δ₀ * z + z * δ₀ = 0 := by rw [hδ₀_z_anti, neg_add_cancel]
    have hi := congrArg QuaternionAlgebra.imI hsum0
    have hj := congrArg QuaternionAlgebra.imJ hsum0
    have hk := congrArg QuaternionAlgebra.imK hsum0
    simp [hδ₀_re] at hi hj hk
    have h1 : z.re * δ₀.imI = 0 := by linarith
    have h2 : z.re * δ₀.imJ = 0 := by linarith
    have h3 : z.re * δ₀.imK = 0 := by linarith
    have hsq : z.re ^ 2 * (δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) = 0 := by
      linear_combination (z.re * δ₀.imI) * h1 + (11 * z.re * δ₀.imJ) * h2 + (11 * z.re * δ₀.imK) * h3
    have hdn : δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2 = (D.natAbs : ℚ) := by
      have := hδ₀_nrd; rw [nrd, hδ₀_re] at this; linarith
    rw [hdn] at hsq
    have hDne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hDne)
  -- Helper: every `x ∈ O11 i₀` with `x.re = 0` has `4 • x = ⟨0, a, b, c⟩` for integers `a, b, c`!
  have h4_int : ∀ x ∈ O11 i₀, x.re = 0 → ∃ a b c : ℤ, (4 : ℚ) • x = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    intro x hx hre
    cases hi₀ : i₀
    · rw [hi₀] at hx; obtain ⟨w, rfl⟩ := hx
      rw [TauTrack.GrossZagier.ofCoord_O1] at hre
      refine ⟨4 * w 1 + 2 * w 3, 2 * w 2, 2 * w 3, ?_⟩
      ext
      · simp [TauTrack.GrossZagier.ofCoord_O1]; linarith
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
    · rw [hi₀] at hx; obtain ⟨w, rfl⟩ := hx
      rw [TauTrack.GrossZagier.ofCoord_O2] at hre
      refine ⟨-w 1 - 4 * w 2 + 3 * w 3, 2 * w 2 + 2 * w 3, w 1 + w 3, ?_⟩
      ext
      · simp [TauTrack.GrossZagier.ofCoord_O2]; linarith
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
  have mul_star_eq_nrd_B11 : ∀ x : B11, x * star x = ⟨nrd x, 0, 0, 0⟩ := fun x ↦ by
    ext <;> simp [nrd] <;> ring
  -- Now split into `p ≠ 2` (odd prime discriminant) vs `p = 2` (`P ∈ {-4, 8, -8}`)!
  have hchi_IW_eq : TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
    by_cases hp2 : p = 2
    · -- Even `P ∈ {-4, 8, -8}`: use Hensel lifting + mod-64 contradiction!
      set a : ℤ := 11 * (Ideal.absNorm I_W.1 : ℤ)
      have ha_odd : Odd a := by
        have hI_odd : Odd (Ideal.absNorm I_W.1) := by
          have h2 : ¬ 2 ∣ Ideal.absNorm I_W.1 := by
            intro h
            have hcop2 : Nat.Coprime (Ideal.absNorm I_W.1) 2 := by
              change Nat.Coprime (Ideal.absNorm I_W.1) p at hIW_cop
              rwa [hp2] at hIW_cop
            have : 2 ∣ 1 := hcop2.symm ▸ Nat.dvd_gcd dvd_rfl h; omega
          exact Nat.odd_iff.mpr (by omega)
        obtain ⟨r, hr⟩ := hI_odd
        exact ⟨11 * r + 5, by omega⟩
      have ha_pos : 0 < a := by positivity
      -- Obtain `D' = ∏ Q ∈ primeDiscrsOf \ {P}, Q`, with `D = P * D'` and `D' ≡ 1 mod 4`!
      set D' := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
      have hPD' : P * D' = D := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D' = ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
      have hD'_mod4 : D' % 4 = 1 := by
        have hprod_mod4 : ∀ s : Finset ℤ, s ⊆ GrossGenus.primeDiscrsOf hD_fund \ {P} →
            (∏ Q ∈ s, Q) % 4 = 1 := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert Q s hQ ih =>
            intro hs
            rw [Finset.prod_insert hQ]
            have hQ_mem : Q ∈ GrossGenus.primeDiscrsOf hD_fund :=
              (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).1
            have hQ_neP : Q ≠ P := by
              intro h; exact (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).2 (Finset.mem_singleton.mpr h)
            have hQ_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hQ_mem
            have hQ_odd : Q % 4 = 1 := by
              rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hQ_pd with hev | ⟨q, hq, hqodd, rfl⟩
              · exfalso
                have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ_mem hQ_neP.symm
                have h2P : (2 : ℤ) ∣ P := by
                  have h2nat : 2 ∣ P.natAbs := by
                    rw [hkP_eq]; rw [hp2]; exact dvd_pow_self 2 (by omega)
                  exact Int.natCast_dvd.mpr h2nat
                have h2Q : (2 : ℤ) ∣ Q := by
                  rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
                have h21 : (2 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' h2P h2Q |> IsUnit.dvd
                omega
              · have hQ_fund := hQ_pd.isFundamentalDiscr
                rcases Int.isFundamentalDiscr_iff_squarefree.mp hQ_fund with ⟨h1, _⟩ | ⟨h4, _, _⟩
                · exact h1
                · exfalso
                  have h2Q : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs :=
                    dvd_trans (by decide : 2 ∣ 4) (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero h4))
                  rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at h2Q
                  obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2Q; omega
            have hs_mod4 := ih ((Finset.subset_insert Q s).trans hs)
            rw [Int.mul_emod, hQ_odd, hs_mod4]; norm_num
        exact hprod_mod4 _ (Finset.Subset.refl _)
      -- Compute coordinates of `q₀ = ⟨t, 2, 1, 0⟩` in the orthogonal basis `(1, δ₀, z, δ₀ * z)`!
      obtain ⟨u₁, u₂, u₃, h4δ⟩ := h4_int δ₀ hδ₀_O11 hδ₀_re
      obtain ⟨v₁, v₂, v₃, h4z⟩ := h4_int z hz_O11 hz_re
      set M : ℕ := 16 * D.natAbs * a.natAbs
      have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hD_neg.ne)) (Int.natAbs_pos.mpr ha_pos.ne')
      let v2M : ℕ := M.factorization 2
      obtain ⟨t, ht_odd, ht_dvd⟩ := hensel_sq_add_fifteen (2 * v2M + 10)
      let q₀ : B11 := ⟨(t : ℚ), 2, 1, 0⟩
      -- Explicit projections in `(1, δ₀, z, δ₀ * z)`:
      have hδz_re_zero : (δ₀ * z).re = 0 := by
        have h1 := congrArg QuaternionAlgebra.re hδ₀_z_anti
        have hcomm : (z * δ₀).re = (δ₀ * z).re := by simp; ring
        rw [QuaternionAlgebra.re_neg, hcomm] at h1; linarith
      have horth_re : ∀ (r₀ r₁ r₂ r₃ : ℚ),
          nrd ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2 := by
        intro r₀ r₁ r₂ r₃
        have h1 : star ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            (⟨r₀, 0, 0, 0⟩ : B11) - r₁ • δ₀ - r₂ • z - r₃ • (δ₀ * z) := by
          have hre_dz : (δ₀ * z).re = 0 := hδz_re_zero
          ext
          · simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
              QuaternionAlgebra.re_smul, smul_eq_mul, hδ₀_re, hz_re, hre_dz]; ring
          · simp; ring
          · simp; ring
          · simp; ring
        have hprod : ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) *
            star ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            ⟨r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2, 0, 0, 0⟩ := by
          rw [h1]
          have hδ2 : δ₀ * δ₀ = ⟨-(D.natAbs : ℚ), 0, 0, 0⟩ := by
            rw [phi_delta_sq φ₀.1, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B11 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          have hδz2 : (δ₀ * z) * (δ₀ * z) = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by
            calc (δ₀ * z) * (δ₀ * z) = δ₀ * (z * δ₀) * z := by simp only [mul_assoc]
              _ = δ₀ * (-(δ₀ * z)) * z := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]
              _ = -((δ₀ * δ₀) * (z * z)) := by simp only [mul_neg, neg_mul, mul_assoc]
              _ = -(⟨-(D.natAbs : ℚ), 0, 0, 0⟩ * ⟨-(a : ℚ), 0, 0, 0⟩) := by rw [hδ2, hz2]
              _ = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by ext <;> simp
          have hcomm_r : ∀ (c : ℚ) (x : B11), (⟨c, 0, 0, 0⟩ : B11) * x = c • x := fun c x ↦ by ext <;> simp
          have hcomm_r' : ∀ (c : ℚ) (x : B11), x * (⟨c, 0, 0, 0⟩ : B11) = c • x := fun c x ↦ by ext <;> simp <;> ring
          have hδ_δz : δ₀ * (δ₀ * z) = -(D.natAbs : ℚ) • z := by
            rw [← mul_assoc, hδ2, hcomm_r]
          have hδz_δ : (δ₀ * z) * δ₀ = (D.natAbs : ℚ) • z := by
            rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, mul_neg, ← mul_assoc, hδ2, hcomm_r,
              _root_.neg_smul, neg_neg]
          have hz_δz : z * (δ₀ * z) = (a : ℚ) • δ₀ := by
            rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, neg_mul, mul_assoc, hz2, hcomm_r',
              _root_.neg_smul, neg_neg]
          have hδz_z : (δ₀ * z) * z = -(a : ℚ) • δ₀ := by
            rw [mul_assoc, hz2, hcomm_r']
          have hzd : z * δ₀ = -(δ₀ * z) := (neg_eq_iff_eq_neg.mpr hδ₀_z_anti).symm
          simp only [add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hcomm_r, hcomm_r', hδ2, hz2, hδz2, hδ_δz, hδz_δ, hz_δz, hδz_z, hzd]
          ext <;> simp <;> ring
        have hre := congrArg QuaternionAlgebra.re hprod
        rw [mul_star_eq_nrd_B11] at hre
        simpa using hre
      -- Express `q₀` as `r₀ + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)`!
      let r₀ : ℚ := q₀.re
      let r₁ : ℚ := -(q₀ * δ₀).re / (D.natAbs : ℚ)
      let r₂ : ℚ := -(q₀ * z).re / (a : ℚ)
      let r₃ : ℚ := -(q₀ * (δ₀ * z)).re / ((D.natAbs : ℚ) * (a : ℚ))
      have hq₀_exp : q₀ = (⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z) := by
        set e : B11 := q₀ - ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z))
        have hδz_re : (δ₀ * z).re = 0 := hδz_re_zero
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have hδ2_re : (δ₀ * δ₀).re = -(D.natAbs : ℚ) := by
          rw [phi_delta_sq φ₀.1]; simp [hD_abs_q]
        have hz2_re : (z * z).re = -(a : ℚ) := by
          have hmul := mul_star_eq_nrd_B11 z
          have hsz : star z = -z := by ext <;> simp [hz_re]
          rw [hsz, mul_neg, hz_nrd] at hmul
          have h1 := congrArg QuaternionAlgebra.re hmul
          simp only [QuaternionAlgebra.re_neg] at h1
          dsimp only [a]; push_cast; linarith
        have hδz2_re : ((δ₀ * z) * (δ₀ * z)).re = -((D.natAbs : ℚ) * (a : ℚ)) := by
          have h1 : (δ₀ * z) * (δ₀ * z) = -((δ₀ * δ₀) * (z * z)) := by
            calc (δ₀ * z) * (δ₀ * z) = δ₀ * (z * δ₀) * z := by simp only [mul_assoc]
              _ = δ₀ * (-(δ₀ * z)) * z := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]
              _ = -((δ₀ * δ₀) * (z * z)) := by simp only [mul_neg, neg_mul, mul_assoc]
          rw [h1]
          have hδ2 : δ₀ * δ₀ = ⟨-(D.natAbs : ℚ), 0, 0, 0⟩ := by
            rw [phi_delta_sq φ₀.1, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B11 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          rw [hδ2, hz2]; simp
        have he0 : e.re = 0 := by simp [e, r₀, hδ₀_re, hz_re, hδz_re]
        have he1 : (e * δ₀).re = 0 := by
          have h1 : (z * δ₀).re = 0 := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]; simp [hδz_re]
          have h2 : ((δ₀ * z) * δ₀).re = 0 := by
            rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, mul_neg, ← mul_assoc, phi_delta_sq φ₀.1]
            simp [hz_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδ2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * δ₀).re = 0 := by simp [hδ₀_re]
          rw [h3]; dsimp only [r₁]; field_simp [hD_ne]; ring
        have he2 : (e * z).re = 0 := by
          have h1 : ((δ₀ * z) * z).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B11 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hz2_re, hδz_re, h1]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * z).re = 0 := by simp [hz_re]
          rw [h3]; dsimp only [r₂]; field_simp [ha_ne]; ring
        have he3 : (e * (δ₀ * z)).re = 0 := by
          have h1 : (δ₀ * (δ₀ * z)).re = 0 := by
            rw [← mul_assoc, phi_delta_sq φ₀.1]; simp [hz_re]
          have h2 : (z * (δ₀ * z)).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B11 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, neg_mul, mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδz2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * (δ₀ * z)).re = 0 := by simp [hδz_re]
          rw [h3]; dsimp only [r₃]; field_simp [hD_ne, ha_ne]; ring
        -- Now `e.re = 0`, and `e` is orthogonal to the 3 orthogonal pure-imaginary vectors `δ₀, z, δ₀ * z`!
        -- Hence `nrd e = 0`, so `e = 0`!
        have he_zero : e = 0 := by
          by_contra hne
          -- The 4 vectors `e, δ₀, z, δ₀ * z` have `re = 0`, so their `(imI, imJ, imK)` are 4 nonzero
          -- pairwise orthogonal vectors in `ℚ³` under `x₁ y₁ + 11 x₂ y₂ + 11 x₃ y₃` — impossible!
          have hdot : ∀ x y : B11, x.re = 0 → y.re = 0 → (x * y).re = 0 →
              x.imI * y.imI + 11 * x.imJ * y.imJ + 11 * x.imK * y.imK = 0 := by
            intro x y hx hy hxy; simp [hx, hy] at hxy; linarith
          have hd1 := hdot e δ₀ he0 hδ₀_re he1
          have hd2 := hdot e z he0 hz_re he2
          have hd3 := hdot e (δ₀ * z) he0 hδz_re he3
          have h12 := hdot δ₀ z hδ₀_re hz_re hδz_re
          -- Notice `(δ₀ * z)` has `(imI, imJ, imK) = (11*(δ₀.imJ*z.imK - δ₀.imK*z.imJ), δ₀.imK*z.imI - δ₀.imI*z.imK, δ₀.imI*z.imJ - δ₀.imJ*z.imI)`!
          -- By Lagrange's identity in `(1, 11, 11)` metric:
          -- `nrd e * (nrd δ₀ * nrd z) = nrd δ₀ * (e·z)² + nrd z * (e·δ₀)² + (e·(δ₀*z))² = 0`!
          have hlag : (e.imI ^ 2 + 11 * e.imJ ^ 2 + 11 * e.imK ^ 2) *
              ((δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) * (z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2) -
                (δ₀.imI * z.imI + 11 * δ₀.imJ * z.imJ + 11 * δ₀.imK * z.imK) ^ 2) =
              (e.imI * (δ₀ * z).imI + 11 * e.imJ * (δ₀ * z).imJ + 11 * e.imK * (δ₀ * z).imK) ^ 2 +
              (δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) *
                (e.imI * z.imI + 11 * e.imJ * z.imJ + 11 * e.imK * z.imK) ^ 2 +
              (z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2) *
                (e.imI * δ₀.imI + 11 * e.imJ * δ₀.imJ + 11 * e.imK * δ₀.imK) ^ 2 -
              2 * (δ₀.imI * z.imI + 11 * δ₀.imJ * z.imJ + 11 * δ₀.imK * z.imK) *
                (e.imI * δ₀.imI + 11 * e.imJ * δ₀.imJ + 11 * e.imK * δ₀.imK) *
                (e.imI * z.imI + 11 * e.imJ * z.imJ + 11 * e.imK * z.imK) := by
            simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
              hδ₀_re, hz_re]
            ring
          rw [h12, hd1, hd2, hd3] at hlag
          have hne_e : 0 < e.imI ^ 2 + 11 * e.imJ ^ 2 + 11 * e.imK ^ 2 := by
            have := nrd_pos_B11 hne; rw [nrd, he0] at this; linarith
          have hne_d : 0 < δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2 := by
            have := hδ₀_nrd; rw [nrd, hδ₀_re] at this
            have : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
            linarith
          have hne_z : 0 < z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2 := by
            have := hz_nrd; rw [nrd, hz_re] at this
            have : (0 : ℚ) < 11 * (Ideal.absNorm I_W.1 : ℚ) := by positivity
            linarith
          nlinarith [mul_pos hne_e (mul_pos hne_d hne_z)]
        exact (sub_eq_zero.mp he_zero)
      -- Clear denominators by multiplying `(r₀, r₁, r₂, r₃)` by `M = 16 * D.natAbs * a.natAbs`!
      have hMr : ∃ B₀ B₁ B₂ B₃ : ℤ,
          (M : ℚ) * r₀ = B₀ ∧ (M : ℚ) * r₁ = B₁ ∧ (M : ℚ) * r₂ = B₂ ∧ (M : ℚ) * r₃ = B₃ ∧
          B₀ = (M : ℤ) * t := by
        have hδ_eq : δ₀ = ⟨0, (u₁ : ℚ) / 4, (u₂ : ℚ) / 4, (u₃ : ℚ) / 4⟩ := by
          have h1 := congrArg ((1 / 4 : ℚ) • ·) h4δ
          rw [smul_smul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have hz_eq : z = ⟨0, (v₁ : ℚ) / 4, (v₂ : ℚ) / 4, (v₃ : ℚ) / 4⟩ := by
          have h1 := congrArg ((1 / 4 : ℚ) • ·) h4z
          rw [smul_smul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have ha_abs : (a.natAbs : ℚ) = (a : ℚ) := by
          have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
          have h2 : ((a.natAbs : ℤ) : ℚ) = (a : ℚ) := by rw [h1]
          simpa using h2
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have huv_orth : (u₁ : ℚ) * v₁ + 11 * u₂ * v₂ + 11 * u₃ * v₃ = 0 := by
          have h1 := hδz_re_zero
          rw [hδ_eq, hz_eq] at h1; simp at h1; linarith
        have hD_abs_ne : |(D : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hD_neg.ne)
        refine ⟨(M : ℤ) * t,
          4 * (a : ℤ) * (2 * u₁ + 11 * u₂),
          4 * (D.natAbs : ℤ) * (2 * v₁ + 11 * v₂),
          2 * (11 * (u₂ * v₃ - u₃ * v₂)) + 11 * (u₃ * v₁ - u₁ * v₃),
          ?_, ?_, ?_, ?_, rfl⟩
        · dsimp only [r₀, q₀]; push_cast; ring
        · dsimp only [r₁, q₀, M]; rw [hδ_eq]; simp [ha_abs]; field_simp [hD_abs_ne]; ring
        · dsimp only [r₂, q₀, M]; rw [hz_eq]; simp [ha_abs]; field_simp [ha_ne]; ring
        · dsimp only [r₃, q₀, M]; rw [hδ_eq, hz_eq]; simp [ha_abs]; field_simp [hD_abs_ne, ha_ne]
          linear_combination 16 * (t : ℚ) * huv_orth
      obtain ⟨B₀, B₁, B₂, B₃, hB₀, hB₁, hB₂, hB₃, hB₀_eq⟩ := hMr
      have hB_norm : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 = (M : ℤ) ^ 2 * (t ^ 2 + 15) := by
        have h1 : nrd q₀ = (t : ℚ) ^ 2 + 15 := by simp [q₀, nrd]; ring
        have h2 := horth_re r₀ r₁ r₂ r₃
        rw [← hq₀_exp, h1] at h2
        have h3 : ((M : ℚ) * r₀) ^ 2 + (D.natAbs : ℚ) * ((M : ℚ) * r₁) ^ 2 +
            (a : ℚ) * ((M : ℚ) * r₂) ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * ((M : ℚ) * r₃) ^ 2 =
            (M : ℚ) ^ 2 * ((t : ℚ) ^ 2 + 15) := by
          linear_combination -(M : ℚ) ^ 2 * h2
        rw [hB₀, hB₁, hB₂, hB₃, hD_abs_q] at h3
        exact_mod_cast (by push_cast; linear_combination h3 :
          ((B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 : ℤ) : ℚ) =
          (((M : ℤ) ^ 2 * (t ^ 2 + 15) : ℤ) : ℚ))
      -- Factor out the exact power of `2` from `(B₀, B₁, B₂, B₃)`!
      -- Since `B₀ = M * t` with `t` odd, `2 ^ (v2M + 1) ∤ B₀`!
      have hB0_ndvd : ¬ (2 : ℤ) ^ (v2M + 1) ∣ B₀ := by
        intro hdvd
        have hnat : 2 ^ (v2M + 1) ∣ B₀.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
        rw [hB₀_eq, Int.natAbs_mul, Int.natAbs_natCast] at hnat
        have hcop_t : Nat.Coprime (2 ^ (v2M + 1)) t.natAbs := by
          refine Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2t ↦ ?_)
          obtain ⟨r, hr⟩ := ht_odd
          have : (2 : ℤ) ∣ t := Int.natCast_dvd.mpr h2t
          omega
        have hM_dvd : 2 ^ (v2M + 1) ∣ M := hcop_t.dvd_of_dvd_mul_right hnat
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM_pos.ne').mp hM_dvd
        omega
      -- Let `s` be the largest `s ≤ v2M` such that `2 ^ s` divides all four of `B₀, B₁, B₂, B₃`!
      have hs_ex : ∃ s : ℕ, s ≤ v2M ∧
          ((2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃) ∧
          ¬ ((2 : ℤ) ^ (s + 1) ∣ B₀ ∧ (2 : ℤ) ^ (s + 1) ∣ B₁ ∧ (2 : ℤ) ^ (s + 1) ∣ B₂ ∧ (2 : ℤ) ^ (s + 1) ∣ B₃) := by
        let S := (Finset.range (v2M + 1)).filter (fun s ↦
          (2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃)
        have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
        let s := S.max' ⟨0, h0⟩
        have hs_mem := Finset.max'_mem S ⟨0, h0⟩
        have hs_le : s ≤ v2M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
        refine ⟨s, hs_le, (Finset.mem_filter.mp hs_mem).2, fun hsucc ↦ ?_⟩
        by_cases hlt : s < v2M
        · have hs1 : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
          have := Finset.le_max' S (s + 1) hs1
          omega
        · have hseq : s = v2M := by omega
          exact hB0_ndvd (hseq ▸ hsucc.1)
      obtain ⟨s, hs_le, ⟨⟨A₀, hA₀⟩, ⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩⟩, hs_max⟩ := hs_ex
      have hA_prim : ¬ ((2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂ ∧ (2 : ℤ) ∣ A₃) := by
        rintro ⟨⟨a₀, rfl⟩, ⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
        exact hs_max ⟨⟨a₀, by rw [hA₀, pow_succ]; ring⟩, ⟨a₁, by rw [hA₁, pow_succ]; ring⟩,
          ⟨a₂, by rw [hA₂, pow_succ]; ring⟩, ⟨a₃, by rw [hA₃, pow_succ]; ring⟩⟩
      have hA_dvd64 : (64 : ℤ) ∣ A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2 := by
        have h2s_dvd_rhs : (2 : ℤ) ^ (2 * s + 6) ∣ (M : ℤ) ^ 2 * (t ^ 2 + 15) := by
          have hpow_le : 2 * s + 6 ≤ 2 * v2M + 10 := by omega
          exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hpow_le) ht_dvd) _
        obtain ⟨q, hq⟩ := h2s_dvd_rhs
        have hfac : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 =
            (2 : ℤ) ^ (2 * s) * (A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2) := by
          rw [hA₀, hA₁, hA₂, hA₃, mul_comm 2 s, pow_mul]; ring
        rw [hfac] at hB_norm
        have hpow_split : (2 : ℤ) ^ (2 * s + 6) = (2 : ℤ) ^ (2 * s) * 64 := by
          rw [pow_add]; norm_num
        rw [hpow_split, mul_assoc] at hq
        have hne : (2 : ℤ) ^ (2 * s) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact ⟨q, mul_left_cancel₀ hne (hB_norm.trans hq)⟩
      -- Apply `even_genus_dvd64_congr` to deduce `chiD hP_fund (-a) = 1`!
      have hP_cases : P = -4 ∨ P = 8 ∨ P = -8 := by
        rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, hqodd, rfl⟩
        · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev
        · exfalso
          have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
            TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
          rw [hqabs] at hkP_eq
          change q = p ^ kP at hkP_eq
          rw [hp2] at hkP_eq
          have h2q : 2 ∣ q := hkP_eq ▸ dvd_pow_self 2 (by omega)
          obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2q; omega
      have hcongr := even_genus_dvd64_congr hP_cases hD'_mod4 ha_odd hA_prim (hPD' ▸ hA_dvd64)
      have hchi_neg_a : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) = 1 := by
        have hcongr_chi : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : P = E),
            TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
              TauTrack.S75.TwistFricke.chiD hE (-a : ℤ) := by
          rintro E _ hE rfl; rfl
        rcases hP_cases with h4 | h8 | hm8
        · have hmod4 : (-a : ℤ) % 4 = 1 := by have := hcongr.1 h4; omega
          have hE : Int.IsFundamentalDiscr (-4 : ℤ) := h4 ▸ hP_fund
          let : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi (-4) hE h4, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
          have hz4 : ((-a : ℤ) : ZMod (-4 : ℤ).natAbs) = (1 : ZMod (-4 : ℤ).natAbs) := by
            rw [← ZMod.intCast_mod (-a) (-4 : ℤ).natAbs]
            change (((-a : ℤ) % 4 : ℤ) : ZMod 4) = 1
            rw [hmod4]; norm_cast
          rw [hz4, map_one]; norm_num
        · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 7 := by have := hcongr.2.1 h8; omega
          have hE : Int.IsFundamentalDiscr (8 : ℤ) := TauCeti.Multiquadratic.isPrimeDiscriminant_eight.isFundamentalDiscr
          let : NeZero (8 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi 8 hE h8, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
            TauCeti.Multiquadratic.fundamentalDiscriminantChar_eight]
          have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 7 := by
            have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
              (ZMod.intCast_mod (-a) 8).symm
            rcases hmod8 with hm | hm
            · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
            · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 7 from hm]; norm_num
          rcases hz8 with hz | hz
          · rw [hz, show ZMod.χ₈ (1 : ZMod 8) = 1 by decide]; norm_num
          · rw [hz, show ZMod.χ₈ (7 : ZMod 8) = 1 by decide]; norm_num
        · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 3 := by have := hcongr.2.2 hm8; omega
          have hE : Int.IsFundamentalDiscr (-8 : ℤ) := TauCeti.Multiquadratic.isPrimeDiscriminant_neg_eight.isFundamentalDiscr
          let : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi (-8) hE hm8, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
            TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_eight]
          have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 3 := by
            have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
              (ZMod.intCast_mod (-a) 8).symm
            rcases hmod8 with hm | hm
            · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
            · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 3 from hm]; norm_num
          rcases hz8 with hz | hz
          · rw [hz, show ZMod.χ₈' (1 : ZMod 8) = 1 by decide]; norm_num
          · rw [hz, show ZMod.χ₈' (3 : ZMod 8) = 1 by decide]; norm_num
      -- From `chiD (-a) = 1` and `chiD (-a) = chiD (-11) * chiD (N(I_W))`:
      have h11_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by
          rw [Int.natAbs_neg, show (11 : ℤ).natAbs = 11 by decide, hcop_P_iff, hp2]; decide)
      have hmul : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by
        have : (-a : ℤ) = (-11 : ℤ) * (Ideal.absNorm I_W.1 : ℤ) := by dsimp only [a]; ring
        rw [this, Int.cast_mul, map_mul]; simp
      rw [hmul] at hchi_neg_a
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [h11_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by rw [hchi_neg_a, mul_one]
    · -- Odd `p ≠ 2`: use the 3 `ring` identities on `4 • δ₀` and `4 • z`!
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hP_natAbs : P.natAbs = p := by
        rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, _, rfl⟩
        · exfalso
          have h2P : 2 ∣ P.natAbs := by
            rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
          rw [hkP_eq] at h2P
          exact hp2 ((Nat.dvd_prime hp_prime).mp (Nat.prime_two.dvd_of_dvd_pow h2P) |>.resolve_left (by decide) |>.symm)
        · have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
            TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
          rw [hqabs] at hkP_eq ⊢
          have hdvd : p ∣ q := hkP_eq ▸ dvd_pow_self p (by omega)
          exact ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp_prime.ne_one).symm
      obtain ⟨a, b, c', h4δ⟩ := h4_int δ₀ hδ₀_O11 hδ₀_re
      obtain ⟨d, e, f, h4z⟩ := h4_int z hz_O11 hz_re
      have habc_sum : a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2 = 16 * (D.natAbs : ℤ) := by
        have h1 : nrd ((4 : ℚ) • δ₀) = 16 * nrd δ₀ := by simp [nrd]; ring
        rw [h4δ, nrd, hδ₀_nrd] at h1; dsimp only at h1
        have hq : ((a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2 : ℤ) : ℚ) = ((16 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
          rw [Int.cast_add, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_mul,
            Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat, Int.cast_natCast]
          linarith
        exact_mod_cast hq
      have hdef_sum : d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 = 16 * 11 * (Ideal.absNorm I_W.1 : ℤ) := by
        have h1 : nrd ((4 : ℚ) • z) = 16 * nrd z := by simp [nrd]; ring
        rw [h4z, nrd, hz_nrd] at h1; dsimp only at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ℚ) = ((16 * 11 * (Ideal.absNorm I_W.1 : ℤ) : ℤ) : ℚ))
      have horth : a * d + 11 * b * e + 11 * c' * f = 0 := by
        have hsum0 : ((4 : ℚ) • δ₀) * ((4 : ℚ) • z) + ((4 : ℚ) • z) * ((4 : ℚ) • δ₀) = 0 := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_smul, smul_smul, ← smul_add, hδ₀_z_anti, neg_add_cancel, smul_zero]
        have hre := congrArg QuaternionAlgebra.re hsum0
        rw [h4δ, h4z] at hre; simp at hre
        exact_mod_cast (by push_cast; linarith : ((a * d + 11 * b * e + 11 * c' * f : ℤ) : ℚ) = 0)
      have hp2_ndvd_D : ¬ (p * p ∣ D.natAbs) := by
        intro hp2D
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
        · have hsfN : Squarefree D.natAbs := Int.squarefree_natAbs.mpr hsf
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsfN p hp2D))
        · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
          have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
          have hcop : Nat.Coprime (p * p) 4 :=
            (Nat.Coprime.mul_left ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
              ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)).pow_right 2
          have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
          rw [hdiv] at hsfN
          obtain ⟨k, hk⟩ := h4D
          have hp2_4 : p * p ∣ D.natAbs / 4 := by
            rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
            exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))
      have hnot_all : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c') := by
        rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c'', rfl⟩⟩
        have hp2z : (p : ℤ) * (p : ℤ) ∣ 16 * (D.natAbs : ℤ) :=
          ⟨a' ^ 2 + 11 * b' ^ 2 + 11 * c'' ^ 2, by linarith⟩
        have hp2n : p * p ∣ 16 * D.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2z)
        have hcop16 : Nat.Coprime (p * p) 16 :=
          (Nat.Coprime.mul_left ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
            ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)).pow_right 4
        exact hp2_ndvd_D (hcop16.dvd_of_dvd_mul_left hp2n)
      have hcong : ∃ x y : ℤ, ¬ ((p : ℤ) ∣ x) ∧
          (p : ℤ) ∣ x ^ 2 * (16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) + y ^ 2 := by
        have hpD_z : (p : ℤ) ∣ 16 * (D.natAbs : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_D) 16
        have hcop11 : IsCoprime (p : ℤ) 11 :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa using (Nat.coprime_primes hp_prime (by decide : Nat.Prime 11)).mpr hp_ne11)
        by_cases ha : (p : ℤ) ∣ a
        · by_cases hb : (p : ℤ) ∣ b
          · have hc : ¬ (p : ℤ) ∣ c' := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
            refine ⟨c', a * e - b * d, hc, ?_⟩
            have hid : 11 * (c' ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (a * e - b * d) ^ 2) =
                (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (d ^ 2 + 11 * e ^ 2) +
                  (a * d + 11 * b * e + 11 * c' * f) * (11 * c' * f - a * d - 11 * b * e) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop11.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
          · refine ⟨b, a * f - c' * d, hb, ?_⟩
            have hid : 11 * (b ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (a * f - c' * d) ^ 2) =
                (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (d ^ 2 + 11 * f ^ 2) +
                  (a * d + 11 * b * e + 11 * c' * f) * (11 * b * e - a * d - 11 * c' * f) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop11.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
        · refine ⟨a, 11 * (b * f - c' * e), ha, ?_⟩
          have hid : a ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (11 * (b * f - c' * e)) ^ 2 =
              (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (11 * e ^ 2 + 11 * f ^ 2) +
                (a * d + 11 * b * e + 11 * c' * f) * (a * d - 11 * b * e - 11 * c' * f) := by ring
          rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
          rw [hid]; exact dvd_mul_of_dvd_left hpD_z _
      obtain ⟨x, y, hx_ndvd, hdvd_xy⟩ := hcong
      have hmod : (((-16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) * x ^ 2 : ℤ) : ZMod P.natAbs) =
          ((y ^ 2 : ℤ) : ZMod P.natAbs) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
        obtain ⟨k, hk⟩ := hdvd_xy
        exact ⟨k, by linarith⟩
      have hchi_eq := congrArg (TauTrack.S75.TwistFricke.chiD hP_fund) hmod
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
        map_mul, map_pow] at hchi_eq
      have hx_cop : Nat.Coprime x.natAbs P.natAbs := by
        rw [hP_natAbs]; exact (hp_prime.coprime_iff_not_dvd.mpr fun h ↦ hx_ndvd (Int.natCast_dvd.mpr h)).symm
      have h2_cop : Nat.Coprime (2 : ℤ).natAbs P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes Nat.prime_two hp_prime).mpr (Ne.symm hp2)
      have h11_cop : Nat.Coprime (11 : ℤ).natAbs P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes (by decide : Nat.Prime 11) hp_prime).mpr (Ne.symm hp_ne11)
      have hy_cop : Nat.Coprime y.natAbs P.natAbs := by
        rw [hP_natAbs]
        refine (hp_prime.coprime_iff_not_dvd.mpr fun hy ↦ ?_).symm
        have hy_z : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hy
        have hprod_dvd : (p : ℤ) ∣ x ^ 2 * (16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd_xy
          obtain ⟨r, rfl⟩ := hy_z
          exact ⟨k - (p : ℤ) * r ^ 2, by linarith⟩
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
        rcases hp_int.dvd_or_dvd hprod_dvd with hx2 | h16N
        · rcases hp_int.dvd_or_dvd (by simpa [sq] using hx2) with hx' | hx' <;> exact hx_ndvd hx'
        · rcases hp_int.dvd_or_dvd h16N with h16_11 | hN
          · rcases hp_int.dvd_or_dvd h16_11 with h16 | h11
            · have h16' : p ∣ 16 := Int.natCast_dvd_natCast.mp h16
              exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16')) |>.resolve_left hp_prime.ne_one)
            · have h11' : p ∣ 11 := Int.natCast_dvd_natCast.mp h11
              exact hp_ne11 ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11' |>.resolve_left hp_prime.ne_one)
          · have hN' : p ∣ Ideal.absNorm I_W.1 := Int.natCast_dvd_natCast.mp hN
            exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hN'))
      have hx_sq : (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hx_cop
      have hy_sq : (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hy_cop
      have h4_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (4 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by simpa using h2_cop.pow_left 2)
      have hneg11_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by simpa [Int.natAbs_neg] using h11_cop)
      have h16_eq : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
        have : (-16 * 11 : ℤ) = (4 : ℤ) ^ 2 * (-11 : ℤ) := by norm_num
        rw [this, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
        have : TauTrack.S75.TwistFricke.chiD hP_fund ((4 : ℤ) : ZMod P.natAbs) ^ 2 = 1 := h4_sq
        rw [this, one_mul]
      have hprod1 : TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
          TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
        have h1 : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) *
            (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 =
            (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 := by
          have h16m : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) =
              TauTrack.S75.TwistFricke.chiD hP_fund (-16 : ℤ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (11 : ℤ) := by
            rw [Int.cast_mul, map_mul]
          rw [h16m]
          simpa [map_neg, map_ofNat] using hchi_eq
        rw [h16_eq, hx_sq, hy_sq, mul_one] at h1; exact h1
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [hneg11_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by rw [hprod1, mul_one]
  rw [← hIW_cls, genusChar_mk0_eq_chiD hD_neg hD_fund hP I_W hIW_cop, hchi_IW_eq]


open Classical in
lemma grossTraceInterior_11_eq_sum_classPairs {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW11 hD_neg hD_fund hχ11
    GrossTraceLocal.grossTraceInterior 11 hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        let n₂ := (m * D.natAbs - n₁) / 11
        let T := (GrossGenus.primeDiscrsOf hD_fund).filter
          (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W) then
              (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
            else 0 :=
  GrossGenusTheory.grossTraceInterior_eq_sum_classPairs 11 hD_neg hD_fund
    (CW11 hD_neg hD_fund hχ11) (fun _ hP ↦ genusChar_CW11_eq_chiD_neg11 hD_neg hD_fund hχ11 hP) hm

end OptimalEmbeddings11

end TauTrack.GrossZagier.GrossHeightPrime
