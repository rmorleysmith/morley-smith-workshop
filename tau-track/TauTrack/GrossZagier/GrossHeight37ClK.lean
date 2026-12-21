module

public import TauTrack.GrossZagier.GrossHeight37Orders
public import TauTrack.GrossZagier.Brandt37
public import TauTrack.GrossZagier.GrossPoints37
public import TauTrack.GrossZagier.GrossTraceLocal
import all Mathlib.LinearAlgebra.StdBasis
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Norm
import all TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.PathComponent
import all TauTrack.GrossZagier.Brandt37
import all TauTrack.GrossZagier.Embeddings
import all TauTrack.GrossZagier.GrossHeight37Orders
import all TauTrack.GrossZagier.GrossTraceLocal
import all TauTrack.GrossZagier.Orders37
import all TauTrack.GrossZagier.QuadFieldConj
import all TauTrack.S52.Theta37
import all TauTrack.S75.TwistFricke
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight11ClK

/-!
# Optimal Embeddings, Free `Cl(K)`-Action, Eichler Count, and `coeff37` Sum

Part 2 of the level-37 Gross Proposition 6.4 proof (`GrossHeight37`):
constructs optimal embeddings `X37 D` into `(R₁, R₂, R₃)`, the Atkin–Lehner involution `tau37`,
complex conjugation `conjX37`, and the free `Cl(K)`-action on `X37 D`; splits `X37 D` into
`X37Pos ⊔ tau37 X37Pos`; establishes the general-`D` Eichler embedding count
`eichler_count_37_allD` (`embA D + 2 * embC D = 2 * h(K)`); proves the `m = 0` identity; and
rewrites `coeff37 m` as a sum over `X37Pos × X37Pos` of bimodule norm shells.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeight37

open TauCeti IsDedekindDomain NumberField Quaternion
open TauTrack.GrossZagier (B37 nrd ofCoord basisR1 basisR2 R1 R2 ofCoord_R1 ofCoord_R2
  ofCoord_mul_R1 ofCoord_mul_R2 two_mul_nrd_R1 two_mul_nrd_R2 mulR1 mulR2 embSet embA embC
  coeff37 grossTheta coeff37_thetaForm)
open TauTrack.GrossZagier.Orders37
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.HasseMinkowskiQuat (chiD_eval_eq_legendreSym)
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S52 (gramA gramB gramC gramD qf)
open scoped NumberField Matrix

/-! ## Section 3: Optimal Embeddings and `Cl(K)`-Action on `B₃₇` -/

section OptimalEmbeddings37

/-- For any negative fundamental discriminant `D < 0` with `χ_D(37) = -1`, automatically `D < -4`
(since `χ_{-3}(37) = 1` and `χ_{-4}(37) = 1`), so `|𝓞_Kˣ| = 2`. -/
lemma disc_lt_neg_four_of_chiD_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    D < -4 := by
  have hleg : legendreSym 37 D = -1 := by
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact chiD_eval_eq_legendreSym hD_fund (by decide) hχ37
  have hne3 : D ≠ -3 := by
    rintro rfl
    have : legendreSym 37 (-3 : ℤ) = 1 := by decide
    rw [this] at hleg; norm_num at hleg
  have hne4 : D ≠ -4 := by
    rintro rfl
    have : legendreSym 37 (-4 : ℤ) = 1 := by decide
    rw [this] at hleg; norm_num at hleg
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨h1, _⟩ | ⟨h0, _, _⟩ <;> omega

lemma card_units_O_K_eq_two {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    [Fact (¬ IsSquare (D : ℚ))] :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ = 2 := by
  have hlt := disc_lt_neg_four_of_chiD_37 hD_neg hD_fund hχ37
  rw [card_units_O_D hD_neg hD_fund]
  simp [show D ≠ -3 by omega, show D ≠ -4 by omega]


lemma algHom_of_emb_O37 {D : ℤ} (i : Fin 3) (x : embSet (basisO37 i) D) :
    ∃ φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37,
      φ (omegaD D) = ofCoord (basisO37 i) x.1 := by
  let q : B37 := ofCoord (basisO37 i) x.1
  have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37) = 0 := x.2
  have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37) := by
    calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37)) +
          ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37)) := by abel
      _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37) := by rw [hq, zero_add]
  let δ : B37 := (2 : ℚ) • q - ((D : ℚ) : B37)
  have hδ_sq : δ * δ = ((D : ℚ) : B37) := by
    dsimp [δ]
    rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hq']
    ext <;> simp <;> ring
  refine ⟨algHomOfSq δ hδ_sq, ?_⟩
  rw [algHomOfSq_omegaD]
  ext <;> simp [δ] <;> ring


lemma centralizer_K_in_B37 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) {z : B37}
    (hz : z * φ ⟨0, 1⟩ = φ ⟨0, 1⟩ * z) : z ∈ Set.range φ :=
  QuadFieldConj.centralizer_K_in_quat (by norm_num) (by norm_num) hD_neg φ hz


lemma exists_base_emb_37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ∃ (i₀ : Fin 3) (φ₀ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37),
      φ₀ (omegaD D) ∈ O37 i₀ := by
  obtain ⟨δ₀, hδ₀_re, hδ₀_nrd⟩ := exists_pure_im_nrd_eq_B37 hD_neg hD_fund hχ37
  have hδ₀_sq : δ₀ * δ₀ = ((D : ℚ) : B37) := by
    have hmul := self_mul_star_B37 δ₀
    have hst : star δ₀ = -δ₀ := by ext <;> simp [hδ₀_re]
    rw [hst, mul_neg, hδ₀_nrd] at hmul
    have h1 := congrArg Neg.neg hmul
    simp only [neg_neg] at h1
    rw [h1]; ext <;> simp
  let φ_raw := algHomOfSq δ₀ hδ₀_sq
  let w := φ_raw (omegaD D)
  have hw_sq : w * w - (D : ℚ) • w +
      (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37) = 0 := by
    have h1 := congrArg φ_raw (omegaD_sq D)
    rw [map_zero, map_add, map_sub, map_mul, map_smul] at h1
    have hc : φ_raw (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) =
        (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B37) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rwa [hc] at h1
  let d : ℕ := w.re.den * w.imI.den * w.imJ.den * w.imK.den
  let M : ℕ := 4 * d
  have hM0 : M ≠ 0 := by
    have h1 := w.re.den_nz; have h2 := w.imI.den_nz
    have h3 := w.imJ.den_nz; have h4 := w.imK.den_nz
    positivity
  have hMw : (M : ℚ) • w ∈ R1 := by
    have hmul : ∀ (q : ℚ) (k : ℕ), k ∣ d → ∃ z : ℤ, (q.den : ℕ) = k → (M : ℚ) * q = 4 * (z : ℚ) := by
      intro q k hk
      refine ⟨(d / k : ℕ) * q.num, fun hqk ↦ ?_⟩
      have hd_eq : d = (d / k) * q.den := by rw [hqk]; exact (Nat.div_mul_cancel hk).symm
      have hq' : (q.den : ℚ) * q = q.num := by
        have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        conv_lhs => rhs; rw [hq_eq]
        have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        field_simp [this]
      calc (M : ℚ) * q = 4 * ((d : ℚ) * q) := by simp only [M, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = 4 * (((d / k : ℕ) : ℚ) * ((q.den : ℚ) * q)) := by
              have hdq : (d : ℚ) = ((d / k : ℕ) : ℚ) * (q.den : ℚ) := by exact_mod_cast hd_eq
              rw [hdq]; ring
        _ = 4 * (((((d / k : ℕ) : ℤ) * q.num : ℤ) : ℚ)) := by
              rw [hq']; simp only [Int.cast_mul, Int.cast_natCast]
    obtain ⟨z0, hz0⟩ := hmul w.re w.re.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    obtain ⟨z1, hz1⟩ := hmul w.imI w.imI.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    obtain ⟨z2, hz2⟩ := hmul w.imJ w.imJ.den (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    obtain ⟨z3, hz3⟩ := hmul w.imK w.imK.den (dvd_mul_left _ _)
    have h0 := hz0 rfl; have h1 := hz1 rfl; have h2 := hz2 rfl; have h3 := hz3 rfl
    refine ⟨![4 * z0 - 4 * z2 - 8 * z3, 4 * z1 + 4 * z2 + 4 * z3, 16 * z3, 8 * z2], ?_⟩
    rw [ofCoord_R1]
    ext
    · simp only [QuaternionAlgebra.re_smul, smul_eq_mul, h0]; simp; ring
    · simp only [QuaternionAlgebra.imI_smul, smul_eq_mul, h1]; simp; ring
    · simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul, h2]; simp; ring
    · simp only [QuaternionAlgebra.imK_smul, smul_eq_mul, h3]; simp; ring
  have hdvd4 : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, _⟩ | ⟨_, _, _⟩
    · have : D = 4 * (D / 4) + 1 := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
    · have : D = 4 * (D / 4) := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
  let c : ℤ := (D ^ 2 - D) / 4
  have hc : (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
    have : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd4
    exact_mod_cast (by linarith [show (4 : ℚ) * (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) by exact_mod_cast this] :
      (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4)
  let L : AddSubgroup B37 :=
    { carrier := { z : B37 | ∃ a b : B37, a ∈ R1 ∧ b ∈ R1 ∧ z = (M : ℚ) • a + b * ((M : ℚ) • w) }
      zero_mem' := ⟨0, 0, R1.zero_mem, R1.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, R1.add_mem ha₁ ha₂, R1.add_mem hb₁ hb₂, by
          rw [smul_add, add_mul]; abel⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨-a, -b, R1.neg_mem ha, R1.neg_mem hb, by rw [smul_neg, neg_mul]; abel⟩ }
  have hL_le : L ≤ R1.toAddSubgroup := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    have hMa : (M : ℚ) • a ∈ R1 := by
      have : (M : ℚ) • a = (M : ℤ) • a := by ext <;> simp
      rw [this]; exact R1.toAddSubgroup.zsmul_mem ha M
    exact R1.add_mem hMa (R1.mul_mem hb hMw)
  have hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L := by
    rintro r hr _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨r * a, r * b, R1.mul_mem hr ha, R1.mul_mem hr hb, by
      rw [mul_add, mul_smul_comm, mul_assoc]⟩
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hM1 : (M : ℚ) • (1 : B37) ∈ L := ⟨1, 0, R1.one_mem, R1.zero_mem, by simp⟩
    rw [hbot, AddSubgroup.mem_bot] at hM1
    have hre := congrArg QuaternionAlgebra.re hM1
    simp at hre
    exact hM0 hre
  have hL_w : ∀ z ∈ L, z * w ∈ L := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    have hww : w * w = (D : ℚ) • w - (c : ℚ) • (1 : B37) := by
      have hc1 : ((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B37) = (c : ℚ) • (1 : B37) := by
        rw [← hc]; ext <;> simp
      rw [hc1] at hw_sq
      calc w * w = (w * w - (D : ℚ) • w + (c : ℚ) • (1 : B37)) + ((D : ℚ) • w - (c : ℚ) • (1 : B37)) := by abel
        _ = (D : ℚ) • w - (c : ℚ) • (1 : B37) := by rw [hw_sq, zero_add]
    refine ⟨(-c : ℤ) • b, a + (D : ℤ) • b, R1.toAddSubgroup.zsmul_mem hb (-c),
      R1.add_mem ha (R1.toAddSubgroup.zsmul_mem hb D), ?_⟩
    have hcb : ((-c : ℤ) • b) = -(c : ℚ) • b := by ext <;> simp
    have hDb : ((D : ℤ) • b) = (D : ℚ) • b := by ext <;> simp
    rw [hcb, hDb]
    calc ((M : ℚ) • a + b * ((M : ℚ) • w)) * w
        = (M : ℚ) • (a * w) + (M : ℚ) • (b * (w * w)) := by
            rw [add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (M : ℚ) • (a * w) + (M : ℚ) • (b * ((D : ℚ) • w - (c : ℚ) • (1 : B37))) := by rw [hww]
      _ = (M : ℚ) • (a * w) + (M : ℚ) • ((D : ℚ) • (b * w) - (c : ℚ) • b) := by
            rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
      _ = (M : ℚ) • (-(c : ℚ) • b) + (a + (D : ℚ) • b) * ((M : ℚ) • w) := by
            ext <;> simp <;> ring
  obtain ⟨i₀, x, hx0, hL_eq⟩ := leftIdeal_R1_three_classes L hL_le hL_mul hL_ne
  refine ⟨i₀, (conjB37 hx0).toAlgHom.comp φ_raw, ?_⟩
  change x * w * invB37 x ∈ O37 i₀
  rw [← mul_mem_L37_iff i₀]
  intro a ha
  have haxL : a * x ∈ L := by rw [hL_eq]; exact ⟨a, ha, rfl⟩
  have haxwL : (a * x) * w ∈ L := hL_w _ haxL
  rw [hL_eq] at haxwL
  obtain ⟨b, hb, hbx⟩ := haxwL
  change b * x = a * x * w at hbx
  have heq : a * (x * w * invB37 x) = b := by
    calc a * (x * w * invB37 x) = (a * x * w) * invB37 x := by simp only [mul_assoc]
      _ = (b * x) * invB37 x := by rw [← hbx]
      _ = b := by rw [mul_assoc, mul_invB37 hx0, mul_one]
  exact heq ▸ hb

/-- The left `R1`-lattice `L · φ(𝔞)` for an integral ideal `𝔞` of `𝓞_K`. -/
def idealProd37 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : AddSubgroup B37 :=
  AddSubgroup.closure { z : B37 | ∃ x ∈ L, ∃ α ∈ 𝔞, z = x * φ (α : _) }

lemma idealProd37_le {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    {L : AddSubgroup B37} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    idealProd37 φ L 𝔞 ≤ L := by
  rw [idealProd37, AddSubgroup.closure_le]
  rintro _ ⟨x, hx, α, _, rfl⟩
  exact hLK α x hx

lemma idealProd37_mul_left {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    {L : AddSubgroup B37} (hL : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ r ∈ R1, ∀ z ∈ idealProd37 φ L 𝔞, r * z ∈ idealProd37 φ L 𝔞 := by
  intro r hr z hz
  induction hz using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨x, hx, α, hα, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * x, hL r hr x hx, α, hα, by rw [mul_assoc]⟩
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [mul_neg]; exact AddSubgroup.neg_mem _ ha

lemma idealProd37_mul_K {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ idealProd37 φ L 𝔞,
      z * φ (α : _) ∈ idealProd37 φ L 𝔞 := by
  intro α z hz
  induction hz using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨x, hx, β, hβ, rfl⟩
    refine AddSubgroup.subset_closure ⟨x, hx, β * α, Ideal.mul_mem_right α 𝔞 hβ, ?_⟩
    rw [mul_assoc]; congr 1
    change φ (β : _) * φ (α : _) = φ ((β : _) * (α : _))
    exact (map_mul φ _ _).symm
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha

lemma idealProd37_top {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    {L : AddSubgroup B37} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L) :
    idealProd37 φ L ⊤ = L :=
  le_antisymm (idealProd37_le φ hLK ⊤) fun z hz ↦
    AddSubgroup.subset_closure ⟨z, hz, 1, Submodule.mem_top, by
      change z = z * φ (1 : QuadraticAlgebra ℚ (D : ℚ) 0); rw [map_one, mul_one]⟩

lemma idealProd37_mul_ideal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37) (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    idealProd37 φ (idealProd37 φ L 𝔞) 𝔟 = idealProd37 φ L (𝔞 * 𝔟) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd37, AddSubgroup.closure_le]
    rintro _ ⟨w, hw, β, hβ, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨x, hx, α * β, Ideal.mul_mem_mul hα hβ, ?_⟩
      rw [mul_assoc]; congr 1
      change φ (α : _) * φ (β : _) = φ ((α : _) * (β : _))
      exact (map_mul φ _ _).symm
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
  · rw [idealProd37, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, γ, hγ, rfl⟩
    exact Submodule.mul_induction_on hγ
      (fun a ha b hb ↦ AddSubgroup.subset_closure
        ⟨x * φ (a : _), AddSubgroup.subset_closure ⟨x, hx, a, ha, rfl⟩, b, hb, by
          rw [mul_assoc]; congr 1
          change φ ((a : _) * (b : _)) = φ (a : _) * φ (b : _)
          exact map_mul φ _ _⟩)
      (fun c d hc hd ↦ by
        have : x * φ ((c + d : 𝓞 _) : _) = x * φ (c : _) + x * φ (d : _) := by
          change x * φ ((c : _) + (d : _)) = _; rw [map_add, mul_add]
        rw [this]; exact AddSubgroup.add_mem _ hc hd)

lemma idealProd37_span_singleton {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37)
    (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    idealProd37 φ L (Ideal.span {β}) = L.map (AddMonoidHom.mulRight (φ (β : _))) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd37, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, γ, hγ, rfl⟩
    rw [Ideal.mem_span_singleton] at hγ
    rcases hγ with ⟨α, rfl⟩
    refine ⟨x * φ (α : _), hLK α x hx, ?_⟩
    change (x * φ (α : _)) * φ (β : _) = x * φ ((β : _) * (α : _))
    rw [show (β : QuadraticAlgebra ℚ (D : ℚ) 0) * (α : _) = (α : _) * (β : _) from mul_comm _ _,
      map_mul, mul_assoc]
  · rintro _ ⟨x, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨x, hx, β, Ideal.subset_span rfl, rfl⟩

lemma idealProd37_conjB37 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {g : B37} (hg : g ≠ 0) :
    idealProd37 ((conjB37 hg).toAlgHom.comp φ) L 𝔞 =
      (idealProd37 φ (L.map (AddMonoidHom.mulRight g)) 𝔞).map (AddMonoidHom.mulRight (invB37 g)) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd37, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, α, hα, rfl⟩
    refine ⟨x * g * φ (α : _), AddSubgroup.subset_closure ⟨x * g, ⟨x, hx, rfl⟩, α, hα, rfl⟩, ?_⟩
    change (x * g * φ (α : _)) * invB37 g = x * (g * φ (α : _) * invB37 g)
    simp only [mul_assoc]
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨_, ⟨x, hx, rfl⟩, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨x, hx, α, hα, ?_⟩
      change (x * g * φ (α : _)) * invB37 g = x * (g * φ (α : _) * invB37 g)
      simp only [mul_assoc]
    | zero => change (0 : B37) * invB37 g ∈ _; rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb =>
      change (a + b) * invB37 g ∈ _; rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha =>
      change (-a) * invB37 g ∈ _; rw [neg_mul]; exact AddSubgroup.neg_mem _ ha

lemma relIndex_pos_of_ne_bot_37 (i : Fin 3) {L : AddSubgroup B37} (hL_le : L ≤ L37 i)
    (hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥) :
    0 < L.relIndex (L37 i) := by
  have hL_R1 : L ≤ R1.toAddSubgroup := le_trans hL_le (L37_le_R1 i)
  obtain ⟨z, hzL, hz0⟩ : ∃ z ∈ L, z ≠ 0 := by
    by_contra h; push Not at h
    exact hL_ne (le_antisymm (fun x hx ↦ h x hx) bot_le)
  obtain ⟨m, hm⟩ := nrd_mem_O37_int 0 (hL_R1 hzL)
  have hm_pos : 0 < m := by exact_mod_cast hm ▸ nrd_pos_B37 hz0
  let q : ℕ := m.toNat
  have hq_pos : 0 < q := Int.lt_toNat.mpr hm_pos
  have hq_mem : ∀ x ∈ L37 i, q • x ∈ L := fun x hx ↦ by
    have hr : x * star z ∈ R1 := R1.mul_mem (L37_le_R1 i hx) (star_mem_R1_37 (hL_R1 hzL))
    have hmem : (x * star z) * z ∈ L := hL_mul _ hr z hzL
    have heq : (x * star z) * z = q • x := by
      rw [mul_assoc, star_mul_self_B37, hm,
        show (m : ℚ) = (q : ℚ) from by exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm]
      ext <;> simp <;> ring
    exact heq ▸ hmem
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hfin : Finite (L37 i ⧸ L.addSubgroupOf (L37 i)) := by
    let f : (Fin 4 → ZMod q) → (L37 i ⧸ L.addSubgroupOf (L37 i)) :=
      fun c ↦ QuotientAddGroup.mk' _ (coordL37Equiv i (fun j ↦ (c j).val))
    refine Finite.of_surjective f fun z ↦ ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    set u := (coordL37Equiv i).symm r
    refine ⟨fun j ↦ (u j : ZMod q), ?_⟩
    dsimp only [f]
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    change (-(coordL37Equiv i (fun j ↦ ((u j : ZMod q).val : ℤ))) + r).1 ∈ L
    have hdiff : -(fun j ↦ ((u j : ZMod q).val : ℤ)) + u =
        q • (fun j ↦ (u j - ((u j : ZMod q).val : ℤ)) / (q : ℤ)) := by
      ext j
      have hdvd : (q : ℤ) ∣ u j - ((u j : ZMod q).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sub_self]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
      rw [Int.mul_ediv_cancel' hdvd]; ring
    have hr_eq : r = coordL37Equiv i u := ((coordL37Equiv i).apply_symm_apply r).symm
    rw [hr_eq, ← map_neg, ← map_add, hdiff, map_nsmul]
    exact hq_mem _ (coordL37Equiv i _).2
  exact Nat.card_pos

lemma algHom_mem_O37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Fin 3)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (hφ : φ (omegaD D) ∈ O37 i)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : φ (α : _) ∈ O37 i := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  change φ α.1 ∈ O37 i
  rw [hmn, map_add, map_mul, map_intCast, map_intCast]
  exact (O37 i).add_mem (intCast_mem (O37 i) m) ((O37 i).mul_mem (intCast_mem (O37 i) n) hφ)

lemma isIntegral_O37 (i : Fin 3) {y : B37} (hy : y ∈ O37 i) : IsIntegral ℤ y := by
  obtain ⟨n, hn⟩ := nrd_mem_O37_int i hy
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * y.re = (t : ℚ) := by
    fin_cases i
    · obtain ⟨u, hu⟩ := hy
      exact ⟨2 * u 0 + u 2 + u 3, by rw [← hu, ofCoord_R1]; simp; ring⟩
    · obtain ⟨u, hu⟩ := hy
      exact ⟨2 * u 0 + u 1 + u 3, by rw [← hu, ofCoord_R2]; simp; ring⟩
    · obtain ⟨u, hu⟩ := hy
      exact ⟨2 * u 0 + u 1 + u 3, by rw [← hu, ofCoord_R3, ofCoord_R2]; simp [j37Conj]; ring⟩
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C n), ?_, ?_⟩
  · have hdeg : (Polynomial.C t * Polynomial.X - Polynomial.C n).degree ≤ 1 := by compute_degree!
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul_X,
      Polynomial.eval₂_C]
    have hsq : y * y - (2 * y.re) • y + (nrd y : ℚ) • (1 : B37) = 0 := by
      ext <;> simp [nrd_B37] <;> ring
    have ht_eq : algebraMap ℤ B37 t * y = (2 * y.re) • y := by
      have h1 : algebraMap ℤ B37 t = (t : ℚ) • (1 : B37) := by ext <;> simp
      rw [h1, smul_mul_assoc, one_mul, ht]
    have hn_eq : algebraMap ℤ B37 n = (nrd y : ℚ) • (1 : B37) := by
      have h1 : algebraMap ℤ B37 n = (n : ℚ) • (1 : B37) := by ext <;> simp
      rw [h1, hn]
    rw [sq, ht_eq, hn_eq]
    calc y * y - ((2 * y.re) • y - (nrd y : ℚ) • (1 : B37))
        = y * y - (2 * y.re) • y + (nrd y : ℚ) • (1 : B37) := by abel
      _ = 0 := hsq

private lemma exists_prime_ideal_dvd_37_case2 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Fin 3) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (hφ₁ : φ₁ (omegaD D) ∈ O37 i₁)
    {L₂ : AddSubgroup B37} (hL₂_le : L₂ ≤ L37 i₁)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    {p : ℕ} [Fact p.Prime] (π : L37 i₁ →+ (Fin 4 → ZMod p))
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ x : L37 i₁, π x = 0 ↔ ∃ y : L37 i₁, x = (p : ℤ) • y)
    (hπ_smul : ∀ (c : ZMod p) (x : L37 i₁), c • π x = π ((c.val : ℤ) • x))
    (W : Submodule (ZMod p) (Fin 4 → ZMod p))
    (hW_def : ∀ v, v ∈ W ↔ ∃ x : L37 i₁, x.1 ∈ L₂ ∧ π x = v)
    (ρ : R1 →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hρ_surj : Function.Surjective ρ)
    (matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p))
    (hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : R1), ρ r = M → ∀ x : L37 i₁,
      matAct M (π x) = π ⟨r.1 * x.1, L37_mul_left_R1 i₁ r.2 x.2⟩)
    (hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W)
    (hW2 : Module.finrank (ZMod p) W = 2) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd37 φ₁ (L37 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  let S := (Fin 4 → ZMod p) ⧸ W
  have hS_dim : Module.finrank (ZMod p) S = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank W
    simp only [Module.finrank_pi, Fintype.card_fin, hW2] at hq
    dsimp only [S]; omega
  let sAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) S :=
    { toFun := fun M ↦ W.mapQ W (matAct M) (fun v hv ↦ hW_inv M v hv)
      map_one' := by apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s; simp
      map_mul' := fun M₁ M₂ ↦ by apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s; simp
      map_zero' := by apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s; simp
      map_add' := fun M₁ M₂ ↦ by apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s; simp }
  let S11 : Submodule (ZMod p) S := (⊤ : Submodule (ZMod p) S).map (sAct e11)
  have hS11_dim : Module.finrank (ZMod p) S11 = 1 := by
    have h := mat2_submodule_finrank sAct ⊤ (fun _ _ _ ↦ Submodule.mem_top)
    rw [finrank_top, hS_dim] at h; dsimp only [S11, e11]; omega
  have hS11_ne : S11 ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hS11_dim; omega
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS11_ne
  have hS11_span : ∀ s ∈ S11, ∃ c : ZMod p, s = c • s₀ := by
    intro s hs
    have hspan : Submodule.span (ZMod p) {s₀} = S11 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs₀_mem)
      · rw [finrank_span_singleton hs₀_ne, hS11_dim]
    rw [← hspan, Submodule.mem_span_singleton] at hs
    rcases hs with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  let R_mul (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : L37 i₁) : L37 i₁ :=
    ⟨x.1 * φ₁ (α : _), (mul_mem_L37_iff i₁ _).mpr (algHom_mem_O37 hD_neg hD_fund i₁ φ₁ hφ₁ α) x.1 x.2⟩
  let R_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (v : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
    π (R_mul α (Classical.choose (hπ_surj v)))
  have hR_eq : ∀ (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : L37 i₁),
      R_fun α (π x) = π (R_mul α x) := by
    intro α x; dsimp only [R_fun]
    set x₀ := Classical.choose (hπ_surj (π x))
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp (by rw [map_sub, hx₀, sub_self])
    apply sub_eq_zero.mp; rw [← map_sub]
    have hdiff : R_mul α x₀ - R_mul α x = (p : ℤ) • R_mul α x' := by
      ext1; have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change x₀.1 * φ₁ (α : _) - x.1 * φ₁ (α : _) = (p : ℤ) • (x'.1 * φ₁ (α : _))
      rw [← sub_mul, hx'1, smul_mul_assoc]
    rw [hdiff]; exact (hπ_ker _).mpr ⟨_, rfl⟩
  let R_lin (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
    { toFun := R_fun α
      map_add' := fun u v ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj u; obtain ⟨y, rfl⟩ := hπ_surj v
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
    intro α v hv; obtain ⟨x, hxL, rfl⟩ := (hW_def v).mp hv
    change R_fun α (π x) ∈ W; rw [hR_eq]; exact (hW_def _).mpr ⟨_, hL₂_K α x.1 hxL, rfl⟩
  have hR_comm : ∀ α M v, R_lin α (matAct M v) = matAct M (R_lin α v) := by
    intro α M v; obtain ⟨x, rfl⟩ := hπ_surj v; obtain ⟨r, hr⟩ := hρ_surj M
    change R_fun α (matAct M (π x)) = matAct M (R_fun α (π x))
    rw [hmatAct_eq M r hr x, hR_eq α _, hR_eq α x, hmatAct_eq M r hr _]
    congr 1; ext1; exact mul_assoc r.1 x.1 _
  let R_quot (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : S →ₗ[ZMod p] S := W.mapQ W (R_lin α) (hR_W α)
  have hRq_comm : ∀ α M s, R_quot α (sAct M s) = sAct M (R_quot α s) := by
    intro α M s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
    simp only [R_quot, sAct, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    erw [Submodule.mapQ_apply, Submodule.mapQ_apply]; rw [hR_comm]
  have hRq_S11 : ∀ α, R_quot α s₀ ∈ S11 := by
    intro α; rcases hs₀_mem with ⟨s, _, rfl⟩
    exact ⟨R_quot α s, Submodule.mem_top, (hRq_comm α e11 s).symm⟩
  let ψ_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : ZMod p :=
    Classical.choose (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hψ_s0 : ∀ α, R_quot α s₀ = ψ_fun α • s₀ := fun α ↦
    Classical.choose_spec (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hRq_all : ∀ α (s : S), R_quot α s = ψ_fun α • s := by
    intro α s
    let e22 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 0, 1]
    let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
    let e21 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
    have he_sum : e11 + e22 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22]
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
        have h2 : (ψ_fun 1 - 1) • s₀ = 0 := by rw [sub_smul, one_smul, ← hψ_s0, h1, sub_self]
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
    rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_intCast]; simp
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
    have hre := congrArg QuadraticAlgebra.re hp0
    simp at hre; exact hp_prime.ne_zero hre
  let L_ideal := idealProd37 φ₁ (L37 i₁) 𝔭
  have hL_ideal_le : L_ideal ≤ L37 i₁ := idealProd37_le φ₁
    (fun α z hz ↦ (mul_mem_L37_iff i₁ _).mpr (algHom_mem_O37 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz) 𝔭
  let W_ideal : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : L37 i₁, x.1 ∈ L_ideal ∧ π x = v }
      zero_mem' := ⟨0, L_ideal.zero_mem, map_zero π⟩
      add_mem' := by rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩; exact ⟨x₁ + x₂, L_ideal.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; refine ⟨(c.val : ℤ) • x, L_ideal.zsmul_mem hx _, by rw [← hπ_smul]⟩ }
  have hW_ideal_le : W_ideal ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : ∀ w ∈ L_ideal, ∀ hw : w ∈ L37 i₁, π ⟨w, hw⟩ ∈ W := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨z, hz, α, hα, rfl⟩
        intro hw'
        have hmem : π ⟨z * φ₁ (α : _), hw'⟩ = R_lin α (π ⟨z, hz⟩) := (hR_eq α ⟨z, hz⟩).symm
        rw [hmem, ← Submodule.Quotient.mk_eq_zero W]
        have hq : W.mkQ (R_lin α (π ⟨z, hz⟩)) = R_quot α (W.mkQ (π ⟨z, hz⟩)) := by
          simp only [R_quot]; erw [Submodule.mapQ_apply]
        change W.mkQ (R_lin α (π ⟨z, hz⟩)) = 0
        rw [hq, hRq_all, show ψ_fun α = ψ α from rfl, RingHom.mem_ker.mp hα, zero_smul]
      | zero => intro _; rw [show (⟨0, _⟩ : L37 i₁) = 0 from rfl, map_zero]; exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro hab
        have ha' := hL_ideal_le ha; have hb' := hL_ideal_le hb
        rw [show (⟨a + b, hab⟩ : L37 i₁) = ⟨a, ha'⟩ + ⟨b, hb'⟩ from rfl, map_add]
        exact W.add_mem (iha ha') (ihb hb')
      | neg a ha iha =>
        intro hna; have ha' := hL_ideal_le ha
        rw [show (⟨-a, hna⟩ : L37 i₁) = -⟨a, ha'⟩ from rfl, map_neg]
        exact W.neg_mem (iha ha')
    exact hsub x.1 hx x.2
  have hW_ideal_inv : ∀ M, ∀ v ∈ W_ideal, matAct M v ∈ W_ideal := by
    rintro M _ ⟨x, hxL, rfl⟩; obtain ⟨r, hr⟩ := hρ_surj M
    rw [hmatAct_eq M r hr x]
    exact ⟨_, idealProd37_mul_left φ₁ (fun r hr z hz ↦ L37_mul_left_R1 i₁ hr hz) 𝔭 r.1 r.2 x.1 hxL, rfl⟩
  have hW_ideal_ne : W_ideal ≠ ⊥ := by
    intro hbot
    have h_int : ∀ α ∈ 𝔭, IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      intro α hα
      have hp_dvd_α : ∀ a ∈ L37 i₁, a * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ L37 i₁ := by
        intro a ha
        have ha_mem : a * φ₁ (α : _) ∈ L_ideal := AddSubgroup.subset_closure ⟨a, ha, α, hα, rfl⟩
        have ha_L37 : a * φ₁ (α : _) ∈ L37 i₁ := hL_ideal_le ha_mem
        have hπ_zero : π ⟨a * φ₁ (α : _), ha_L37⟩ ∈ W_ideal := ⟨_, ha_mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hπ_zero
        obtain ⟨y, hy⟩ := (hπ_ker ⟨a * φ₁ (α : _), ha_L37⟩).mp hπ_zero
        have hy1 : a * φ₁ (α : _) = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have heq : a * ((p : ℚ)⁻¹ • φ₁ (α : _)) = y.1 := by
          rw [Algebra.mul_smul_comm, hy1, show (p : ℤ) • y.1 = (p : ℚ) • y.1 by ext <;> simp,
            smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
        rw [heq]; exact y.2
      have hO37 : ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ O37 i₁ := (mul_mem_L37_iff i₁ _).mp hp_dvd_α
      have hφ_int : IsIntegral ℤ (φ₁ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
        rw [map_smul]; exact isIntegral_O37 i₁ hO37
      rcases hφ_int with ⟨P, hP_mon, hP_ev⟩
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ₁.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B37 := by ext1; simp
      rw [← heq]; exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
    let ω : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨omegaD D, omegaD_isIntegral hD_fund⟩
    let c : ℤ := (ψ ω).val
    have hmem : ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_sub, map_intCast]; simp [c]
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund _).mp (h_int _ hmem)
    have heq : (p : ℚ) • ((m : QuadraticAlgebra ℚ (D : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D) = omegaD D - (c : ℚ) := by
      rw [← hmn, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
      have hsub : ((ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : 𝓞 _) :
          QuadraticAlgebra ℚ (D : ℚ) 0) = omegaD D - (c : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
      rw [hsub]; ext <;> simp
    have him := congrArg QuadraticAlgebra.im heq
    simp [omegaD] at him
    have hpn : (p : ℤ) * n = 1 := by exact_mod_cast (by push_cast; linarith : ((p * n : ℤ) : ℚ) = 1)
    exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp ⟨n, hpn.symm⟩)
  have hW_ideal_dim : Module.finrank (ZMod p) W_ideal =
      2 * Module.finrank (ZMod p) (W_ideal.map (matAct e11)) :=
    mat2_submodule_finrank matAct W_ideal hW_ideal_inv
  have hW_ideal_pos : 0 < Module.finrank (ZMod p) W_ideal := by
    by_contra h0; exact hW_ideal_ne (Submodule.finrank_eq_zero.mp (by omega))
  have hW_ideal_eq : W_ideal = W := by
    apply Submodule.eq_of_le_of_finrank_eq hW_ideal_le
    have hle : Module.finrank (ZMod p) W_ideal ≤ Module.finrank (ZMod p) W := Submodule.finrank_mono hW_ideal_le
    omega
  have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_intCast]; simp
  refine ⟨𝔭, h𝔭_ne_bot, h𝔭_ne_top, hp_mem, fun z hzL ↦ ?_⟩
  have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W_ideal := by
    rw [hW_ideal_eq]; exact (hW_def _).mpr ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
  obtain ⟨x, hxL, hzx⟩ := hπz
  obtain ⟨y, hy⟩ := (hπ_ker (⟨z, hL₂_le hzL⟩ - x)).mp (by rw [map_sub, hzx, sub_self])
  have hz_eq : z = x.1 + y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
    have hy1 : z - x.1 = (p : ℤ) • y.1 := congrArg (fun t : L37 i₁ ↦ t.1) hy
    have hpy : (p : ℤ) • y.1 = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
      have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
          ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
      rw [hcoe, map_intCast]; ext <;> simp <;> ring
    rw [← hpy, ← hy1]; abel
  rw [hz_eq]
  exact L_ideal.add_mem hxL (AddSubgroup.subset_closure ⟨y.1, y.2, _, hp_mem, rfl⟩)

private lemma exists_prime_ideal_dvd_37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Fin 3) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (hφ₁ : φ₁ (omegaD D) ∈ O37 i₁)
    {L₂ : AddSubgroup B37} (hL₂_le : L₂ ≤ L37 i₁)
    (hL₂_mul : ∀ r ∈ R1, ∀ z ∈ L₂, r * z ∈ L₂)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    (hL₂_ne : L₂ ≠ ⊥)
    {p : ℕ} [Fact p.Prime] (hp37 : p ≠ 37) (hp_dvd : p ∣ L₂.relIndex (L37 i₁)) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd37 φ₁ (L37 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let π : L37 i₁ →+ (Fin 4 → ZMod p) :=
    { toFun := fun x k ↦ (((coordL37Equiv i₁).symm x k : ℤ) : ZMod p)
      map_zero' := by ext k; simp
      map_add' := fun x y ↦ by ext k; simp }
  have hπ_surj : Function.Surjective π := fun v ↦
    ⟨coordL37Equiv i₁ (fun k ↦ ((v k).val : ℤ)), by ext k; simp [π]⟩
  have hπ_ker : ∀ x : L37 i₁, π x = 0 ↔ ∃ y : L37 i₁, x = (p : ℤ) • y := by
    intro x; constructor
    · intro hx
      have hdvd : ∀ k : Fin 4, (p : ℤ) ∣ (coordL37Equiv i₁).symm x k := fun k ↦ by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact congrFun hx k
      refine ⟨coordL37Equiv i₁ (fun k ↦ (coordL37Equiv i₁).symm x k / p), ?_⟩
      apply (coordL37Equiv i₁).symm.injective
      rw [map_zsmul, (coordL37Equiv i₁).symm_apply_apply]
      ext k; exact (Int.mul_ediv_cancel' (hdvd k)).symm
    · rintro ⟨y, rfl⟩; ext k; simp [π]
  let W : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : L37 i₁, x.1 ∈ L₂ ∧ π x = v }
      zero_mem' := ⟨0, L₂.zero_mem, map_zero π⟩
      add_mem' := by rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩; exact ⟨x₁ + x₂, L₂.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; refine ⟨(c.val : ℤ) • x, L₂.zsmul_mem hx _, by ext k; simp [π]⟩ }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hsurj_q : Function.Surjective (fun q : L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁) ↦ (p : ℤ) • q) := by
      intro q; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨z, hzL, hzx⟩ := (htop ▸ Submodule.mem_top : π x ∈ W)
      obtain ⟨y, hy⟩ := (hπ_ker (x - z)).mp (by rw [map_sub, hzx, sub_self])
      refine ⟨QuotientAddGroup.mk y, ?_⟩; dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((p : ℤ) • y) + x : L37 i₁).1 ∈ L₂
      have heq : -((p : ℤ) • y) + x = z := by rw [← hy]; abel
      rw [heq]; exact hzL
    have hidx_pos : 0 < L₂.relIndex (L37 i₁) := relIndex_pos_of_ne_bot_37 i₁ hL₂_le hL₂_mul hL₂_ne
    have hfin : Finite (L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁)) := Nat.finite_of_card_ne_zero hidx_pos.ne'
    let _ := Fintype.ofFinite (L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁))
    let g : (L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁)) →+ (L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁)) :=
      { toFun := fun q ↦ (p : ℤ) • q, map_zero' := by simp, map_add' := fun a b ↦ smul_add (p : ℤ) a b }
    have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj_q, hsurj_q⟩
    have hcard : Fintype.card (L37 i₁ ⧸ L₂.addSubgroupOf (L37 i₁)) = L₂.relIndex (L37 i₁) := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [← hcard] at hp_dvd
    obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq_ord; exact hp_prime.ne_one hq_ord.symm
    have hgq : g q = 0 := by change (p : ℤ) • q = 0; rw [natCast_zsmul, ← hq_ord, addOrderOf_nsmul_eq_zero]
    exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))
  obtain ⟨ρ, hρ_surj, hρ_ker⟩ := exists_mat2_rep_R1_mod_p hp37
  let matActFun : Matrix (Fin 2) (Fin 2) (ZMod p) → (Fin 4 → ZMod p) → (Fin 4 → ZMod p) :=
    fun M v ↦
      let r := Classical.choose (hρ_surj M)
      let x := Classical.choose (hπ_surj v)
      π ⟨r.1 * x.1, L37_mul_left_R1 i₁ r.2 x.2⟩
  have hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : R1) (hr : ρ r = M) (x : L37 i₁),
      matActFun M (π x) = π ⟨r.1 * x.1, L37_mul_left_R1 i₁ r.2 x.2⟩ := by
    intro M r hr x; dsimp only [matActFun]
    set r₀ := Classical.choose (hρ_surj M); set x₀ := Classical.choose (hπ_surj (π x))
    have hr₀ : ρ r₀ = M := Classical.choose_spec (hρ_surj M)
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    obtain ⟨r', hr'⟩ := (hρ_ker (r₀ - r)).mp (by rw [map_sub, hr₀, hr, sub_self])
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp (by rw [map_sub, hx₀, sub_self])
    apply sub_eq_zero.mp; rw [← map_sub]
    have hdiff : (⟨r₀.1 * x₀.1, L37_mul_left_R1 i₁ r₀.2 x₀.2⟩ : L37 i₁) -
        ⟨r.1 * x.1, L37_mul_left_R1 i₁ r.2 x.2⟩ =
        (p : ℤ) • (⟨r'.1 * x₀.1 + r.1 * x'.1,
          (L37 i₁).add_mem (L37_mul_left_R1 i₁ r'.2 x₀.2) (L37_mul_left_R1 i₁ r.2 x'.2)⟩ : L37 i₁) := by
      ext1
      have hr'1 : r₀.1 - r.1 = (p : ℤ) • r'.1 := congrArg Subtype.val hr'
      have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change r₀.1 * x₀.1 - r.1 * x.1 = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1)
      calc r₀.1 * x₀.1 - r.1 * x.1
          = (r₀.1 - r.1) * x₀.1 + r.1 * (x₀.1 - x.1) := by rw [sub_mul, mul_sub]; abel
        _ = ((p : ℤ) • r'.1) * x₀.1 + r.1 * ((p : ℤ) • x'.1) := by rw [hr'1, hx'1]
        _ = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1) := by rw [smul_mul_assoc, mul_smul_comm, smul_add]
    rw [hdiff]; exact (hπ_ker _).mpr ⟨_, rfl⟩
  let matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p) :=
    { toFun := fun M ↦
        { toFun := matActFun M
          map_add' := fun u v ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u; obtain ⟨y, rfl⟩ := hπ_surj v; obtain ⟨r, hr⟩ := hρ_surj M
            rw [← map_add, hmatAct_eq M r hr x, hmatAct_eq M r hr y, hmatAct_eq M r hr (x + y), ← map_add]
            congr 1; ext1; exact mul_add r.1 x.1 y.1
          map_smul' := fun c u ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u; obtain ⟨r, hr⟩ := hρ_surj M
            have hcx : c • π x = π ((c.val : ℤ) • x) := by ext k; simp [π]
            rw [RingHom.id_apply, hcx, hmatAct_eq M r hr ((c.val : ℤ) • x), hmatAct_eq M r hr x]
            have heq : (⟨r.1 * ((c.val : ℤ) • x).1, L37_mul_left_R1 i₁ r.2 ((c.val : ℤ) • x).2⟩ : L37 i₁) =
                (c.val : ℤ) • ⟨r.1 * x.1, L37_mul_left_R1 i₁ r.2 x.2⟩ := by
              ext1; change r.1 * ((c.val : ℤ) • x.1) = (c.val : ℤ) • (r.1 * x.1); rw [mul_smul_comm]
            rw [heq]; ext k; simp [π] }
      map_one' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h1 : ρ 1 = 1 := map_one ρ
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hmatAct_eq 1 1 h1 x]
        have hx1 : (⟨(1 : R1).1 * x.1, L37_mul_left_R1 i₁ (1 : R1).2 x.2⟩ : L37 i₁) = x :=
          Subtype.ext (one_mul x.1)
        rw [hx1]; exact (one_apply_eq_self _).symm
      map_mul' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁; obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ * r₂) = M₁ * M₂ := by rw [map_mul, hr₁, hr₂]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
        rw [hmatAct_eq (M₁ * M₂) (r₁ * r₂) hr12 x, hmatAct_eq M₂ r₂ hr₂ x, hmatAct_eq M₁ r₁ hr₁ _]
        congr 1; ext1; exact mul_assoc r₁.1 r₂.1 x.1
      map_zero' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h0 : ρ 0 = 0 := map_zero ρ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        rw [hmatAct_eq 0 0 h0 x]
        have : (⟨(0 : R1).1 * x.1, L37_mul_left_R1 i₁ (0 : R1).2 x.2⟩ : L37 i₁) = 0 :=
          Subtype.ext (zero_mul x.1)
        rw [this, map_zero]
      map_add' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁; obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ + r₂) = M₁ + M₂ := by rw [map_add, hr₁, hr₂]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hmatAct_eq (M₁ + M₂) (r₁ + r₂) hr12 x, hmatAct_eq M₁ r₁ hr₁ x, hmatAct_eq M₂ r₂ hr₂ x, ← map_add]
        congr 1; ext1; exact add_mul r₁.1 r₂.1 x.1 }
  have hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W := by
    rintro M _ ⟨x, hxL, rfl⟩; obtain ⟨r, hr⟩ := hρ_surj M
    change matActFun M (π x) ∈ W; rw [hmatAct_eq M r hr x]
    exact ⟨_, hL₂_mul r.1 r.2 x.1 hxL, rfl⟩
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)) = 4 := by simp
  have hW_dim_lt : Module.finrank (ZMod p) W < 4 :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)) htop_dim
  have hW_dim : Module.finrank (ZMod p) W = 2 * Module.finrank (ZMod p) (W.map (matAct e11)) :=
    mat2_submodule_finrank matAct W hW_inv
  have h01 : Module.finrank (ZMod p) (W.map (matAct e11)) = 0 ∨
      Module.finrank (ZMod p) (W.map (matAct e11)) = 1 := by omega
  rcases h01 with h0 | h1
  · have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hW_dim, h0])
    have hp_ideal_ne : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨α, hα⟩ := htop
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
      have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • α.1 := by
        have h := congrArg Subtype.val hα
        change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
        rw [h]; ext <;> simp
      rw [hmn] at h1
      have hre := congrArg QuadraticAlgebra.re h1
      have him := congrArg QuadraticAlgebra.im h1
      simp only [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, smul_eq_mul, zero_mul,
        add_zero, zero_add, mul_zero] at hre him
      have hn0 : n = 0 := by
        have hz : p * n = 0 := by exact_mod_cast (by push_cast; linarith : ((p * n : ℤ) : ℚ) = 0)
        exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hp_prime.ne_zero)
      rw [hn0] at hre
      have hm1 : (p : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((p * m : ℤ) : ℚ) = 1)
      exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp ⟨m, hm1.symm⟩)
    obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal _ hp_ideal_ne
    refine ⟨𝔭, ?_, h𝔭_max.ne_top, h𝔭_le (Ideal.subset_span rfl), ?_⟩
    · intro hbot
      have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := h𝔭_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at hp_mem
      have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
      have hre := congrArg QuadraticAlgebra.re hp0
      simp at hre; exact hp_prime.ne_zero hre
    · intro z hzL
      have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W := ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
      rw [hW_bot, Submodule.mem_bot] at hπz
      obtain ⟨y, hy⟩ := (hπ_ker ⟨z, hL₂_le hzL⟩).mp hπz
      have hz_eq : z = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
        have hy1 : z = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
            ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
        rw [hy1, hcoe, map_intCast]; ext <;> simp <;> ring
      rw [hz_eq]
      exact AddSubgroup.subset_closure ⟨y.1, y.2, _, h𝔭_le (Ideal.subset_span rfl), rfl⟩
  · have hW2 : Module.finrank (ZMod p) W = 2 := by rw [hW_dim, h1]
    exact exists_prime_ideal_dvd_37_case2 hD_neg hD_fund i₁ φ₁ hφ₁ hL₂_le hL₂_K π hπ_surj hπ_ker
      (fun c x ↦ by ext k; simp [π]) W (fun v ↦ Iff.rfl) ρ hρ_surj matAct hmatAct_eq hW_inv hW2

/-! ### Norm-37 ideal `j₃₇` and Atkin–Lehner involution `w₃₇` -/

def w37 : Fin 3 → Fin 3 := ![0, 2, 1]

lemma w37_invol (i : Fin 3) : w37 (w37 i) = i := by fin_cases i <;> rfl

lemma invB37_j37_eq : invB37 j37 = (-1 / 37 : ℚ) • j37 := by
  ext <;> simp [invB37, QuadFieldConj.invQuat, j37, nrd_B37]; norm_num

lemma j37Conj_eq_conjB37 (x : B37) : j37Conj x = conjB37 j37_ne_zero x := by
  change j37Conj x = j37 * x * invB37 j37
  rw [invB37_j37_eq]; ext <;> simp [j37Conj, j37] <;> ring

lemma j37Conj_mem_L37_iff (i : Fin 3) (x : B37) :
    j37Conj x ∈ L37 i ↔ x ∈ L37 (w37 i) := by
  fin_cases i
  · exact ⟨fun h ↦ by have h1 := j37Conj_mem_R1 h; rwa [j37Conj_invol] at h1, fun h ↦ j37Conj_mem_R1 h⟩
  · exact j37Conj_mem_I12_37_iff
  · exact j37Conj_mem_I13_37_iff

lemma j37Conj_mem_O37_iff (i : Fin 3) (x : B37) :
    j37Conj x ∈ O37 i ↔ x ∈ O37 (w37 i) := by
  fin_cases i
  · exact ⟨fun h ↦ by have h1 := j37Conj_mem_R1 h; rwa [j37Conj_invol] at h1, fun h ↦ j37Conj_mem_R1 h⟩
  · constructor
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      have h1 := congrArg j37Conj hu; rw [j37Conj_invol] at h1
      rw [← h1]; simp [ofCoord_R3, ofCoord_R2]
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      rw [← hu]; simp [ofCoord_R3, ofCoord_R2, j37Conj_invol]
  · constructor
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      have h1 := congrArg j37Conj hu; rw [j37Conj_invol] at h1
      rw [← h1]; simp [ofCoord_R3, ofCoord_R2, j37Conj_invol]
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      rw [← hu]; simp [ofCoord_R3, ofCoord_R2]

lemma j37_mul_L37_mem (i : Fin 3) {x : B37} (hx : x ∈ L37 i) : j37 * x ∈ L37 i :=
  L37_mul_left_R1 i j37_mem_R1 hx

lemma L37_mul_j37_mem (i : Fin 3) {x : B37} (hx : x ∈ L37 i) : x * j37 ∈ L37 (w37 i) := by
  have heq : x * j37 = j37 * j37Conj x := by
    rw [j37Conj_eq_conjB37]; change x * j37 = j37 * (j37 * x * invB37 j37)
    rw [← mul_assoc, ← mul_assoc, j37_sq, invB37_j37_eq]
    ext <;> simp [j37] <;> ring
  rw [heq]
  exact j37_mul_L37_mem (w37 i) ((j37Conj_mem_L37_iff (w37 i) x).mpr (by rwa [w37_invol]))

lemma invB37_j37_mul_mem_L37_iff (i : Fin 3) (z : B37) :
    invB37 j37 * z ∈ L37 i ↔ z * invB37 j37 ∈ L37 (w37 i) := by
  have heq : j37Conj (z * invB37 j37) = invB37 j37 * z := by
    rw [j37Conj_eq_conjB37]; change j37 * (z * invB37 j37) * invB37 j37 = invB37 j37 * z
    rw [invB37_j37_eq]; ext <;> simp [j37] <;> ring
  rw [← heq, j37Conj_mem_L37_iff]

private lemma invB37_j37_mul_R1_iff (v : Fin 4 → ℤ) :
    invB37 j37 * ofCoord basisR1 v ∈ R1 ↔
      (37 : ℤ) ∣ (v 0 ^ 2 + v 0 * v 2 + v 0 * v 3 + 2 * v 1 ^ 2 - v 1 * v 2 - 2 * v 1 * v 3 +
        5 * v 2 ^ 2 + v 2 * v 3 + 10 * v 3 ^ 2) := by
  have h37_sq : ∀ a b : Fin 37, (2 * a.val ^ 2 + b.val ^ 2) % 37 = 0 →
      a.val = 0 ∧ b.val = 0 := by decide
  constructor
  · rintro ⟨w, hw⟩
    have hmul : ofCoord basisR1 v = j37 * ofCoord basisR1 w := by
      calc ofCoord basisR1 v = j37 * (invB37 j37 * ofCoord basisR1 v) := by
            rw [← mul_assoc, mul_invB37 j37_ne_zero, one_mul]
        _ = j37 * ofCoord basisR1 w := by rw [← hw]
    have hnr : nrd (ofCoord basisR1 v) = 37 * nrd (ofCoord basisR1 w) := by
      rw [hmul, nrd_mul_B37, nrd_j37]
    have hnr_v : nrd (ofCoord basisR1 v) =
        ((v 0 ^ 2 + v 0 * v 2 + v 0 * v 3 + 2 * v 1 ^ 2 - v 1 * v 2 - 2 * v 1 * v 3 +
          5 * v 2 ^ 2 + v 2 * v 3 + 10 * v 3 ^ 2 : ℤ) : ℚ) := by
      rw [ofCoord_R1]; simp [nrd_B37]; ring
    have hnr_w : nrd (ofCoord basisR1 w) =
        ((w 0 ^ 2 + w 0 * w 2 + w 0 * w 3 + 2 * w 1 ^ 2 - w 1 * w 2 - 2 * w 1 * w 3 +
          5 * w 2 ^ 2 + w 2 * w 3 + 10 * w 3 ^ 2 : ℤ) : ℚ) := by
      rw [ofCoord_R1]; simp [nrd_B37]; ring
    rw [hnr_v, hnr_w] at hnr
    refine ⟨w 0 ^ 2 + w 0 * w 2 + w 0 * w 3 + 2 * w 1 ^ 2 - w 1 * w 2 - 2 * w 1 * w 3 +
      5 * w 2 ^ 2 + w 2 * w 3 + 10 * w 3 ^ 2, ?_⟩
    exact_mod_cast hnr
  · intro hdvd
    set A : ℤ := 2 * v 0 + v 2 + v 3
    set B : ℤ := 4 * v 1 - v 2 - 2 * v 3
    have h16 : (37 : ℤ) ∣ 2 * A ^ 2 + B ^ 2 := by
      have hid : 2 * (2 * A ^ 2 + B ^ 2) =
          16 * (v 0 ^ 2 + v 0 * v 2 + v 0 * v 3 + 2 * v 1 ^ 2 - v 1 * v 2 - 2 * v 1 * v 3 +
            5 * v 2 ^ 2 + v 2 * v 3 + 10 * v 3 ^ 2) - 37 * (2 * v 2 ^ 2 + 4 * v 3 ^ 2) := by
        simp only [A, B]; ring
      have h2dvd : (37 : ℤ) ∣ 2 * (2 * A ^ 2 + B ^ 2) := by
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hdvd 16) (dvd_mul_right 37 _)
      have hcop : IsCoprime (37 : ℤ) 2 := by decide
      exact hcop.dvd_of_dvd_mul_left h2dvd
    have hz : (2 : ZMod 37) * ((A : ZMod 37)) ^ 2 + ((B : ZMod 37)) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr h16
      simpa using this
    have hz_mod : (2 * (A : ZMod 37).val ^ 2 + (B : ZMod 37).val ^ 2) % 37 = 0 := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      simpa using hz
    obtain ⟨hA0, hB0⟩ := h37_sq (A : ZMod 37) (B : ZMod 37) hz_mod
    have hdA : (37 : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A 37).mp (by
      rw [← ZMod.natCast_zmod_val (A : ZMod 37)]; exact congrArg Nat.cast hA0)
    have hdB : (37 : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B 37).mp (by
      rw [← ZMod.natCast_zmod_val (B : ZMod 37)]; exact congrArg Nat.cast hB0)
    have hd0 : (37 : ℤ) ∣ (v 0 - 2 * v 1 + v 2 + 20 * v 3) := by
      have hid : 2 * (v 0 - 2 * v 1 + v 2 + 20 * v 3) = A - B + 37 * v 3 := by simp only [A, B]; ring
      have hcop : IsCoprime (37 : ℤ) 2 := by decide
      exact hcop.dvd_of_dvd_mul_left (hid ▸ dvd_add (dvd_sub hdA hdB) (dvd_mul_right 37 _))
    have hd1 : (37 : ℤ) ∣ (-v 0 + v 1 - 10 * v 2 - v 3) := by
      have hid : 4 * (-v 0 + v 1 - 10 * v 2 - v 3) = -2 * A + B - 37 * v 2 := by simp only [A, B]; ring
      have hcop : IsCoprime (37 : ℤ) 4 := by decide
      exact hcop.dvd_of_dvd_mul_left (hid ▸ dvd_sub (dvd_add (dvd_mul_of_dvd_right hdA (-2)) hdB) (dvd_mul_right 37 _))
    obtain ⟨w0, hw0⟩ := hd0
    obtain ⟨w1, hw1⟩ := hd1
    obtain ⟨w2, hw2⟩ := hdB
    obtain ⟨w3, hw3⟩ := hdA
    refine ⟨![w0, w1, w2, -w3], ?_⟩
    rw [ofCoord_R1, ofCoord_R1, invB37_j37_eq]
    have h0q : (w0 : ℚ) = ((v 0 : ℚ) - 2 * v 1 + v 2 + 20 * v 3) / 37 := by
      have : (37 : ℚ) * (w0 : ℚ) = (v 0 : ℚ) - 2 * v 1 + v 2 + 20 * v 3 := by exact_mod_cast hw0.symm
      linarith
    have h1q : (w1 : ℚ) = (-(v 0 : ℚ) + v 1 - 10 * v 2 - v 3) / 37 := by
      have : (37 : ℚ) * (w1 : ℚ) = -(v 0 : ℚ) + v 1 - 10 * v 2 - v 3 := by exact_mod_cast hw1.symm
      linarith
    have h2q : (w2 : ℚ) = (4 * (v 1 : ℚ) - v 2 - 2 * v 3) / 37 := by
      have : (37 : ℚ) * (w2 : ℚ) = 4 * (v 1 : ℚ) - v 2 - 2 * v 3 := by exact_mod_cast hw2.symm
      linarith
    have h3q : (w3 : ℚ) = (2 * (v 0 : ℚ) + v 2 + v 3) / 37 := by
      have : (37 : ℚ) * (w3 : ℚ) = 2 * (v 0 : ℚ) + v 2 + v 3 := by exact_mod_cast hw3.symm
      linarith
    ext <;> simp [j37, h0q, h1q, h2q, h3q] <;> ring

lemma I12_mul_star_I12_div2 {x z : B37} (hx : x ∈ I12) (hz : z ∈ I12) :
    (1 / 2 : ℚ) • (x * star z) ∈ R1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hz
  refine ⟨![2 * u 0 * v 0 + u 1 * v 0 + 3 * u 1 * v 1 - u 1 * v 2 + u 1 * v 3 - u 2 * v 0 -
      2 * u 2 * v 1 + 4 * u 2 * v 2 + u 2 * v 3 - u 3 * v 0 + u 3 * v 1 + 3 * u 3 * v 2 + 7 * u 3 * v 3,
    u 0 * v 1 + u 0 * v 2 + u 0 * v 3 - u 1 * v 0 - 2 * u 1 * v 3 - u 2 * v 0 + 3 * u 2 * v 3 -
      u 3 * v 0 + 2 * u 3 * v 1 - 3 * u 3 * v 2,
    u 0 * v 1 - u 0 * v 2 - u 1 * v 0 + u 1 * v 3 + u 2 * v 0 + u 2 * v 3 - u 3 * v 1 - u 3 * v 2,
    -u 0 * v 3 - u 1 * v 2 - u 1 * v 3 + u 2 * v 1 + u 2 * v 3 + u 3 * v 0 + u 3 * v 1 - u 3 * v 2], ?_⟩
  rw [ofCoord_R1, ofCoord_I12_37, ofCoord_I12_37]
  ext <;> simp <;> ring

lemma I13_mul_star_I13_div2 {x z : B37} (hx : x ∈ I13) (hz : z ∈ I13) :
    (1 / 2 : ℚ) • (x * star z) ∈ R1 := by
  have hx' : j37Conj x ∈ I12 := (j37Conj_mem_I12_37_iff).mpr hx
  have hz' : j37Conj z ∈ I12 := (j37Conj_mem_I12_37_iff).mpr hz
  have h1 := j37Conj_mem_R1 (I12_mul_star_I12_div2 hx' hz')
  have heq : j37Conj ((1 / 2 : ℚ) • (j37Conj x * star (j37Conj z))) = (1 / 2 : ℚ) • (x * star z) := by
    ext <;> simp [j37Conj] <;> ring
  exact heq ▸ h1

private lemma mem_I12_of_37_smul {x : B37} (hx : x ∈ R1) (h37 : (37 : ℤ) • x ∈ I12) : x ∈ I12 := by
  have h2x : (2 : ℤ) • x ∈ I12 := by
    obtain ⟨u, rfl⟩ := hx
    refine ⟨![-u 0 - u 2 - u 3, u 1 + u 2 + u 3, u 1 - u 2 + u 3, -2 * u 3], ?_⟩
    rw [ofCoord_I12_37, two_zsmul, ofCoord_R1]; ext <;> simp <;> ring
  have h1 : x = (37 : ℤ) • x - (18 : ℤ) • ((2 : ℤ) • x) := by
    rw [smul_smul, ← sub_smul]; norm_num
  rw [h1]
  exact I12.sub_mem h37 (I12.zsmul_mem h2x 18)

private lemma mem_I13_of_37_smul {x : B37} (hx : x ∈ R1) (h37 : (37 : ℤ) • x ∈ I13) : x ∈ I13 := by
  have hx' : j37Conj x ∈ R1 := j37Conj_mem_R1 hx
  have h37' : (37 : ℤ) • j37Conj x ∈ I12 := by
    have h1 : j37Conj ((37 : ℤ) • x) ∈ I12 := (j37Conj_mem_I12_37_iff).mpr h37
    have heq : j37Conj ((37 : ℤ) • x) = (37 : ℤ) • j37Conj x := by
      have h37q : ∀ y : B37, (37 : ℤ) • y = (37 : ℚ) • y := fun y ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ (37 : ℤ) y]; simp
      rw [h37q x, h37q (j37Conj x)]
      ext <;> simp [j37Conj]
    exact heq ▸ h1
  exact (j37Conj_mem_I12_37_iff).mp (mem_I12_of_37_smul hx' h37')

private lemma le_j37_mul_L37_of_37_dvd_relIndex (i₁ : Fin 3)
    {L : AddSubgroup B37} (hL_le : L ≤ L37 i₁)
    (hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    (h37_dvd : 37 ∣ L.relIndex (L37 i₁)) :
    ∀ z ∈ L, invB37 j37 * z ∈ L37 i₁ := by
  intro z hzL
  by_contra hnot
  have hzR1 : z ∈ R1 := L37_le_R1 i₁ (hL_le hzL)
  obtain ⟨vz, hvz⟩ := hzR1
  set nz : ℤ := vz 0 ^ 2 + vz 0 * vz 2 + vz 0 * vz 3 + 2 * vz 1 ^ 2 - vz 1 * vz 2 - 2 * vz 1 * vz 3 +
    5 * vz 2 ^ 2 + vz 2 * vz 3 + 10 * vz 3 ^ 2
  have hnz_eq : nrd z = (nz : ℚ) := by rw [← hvz, ofCoord_R1]; simp [nrd_B37, nz]; ring
  have hnot_R1 : invB37 j37 * z ∉ R1 := by
    intro hR1
    apply hnot
    have h37_eq : (37 : ℤ) • (invB37 j37 * z) = -j37 * z := by
      rw [invB37_j37_eq, ← smul_mul_assoc]; congr 1
      ext <;> simp [j37]; norm_num
    fin_cases i₁
    · exact hR1
    · apply mem_I12_of_37_smul hR1
      rw [h37_eq]; exact R1_mul_mem_I12_37 (R1.neg_mem j37_mem_R1) (hL_le hzL)
    · apply mem_I13_of_37_smul hR1
      rw [h37_eq]; exact L37_mul_left_R1 2 (R1.neg_mem j37_mem_R1) (hL_le hzL)
  have hnot_dvd37 : ¬ (37 : ℤ) ∣ nz := fun hdvd ↦ hnot_R1 (hvz ▸ (invB37_j37_mul_R1_iff vz).mpr hdvd)
  have hsurj37 : Function.Surjective (fun q : L37 i₁ ⧸ L.addSubgroupOf (L37 i₁) ↦ (37 : ℤ) • q) := by
    intro q; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    fin_cases i₁
    · have hcop : IsCoprime nz (37 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).coprime_iff_not_dvd.mpr hnot_dvd37).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hmemL : x.1 * ((a : ℤ) • star z) * z ∈ L :=
        hL_mul _ (R1.mul_mem x.2 (R1.toAddSubgroup.zsmul_mem (star_mem_R1_37 (hvz ▸ ⟨vz, rfl⟩)) a)) z hzL
      have hmul_eq : x.1 * ((a : ℤ) • star z) * z = (a * nz : ℤ) • x.1 := by
        have hsz : star z * z = (⟨(nz : ℚ), 0, 0, 0⟩ : B37) := by
          rw [← hnz_eq]; ext <;> simp [nrd_B37] <;> ring
        rw [mul_assoc, Algebra.smul_mul_assoc, hsz]; ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩; dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((37 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((37 : ℤ) • (b • x.1)) + x.1 = (a * nz : ℤ) • x.1 := by
        have h1 : a * nz = 1 - 37 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]; exact hmemL
    · have h2_dvd : (2 : ℤ) ∣ nz := by
        obtain ⟨u, hu⟩ := hL_le hzL
        have hq2 : (nz : ℚ) = 2 * ((2 * u 0 ^ 2 + u 0 * u 1 - u 0 * u 2 - u 0 * u 3 +
            3 * u 1 ^ 2 - 3 * u 1 * u 2 + 2 * u 1 * u 3 + 4 * u 2 ^ 2 + 4 * u 2 * u 3 + 7 * u 3 ^ 2 : ℤ) : ℚ) := by
          rw [← hnz_eq, ← hu, ofCoord_I12_37]; simp [nrd_B37]; ring
        exact ⟨_, by exact_mod_cast hq2⟩
      obtain ⟨k, hk⟩ := h2_dvd
      have hnot_dvd_k : ¬ (37 : ℤ) ∣ k := fun h ↦ hnot_dvd37 (hk ▸ dvd_mul_of_dvd_right h 2)
      have hcop : IsCoprime k (37 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).coprime_iff_not_dvd.mpr hnot_dvd_k).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hr : (1 / 2 : ℚ) • (x.1 * star z) ∈ R1 := I12_mul_star_I12_div2 x.2 (hL_le hzL)
      have hmemL : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z ∈ L :=
        hL_mul _ (R1.toAddSubgroup.zsmul_mem hr a) z hzL
      have hmul_eq : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z = (a * k : ℤ) • x.1 := by
        have hsz : star z * z = (⟨2 * (k : ℚ), 0, 0, 0⟩ : B37) := by
          have hk' : (nz : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
          rw [← hk', ← hnz_eq]; ext <;> simp [nrd_B37] <;> ring
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc, hsz]; ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩; dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((37 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((37 : ℤ) • (b • x.1)) + x.1 = (a * k : ℤ) • x.1 := by
        have h1 : a * k = 1 - 37 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]; exact hmemL
    · have h2_dvd : (2 : ℤ) ∣ nz := by
        obtain ⟨u, hu⟩ := hL_le hzL
        have hq2 : (nz : ℚ) = 2 * ((2 * u 0 ^ 2 + u 0 * u 1 - u 0 * u 2 - u 0 * u 3 +
            3 * u 1 ^ 2 - 3 * u 1 * u 2 + 2 * u 1 * u 3 + 4 * u 2 ^ 2 + 4 * u 2 * u 3 + 7 * u 3 ^ 2 : ℤ) : ℚ) := by
          rw [← hnz_eq, ← hu, ofCoord_I13_37, ofCoord_I12_37]; simp [j37Conj, nrd_B37]; ring
        exact ⟨_, by exact_mod_cast hq2⟩
      obtain ⟨k, hk⟩ := h2_dvd
      have hnot_dvd_k : ¬ (37 : ℤ) ∣ k := fun h ↦ hnot_dvd37 (hk ▸ dvd_mul_of_dvd_right h 2)
      have hcop : IsCoprime k (37 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).coprime_iff_not_dvd.mpr hnot_dvd_k).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hr : (1 / 2 : ℚ) • (x.1 * star z) ∈ R1 := I13_mul_star_I13_div2 x.2 (hL_le hzL)
      have hmemL : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z ∈ L :=
        hL_mul _ (R1.toAddSubgroup.zsmul_mem hr a) z hzL
      have hmul_eq : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z = (a * k : ℤ) • x.1 := by
        have hsz : star z * z = (⟨2 * (k : ℚ), 0, 0, 0⟩ : B37) := by
          have hk' : (nz : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
          rw [← hk', ← hnz_eq]; ext <;> simp [nrd_B37] <;> ring
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc, hsz]; ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩; dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((37 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((37 : ℤ) • (b • x.1)) + x.1 = (a * k : ℤ) • x.1 := by
        have h1 : a * k = 1 - 37 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]; exact hmemL
  have hidx_pos : 0 < L.relIndex (L37 i₁) := relIndex_pos_of_ne_bot_37 i₁ hL_le hL_mul hL_ne
  have hfin : Finite (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁)) := Nat.finite_of_card_ne_zero hidx_pos.ne'
  let _ := Fintype.ofFinite (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁))
  let g : (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁)) →+ (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁)) :=
    { toFun := fun q ↦ (37 : ℤ) • q, map_zero' := by simp, map_add' := fun a b ↦ smul_add (37 : ℤ) a b }
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj37, hsurj37⟩
  have hcard : Fintype.card (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁)) = L.relIndex (L37 i₁) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard] at h37_dvd
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card 37 h37_dvd
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq_ord
  have hgq : g q = 0 := by
    change (37 : ℤ) • q = 0
    rw [show (37 : ℤ) • q = (37 : ℕ) • q from rfl, ← hq_ord, addOrderOf_nsmul_eq_zero]
  exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))

/-! ### Distinctness of ideal classes, `exists_ideal_mul_j37_pow`, and `Cl(K)`-action on `X37 D` -/

lemma nrd_I12_ne_two {x : B37} (hx : x ∈ I12) : nrd x ≠ 2 := by
  obtain ⟨u, rfl⟩ := hx
  intro h
  rw [ofCoord_I12_37, nrd_B37] at h
  have hre : (-2 * (u 0 : ℚ) - (u 1 : ℚ) / 2 + (u 2 : ℚ) / 2 + (u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himI : (3 * (u 1 : ℚ) / 4 + 5 * (u 2 : ℚ) / 4 + 3 * (u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himJ : (-(u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himK : ((u 1 : ℚ) / 4 - (u 2 : ℚ) / 4) ^ 2 ≥ 0 := sq_nonneg _
  have hu3 : u 3 = 0 := by
    have h1 : 37 * (-(u 3 : ℚ) / 2) ^ 2 ≤ 2 := by linarith
    have h2 : (u 3 : ℚ) ^ 2 < 1 := by nlinarith
    have h3 : (u 3) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  have hu12 : u 1 = u 2 := by
    have h1 : 74 * ((u 1 : ℚ) / 4 - (u 2 : ℚ) / 4) ^ 2 ≤ 2 := by linarith
    have h2 : ((u 1 - u 2 : ℤ) : ℚ) ^ 2 < 1 := by push_cast; nlinarith
    have h3 : (u 1 - u 2) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  have hu2 : u 2 = 0 := by
    have h1 : 2 * (3 * (u 1 : ℚ) / 4 + 5 * (u 2 : ℚ) / 4 + 3 * (u 3 : ℚ) / 2) ^ 2 ≤ 2 := by linarith
    rw [hu12, hu3] at h1
    have h2 : (u 2 : ℚ) ^ 2 < 1 := by push_cast at h1; nlinarith
    have h3 : (u 2) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  rw [hu2] at hu12
  rw [hu12, hu2, hu3] at h
  have h4 : (4 * (u 0) ^ 2 : ℤ) = 2 := by exact_mod_cast (by push_cast at h ⊢; linarith : ((4 * (u 0) ^ 2 : ℤ) : ℚ) = 2)
  omega

lemma nrd_I23_ne_one {x : B37} (hx : x ∈ I23) : nrd x ≠ 1 := by
  obtain ⟨u, rfl⟩ := hx
  intro h
  rw [ofCoord_I23_37, nrd_B37] at h
  have hre : (-3 * (u 0 : ℚ) / 4 - (u 1 : ℚ) / 4 - 5 * (u 2 : ℚ) / 4 + (u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himI : (3 * (u 0 : ℚ) / 8 + 5 * (u 1 : ℚ) / 8 - 3 * (u 2 : ℚ) / 8 + (u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himJ : ((u 3 : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
  have himK : ((u 0 : ℚ) / 8 - (u 1 : ℚ) / 8 - (u 2 : ℚ) / 8) ^ 2 ≥ 0 := sq_nonneg _
  have hu3 : u 3 = 0 := by
    have h1 : 37 * ((u 3 : ℚ) / 2) ^ 2 ≤ 1 := by linarith
    have h2 : (u 3 : ℚ) ^ 2 < 1 := by nlinarith
    have h3 : (u 3) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  have hu0 : u 0 = u 1 + u 2 := by
    have h1 : 74 * ((u 0 : ℚ) / 8 - (u 1 : ℚ) / 8 - (u 2 : ℚ) / 8) ^ 2 ≤ 1 := by linarith
    have h2 : ((u 0 - u 1 - u 2 : ℤ) : ℚ) ^ 2 < 1 := by push_cast; nlinarith
    have h3 : (u 0 - u 1 - u 2) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  rw [hu3, hu0] at h
  have hu1 : u 1 = 0 := by
    have h1 : 2 * (3 * ((u 1 + u 2 : ℤ) : ℚ) / 8 + 5 * (u 1 : ℚ) / 8 - 3 * (u 2 : ℚ) / 8 + ((0 : ℤ) : ℚ) / 2) ^ 2 ≤ 1 := by
      have : (-3 * ((u 1 + u 2 : ℤ) : ℚ) / 4 - (u 1 : ℚ) / 4 - 5 * (u 2 : ℚ) / 4 + ((0 : ℤ) : ℚ) / 2) ^ 2 ≥ 0 := sq_nonneg _
      have : 37 * (((0 : ℤ) : ℚ) / 2) ^ 2 ≥ 0 := by positivity
      have : 74 * (((u 1 + u 2 : ℤ) : ℚ) / 8 - (u 1 : ℚ) / 8 - (u 2 : ℚ) / 8) ^ 2 ≥ 0 := by positivity
      linarith
    have h2 : (u 1 : ℚ) ^ 2 < 1 := by push_cast at h1; nlinarith
    have h3 : (u 1) ^ 2 < 1 := by exact_mod_cast h2
    nlinarith
  rw [hu1] at h
  have h4 : (4 * (u 2) ^ 2 : ℤ) = 1 := by
    exact_mod_cast (by push_cast at h ⊢; linarith : ((4 * (u 2) ^ 2 : ℤ) : ℚ) = 1)
  omega

lemma invB37_ne_zero {x : B37} (hx : x ≠ 0) : invB37 x ≠ 0 := by
  intro h0
  have := mul_invB37 hx
  rw [h0, mul_zero] at this
  exact one_ne_zero this.symm

lemma invB37_invB37 {x : B37} (hx : x ≠ 0) : invB37 (invB37 x) = x := by
  have h1 : invB37 x * x = 1 := invB37_mul hx
  have hne : invB37 x ≠ 0 := invB37_ne_zero hx
  have h2 := congrArg (invB37 (invB37 x) * ·) h1
  rw [← mul_assoc, invB37_mul hne, one_mul, mul_one] at h2
  exact h2.symm

lemma L37_map_mulRight_eq_iff {i₁ i₂ : Fin 3} {g₁ g₂ : B37} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (heq : (L37 i₁).map (AddMonoidHom.mulRight g₁) = (L37 i₂).map (AddMonoidHom.mulRight g₂)) :
    i₁ = i₂ ∧ (g₁ = g₂ ∨ g₁ = -g₂) := by
  let u := g₁ * invB37 g₂
  have hu0 : u ≠ 0 := fun h ↦ hg₁ (by
    have := congrArg (· * g₂) h
    rw [zero_mul] at this
    simpa [u, mul_assoc, invB37_mul hg₂] using this)
  have hmap : ∀ z, z ∈ L37 i₁ → z * u ∈ L37 i₂ := fun z hz ↦ by
    have h1 : z * g₁ ∈ (L37 i₂).map (AddMonoidHom.mulRight g₂) := heq ▸ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwg⟩ := h1
    have hzw : z * u = w := by
      change z * (g₁ * invB37 g₂) = w
      rw [← mul_assoc, ← show w * g₂ = z * g₁ from hwg, mul_assoc, mul_invB37 hg₂, mul_one]
    exact hzw ▸ hw
  have hmap_inv : ∀ z, z ∈ L37 i₂ → z * invB37 u ∈ L37 i₁ := fun z hz ↦ by
    have h1 : z * g₂ ∈ (L37 i₁).map (AddMonoidHom.mulRight g₁) := heq.symm ▸ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwg⟩ := h1
    have hzw : z * invB37 u = w := by
      have hinvu : invB37 u = g₂ * invB37 g₁ := by
        have hmul : u * (g₂ * invB37 g₁) = 1 := by
          change g₁ * invB37 g₂ * (g₂ * invB37 g₁) = 1
          calc g₁ * invB37 g₂ * (g₂ * invB37 g₁) = g₁ * (invB37 g₂ * g₂) * invB37 g₁ := by simp only [mul_assoc]
            _ = 1 := by rw [invB37_mul hg₂, mul_one, mul_invB37 hg₁]
        have h2 := congrArg (invB37 u * ·) hmul
        rw [← mul_assoc, invB37_mul hu0, one_mul, mul_one] at h2
        exact h2.symm
      rw [hinvu, ← mul_assoc, ← show w * g₁ = z * g₂ from hwg, mul_assoc, mul_invB37 hg₁, mul_one]
    exact hzw ▸ hw
  have hi : i₁ = i₂ := by
    have hno01 : ∀ (a : B37), a ≠ 0 → (∀ z ∈ R1, z * a ∈ I12) → (∀ z ∈ I12, z * invB37 a ∈ R1) → False := by
      intro a ha h1 h2
      have haI12 : a ∈ I12 := by simpa using h1 1 R1.one_mem
      have hna_pos : 0 < nrd a := nrd_pos_B37 ha
      have hna_ge : ∃ k : ℤ, nrd a = 2 * (k : ℚ) := by
        obtain ⟨v, rfl⟩ := haI12
        exact ⟨2 * v 0 ^ 2 + v 0 * v 1 - v 0 * v 2 - v 0 * v 3 +
          3 * v 1 ^ 2 - 3 * v 1 * v 2 + 2 * v 1 * v 3 + 4 * v 2 ^ 2 + 4 * v 2 * v 3 + 7 * v 3 ^ 2,
          by rw [ofCoord_I12_37]; simp [nrd_B37]; ring⟩
      have hinv_I12 : ∀ z ∈ I12, nrd z / nrd a ∈ Set.range (Int.cast : ℤ → ℚ) := fun z hz ↦ by
        obtain ⟨k, hk⟩ := nrd_mem_O37_int 0 (h2 z hz)
        refine ⟨k, ?_⟩
        rw [← hk, nrd_mul_B37, show nrd (invB37 a) = (nrd a)⁻¹ from by
          have := congrArg nrd (mul_invB37 ha)
          rw [nrd_mul_B37, show nrd (1 : B37) = 1 from by simp [nrd_B37]] at this
          exact eq_inv_of_mul_eq_one_right this]
        ring
      have h4 : (4 : ℚ) / nrd a ∈ Set.range (Int.cast : ℤ → ℚ) := by
        have hb0 : basisI12_37 0 ∈ I12 := ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
        have hn4 : nrd (basisI12_37 0) = 4 := by simp [basisI12_37, nrd_B37]; norm_num
        simpa [hn4] using hinv_I12 _ hb0
      have h6 : (6 : ℚ) / nrd a ∈ Set.range (Int.cast : ℤ → ℚ) := by
        have hb1 : basisI12_37 1 ∈ I12 := ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
        have hn6 : nrd (basisI12_37 1) = 6 := by simp [basisI12_37, nrd_B37]; norm_num
        simpa [hn6] using hinv_I12 _ hb1
      obtain ⟨k, hk⟩ := hna_ge
      obtain ⟨c4, hc4⟩ := h4
      obtain ⟨c6, hc6⟩ := h6
      have hne0 : nrd a ≠ 0 := hna_pos.ne'
      have h4eq : (c4 : ℚ) * (2 * (k : ℚ)) = 4 := by
        have h1 : (c4 : ℚ) * nrd a = 4 := by rw [hc4]; field_simp [hne0]
        rwa [hk] at h1
      have h6eq : (c6 : ℚ) * (2 * (k : ℚ)) = 6 := by
        have h1 : (c6 : ℚ) * nrd a = 6 := by rw [hc6]; field_simp [hne0]
        rwa [hk] at h1
      have h4z : c4 * (2 * k) = 4 := by exact_mod_cast h4eq
      have h6z : c6 * (2 * k) = 6 := by exact_mod_cast h6eq
      have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < k)
      have hk1 : k = 1 := by
        have h2z : (c6 - c4) * (2 * k) = 2 := by linarith
        have hdvd : 2 * k ∣ 2 := ⟨c6 - c4, by linarith⟩
        have hle : (2 * k).natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hdvd)
        omega
      rw [hk1] at hk
      exact nrd_I12_ne_two haI12 (by simpa using hk)
    have hno12 : ∀ (a : B37), a ≠ 0 → (∀ z ∈ I12, z * a ∈ I13) → (∀ z ∈ I13, z * invB37 a ∈ I12) → False := by
      intro a ha h1 h2
      have haI23 : a ∈ I23 := (I12_37_mul_mem_I13_37_iff_mem_I23_37 a).mp h1
      have hinvI23 : j37Conj (invB37 a) ∈ I23 := by
        rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
        intro z hz
        have hmem := h2 (j37Conj z) ((j37Conj_mem_I13_37_iff).mpr hz)
        have heq : j37Conj (j37Conj z * invB37 a) = z * j37Conj (invB37 a) := by
          rw [j37Conj_mul, j37Conj_invol]
        exact heq ▸ (j37Conj_mem_I13_37_iff).mpr (by simpa [j37Conj_invol] using hmem)
      have hnrd_I23_int : ∀ x ∈ I23, ∃ k : ℤ, nrd x = (k : ℚ) := by
        rintro _ ⟨u, rfl⟩
        exact ⟨2 * u 0 ^ 2 - u 0 * u 1 - u 0 * u 2 + 2 * u 1 ^ 2 + 2 * u 1 * u 2 + u 1 * u 3 +
          3 * u 2 ^ 2 - 2 * u 2 * u 3 + 10 * u 3 ^ 2,
          by rw [ofCoord_I23_37]; simp [nrd_B37]; ring⟩
      obtain ⟨k1, hk1⟩ := hnrd_I23_int a haI23
      obtain ⟨k2, hk2⟩ := hnrd_I23_int (j37Conj (invB37 a)) hinvI23
      have hprod : nrd a * nrd (j37Conj (invB37 a)) = 1 := by
        have hj : nrd (j37Conj (invB37 a)) = nrd (invB37 a) := by simp [j37Conj, nrd_B37]
        rw [hj, ← nrd_mul_B37, mul_invB37 ha]; simp [nrd_B37]
      have hk12 : k1 * k2 = 1 := by
        exact_mod_cast (by push_cast; rw [← hk1, ← hk2]; exact hprod : ((k1 * k2 : ℤ) : ℚ) = 1)
      have hk1_pos : 0 < k1 := by exact_mod_cast hk1 ▸ nrd_pos_B37 ha
      have hk2_pos : 0 < k2 := by nlinarith
      have hk1_eq : k1 = 1 := by nlinarith
      exact nrd_I23_ne_one haI23 (by rw [hk1, hk1_eq, Int.cast_one])
    fin_cases i₁ <;> fin_cases i₂ <;> try rfl
    · exact absurd (hno01 u hu0 hmap hmap_inv) id
    · exact absurd (hno01 (j37Conj u) (fun h ↦ hu0 (by have := congrArg j37Conj h; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj]))
        (fun z hz ↦ by
          have := hmap (j37Conj z) (j37Conj_mem_R1 hz)
          have h1 : j37Conj (j37Conj z * u) = z * j37Conj u := by rw [j37Conj_mul, j37Conj_invol]
          exact h1 ▸ (j37Conj_mem_I12_37_iff).mpr this)
        (fun z hz ↦ by
          have := hmap_inv (j37Conj z) ((j37Conj_mem_I13_37_iff).mpr hz)
          have hinv : invB37 (j37Conj u) = j37Conj (invB37 u) := by
            ext <;> simp [invB37, QuadFieldConj.invQuat, nrd_B37]
          have h1 : j37Conj (j37Conj z * invB37 u) = z * invB37 (j37Conj u) := by
            rw [j37Conj_mul, j37Conj_invol, hinv]
          exact h1 ▸ j37Conj_mem_R1 this)) id
    · exact absurd (hno01 (invB37 u) (invB37_ne_zero hu0) hmap_inv (fun z hz ↦ by
        have := hmap z hz; rwa [invB37_invB37 hu0])) id
    · exact absurd (hno12 u hu0 hmap hmap_inv) id
    · exact absurd (hno01 (j37Conj (invB37 u)) (fun h ↦ invB37_ne_zero hu0 (by have := congrArg j37Conj h; rw [j37Conj_invol] at this; rw [this]; ext <;> simp [j37Conj]))
        (fun z hz ↦ by
          have := hmap_inv (j37Conj z) (j37Conj_mem_R1 hz)
          have h1 : j37Conj (j37Conj z * invB37 u) = z * j37Conj (invB37 u) := by rw [j37Conj_mul, j37Conj_invol]
          exact h1 ▸ (j37Conj_mem_I12_37_iff).mpr this)
        (fun z hz ↦ by
          have hinv : invB37 (j37Conj (invB37 u)) = j37Conj u := by
            have h1 : j37Conj (invB37 u) * j37Conj u = 1 := by
              rw [← j37Conj_mul, invB37_mul hu0]; ext <;> simp [j37Conj]
            have hne : j37Conj (invB37 u) ≠ 0 := fun h ↦ by rw [h, zero_mul] at h1; exact one_ne_zero h1.symm
            have h2 := congrArg (invB37 (j37Conj (invB37 u)) * ·) h1
            rw [← mul_assoc, invB37_mul hne, one_mul, mul_one] at h2
            exact h2.symm
          rw [hinv]
          have := hmap (j37Conj z) ((j37Conj_mem_I13_37_iff).mpr hz)
          have h1 : j37Conj (j37Conj z * u) = z * j37Conj u := by rw [j37Conj_mul, j37Conj_invol]
          exact h1 ▸ j37Conj_mem_R1 this)) id
    · exact absurd (hno12 (invB37 u) (invB37_ne_zero hu0) hmap_inv (fun z hz ↦ by
        have := hmap z hz; rwa [invB37_invB37 hu0])) id
  subst hi
  have hu_mem : u ∈ O37 i₁ := (mul_mem_L37_iff i₁ u).mp hmap
  have hinv_mem : invB37 u ∈ O37 i₁ := (mul_mem_L37_iff i₁ (invB37 u)).mp hmap_inv
  let u_unit : (O37 i₁)ˣ :=
    { val := ⟨u, hu_mem⟩
      inv := ⟨invB37 u, hinv_mem⟩
      val_inv := Subtype.ext (mul_invB37 hu0)
      inv_val := Subtype.ext (invB37_mul hu0) }
  refine ⟨rfl, ?_⟩
  rcases unit_O37_eq_one_or_neg_one i₁ u_unit with h1 | hneg1
  · left
    have hu1 : u = 1 := h1
    calc g₁ = u * g₂ := by simp only [u, mul_assoc, invB37_mul hg₂, mul_one]
      _ = g₂ := by rw [hu1, one_mul]
  · right
    have hu1 : u = -1 := hneg1
    calc g₁ = u * g₂ := by simp only [u, mul_assoc, invB37_mul hg₂, mul_one]
      _ = -g₂ := by rw [hu1, neg_one_mul]

lemma idealProd37_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (L : AddSubgroup B37)
    (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L) (n : ℤ) :
    idealProd37 φ L (Ideal.span {(n : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      L.map (zsmulAddGroupHom n) := by
  rw [idealProd37_span_singleton φ L hLK (n : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))]
  congr 1; ext1 z
  change z * φ ((n : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = n • z
  rw [map_intCast]; ext <;> simp <;> ring

lemma idealProd37_map_mulLeft {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (L : AddSubgroup B37) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (g : B37) :
    (idealProd37 φ L 𝔞).map (AddMonoidHom.mulLeft g) =
      idealProd37 φ (L.map (AddMonoidHom.mulLeft g)) 𝔞 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, α, hα, rfl⟩
      exact AddSubgroup.subset_closure ⟨g * x, ⟨x, hx, rfl⟩, α, hα, (mul_assoc g x _).symm⟩
    | zero => change g * 0 ∈ _; rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => change g * (a + b) ∈ _; rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => change g * (-a) ∈ _; rw [mul_neg]; exact AddSubgroup.neg_mem _ ha
  · rw [idealProd37, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, α, hα, rfl⟩
    exact ⟨x * φ (α : _), AddSubgroup.subset_closure ⟨x, hx, α, hα, rfl⟩, (mul_assoc g x _).symm⟩

private lemma isIntegral_of_right_mul_R1_leftIdeal {L : AddSubgroup B37}
    (hL_le : L ≤ R1.toAddSubgroup) (hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    {y : B37} (hy : ∀ z ∈ L, z * y ∈ L) : IsIntegral ℤ y := by
  obtain ⟨i, x, hx0, hL_eq⟩ := leftIdeal_R1_three_classes L hL_le hL_mul hL_ne
  have hconj : x * y * invB37 x ∈ O37 i := by
    rw [← mul_mem_L37_iff i]
    intro a ha
    have hax : a * x ∈ L := by rw [hL_eq]; exact ⟨a, ha, rfl⟩
    have haxy : (a * x) * y ∈ L := hy _ hax
    rw [hL_eq] at haxy
    obtain ⟨b, hb, hbx⟩ := haxy
    change b * x = a * x * y at hbx
    have heq : a * (x * y * invB37 x) = b := by
      calc a * (x * y * invB37 x) = (a * x * y) * invB37 x := by simp only [mul_assoc]
        _ = (b * x) * invB37 x := by rw [← hbx]
        _ = b := by rw [mul_assoc, mul_invB37 hx0, mul_one]
    exact heq ▸ hb
  obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O37 i hconj
  refine ⟨P, hP_mon, ?_⟩
  apply (conjB37 hx0).injective
  rw [map_zero]
  have hhom := Polynomial.hom_eval₂ P (algebraMap ℤ B37) (conjB37 hx0).toRingHom y
  have heq : (conjB37 hx0).toRingHom.comp (algebraMap ℤ B37) = algebraMap ℤ B37 := RingHom.ext_int _ _
  rw [heq] at hhom
  change (conjB37 hx0).toRingHom (Polynomial.eval₂ (algebraMap ℤ B37) y P) = 0
  rw [hhom]
  exact hP_ev

private lemma exists_ideal_mul_j37_pow {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Fin 3) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37)
    (hφ₁ : φ₁ (omegaD D) ∈ O37 i₁)
    {L : AddSubgroup B37} (hL_le : L ≤ L37 i₁)
    (hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L)
    (hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L)
    (hL_ne : L ≠ ⊥) :
    ∃ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k : ℕ),
      𝔞 ≠ ⊥ ∧ L = (idealProd37 φ₁ (L37 i₁) 𝔞).map (AddMonoidHom.mulLeft (j37 ^ k)) := by
  have hmain : ∀ n : ℕ, ∀ L : AddSubgroup B37,
      L ≤ L37 i₁ → (∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L) →
      (∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L) →
      L ≠ ⊥ → L.relIndex (L37 i₁) = n →
      ∃ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k : ℕ),
        𝔞 ≠ ⊥ ∧ L = (idealProd37 φ₁ (L37 i₁) 𝔞).map (AddMonoidHom.mulLeft (j37 ^ k)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hL_le hL_mul hL_K hL_ne hL_idx
      have hn_pos : 0 < n := hL_idx ▸ relIndex_pos_of_ne_bot_37 i₁ hL_le hL_mul hL_ne
      by_cases hn1 : n = 1
      · refine ⟨⊤, 0, top_ne_bot, ?_⟩
        rw [pow_zero, idealProd37_top φ₁ (fun α z hz ↦ (mul_mem_L37_iff i₁ _).mpr (algHom_mem_O37 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz)]
        have hmap1 : (L37 i₁).map (AddMonoidHom.mulLeft (1 : B37)) = L37 i₁ := by ext z; simp
        rw [hmap1]
        apply le_antisymm hL_le
        intro z hz
        have : Subsingleton (L37 i₁ ⧸ L.addSubgroupOf (L37 i₁)) :=
          (Nat.card_eq_one_iff_unique.mp (by rw [← hn1, ← hL_idx]; rfl)).1
        have hq0 : QuotientAddGroup.mk' (L.addSubgroupOf (L37 i₁)) ⟨z, hz⟩ = 0 := Subsingleton.elim _ _
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
        exact hq0
      · have hn_gt1 : 1 < n := by omega
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        by_cases hp37 : p = 37
        · subst hp37
          have hdiv_j := le_j37_mul_L37_of_37_dvd_relIndex i₁ hL_le hL_mul hL_ne (hL_idx.symm ▸ hp_dvd)
          let L' : AddSubgroup B37 := L.map (AddMonoidHom.mulLeft (invB37 j37))
          have hL'_le : L' ≤ L37 i₁ := by rintro _ ⟨z, hzL, rfl⟩; exact hdiv_j z hzL
          have hL'_mul : ∀ r ∈ R1, ∀ z ∈ L', r * z ∈ L' := by
            rintro r hr _ ⟨z, hzL, rfl⟩
            refine ⟨j37Conj r * z, hL_mul _ (j37Conj_mem_R1 hr) z hzL, ?_⟩
            change invB37 j37 * (j37Conj r * z) = r * (invB37 j37 * z)
            rw [j37Conj_eq_conjB37]; change invB37 j37 * (j37 * r * invB37 j37 * z) = r * (invB37 j37 * z)
            calc invB37 j37 * (j37 * r * invB37 j37 * z)
                = (invB37 j37 * j37) * r * (invB37 j37 * z) := by simp only [mul_assoc]
              _ = r * (invB37 j37 * z) := by rw [invB37_mul j37_ne_zero, one_mul]
          have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
            rintro α _ ⟨z, hzL, rfl⟩
            exact ⟨z * φ₁ (α : _), hL_K α z hzL, (mul_assoc (invB37 j37) z _).symm⟩
          have hL'_ne : L' ≠ ⊥ := by
            intro hbot; apply hL_ne; apply le_antisymm _ bot_le
            intro z hzL
            have h0 : invB37 j37 * z ∈ L' := ⟨z, hzL, rfl⟩
            rw [hbot, AddSubgroup.mem_bot] at h0
            have := congrArg (j37 * ·) h0
            rw [← mul_assoc, mul_invB37 j37_ne_zero, one_mul, mul_zero] at this
            exact this
          have hL_eq_jL' : L = L'.map (AddMonoidHom.mulLeft j37) := by
            ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, L']
            constructor
            · intro hzL; exact ⟨invB37 j37 * z, ⟨z, hzL, rfl⟩, by rw [← mul_assoc, mul_invB37 j37_ne_zero, one_mul]⟩
            · rintro ⟨_, ⟨w, hwL, rfl⟩, rfl⟩; rwa [← mul_assoc, mul_invB37 j37_ne_zero, one_mul]
          have hL_lt_L' : L'.relIndex (L37 i₁) < n := by
            have hjL'_le : L ≤ L' := by
              rw [hL_eq_jL']; rintro _ ⟨z, hzL', rfl⟩; exact hL'_mul j37 j37_mem_R1 z hzL'
            have hmul := AddSubgroup.relIndex_mul_relIndex L L' (L37 i₁) hjL'_le hL'_le
            rw [hL_idx] at hmul
            have hL'_pos : 0 < L'.relIndex (L37 i₁) := relIndex_pos_of_ne_bot_37 i₁ hL'_le hL'_mul hL'_ne
            have hgt1 : 1 < L.relIndex L' := by
              by_contra hle
              have h1 : L.relIndex L' = 1 := by
                have hpos : 0 < L.relIndex L' := by
                  by_contra h0; have h0' : L.relIndex L' = 0 := by omega
                  rw [h0', zero_mul] at hmul; omega
                omega
              have hEq : L = L' := by
                apply le_antisymm hjL'_le; intro z hzL'
                have : Subsingleton (L' ⧸ L.addSubgroupOf L') := (Nat.card_eq_one_iff_unique.mp h1).1
                have hq0 : QuotientAddGroup.mk' (L.addSubgroupOf L') ⟨z, hzL'⟩ = 0 := Subsingleton.elim _ _
                rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
                exact hq0
              -- If `L = L' = j37 * L'`, then `invB37 j37 ^ m * z ∈ R1` for all `m`, impossible!
              obtain ⟨z, hzL', hz0⟩ : ∃ z ∈ L', z ≠ 0 := by
                by_contra h; push Not at h; exact hL'_ne (le_antisymm (fun x hx ↦ h x hx) bot_le)
              have hpow : ∀ m : ℕ, (invB37 j37) ^ m * z ∈ L' := by
                intro m; induction m with
                | zero => simpa using hzL'
                | succ m ihm =>
                  have hmL : (invB37 j37) ^ m * z ∈ L := hEq.symm ▸ ihm
                  have hmem : invB37 j37 * ((invB37 j37) ^ m * z) ∈ L' := ⟨_, hmL, rfl⟩
                  rwa [← mul_assoc, ← pow_succ'] at hmem
              obtain ⟨q, hq⟩ := nrd_mem_O37_int 0 (L37_le_R1 i₁ (hL'_le hzL'))
              have hq_pos : 0 < q := by exact_mod_cast hq ▸ nrd_pos_B37 hz0
              have hinv_pow : ∀ n : ℕ, nrd ((invB37 j37) ^ n) = (37 : ℚ)⁻¹ ^ n := by
                intro n
                induction n with
                | zero => simp [nrd_B37]
                | succ n ihn =>
                  rw [pow_succ, nrd_mul_B37, ihn, pow_succ]
                  have : nrd (invB37 j37) = (37 : ℚ)⁻¹ := by
                    rw [invB37_j37_eq]; simp [nrd_B37, j37]; norm_num
                  rw [this]
              have hdvd_pow : ∀ m : ℕ, (37 : ℤ) ^ m ∣ q := fun m ↦ by
                obtain ⟨r, hr⟩ := nrd_mem_O37_int 0 (L37_le_R1 i₁ (hL'_le (hpow m)))
                have hnr : nrd ((invB37 j37) ^ m * z) = (37 : ℚ)⁻¹ ^ m * (q : ℚ) := by
                  rw [nrd_mul_B37, hq, hinv_pow m]
                rw [hr] at hnr
                refine ⟨r, ?_⟩
                have h37ne : ((37 : ℚ) ^ m) ≠ 0 := by positivity
                have hqeq : ((q : ℤ) : ℚ) = ((37 ^ m * r : ℤ) : ℚ) := by
                  push_cast
                  have h1 : (r : ℚ) * (37 : ℚ) ^ m = (q : ℚ) := by
                    rw [inv_pow] at hnr; field_simp [h37ne] at hnr; linarith
                  linarith
                exact_mod_cast hqeq
              have hle : (37 : ℤ) ^ q.natAbs ≤ q :=
                Int.le_of_dvd hq_pos (hdvd_pow q.natAbs)
              have hlt : q < (37 : ℤ) ^ q.natAbs := by
                have hnat : q.natAbs < 37 ^ q.natAbs :=
                  lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) _)
                have : (q.natAbs : ℤ) < (37 : ℤ) ^ q.natAbs := by exact_mod_cast hnat
                omega
              omega
            nlinarith
          obtain ⟨𝔞, k, h𝔞_ne, hL'_eq⟩ := ih (L'.relIndex (L37 i₁)) hL_lt_L' L' hL'_le hL'_mul hL'_K hL'_ne rfl
          refine ⟨𝔞, k + 1, h𝔞_ne, ?_⟩
          rw [hL_eq_jL', hL'_eq, AddSubgroup.map_map]
          congr 1; ext1 z
          change j37 * (j37 ^ k * z) = j37 ^ (k + 1) * z
          rw [← mul_assoc, ← pow_succ']
        · -- `p ≠ 37`: extract prime ideal `𝔭` with `L ≤ L37 i₁ · φ₁(𝔭)` and pull back by `𝔭⁻¹`
          have : Fact p.Prime := ⟨hp_prime⟩
          obtain ⟨𝔭, h𝔭_ne_bot, h𝔭_ne_top, hp_mem, hL_le_𝔭⟩ :=
            exists_prime_ideal_dvd_37 hD_neg hD_fund i₁ φ₁ hφ₁ hL_le hL_mul hL_K hL_ne hp37
              (hL_idx.symm ▸ hp_dvd)
          have hp_span_le : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
          obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hp_span_le
          have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
            intro hbot; rw [hbot, Ideal.mul_bot] at h𝔮_eq
            have h1 : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ (⊥ : Ideal _) :=
              h𝔮_eq ▸ Ideal.subset_span rfl
            rw [Ideal.mem_bot] at h1
            have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val h1
            have hre := congrArg QuadraticAlgebra.re hp0
            simp at hre; exact hp_prime.ne_zero hre
          -- `L' := (1/p) • idealProd37 φ₁ L 𝔮 ≤ L37 i₁`
          have hL𝔮_le_p : idealProd37 φ₁ L 𝔮 ≤ (L37 i₁).map (zsmulAddGroupHom (p : ℤ)) := by
            calc idealProd37 φ₁ L 𝔮 ≤ idealProd37 φ₁ (idealProd37 φ₁ (L37 i₁) 𝔭) 𝔮 := by
                  rw [idealProd37, AddSubgroup.closure_le]
                  rintro _ ⟨x, hxL, α, hα, rfl⟩
                  exact AddSubgroup.subset_closure ⟨x, hL_le_𝔭 hxL, α, hα, rfl⟩
              _ = idealProd37 φ₁ (L37 i₁) (𝔭 * 𝔮) := idealProd37_mul_ideal φ₁ (L37 i₁) 𝔭 𝔮
              _ = idealProd37 φ₁ (L37 i₁) (Ideal.span {((p : ℤ) : 𝓞 _)}) := by rw [← h𝔮_eq]
              _ = (L37 i₁).map (zsmulAddGroupHom (p : ℤ)) :=
                  idealProd37_span_int φ₁ (L37 i₁)
                    (fun α z hz ↦ (mul_mem_L37_iff i₁ _).mpr (algHom_mem_O37 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz) p
          let scaleInv : B37 →+ B37 :=
            { toFun := fun z ↦ (p : ℚ)⁻¹ • z, map_zero' := smul_zero _, map_add' := smul_add _ }
          let L' : AddSubgroup B37 := (idealProd37 φ₁ L 𝔮).map scaleInv
          have hp0q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          have hL'_le : L' ≤ L37 i₁ := by
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨x, hx, hxw⟩ := hL𝔮_le_p hw
            change (p : ℚ)⁻¹ • w ∈ L37 i₁
            have hw' : w = (p : ℚ) • x := by
              have : (p : ℤ) • x = w := hxw
              rw [← this]; ext <;> simp
            rw [hw', smul_smul, inv_mul_cancel₀ hp0q, one_smul]; exact hx
          have hL'_mul : ∀ r ∈ R1, ∀ z ∈ L', r * z ∈ L' := by
            rintro r hr _ ⟨w, hw, rfl⟩
            exact ⟨r * w, idealProd37_mul_left φ₁ hL_mul 𝔮 r hr w hw, (mul_smul_comm _ r w).symm⟩
          have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
            rintro α _ ⟨w, hw, rfl⟩
            exact ⟨w * φ₁ (α : _), idealProd37_mul_K φ₁ L 𝔮 α w hw, (smul_mul_assoc _ w _).symm⟩
          have hL'_ne : L' ≠ ⊥ := by
            intro hbot
            obtain ⟨z, hzL, hz0⟩ : ∃ z ∈ L, z ≠ 0 := by
              by_contra h; push Not at h; exact hL_ne (le_antisymm (fun x hx ↦ h x hx) bot_le)
            obtain ⟨α, hα𝔮, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔮_ne_bot
            have hmem : (p : ℚ)⁻¹ • (z * φ₁ (α : _)) ∈ L' :=
              ⟨z * φ₁ (α : _), AddSubgroup.subset_closure ⟨z, hzL, α, hα𝔮, rfl⟩, rfl⟩
            rw [hbot, AddSubgroup.mem_bot] at hmem
            have h0 : z * φ₁ (α : _) = 0 := (smul_eq_zero.mp hmem).resolve_left (inv_ne_zero hp0q)
            rcases mul_eq_zero_B37 h0 with h | h
            · exact hz0 h
            · exact hα0 (Subtype.ext (RingHom.injective φ₁.toRingHom (h.trans (map_zero φ₁).symm)))
          have hL_eq_L'𝔭 : L = idealProd37 φ₁ L' 𝔭 := by
            have h1 : idealProd37 φ₁ L' 𝔭 = (idealProd37 φ₁ (idealProd37 φ₁ L 𝔮) 𝔭).map scaleInv := by
              refine le_antisymm ?_ ?_
              · rw [idealProd37, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨w, hw, rfl⟩, α, hα, rfl⟩
                exact ⟨w * φ₁ (α : _), AddSubgroup.subset_closure ⟨w, hw, α, hα, rfl⟩, (smul_mul_assoc _ w _).symm⟩
              · rintro _ ⟨w, hw, rfl⟩
                induction hw using AddSubgroup.closure_induction with
                | mem _ h =>
                  rcases h with ⟨u, hu, α, hα, rfl⟩
                  exact AddSubgroup.subset_closure ⟨(p : ℚ)⁻¹ • u, ⟨u, hu, rfl⟩, α, hα, (smul_mul_assoc _ u _).symm⟩
                | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
                | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
                | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
            rw [h1, idealProd37_mul_ideal, mul_comm 𝔮 𝔭, ← h𝔮_eq, idealProd37_span_int φ₁ L hL_K p]
            ext z; simp only [AddSubgroup.mem_map, zsmulAddGroupHom_apply, scaleInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            constructor
            · intro hzL
              refine ⟨(p : ℤ) • z, ⟨z, hzL, rfl⟩, ?_⟩
              rw [show (p : ℤ) • z = (p : ℚ) • z from by ext <;> simp, smul_smul, inv_mul_cancel₀ hp0q, one_smul]
            · rintro ⟨_, ⟨w, hwL, rfl⟩, rfl⟩
              rw [show (p : ℤ) • w = (p : ℚ) • w from by ext <;> simp, smul_smul, inv_mul_cancel₀ hp0q, one_smul]
              exact hwL
          have hL_le_L' : L ≤ L' := by
            rw [hL_eq_L'𝔭]; exact idealProd37_le φ₁ hL'_K 𝔭
          have hL_ne_L' : L ≠ L' := by
            intro hEq
            have hmul_𝔮 : ∀ α ∈ 𝔮, ∀ z ∈ L, z * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ L := fun α hα z hzL ↦ by
              rw [hEq]; exact ⟨z * φ₁ (α : _), AddSubgroup.subset_closure ⟨z, hzL, α, hα, rfl⟩, (mul_smul_comm _ z _).symm⟩
            have h_int : ∀ α ∈ 𝔮, IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := fun α hα ↦ by
              have hφ_int := isIntegral_of_right_mul_R1_leftIdeal (le_trans hL_le (L37_le_R1 i₁)) hL_mul hL_ne (hmul_𝔮 α hα)
              rw [← map_smul] at hφ_int
              obtain ⟨P, hP_mon, hP_ev⟩ := hφ_int
              refine ⟨P, hP_mon, ?_⟩
              apply RingHom.injective φ₁.toRingHom
              rw [map_zero, ← hP_ev]
              have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B37 := by ext1; simp
              rw [← heq]; exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
            have h𝔮_le_p : 𝔮 ≤ Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := fun α hα ↦ by
              rw [Ideal.mem_span_singleton]
              refine ⟨⟨(p : ℚ)⁻¹ • (α : _), h_int α hα⟩, ?_⟩
              ext1; change (α : QuadraticAlgebra ℚ (D : ℚ) 0) = ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((p : ℚ)⁻¹ • (α : _))
              rw [Algebra.mul_smul_comm, show ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • 1 from by ext <;> simp,
                smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hp0q, one_smul]
            have h𝔭_top : 𝔭 = ⊤ :=
              mul_right_cancel₀ h𝔮_ne_bot (by rw [Ideal.top_mul]; exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_p))
            exact h𝔭_ne_top h𝔭_top
          have hL'_lt : L'.relIndex (L37 i₁) < n := by
            have hmul := AddSubgroup.relIndex_mul_relIndex L L' (L37 i₁) hL_le_L' hL'_le
            rw [hL_idx] at hmul
            have hL'_pos : 0 < L'.relIndex (L37 i₁) := relIndex_pos_of_ne_bot_37 i₁ hL'_le hL'_mul hL'_ne
            have hgt1 : 1 < L.relIndex L' := by
              by_contra hle
              have h1 : L.relIndex L' = 1 := by
                have hpos : 0 < L.relIndex L' := by
                  by_contra h0; have h0' : L.relIndex L' = 0 := by omega
                  rw [h0', zero_mul] at hmul; omega
                omega
              apply hL_ne_L'; apply le_antisymm hL_le_L'; intro z hzL'
              have : Subsingleton (L' ⧸ L.addSubgroupOf L') := (Nat.card_eq_one_iff_unique.mp h1).1
              have hq0 : QuotientAddGroup.mk' (L.addSubgroupOf L') ⟨z, hzL'⟩ = 0 := Subsingleton.elim _ _
              rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq0
              exact hq0
            nlinarith
          obtain ⟨𝔞', k, h𝔞'_ne, hL'_eq⟩ := ih (L'.relIndex (L37 i₁)) hL'_lt L' hL'_le hL'_mul hL'_K hL'_ne rfl
          refine ⟨𝔞' * 𝔭, k, mul_ne_zero h𝔞'_ne h𝔭_ne_bot, ?_⟩
          rw [hL_eq_L'𝔭, hL'_eq, ← idealProd37_mul_ideal, ← idealProd37_map_mulLeft]
  exact hmain (L.relIndex (L37 i₁)) L hL_le hL_mul hL_K hL_ne rfl

/-! ### `X37 D`, `tau37`, `conjX37`, and the free `Cl(K)`-action -/

/-- Optimal embeddings of `𝓞_K` into the three maximal orders `R₁, R₂, R₃` of `B₃₇`.
Since `|(O37 i)ˣ| = {±1}`, conjugation by `(O37 i)ˣ` is trivial, so no unit quotient is needed. -/
abbrev X37 (D : ℤ) :=
  { p : Fin 3 × (QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) // p.2 (omegaD D) ∈ O37 p.1 }

def X37.ord {D : ℤ} (x : X37 D) : Fin 3 := x.1.1
def X37.hom {D : ℤ} (x : X37 D) : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37 := x.1.2

lemma X37.ext {D : ℤ} {x y : X37 D} (hord : x.1.1 = y.1.1) (hhom : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext hord hhom)


/-- The Atkin–Lehner involution `τ₃₇(i, φ) = (w₃₇ i, j₃₇Conj ∘ φ)` on `X37 D`. -/
def tau37 (D : ℤ) (x : X37 D) : X37 D :=
  ⟨⟨w37 x.ord, j37Conj.toAlgHom.comp x.hom⟩, by
    change j37Conj (x.hom (omegaD D)) ∈ O37 (w37 x.ord)
    rw [j37Conj_mem_O37_iff, w37_invol]
    exact x.2⟩

lemma tau37_invol (D : ℤ) (x : X37 D) : tau37 D (tau37 D x) = x := by
  apply X37.ext (w37_invol x.ord)
  apply AlgHom.ext; intro z
  change j37Conj (j37Conj (x.hom z)) = x.hom z
  rw [j37Conj_invol]

lemma tau37_ord (D : ℤ) (x : X37 D) : (tau37 D x).ord = w37 x.ord := rfl


/-- Complex conjugation `conjX37(i, φ) = (i, φ ∘ conjK)` on `X37 D` (fixes `ord`). -/
def conjX37 (D : ℤ) (x : X37 D) : X37 D :=
  ⟨⟨x.ord, x.hom.comp (conjK D)⟩, by
    change x.hom (conjK D (omegaD D)) ∈ O37 x.ord
    rw [conjK_omegaD, map_sub, map_intCast]
    exact (O37 x.ord).sub_mem (intCast_mem (O37 x.ord) D) x.2⟩

lemma conjX37_invol (D : ℤ) (x : X37 D) : conjX37 D (conjX37 D x) = x := by
  refine X37.ext rfl ?_
  apply AlgHom.ext; intro z; exact congrArg x.hom (conjK_invol D z)

lemma conjX37_ord (D : ℤ) (x : X37 D) : (conjX37 D x).ord = x.ord := rfl

lemma conjB37_neg {g : B37} (hg : g ≠ 0) (x : B37) :
    conjB37 (neg_ne_zero.mpr hg) x = conjB37 hg x := by
  change (-g) * x * invB37 (-g) = g * x * invB37 g
  have hinv : invB37 (-g) = -invB37 g := by
    ext <;> simp [invB37, QuadFieldConj.invQuat, nrd_B37]
  rw [hinv, neg_mul, neg_mul, mul_neg, neg_neg]

lemma idealProd37_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Fin 3)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (hφ : φ (omegaD D) ∈ O37 i)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ (j : Fin 3) (g : B37) (hg : g ≠ 0),
      idealProd37 φ (L37 i) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g) ∧
      ((conjB37 hg).toAlgHom.comp φ) (omegaD D) ∈ O37 j := by
  have hL_le : idealProd37 φ (L37 i) 𝔞 ≤ L37 i := idealProd37_le φ
    (fun α z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ α) z hz) 𝔞
  have hL_mul : ∀ r ∈ R1, ∀ z ∈ idealProd37 φ (L37 i) 𝔞, r * z ∈ idealProd37 φ (L37 i) 𝔞 :=
    idealProd37_mul_left φ (fun r hr z hz ↦ L37_mul_left_R1 i hr hz) 𝔞
  have hL_ne : idealProd37 φ (L37 i) 𝔞 ≠ ⊥ := by
    intro hbot
    obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    have h1 : basisL37 i 0 ∈ L37 i := (mem_L37_iff_range i _).mpr ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
    have hb0 : basisL37 i 0 ≠ 0 := by
      fin_cases i
      · intro h; have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisR1] at this
      · intro h; have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisI12_37] at this
      · intro h; have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisI13_37, basisI12_37, j37Conj] at this
    have hmem : basisL37 i 0 * φ (α : _) ∈ idealProd37 φ (L37 i) 𝔞 :=
      AddSubgroup.subset_closure ⟨basisL37 i 0, h1, α, hα, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    rcases mul_eq_zero_B37 hmem with h | h
    · exact hb0 h
    · exact hα0 (Subtype.ext (RingHom.injective φ.toRingHom (h.trans (map_zero φ).symm)))
  obtain ⟨j, g, hg, hEq⟩ := leftIdeal_R1_three_classes _ (le_trans hL_le (L37_le_R1 i)) hL_mul hL_ne
  refine ⟨j, g, hg, hEq, ?_⟩
  change g * φ (omegaD D) * invB37 g ∈ O37 j
  rw [← mul_mem_L37_iff j]
  intro a ha
  have hag : a * g ∈ idealProd37 φ (L37 i) 𝔞 := by rw [hEq]; exact ⟨a, ha, rfl⟩
  have hagw : (a * g) * φ (omegaD D) ∈ idealProd37 φ (L37 i) 𝔞 :=
    idealProd37_mul_K φ (L37 i) 𝔞 ⟨omegaD D, omegaD_isIntegral hD_fund⟩ _ hag
  rw [hEq] at hagw
  obtain ⟨b, hb, hbg⟩ := hagw
  change b * g = a * g * φ (omegaD D) at hbg
  have heq : a * (g * φ (omegaD D) * invB37 g) = b := by
    calc a * (g * φ (omegaD D) * invB37 g) = (a * g * φ (omegaD D)) * invB37 g := by simp only [mul_assoc]
      _ = (b * g) * invB37 g := by rw [← hbg]
      _ = b := by rw [mul_assoc, mul_invB37 hg, mul_one]
  exact heq ▸ hb

noncomputable def idealAct37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (x : X37 D) : X37 D :=
  let h := idealProd37_rep hD_neg hD_fund x.ord x.hom x.2 𝔞 h𝔞
  let j := Classical.choose h
  let _g := Classical.choose (Classical.choose_spec h)
  let hg := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨⟨j, (conjB37 hg).toAlgHom.comp x.hom⟩, hspec.2⟩

lemma idealAct37_eq_of_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    {x : X37 D} {j : Fin 3} {g : B37} (hg : g ≠ 0)
    (hEq : idealProd37 x.hom (L37 x.ord) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g))
    (hφ' : ((conjB37 hg).toAlgHom.comp x.hom) (omegaD D) ∈ O37 j) :
    idealAct37 hD_neg hD_fund 𝔞 h𝔞 x = ⟨⟨j, (conjB37 hg).toAlgHom.comp x.hom⟩, hφ'⟩ := by
  dsimp only [idealAct37]
  set h := idealProd37_rep hD_neg hD_fund x.ord x.hom x.2 𝔞 h𝔞
  set j₀ := Classical.choose h
  set g₀ := Classical.choose (Classical.choose_spec h)
  set hg₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  obtain ⟨hj, hg_eq⟩ := L37_map_mulRight_eq_iff hg₀ hg (hspec.1.symm.trans hEq)
  refine X37.ext hj ?_
  apply AlgHom.ext; intro z
  have h1 : g₀ * x.hom z * invB37 g₀ = g * x.hom z * invB37 g := by
    rcases hg_eq with hg_eq | hg_eq
    · rw [show g₀ = g from hg_eq]
    · have hinv : invB37 (-g) = -invB37 g := by ext <;> simp [invB37, QuadFieldConj.invQuat, nrd_B37]
      rw [show g₀ = -g from hg_eq, hinv, neg_mul, neg_mul, mul_neg, neg_neg]
  exact h1

lemma idealAct37_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X37 D) :
    idealAct37 hD_neg hD_fund ⊤ top_ne_bot x = x := by
  have hEq : idealProd37 x.hom (L37 x.ord) ⊤ = (L37 x.ord).map (AddMonoidHom.mulRight 1) := by
    rw [idealProd37_top x.hom (fun α z hz ↦ (mul_mem_L37_iff x.ord _).mpr
      (algHom_mem_O37 hD_neg hD_fund x.ord x.hom x.2 α) z hz)]
    ext z; simp
  have hφ1 : ((conjB37 one_ne_zero).toAlgHom.comp x.hom) (omegaD D) ∈ O37 x.ord := by
    have : (conjB37 one_ne_zero).toAlgHom.comp x.hom = x.hom := by
      apply AlgHom.ext; intro z; change (1 : B37) * x.hom z * invB37 1 = x.hom z
      have h1 : invB37 (1 : B37) = 1 := by ext <;> simp [invB37, QuadFieldConj.invQuat, nrd_B37]
      rw [h1, one_mul, mul_one]
    rw [this]; exact x.2
  rw [idealAct37_eq_of_rep hD_neg hD_fund ⊤ top_ne_bot one_ne_zero hEq hφ1]
  refine X37.ext rfl ?_
  apply AlgHom.ext; intro z; change (1 : B37) * x.hom z * invB37 1 = x.hom z
  have h1 : invB37 (1 : B37) = 1 := by ext <;> simp [invB37, QuadFieldConj.invQuat, nrd_B37]
  rw [h1, one_mul, mul_one]

lemma idealAct37_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (x : X37 D) :
    idealAct37 hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) x =
      idealAct37 hD_neg hD_fund 𝔟 h𝔟 (idealAct37 hD_neg hD_fund 𝔞 h𝔞 x) := by
  obtain ⟨j₁, g₁, hg₁, hEq₁, hφ₁⟩ := idealProd37_rep hD_neg hD_fund x.ord x.hom x.2 𝔞 h𝔞
  rw [idealAct37_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hg₁ hEq₁ hφ₁]
  let y : X37 D := ⟨⟨j₁, (conjB37 hg₁).toAlgHom.comp x.hom⟩, hφ₁⟩
  obtain ⟨j₂, g₂, hg₂, hEq₂, hφ₂⟩ := idealProd37_rep hD_neg hD_fund j₁ y.hom hφ₁ 𝔟 h𝔟
  rw [idealAct37_eq_of_rep hD_neg hD_fund 𝔟 h𝔟 hg₂ hEq₂ hφ₂]
  have hg₂₁ : g₂ * g₁ ≠ 0 := fun h0 ↦ (mul_eq_zero_B37 h0).elim hg₂ hg₁
  have hEq12 : idealProd37 x.hom (L37 x.ord) (𝔞 * 𝔟) = (L37 j₂).map (AddMonoidHom.mulRight (g₂ * g₁)) := by
    rw [← idealProd37_mul_ideal, hEq₁]
    have hmap : idealProd37 y.hom (L37 j₁) 𝔟 =
        (idealProd37 x.hom ((L37 j₁).map (AddMonoidHom.mulRight g₁)) 𝔟).map (AddMonoidHom.mulRight (invB37 g₁)) :=
      idealProd37_conjB37 x.hom (L37 j₁) 𝔟 hg₁
    have hback := congrArg (AddSubgroup.map (AddMonoidHom.mulRight g₁)) (hEq₂.symm.trans hmap)
    rw [AddSubgroup.map_map, AddSubgroup.map_map] at hback
    have hcancel : ((AddMonoidHom.mulRight g₁).comp (AddMonoidHom.mulRight (invB37 g₁))) = AddMonoidHom.id B37 := by
      ext1 z; change z * invB37 g₁ * g₁ = z; rw [mul_assoc, invB37_mul hg₁, mul_one]
    rw [hcancel, AddSubgroup.map_id] at hback
    rw [← hback]; congr 1; ext1 z; exact mul_assoc z g₂ g₁
  have hhom_eq : (conjB37 hg₂₁).toAlgHom.comp x.hom = (conjB37 hg₂).toAlgHom.comp y.hom := by
    apply AlgHom.ext; intro z
    change g₂ * g₁ * x.hom z * invB37 (g₂ * g₁) = g₂ * (g₁ * x.hom z * invB37 g₁) * invB37 g₂
    have hinv : invB37 (g₂ * g₁) = invB37 g₁ * invB37 g₂ := by
      have h1 : (g₂ * g₁) * (invB37 g₁ * invB37 g₂) = 1 := by
        calc g₂ * g₁ * (invB37 g₁ * invB37 g₂) = g₂ * (g₁ * invB37 g₁) * invB37 g₂ := by simp only [mul_assoc]
          _ = 1 := by rw [mul_invB37 hg₁, mul_one, mul_invB37 hg₂]
      have h2 := congrArg (invB37 (g₂ * g₁) * ·) h1
      rw [← mul_assoc, invB37_mul hg₂₁, one_mul, mul_one] at h2; exact h2.symm
    rw [hinv]; simp only [mul_assoc]
  have hφ12 : ((conjB37 hg₂₁).toAlgHom.comp x.hom) (omegaD D) ∈ O37 j₂ := by
    rw [hhom_eq]; exact hφ₂
  rw [idealAct37_eq_of_rep hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hg₂₁ hEq12 hφ12]
  exact X37.ext rfl hhom_eq

lemma idealAct37_span_singleton {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)} (hβ : β ≠ 0) (x : X37 D) :
    idealAct37 hD_neg hD_fund (Ideal.span {β}) (mt Ideal.span_singleton_eq_bot.mp hβ) x = x := by
  have hφβ : x.hom β.1 ≠ 0 := fun h0 ↦
    hβ (Subtype.ext (RingHom.injective x.hom.toRingHom (h0.trans (map_zero x.hom).symm)))
  have hEq : idealProd37 x.hom (L37 x.ord) (Ideal.span {β}) =
      (L37 x.ord).map (AddMonoidHom.mulRight (x.hom β.1)) :=
    idealProd37_span_singleton x.hom (L37 x.ord)
      (fun α z hz ↦ (mul_mem_L37_iff x.ord _).mpr (algHom_mem_O37 hD_neg hD_fund x.ord x.hom x.2 α) z hz) β
  have hcomm : (conjB37 hφβ).toAlgHom.comp x.hom = x.hom := by
    apply AlgHom.ext; intro z
    change x.hom β.1 * x.hom z * invB37 (x.hom β.1) = x.hom z
    rw [← map_mul, mul_comm β.1 z, map_mul, mul_assoc, mul_invB37 hφβ, mul_one]
  have hφ' : ((conjB37 hφβ).toAlgHom.comp x.hom) (omegaD D) ∈ O37 x.ord := by
    rw [hcomm]; exact x.2
  rw [idealAct37_eq_of_rep hD_neg hD_fund (Ideal.span {β}) (mt Ideal.span_singleton_eq_bot.mp hβ) hφβ hEq hφ']
  exact X37.ext rfl hcomm

lemma invB37_j37Conj (g : B37) : invB37 (j37Conj g) = j37Conj (invB37 g) := by
  simp only [invB37, QuadFieldConj.invQuat, nrd_j37Conj]
  ext <;> simp

lemma idealAct37_tau37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (x : X37 D) :
    idealAct37 hD_neg hD_fund 𝔞 h𝔞 (tau37 D x) = tau37 D (idealAct37 hD_neg hD_fund 𝔞 h𝔞 x) := by
  rcases x with ⟨⟨i, φ⟩, hφ⟩
  obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd37_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
  have hx_eq : idealAct37 hD_neg hD_fund 𝔞 h𝔞 ⟨(i, φ), hφ⟩ =
      ⟨(j, (conjB37 hg).toAlgHom.comp φ), hφ'⟩ :=
    idealAct37_eq_of_rep (x := ⟨(i, φ), hφ⟩) hD_neg hD_fund 𝔞 h𝔞 hg hEq hφ'
  have hjg : j37Conj g ≠ 0 := fun h0 ↦ hg (by
    have := congrArg j37Conj h0; rw [j37Conj_invol] at this; rw [this]; ext <;> simp)
  have hEq_tau : idealProd37 (j37Conj.toAlgHom.comp φ) (L37 (w37 i)) 𝔞 =
      (L37 (w37 j)).map (AddMonoidHom.mulRight (j37Conj g)) := by
    have hmap : idealProd37 (j37Conj.toAlgHom.comp φ) (L37 (w37 i)) 𝔞 =
        (idealProd37 φ (L37 i) 𝔞).map j37Conj.toAddMonoidHom := by
      refine le_antisymm ?_ ?_
      · rw [idealProd37, AddSubgroup.closure_le]
        rintro _ ⟨a, ha, α, hα, rfl⟩
        have h1 : j37Conj a ∈ L37 i := (j37Conj_mem_L37_iff i a).mpr ha
        refine ⟨j37Conj a * φ α.1, AddSubgroup.subset_closure ⟨j37Conj a, h1, α, hα, rfl⟩, ?_⟩
        exact (j37Conj_mul (j37Conj a) (φ α.1)).trans (by rw [j37Conj_invol]; rfl)
      · rintro _ ⟨w, hw, rfl⟩
        induction hw using AddSubgroup.closure_induction with
        | mem _ h =>
          rcases h with ⟨a, ha, α, hα, rfl⟩
          have ha' : j37Conj a ∈ L37 (w37 i) := (j37Conj_mem_L37_iff (w37 i) a).mpr (by rwa [w37_invol])
          refine AddSubgroup.subset_closure ⟨j37Conj a, ha', α, hα, ?_⟩
          exact j37Conj_mul a (φ α.1)
        | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
        | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    rw [hmap, hEq]
    ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨j37Conj a, (j37Conj_mem_L37_iff (w37 j) a).mpr (by rwa [w37_invol]), ?_⟩
      exact (j37Conj_mul a g).symm
    · rintro ⟨a, ha, rfl⟩
      refine ⟨j37Conj a * g, ⟨j37Conj a, (j37Conj_mem_L37_iff j a).mpr ha, rfl⟩, ?_⟩
      exact (j37Conj_mul (j37Conj a) g).trans (by rw [j37Conj_invol])
  have hhom : (conjB37 hjg).toAlgHom.comp (j37Conj.toAlgHom.comp φ) =
      j37Conj.toAlgHom.comp ((conjB37 hg).toAlgHom.comp φ) := by
    apply AlgHom.ext; intro z
    change j37Conj g * j37Conj (φ z) * invB37 (j37Conj g) = j37Conj (g * φ z * invB37 g)
    rw [invB37_j37Conj, j37Conj_mul, j37Conj_mul]
  have hφ_tau : ((conjB37 hjg).toAlgHom.comp (j37Conj.toAlgHom.comp φ)) (omegaD D) ∈ O37 (w37 j) := by
    rw [hhom]
    change j37Conj (((conjB37 hg).toAlgHom.comp φ) (omegaD D)) ∈ O37 (w37 j)
    rw [j37Conj_mem_O37_iff, w37_invol]; exact hφ'
  have hrep := idealAct37_eq_of_rep (x := tau37 D ⟨(i, φ), hφ⟩) hD_neg hD_fund 𝔞 h𝔞 hjg hEq_tau hφ_tau
  rw [hx_eq, hrep]
  apply Subtype.ext
  change (w37 j, (conjB37 hjg).toAlgHom.comp (j37Conj.toAlgHom.comp φ)) =
    (w37 j, j37Conj.toAlgHom.comp ((conjB37 hg).toAlgHom.comp φ))
  exact Prod.ext rfl hhom

/-- The `Cl(K)`-action on `X37 D` via `ClassGroup.mk0 𝔞 ↦ idealAct37 𝔞`. -/
noncomputable def clKAct37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X37 D) : X37 D :=
  let 𝔞 := Classical.choose (ClassGroup.mk0_surjective A)
  idealAct37 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

lemma clKAct37_mk0 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) (x : X37 D) :
    clKAct37 hD_neg hD_fund (ClassGroup.mk0 𝔞) x =
      idealAct37 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x := by
  dsimp only [clKAct37]
  set 𝔟 := Classical.choose (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  have h𝔟_eq : ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 :=
    Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  rw [ClassGroup.mk0_eq_mk0_iff] at h𝔟_eq
  obtain ⟨α, β, hα, hβ, hab⟩ := h𝔟_eq
  have h1 := idealAct37_mul hD_neg hD_fund (Ideal.span {α}) 𝔟.1
    (mt Ideal.span_singleton_eq_bot.mp hα) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x
  have h2 := idealAct37_mul hD_neg hD_fund (Ideal.span {β}) 𝔞.1
    (mt Ideal.span_singleton_eq_bot.mp hβ) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x
  rw [idealAct37_span_singleton hD_neg hD_fund hα x] at h1
  rw [idealAct37_span_singleton hD_neg hD_fund hβ x] at h2
  have heq : Ideal.span {α} * 𝔟.1 = Ideal.span {β} * 𝔞.1 := by
    simpa only [Ideal.submodule_span_eq] using hab
  rw [← h1, ← h2]
  congr 1

lemma clKAct37_one {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X37 D) :
    clKAct37 hD_neg hD_fund 1 x = x := by
  have h1 : (1 : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ClassGroup.mk0 1 :=
    (map_one ClassGroup.mk0).symm
  rw [h1, clKAct37_mk0]
  have htop : (1 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))).1 = ⊤ := Ideal.one_eq_top
  convert idealAct37_top hD_neg hD_fund x using 2

lemma clKAct37_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X37 D) :
    clKAct37 hD_neg hD_fund (A * B) x =
      clKAct37 hD_neg hD_fund B (clKAct37 hD_neg hD_fund A x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  obtain ⟨𝔟, rfl⟩ := ClassGroup.mk0_surjective B
  rw [← map_mul, clKAct37_mk0, clKAct37_mk0, clKAct37_mk0]
  exact idealAct37_mul hD_neg hD_fund 𝔞.1 𝔟.1
    (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x

lemma clKAct37_tau37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X37 D) :
    clKAct37 hD_neg hD_fund A (tau37 D x) = tau37 D (clKAct37 hD_neg hD_fund A x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  rw [clKAct37_mk0, clKAct37_mk0]
  exact idealAct37_tau37 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

lemma idealProd37_eq_self_iff_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (j : Fin 3)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (hφ : φ (omegaD D) ∈ O37 j)
    (𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔟_ne : 𝔟 ≠ ⊥)
    (heq : idealProd37 φ (L37 j) 𝔟 = L37 j) : 𝔟 = ⊤ := by
  by_contra hne_top
  obtain ⟨𝔭, h𝔭_max, h𝔟_le_𝔭⟩ := Ideal.exists_le_maximal 𝔟 hne_top
  have h𝔭_eq : idealProd37 φ (L37 j) 𝔭 = L37 j := by
    apply le_antisymm
    · exact idealProd37_le φ
        (fun α z hz ↦ (mul_mem_L37_iff j _).mpr (algHom_mem_O37 hD_neg hD_fund j φ hφ α) z hz) 𝔭
    · conv_lhs => rw [← heq]
      rw [idealProd37, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, α, hα, rfl⟩
      exact AddSubgroup.subset_closure ⟨x, hx, α, h𝔟_le_𝔭 hα, rfl⟩
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun hbot ↦ h𝔟_ne (le_antisymm (hbot ▸ h𝔟_le_𝔭) bot_le)
  -- Take nonzero `β ∈ 𝔭`, its norm `m ∈ ℕ+` is in `𝔭`
  obtain ⟨β, hβ𝔭, hβ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔭_ne_bot
  obtain ⟨m_int, hm_int⟩ := nrd_mem_O37_int j (algHom_mem_O37 hD_neg hD_fund j φ hφ β)
  have hφβ_ne : φ (β : _) ≠ 0 := fun h0 ↦
    hβ0 (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
  have hm_pos : 0 < m_int := by exact_mod_cast hm_int ▸ nrd_pos_B37 hφβ_ne
  let m : ℕ := m_int.toNat
  have hm_nat_pos : 0 < m := Int.lt_toNat.mpr hm_pos
  have hm_eq : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_pos.le
  have hβbar_int : IsIntegral ℤ (conjK D (β : _)) := by
    obtain ⟨a, b, hab⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund β.1).mp β.2
    change IsIntegral ℤ (conjK D β.1)
    rw [hab, map_add, map_mul, map_intCast, map_intCast, conjK_omegaD]
    exact (isIntegral_intCast (R := ℤ) a).add
      ((isIntegral_intCast (R := ℤ) b).mul ((isIntegral_intCast (R := ℤ) D).sub (omegaD_isIntegral hD_fund)))
  have hm_mem : ((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
    have hprod : (β : 𝓞 _) * ⟨conjK D β.1, hβbar_int⟩ = ((m : ℤ) : 𝓞 _) := by
      ext1
      change β.1 * conjK D β.1 = ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)
      have h1 : φ (β.1 * conjK D β.1) = φ ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by
        have hδ : φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : B37) := by
          rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
            algebraMap ℚ _ (D : ℚ) by ext <;> simp, AlgHom.commutes]; rfl
        have hre_δ : (φ ⟨0, 1⟩).re = 0 := by
          have h1 := congrArg QuaternionAlgebra.imI hδ
          have h2 := congrArg QuaternionAlgebra.imJ hδ
          have h3 := congrArg QuaternionAlgebra.imK hδ
          simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul] at h1 h2 h3
          have hD1 : ((D : ℚ) : B37).imI = 0 := rfl
          have hD2 : ((D : ℚ) : B37).imJ = 0 := rfl
          have hD3 : ((D : ℚ) : B37).imK = 0 := rfl
          rw [hD1] at h1; rw [hD2] at h2; rw [hD3] at h3
          by_contra hne
          have h2r : 2 * (φ ⟨0, 1⟩).re ≠ 0 := mul_ne_zero two_ne_zero hne
          have hI : (φ ⟨0, 1⟩).imI = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h2r
          have hJ : (φ ⟨0, 1⟩).imJ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h2r
          have hK : (φ ⟨0, 1⟩).imK = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h2r
          have hre := congrArg QuaternionAlgebra.re hδ
          simp [hI, hJ, hK] at hre
          have hDq : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
          nlinarith [sq_nonneg (φ ⟨0, 1⟩).re]
        have hnrd_δ : nrd (φ ⟨0, 1⟩) = -(D : ℚ) := by
          have hst : star (φ ⟨0, 1⟩) = -(φ ⟨0, 1⟩) := by ext <;> simp [hre_δ]
          have hmul := self_mul_star_B37 (φ ⟨0, 1⟩)
          rw [hst, mul_neg, hδ] at hmul
          have hre := congrArg QuaternionAlgebra.re hmul
          simp at hre; linarith
        have hβ_dec : φ β.1 = (β.1.re : ℚ) • (1 : B37) + (β.1.im : ℚ) • φ ⟨0, 1⟩ := by
          conv_lhs => rw [show β.1 = (β.1.re : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + (β.1.im : ℚ) • ⟨0, 1⟩ by
            ext <;> simp]
          rw [map_add, map_smul, map_smul, map_one]
        have hnrd_β : nrd (φ β.1) = β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 := by
          rw [hβ_dec]; simp only [nrd_B37, hre_δ, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
            QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
            QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
            QuaternionAlgebra.imK_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          rw [nrd_B37, hre_δ] at hnrd_δ
          linear_combination β.1.im ^ 2 * hnrd_δ
        have hprod_K : β.1 * conjK D β.1 = algebraMap ℚ _ (β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2) := by
          ext
          · simp only [conjK, QuadraticAlgebra.re_mul, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
              OneHom.coe_mk, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
              QuadraticAlgebra.re_one, smul_eq_mul, mul_one]; ring
          · simp only [conjK, QuadraticAlgebra.im_mul, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
              OneHom.coe_mk, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul,
              QuadraticAlgebra.im_one, smul_eq_mul, mul_zero]; ring
        have hm_eq' : (m : ℚ) = (m_int : ℚ) := by exact_mod_cast hm_eq
        rw [hprod_K, AlgHom.commutes]
        have hnr_eq : β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 = (m : ℚ) := by
          have hm_int' : nrd (φ β.1) = (m_int : ℚ) := hm_int
          rw [← hnrd_β, hm_int', ← hm_eq']
        rw [hnr_eq, map_intCast]; ext <;> simp
      exact RingHom.injective φ.toRingHom h1
    rw [← hprod]; exact Ideal.mul_mem_right _ 𝔭 hβ𝔭
  have hm_span_le : Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_mem)
  obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hm_span_le
  have h𝔮_ne : 𝔮 ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mul_bot] at h𝔮_eq
    have h1 : ((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ (⊥ : Ideal _) := h𝔮_eq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h1
    have hm0 : ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val h1
    have hre := congrArg QuadraticAlgebra.re hm0
    simp at hre; exact hm_nat_pos.ne' hre
  have h𝔮_prod : idealProd37 φ (L37 j) 𝔮 = (L37 j).map (zsmulAddGroupHom (m : ℤ)) := by
    calc idealProd37 φ (L37 j) 𝔮 = idealProd37 φ (idealProd37 φ (L37 j) 𝔭) 𝔮 := by rw [h𝔭_eq]
      _ = idealProd37 φ (L37 j) (𝔭 * 𝔮) := idealProd37_mul_ideal φ (L37 j) 𝔭 𝔮
      _ = idealProd37 φ (L37 j) (Ideal.span {((m : ℤ) : 𝓞 _)}) := by rw [← h𝔮_eq]
      _ = (L37 j).map (zsmulAddGroupHom (m : ℤ)) :=
          idealProd37_span_int φ (L37 j)
            (fun α z hz ↦ (mul_mem_L37_iff j _).mpr (algHom_mem_O37 hD_neg hD_fund j φ hφ α) z hz) m
  have hm_q0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_nat_pos.ne'
  have h𝔮_le_span : 𝔮 ≤ Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro γ hγ
    rw [Ideal.mem_span_singleton]
    have hO : (m : ℚ)⁻¹ • φ (γ : _) ∈ O37 j := by
      rw [← mul_mem_L37_iff j]
      intro a ha
      have hmem : a * φ (γ : _) ∈ (L37 j).map (zsmulAddGroupHom (m : ℤ)) :=
        h𝔮_prod ▸ AddSubgroup.subset_closure ⟨a, ha, γ, hγ, rfl⟩
      obtain ⟨b, hb, hba⟩ := hmem
      have heq : a * ((m : ℚ)⁻¹ • φ (γ : _)) = b := by
        rw [mul_smul_comm, ← show (m : ℤ) • b = a * φ (γ : _) from hba,
          show (m : ℤ) • b = (m : ℚ) • b from by ext <;> simp, smul_smul, inv_mul_cancel₀ hm_q0, one_smul]
      exact heq ▸ hb
    have hγ_int : IsIntegral ℤ ((m : ℚ)⁻¹ • (γ : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O37 j hO
      rw [← map_smul] at hP_ev
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B37 := by ext1; simp
      rw [← heq]; exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    refine ⟨⟨(m : ℚ)⁻¹ • (γ : _), hγ_int⟩, ?_⟩
    ext1; change (γ : QuadraticAlgebra ℚ (D : ℚ) 0) = ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m : ℚ)⁻¹ • (γ : _))
    rw [Algebra.mul_smul_comm, show ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (m : ℚ) • 1 from by ext <;> simp,
      smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hm_q0, one_smul]
  have h𝔭_eq_top : 𝔭 = ⊤ :=
    mul_right_cancel₀ h𝔮_ne (by rw [Ideal.top_mul]; exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_span))
  exact h𝔭_max.ne_top h𝔭_eq_top

lemma clKAct37_free {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} {x : X37 D}
    (h : clKAct37 hD_neg hD_fund A x = x) : A = 1 := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  rcases x with ⟨⟨i, φ⟩, hφ⟩
  rw [clKAct37_mk0] at h
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd37_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
  rw [idealAct37_eq_of_rep (x := ⟨(i, φ), hφ⟩) hD_neg hD_fund 𝔞.1 h𝔞_ne hg hEq hφ'] at h
  have hj : j = i := congrArg X37.ord h
  subst hj
  have hhom : (conjB37 hg).toAlgHom.comp φ = φ := congrArg X37.hom h
  have hcomm : g * φ ⟨0, 1⟩ = φ ⟨0, 1⟩ * g := by
    have hz : g * φ ⟨0, 1⟩ * invB37 g = φ ⟨0, 1⟩ := AlgHom.congr_fun hhom ⟨0, 1⟩
    calc g * φ ⟨0, 1⟩ = g * φ ⟨0, 1⟩ * (invB37 g * g) := by rw [invB37_mul hg, mul_one]
      _ = (g * φ ⟨0, 1⟩ * invB37 g) * g := by simp only [mul_assoc]
      _ = φ ⟨0, 1⟩ * g := by rw [hz]
  obtain ⟨α, hα_eq⟩ := centralizer_K_in_B37 hD_neg φ hcomm
  have hEq_α : idealProd37 φ (L37 j) 𝔞.1 = (L37 j).map (AddMonoidHom.mulRight (φ α)) := hα_eq ▸ hEq
  have hφα_ne : φ α ≠ 0 := hα_eq.symm ▸ hg
  have hα_ne : α ≠ 0 := fun h0 ↦ hφα_ne (h0 ▸ map_zero φ)
  have hφα_O : φ α ∈ O37 j := by
    rw [← mul_mem_L37_iff j]
    intro a ha
    have hle := idealProd37_le φ
      (fun β z hz ↦ (mul_mem_L37_iff j _).mpr (algHom_mem_O37 hD_neg hD_fund j φ hφ β) z hz) 𝔞.1
    exact hle (hEq_α.symm ▸ ⟨a, ha, rfl⟩)
  have hα_int : IsIntegral ℤ α := by
    obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O37 j hφα_O
    refine ⟨P, hP_mon, ?_⟩
    apply RingHom.injective φ.toRingHom
    rw [map_zero, ← hP_ev]
    have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B37 := by ext1; simp
    rw [← heq]; exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
  let α₀ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨α, hα_int⟩
  have h𝔞_le : 𝔞.1 ≤ Ideal.span {α₀} := by
    intro β hβ
    rw [Ideal.mem_span_singleton]
    have hdiv_O : φ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) ∈ O37 j := by
      rw [← mul_mem_L37_iff j]
      intro a ha
      have hmem : a * φ (β : _) ∈ (L37 j).map (AddMonoidHom.mulRight (φ α)) :=
        hEq_α ▸ AddSubgroup.subset_closure ⟨a, ha, β, hβ, rfl⟩
      rcases hmem with ⟨b, hb, hba⟩
      have heq : a * φ ((β : _) * α⁻¹) = b := by
        rw [map_mul, ← mul_assoc, ← show b * φ α = a * φ (β : _) from hba, mul_assoc,
          ← map_mul, mul_inv_cancel₀ hα_ne, map_one, mul_one]
      rwa [heq]
    have hdiv_int : IsIntegral ℤ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) := by
      obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O37 j hdiv_O
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B37 := by ext1; simp
      rw [← heq]; exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    refine ⟨⟨(β : _) * α⁻¹, hdiv_int⟩, ?_⟩
    ext1; change (β : QuadraticAlgebra ℚ (D : ℚ) 0) = α * ((β : _) * α⁻¹)
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
  obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le
  have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
  have h𝔟_prod : idealProd37 φ (L37 j) 𝔟 = L37 j := by
    have h1 : (idealProd37 φ (L37 j) 𝔟).map (AddMonoidHom.mulRight (φ α)) =
        (L37 j).map (AddMonoidHom.mulRight (φ α)) := by
      rw [← hEq_α, h𝔟_eq, mul_comm, ← idealProd37_mul_ideal,
        idealProd37_span_singleton φ _ (idealProd37_mul_K φ (L37 j) 𝔟) α₀]
      rfl
    ext z; constructor
    · intro hz
      rcases (h1 ▸ ⟨z, hz, rfl⟩ : z * φ α ∈ (L37 j).map (AddMonoidHom.mulRight (φ α))) with ⟨w, hw, hwz⟩
      have hzw : z = w := by
        have := congrArg (· * invB37 (φ α)) hwz
        simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB37 hφα_ne, mul_one] using this.symm
      rwa [hzw]
    · intro hz
      rcases (h1.symm ▸ ⟨z, hz, rfl⟩ : z * φ α ∈ (idealProd37 φ (L37 j) 𝔟).map (AddMonoidHom.mulRight (φ α))) with ⟨w, hw, hwz⟩
      have hzw : z = w := by
        have := congrArg (· * invB37 (φ α)) hwz
        simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB37 hφα_ne, mul_one] using this.symm
      rwa [hzw]
  have h𝔟_top : 𝔟 = ⊤ := idealProd37_eq_self_iff_top hD_neg hD_fund j φ hφ 𝔟 h𝔟_ne h𝔟_prod
  have h𝔞_span : 𝔞.1 = Ideal.span {α₀} := by rw [h𝔟_eq, h𝔟_top, Ideal.mul_top]
  rw [ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨α₀, by simpa only [Ideal.submodule_span_eq] using h𝔞_span⟩⟩

lemma clKAct37_or_tau37_transitive {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x₁ x₂ : X37 D) :
    ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      clKAct37 hD_neg hD_fund A x₁ = x₂ ∨ tau37 D (clKAct37 hD_neg hD_fund A x₁) = x₂ := by
  rcases x₁ with ⟨⟨i₁, φ₁⟩, hφ₁⟩
  rcases x₂ with ⟨⟨i₂, φ₂⟩, hφ₂⟩
  obtain ⟨g, hg, hφ₂_eq⟩ := QuadFieldConj.exists_conj_of_algHom (by norm_num) (by norm_num) hD_neg φ₁ φ₂
  have hexM : ∃ M : ℕ, 0 < M ∧
      (L37 i₂).map (AddMonoidHom.mulRight ((M : ℚ) • g)) ≤ L37 i₁ := by
    let b : Fin 4 → B37 := fun k ↦ basisL37 i₂ k * g
    have hden : ∀ k : Fin 4, ∃ m : ℕ, 0 < m ∧ (m : ℚ) • b k ∈ L37 i₁ := by
      intro k
      let q := b k
      let d : ℕ := q.re.den * q.imI.den * q.imJ.den * q.imK.den
      have hd0 : 0 < d := by
        have := q.re.den_nz; have := q.imI.den_nz; have := q.imJ.den_nz; have := q.imK.den_nz
        positivity
      refine ⟨8 * d, by omega, ?_⟩
      have hmul : ∀ (r : ℚ) (n : ℕ), n ∣ d → ∃ z : ℤ, (r.den : ℕ) = n → (8 * d : ℚ) * r = 8 * (z : ℚ) := by
        intro r n hn
        refine ⟨(d / n : ℕ) * r.num, fun hrn ↦ ?_⟩
        have hd_eq : d = (d / n) * r.den := by rw [hrn]; exact (Nat.div_mul_cancel hn).symm
        have hr' : (r.den : ℚ) * r = r.num := by
          have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
          conv_lhs => rhs; rw [hr_eq]
          have : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
          field_simp [this]
        calc (8 * d : ℚ) * r = 8 * ((d : ℚ) * r) := by ring
          _ = 8 * (((d / n : ℕ) : ℚ) * ((r.den : ℚ) * r)) := by
                have hdq : (d : ℚ) = ((d / n : ℕ) : ℚ) * (r.den : ℚ) := by exact_mod_cast hd_eq
                rw [hdq]; ring
          _ = 8 * (((((d / n : ℕ) : ℤ) * r.num : ℤ) : ℚ)) := by rw [hr']; simp only [Int.cast_mul, Int.cast_natCast]
      obtain ⟨z0, hz0⟩ := hmul q.re q.re.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      obtain ⟨z1, hz1⟩ := hmul q.imI q.imI.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      obtain ⟨z2, hz2⟩ := hmul q.imJ q.imJ.den (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      obtain ⟨z3, hz3⟩ := hmul q.imK q.imK.den (dvd_mul_left _ _)
      have h0 := hz0 rfl; have h1 := hz1 rfl; have h2 := hz2 rfl; have h3 := hz3 rfl
      have hR1 : ((8 * d : ℕ) : ℚ) • q ∈ R1 := by
        refine ⟨![8 * z0 - 8 * z2 - 16 * z3, 8 * z1 + 8 * z2 + 8 * z3, 32 * z3, 16 * z2], ?_⟩
        rw [ofCoord_R1]; push_cast
        ext
        · simp only [QuaternionAlgebra.re_smul, smul_eq_mul, h0]; ring
        · simp only [QuaternionAlgebra.imI_smul, smul_eq_mul, h1]; ring
        · simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul, h2]; ring
        · simp only [QuaternionAlgebra.imK_smul, smul_eq_mul, h3]; ring
      have h2_mem_I12 : ∀ r ∈ R1, (2 : ℚ) • r ∈ I12 := fun r hr ↦ by
        obtain ⟨u, rfl⟩ := hr
        refine ⟨![-u 0 - u 2 - u 3, u 1 + u 2 + u 3, u 1 - u 2 + u 3, -2 * u 3], ?_⟩
        rw [ofCoord_I12_37, ofCoord_R1]; ext <;> simp <;> ring
      have h4R1 : ((4 * d : ℕ) : ℚ) • q ∈ R1 := by
        refine ⟨![4 * z0 - 4 * z2 - 8 * z3, 4 * z1 + 4 * z2 + 4 * z3, 16 * z3, 8 * z2], ?_⟩
        rw [ofCoord_R1]; push_cast
        ext
        · simp only [QuaternionAlgebra.re_smul, smul_eq_mul]; linarith
        · simp only [QuaternionAlgebra.imI_smul, smul_eq_mul]; linarith
        · simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul]; linarith
        · simp only [QuaternionAlgebra.imK_smul, smul_eq_mul]; linarith
      have h8eq : ((8 * d : ℕ) : ℚ) • q = (2 : ℚ) • (((4 * d : ℕ) : ℚ) • q) := by
        rw [smul_smul]; push_cast; ring_nf
      fin_cases i₁
      · exact hR1
      · rw [h8eq]; exact h2_mem_I12 _ h4R1
      · rw [h8eq]
        have h1 := h2_mem_I12 (j37Conj (((4 * d : ℕ) : ℚ) • q)) (j37Conj_mem_R1 h4R1)
        have heq : j37Conj ((2 : ℚ) • j37Conj (((4 * d : ℕ) : ℚ) • q)) = (2 : ℚ) • (((4 * d : ℕ) : ℚ) • q) := by
          ext <;> simp [j37Conj]
        exact heq ▸ (j37Conj_mem_I13_37_iff).mpr h1
    choose m hm_pos hm_mem using hden
    let M : ℕ := m 0 * m 1 * m 2 * m 3
    have hM_pos : 0 < M := by have := hm_pos 0; have := hm_pos 1; have := hm_pos 2; have := hm_pos 3; positivity
    refine ⟨M, hM_pos, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_L37_iff_range i₂ a).mp ha
    change ofCoord (basisL37 i₂) u * ((M : ℚ) • g) ∈ L37 i₁
    have hsum : ofCoord (basisL37 i₂) u * ((M : ℚ) • g) =
        ∑ k : Fin 4, (u k : ℤ) • (((M / m k : ℕ) : ℤ) • ((m k : ℚ) • b k)) := by
      have hMdvd : ∀ k : Fin 4, m k ∣ M := fun k ↦ by
        fin_cases k
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
      simp only [ofCoord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm]
      have hMeq : (M : ℚ) = ((M / m k : ℕ) : ℚ) * (m k : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel (hMdvd k)).symm
      congr 1
      change (M : ℚ) • b k = ((M / m k : ℕ) : ℤ) • ((m k : ℚ) • b k)
      rw [hMeq, ← smul_smul, ← Int.cast_smul_eq_zsmul ℚ ((M / m k : ℕ) : ℤ)]
      simp only [Int.cast_natCast]
    rw [hsum]
    exact (L37 i₁).sum_mem fun k _ ↦ (L37 i₁).zsmul_mem ((L37 i₁).zsmul_mem (hm_mem k) _) _
  obtain ⟨M, hM_pos, hM_le⟩ := hexM
  let g' : B37 := (M : ℚ) • g
  have hM0q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hg'0 : g' ≠ 0 := smul_ne_zero hM0q hg
  let L : AddSubgroup B37 := (L37 i₂).map (AddMonoidHom.mulRight g')
  have hL_mul : ∀ r ∈ R1, ∀ z ∈ L, r * z ∈ L := by
    rintro r hr _ ⟨a, ha, rfl⟩; exact ⟨r * a, L37_mul_left_R1 i₂ hr ha, by simp [mul_assoc]⟩
  have hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L := by
    rintro α _ ⟨a, ha, rfl⟩
    refine ⟨a * φ₂ (α : _), (mul_mem_L37_iff i₂ _).mpr (algHom_mem_O37 hD_neg hD_fund i₂ φ₂ hφ₂ α) a ha, ?_⟩
    change a * φ₂ (α : _) * g' = a * g' * φ₁ (α : _)
    rw [hφ₂_eq (α : _)]; change a * (g * φ₁ (α : _) * invB37 g) * ((M : ℚ) • g) = a * ((M : ℚ) • g) * φ₁ (α : _)
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc]
    congr 1; simp only [mul_assoc, invB37_mul hg, mul_one]
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hb0 : basisL37 i₂ 0 ∈ L37 i₂ := (mem_L37_iff_range i₂ _).mpr ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
    have hmem : basisL37 i₂ 0 * g' ∈ L := ⟨basisL37 i₂ 0, hb0, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    rcases mul_eq_zero_B37 hmem with h | h
    · fin_cases i₂
      · have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisR1] at this
      · have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisI12_37] at this
      · have := congrArg QuaternionAlgebra.re h; simp [basisL37, basisI13_37, basisI12_37, j37Conj] at this
    · exact hg'0 h
  obtain ⟨𝔞, k, h𝔞_ne, hL_eq⟩ := exists_ideal_mul_j37_pow hD_neg hD_fund i₁ φ₁ hφ₁ hM_le hL_mul hL_K hL_ne
  let 𝔞₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞_ne⟩
  refine ⟨ClassGroup.mk0 𝔞₀, ?_⟩
  rw [clKAct37_mk0]
  have hconj_g' : ∀ α, φ₂ α = conjB37 hg'0 (φ₁ α) := fun α ↦ by
    rw [hφ₂_eq α]; change g * φ₁ α * invB37 g = ((M : ℚ) • g) * φ₁ α * invB37 ((M : ℚ) • g)
    have hinv : invB37 ((M : ℚ) • g) = (M : ℚ)⁻¹ • invB37 g := by
      have h1 : ((M : ℚ) • g) * ((M : ℚ)⁻¹ • invB37 g) = 1 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hM0q, one_smul, mul_invB37 hg]
      have h2 := congrArg (invB37 ((M : ℚ) • g) * ·) h1
      rw [← mul_assoc, invB37_mul hg'0, one_mul, mul_one] at h2; exact h2.symm
    rw [hinv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hM0q, one_smul]
  have hjk_ne : ∀ n : ℕ, j37 ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [pow_succ]; exact fun h0 ↦ (mul_eq_zero_B37 h0).elim ih j37_ne_zero
  have hpow_neg37 : ∀ n : ℕ, ((-37 : ℚ) • (1 : B37)) ^ n = ((-37 : ℚ) ^ n) • (1 : B37) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, pow_succ, ihn, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- `k = m + m` even: `j37 ^ (m + m) = (-37) ^ m` is scalar
    left
    have hjm : j37 ^ (m + m) = (((-37 : ℚ) ^ m) • (1 : B37)) := by
      rw [← two_mul, pow_mul, show j37 ^ 2 = (-37 : ℚ) • (1 : B37) by rw [sq, j37_sq]; ext <;> simp]
      exact hpow_neg37 m
    let c : ℚ := (-37 : ℚ) ^ m
    have hc0 : c ≠ 0 := pow_ne_zero m (by norm_num)
    let g'' : B37 := c⁻¹ • g'
    have hg''0 : g'' ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hg'0
    have hEq_𝔞 : idealProd37 φ₁ (L37 i₁) 𝔞 = (L37 i₂).map (AddMonoidHom.mulRight g'') := by
      ext z; constructor
      · intro hz
        have h1 : j37 ^ (m + m) * z ∈ (L37 i₂).map (AddMonoidHom.mulRight g') := by
          rw [hL_eq]; exact ⟨z, hz, rfl⟩
        rw [hjm, smul_mul_assoc, one_mul] at h1
        obtain ⟨a, ha, hax⟩ := h1
        refine ⟨a, ha, ?_⟩
        change a * (c⁻¹ • g') = z
        rw [mul_smul_comm, show a * g' = c • z from hax, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      · rintro ⟨a, ha, rfl⟩
        have h1 : a * g' ∈ (idealProd37 φ₁ (L37 i₁) 𝔞).map (AddMonoidHom.mulLeft (j37 ^ (m + m))) := by
          rw [← hL_eq]; exact ⟨a, ha, rfl⟩
        obtain ⟨w, hw, hwa⟩ := h1
        change j37 ^ (m + m) * w = a * g' at hwa
        rw [hjm, smul_mul_assoc, one_mul] at hwa
        have heq : a * g'' = w := by
          change a * (c⁻¹ • g') = w
          rw [mul_smul_comm, ← hwa, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        change a * g'' ∈ idealProd37 φ₁ (L37 i₁) 𝔞
        rwa [heq]
    have hhom_eq : (conjB37 hg''0).toAlgHom.comp φ₁ = φ₂ := by
      apply AlgHom.ext; intro α
      rw [hconj_g' α]
      change (c⁻¹ • g') * φ₁ α * invB37 (c⁻¹ • g') = g' * φ₁ α * invB37 g'
      have hinv : invB37 (c⁻¹ • g') = c • invB37 g' := by
        have h1 : (c⁻¹ • g') * (c • invB37 g') = 1 := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul, mul_invB37 hg'0]
        have h2 := congrArg (invB37 (c⁻¹ • g') * ·) h1
        rw [← mul_assoc, invB37_mul hg''0, one_mul, mul_one] at h2; exact h2.symm
      rw [hinv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hφ'' : ((conjB37 hg''0).toAlgHom.comp φ₁) (omegaD D) ∈ O37 i₂ := by
      rw [hhom_eq]; exact hφ₂
    rw [idealAct37_eq_of_rep (x := ⟨(i₁, φ₁), hφ₁⟩) hD_neg hD_fund 𝔞 h𝔞_ne hg''0 hEq_𝔞 hφ'']
    exact X37.ext rfl hhom_eq
  · -- `k = 2 * m + 1` odd: `j37 ^ (2 * m + 1) = (-37)^m * j37`
    right
    have hjm : j37 ^ (2 * m + 1) = (((-37 : ℚ) ^ m) • j37) := by
      rw [pow_succ, pow_mul, show j37 ^ 2 = (-37 : ℚ) • (1 : B37) by rw [sq, j37_sq]; ext <;> simp,
        hpow_neg37 m, smul_mul_assoc, one_mul]
    let c : ℚ := (-37 : ℚ) ^ m
    have hc0 : c ≠ 0 := pow_ne_zero m (by norm_num)
    let g'' : B37 := invB37 j37 * (c⁻¹ • g')
    have hg''0 : g'' ≠ 0 := fun h0 ↦ (mul_eq_zero_B37 h0).elim (invB37_ne_zero j37_ne_zero)
      (smul_ne_zero (inv_ne_zero hc0) hg'0)
    have hEq_𝔞 : idealProd37 φ₁ (L37 i₁) 𝔞 = (L37 (w37 i₂)).map (AddMonoidHom.mulRight g'') := by
      ext z; constructor
      · intro hz
        have h1 : j37 ^ (2 * m + 1) * z ∈ (L37 i₂).map (AddMonoidHom.mulRight g') := by
          rw [hL_eq]; exact ⟨z, hz, rfl⟩
        rw [hjm, smul_mul_assoc] at h1
        obtain ⟨a, ha, hax⟩ := h1
        refine ⟨j37Conj a, (j37Conj_mem_L37_iff (w37 i₂) a).mpr (by rwa [w37_invol]), ?_⟩
        change j37Conj a * (invB37 j37 * (c⁻¹ • g')) = z
        rw [j37Conj_eq]
        have hja : j37 * a * invB37 j37 * invB37 j37 = invB37 j37 * a := by
          rw [invB37_j37_eq]; ext <;> simp [j37] <;> ring
        have hax' : a * g' = c • (j37 * z) := by
          change a * g' = ((-37 : ℚ) ^ m) • (j37 * z); exact hax
        calc j37 * a * invB37 j37 * (invB37 j37 * (c⁻¹ • g'))
            = (j37 * a * invB37 j37 * invB37 j37) * (c⁻¹ • g') := by simp only [mul_assoc]
          _ = invB37 j37 * (c⁻¹ • (a * g')) := by rw [hja, mul_assoc, mul_smul_comm]
          _ = invB37 j37 * (j37 * z) := by rw [hax', smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = z := by rw [← mul_assoc, invB37_mul j37_ne_zero, one_mul]
      · rintro ⟨a, ha, rfl⟩
        have h1 : j37Conj a * g' ∈ (idealProd37 φ₁ (L37 i₁) 𝔞).map (AddMonoidHom.mulLeft (j37 ^ (2 * m + 1))) := by
          rw [← hL_eq]; exact ⟨j37Conj a, (j37Conj_mem_L37_iff i₂ a).mpr ha, rfl⟩
        obtain ⟨w, hw, hwa⟩ := h1
        change j37 ^ (2 * m + 1) * w = j37Conj a * g' at hwa
        rw [hjm, smul_mul_assoc] at hwa
        have hwa' : j37Conj a * g' = c • (j37 * w) := hwa.symm
        have heq : a * g'' = w := by
          have haj : a * invB37 j37 = invB37 j37 * j37Conj a := by
            rw [j37Conj_eq]
            rw [← mul_assoc, ← mul_assoc, invB37_mul j37_ne_zero, one_mul]
          calc a * g'' = (a * invB37 j37) * (c⁻¹ • g') := by simp only [g'', mul_assoc]
            _ = invB37 j37 * (c⁻¹ • (j37Conj a * g')) := by rw [haj, mul_assoc, mul_smul_comm]
            _ = invB37 j37 * (j37 * w) := by rw [hwa', smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = w := by rw [← mul_assoc, invB37_mul j37_ne_zero, one_mul]
        change a * g'' ∈ idealProd37 φ₁ (L37 i₁) 𝔞
        rwa [heq]
    have hhom_tau : j37Conj.toAlgHom.comp ((conjB37 hg''0).toAlgHom.comp φ₁) = φ₂ := by
      apply AlgHom.ext; intro α
      rw [hconj_g' α]
      change j37Conj (g'' * φ₁ α * invB37 g'') = g' * φ₁ α * invB37 g'
      have hinv : invB37 g'' = (c • invB37 g') * j37 := by
        have h1 : g'' * ((c • invB37 g') * j37) = 1 := by
          have hmid : (c⁻¹ • g') * (c • invB37 g') = 1 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul, mul_invB37 hg'0]
          calc invB37 j37 * (c⁻¹ • g') * ((c • invB37 g') * j37)
              = invB37 j37 * ((c⁻¹ • g') * (c • invB37 g')) * j37 := by simp only [mul_assoc]
            _ = invB37 j37 * 1 * j37 := by rw [hmid]
            _ = 1 := by rw [mul_one, invB37_mul j37_ne_zero]
        have h2 := congrArg (invB37 g'' * ·) h1
        rw [← mul_assoc, invB37_mul hg''0, one_mul, mul_one] at h2; exact h2.symm
      rw [j37Conj_eq, hinv]
      change j37 * (invB37 j37 * (c⁻¹ • g') * φ₁ α * (c • invB37 g' * j37)) * invB37 j37 = g' * φ₁ α * invB37 g'
      calc j37 * (invB37 j37 * (c⁻¹ • g') * φ₁ α * (c • invB37 g' * j37)) * invB37 j37
          = (j37 * invB37 j37) * ((c⁻¹ • g') * φ₁ α * (c • invB37 g')) * (j37 * invB37 j37) := by simp only [mul_assoc]
        _ = (c⁻¹ • g') * φ₁ α * (c • invB37 g') := by rw [mul_invB37 j37_ne_zero, one_mul, mul_one]
        _ = g' * φ₁ α * invB37 g' := by
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hφ'' : ((conjB37 hg''0).toAlgHom.comp φ₁) (omegaD D) ∈ O37 (w37 i₂) := by
      rw [← j37Conj_mem_O37_iff i₂]
      have h1 := AlgHom.congr_fun hhom_tau (omegaD D)
      change j37Conj (((conjB37 hg''0).toAlgHom.comp φ₁) (omegaD D)) = φ₂ (omegaD D) at h1
      rw [h1]; exact hφ₂
    rw [idealAct37_eq_of_rep (x := ⟨(i₁, φ₁), hφ₁⟩) hD_neg hD_fund 𝔞 h𝔞_ne hg''0 hEq_𝔞 hφ'']
    exact X37.ext (w37_invol i₂) hhom_tau


/-! ### Section 3d: Bimodules, `tau37_ne_clKAct37`, `X37Pos`, fiber counts, and `coeff37` sum -/

open TauTrack.S52 TauTrack.GrossZagier.GrossTraceLocal

def nrdScale37 : Fin 3 → Fin 3 → ℚ
  | 0, 1 => 2
  | 0, 2 => 2
  | 1, 0 => 2
  | 2, 0 => 2
  | _, _ => 1

lemma nrd_O37_int (i : Fin 3) {y : B37} (hy : y ∈ O37 i) :
    ∃ k : ℤ, nrd y = (k : ℚ) :=
  nrd_mem_O37_int i hy


lemma nrd_bimod37_int (i j : Fin 3) {b : B37} (hb : b ∈ bimod37 i j) :
    ∃ k : ℤ, nrd b = nrdScale37 i j * (k : ℚ) := by
  fin_cases i <;> fin_cases j
  · obtain ⟨k, hk⟩ := nrd_O37_int 0 hb; exact ⟨k, by rw [hk]; simp [nrdScale37]⟩
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨2 * v 0 ^ 2 + 3 * v 1 ^ 2 + 4 * v 2 ^ 2 + 7 * v 3 ^ 2 + v 0 * v 1 - v 0 * v 2 -
      v 0 * v 3 - 3 * v 1 * v 2 + 2 * v 1 * v 3 + 4 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I12_37]; ring
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨2 * v 0 ^ 2 + 3 * v 1 ^ 2 + 4 * v 2 ^ 2 + 7 * v 3 ^ 2 + v 0 * v 1 - v 0 * v 2 -
      v 0 * v 3 - 3 * v 1 * v 2 + 2 * v 1 * v 3 + 4 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I13_37, ofCoord_I12_37, j37Conj]; ring
  · rcases hb with ⟨x, ⟨v, rfl⟩, rfl⟩
    change ∃ k : ℤ, nrd (star (ofCoord basisI12_37 v)) = _
    rw [nrd_star_B37]
    refine ⟨2 * v 0 ^ 2 + 3 * v 1 ^ 2 + 4 * v 2 ^ 2 + 7 * v 3 ^ 2 + v 0 * v 1 - v 0 * v 2 -
      v 0 * v 3 - 3 * v 1 * v 2 + 2 * v 1 * v 3 + 4 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I12_37]; ring
  · obtain ⟨k, hk⟩ := nrd_O37_int 1 hb; exact ⟨k, by rw [hk]; simp [nrdScale37]⟩
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 3 * v 2 ^ 2 + 10 * v 3 ^ 2 - v 0 * v 1 - v 0 * v 2 +
      2 * v 1 * v 2 + v 1 * v 3 - 2 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I23_37]; ring
  · rcases hb with ⟨x, ⟨v, rfl⟩, rfl⟩
    change ∃ k : ℤ, nrd (star (ofCoord basisI13_37 v)) = _
    rw [nrd_star_B37]
    refine ⟨2 * v 0 ^ 2 + 3 * v 1 ^ 2 + 4 * v 2 ^ 2 + 7 * v 3 ^ 2 + v 0 * v 1 - v 0 * v 2 -
      v 0 * v 3 - 3 * v 1 * v 2 + 2 * v 1 * v 3 + 4 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I13_37, ofCoord_I12_37, j37Conj]; ring
  · rcases hb with ⟨x, ⟨v, rfl⟩, rfl⟩
    change ∃ k : ℤ, nrd (star (ofCoord basisI23_37 v)) = _
    rw [nrd_star_B37]
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 3 * v 2 ^ 2 + 10 * v 3 ^ 2 - v 0 * v 1 - v 0 * v 2 +
      2 * v 1 * v 2 + v 1 * v 3 - 2 * v 2 * v 3, ?_⟩
    simp [nrdScale37, nrd_B37, ofCoord_I23_37]; ring
  · obtain ⟨k, hk⟩ := nrd_O37_int 2 hb; exact ⟨k, by rw [hk]; simp [nrdScale37]⟩

lemma star_mem_bimod37 (i j : Fin 3) {b : B37} (hb : b ∈ bimod37 i j) :
    star b ∈ bimod37 j i := by
  fin_cases i <;> fin_cases j
  · exact star_mem_O37 0 hb
  · exact ⟨b, hb, rfl⟩
  · exact ⟨b, hb, rfl⟩
  · rcases hb with ⟨x, hx, rfl⟩; change star (star x) ∈ I12; rwa [star_star]
  · exact star_mem_O37 1 hb
  · exact ⟨b, hb, rfl⟩
  · rcases hb with ⟨x, hx, rfl⟩; change star (star x) ∈ I13; rwa [star_star]
  · rcases hb with ⟨x, hx, rfl⟩; change star (star x) ∈ I23; rwa [star_star]
  · exact star_mem_O37 2 hb

lemma j37Conj_mem_star_I23_iff {q : B37} :
    j37Conj q ∈ I32_37 ↔ q ∈ I23 := by
  have h1 : ∀ x : B37, x ∈ I32_37 ↔ ∀ z ∈ I13, z * x ∈ I12 := by
    intro x; constructor
    · rintro ⟨y, hy, rfl⟩ z hz; exact I13_mul_star_I23 hz hy
    · intro hx
      have hj : j37Conj x ∈ I23 := by
        rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
        intro z hz
        rw [← j37Conj_mem_I12_37_iff, j37Conj_mul, j37Conj_invol]
        exact hx (j37Conj z) (j37Conj_mem_I13_37_iff.mpr hz)
      refine ⟨star x, ?_, star_star x⟩
      obtain ⟨v, hv⟩ := hj
      have hx_eq : x = j37Conj (ofCoord basisI23_37 v) := by rw [hv, j37Conj_invol]
      rw [hx_eq]
      exact ⟨![v 0, v 1 + v 3, v 2 - v 3, -v 3], by
        ext <;> simp [ofCoord_I23_37, j37Conj] <;> ring⟩
  rw [h1]
  constructor
  · intro h
    rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
    intro z hz
    rw [← j37Conj_mem_I12_37_iff, j37Conj_mul]
    exact h (j37Conj z) (j37Conj_mem_I13_37_iff.mpr hz)
  · intro hq z hz
    have h2 : j37Conj z * q ∈ I13 := I12_37_mul_I23_37 (j37Conj_mem_I12_37_iff.mpr hz) hq
    have h3 := j37Conj_mem_I12_37_iff.mpr h2
    rwa [j37Conj_mul, j37Conj_invol] at h3

lemma j37Conj_mem_bimod37 (i j : Fin 3) {b : B37} (hb : b ∈ bimod37 i j) :
    j37Conj b ∈ bimod37 (w37 i) (w37 j) := by
  fin_cases i <;> fin_cases j <;> dsimp only [w37, bimod37] at hb ⊢
  · exact j37Conj_mem_R1 hb
  · exact j37Conj_mem_I13_37_iff.mpr hb
  · exact j37Conj_mem_I12_37_iff.mpr hb
  · rcases hb with ⟨x, hx, rfl⟩
    exact ⟨j37Conj x, j37Conj_mem_I13_37_iff.mpr hx, (j37Conj_star x).symm⟩
  · exact j37Conj_mem_R3_iff.mpr hb
  · exact j37Conj_mem_star_I23_iff.mpr hb
  · rcases hb with ⟨x, hx, rfl⟩
    exact ⟨j37Conj x, j37Conj_mem_I12_37_iff.mpr hx, (j37Conj_star x).symm⟩
  · have h := j37Conj_mem_star_I23_iff.mp (by rwa [j37Conj_invol])
    exact h
  · exact j37Conj_mem_R2_iff.mpr hb

lemma bimod37_mul_bimod37_le (i j k : Fin 3) {a b : B37}
    (ha : a ∈ bimod37 i j) (hb : b ∈ bimod37 j k) : a * b ∈ bimod37 i k := by
  -- Reduce via `L37 i * (a * b) ⊆ L37 k`? Even simpler: handle the 27 cases via existing lemmas + `star` + `j37Conj`!
  have htwo : ∀ x ∈ R1, (2 : ℚ) • x ∈ I12 := fun x hx ↦ by
    have h1 : (⟨-2, 0, 0, 0⟩ : B37) ∈ I12 := ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I12_37]⟩
    have h2 : -(x * (⟨-2, 0, 0, 0⟩ : B37)) = (2 : ℚ) • x := by ext <;> simp <;> ring
    rw [← h2]; exact I12.neg_mem (R1_mul_mem_I12_37 hx h1)
  have htwo13 : ∀ x ∈ R1, (2 : ℚ) • x ∈ I13 := fun x hx ↦ by
    rw [← j37Conj_mem_I12_37_iff]
    have : j37Conj ((2 : ℚ) • x) = (2 : ℚ) • j37Conj x := by ext <;> simp [j37Conj]
    rw [this]; exact htwo _ (j37Conj_mem_R1 hx)
  have hI12_star_I12 : ∀ x ∈ I12, ∀ y ∈ I12, x * star y ∈ R1 := fun x hx y hy ↦ by
    have h := I12_mul_star_I12_div2 hx hy
    have h2 : x * star y = (2 : ℤ) • ((1 / 2 : ℚ) • (x * star y)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 2]; ext <;> simp
    rw [h2]; exact R1.zsmul_mem h 2
  have hI13_star_I13 : ∀ x ∈ I13, ∀ y ∈ I13, x * star y ∈ R1 := fun x hx y hy ↦ by
    have h := I13_mul_star_I13_div2 hx hy
    have h2 : x * star y = (2 : ℤ) • ((1 / 2 : ℚ) • (x * star y)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 2]; ext <;> simp
    rw [h2]; exact R1.zsmul_mem h 2
  have hstar_I12_I12 : ∀ x ∈ I12, ∀ y ∈ I12, star x * y ∈ R2 := fun x hx y hy ↦ by
    rw [← mul_mem_I12_37_iff_mem_R2]; intro w hw
    have h1 := I12_mul_star_I12_div2 hw hx
    have h2 : w * (star x * y) = ((1 / 2 : ℚ) • (w * star x)) * ((2 : ℚ) • y) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num; rw [mul_assoc]
    rw [h2]; exact R1_mul_mem_I12_37 h1 (htwo y (I12_37_le_R1 hy))
  have hstar_I13_I13 : ∀ x ∈ I13, ∀ y ∈ I13, star x * y ∈ R3 := fun x hx y hy ↦ by
    rw [← j37Conj_mem_R2_iff, j37Conj_mul, j37Conj_star]
    exact hstar_I12_I12 _ (j37Conj_mem_I12_37_iff.mpr hx) _ (j37Conj_mem_I12_37_iff.mpr hy)
  have hstar_I12_I13 : ∀ x ∈ I12, ∀ y ∈ I13, star x * y ∈ I23 := fun x hx y hy ↦ by
    rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro w hw
    have h1 := I12_mul_star_I12_div2 hw hx
    have h2 : w * (star x * y) = ((1 / 2 : ℚ) • (w * star x)) * ((2 : ℚ) • y) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num; rw [mul_assoc]
    rw [h2]; exact R1_mul_mem_I13_37 h1 (htwo13 y (I13_37_le_R1 hy))
  have hR2_I23 : ∀ r ∈ R2, ∀ y ∈ I23, r * y ∈ I23 := fun r hr y hy ↦ by
    rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro w hw
    rw [← mul_assoc]; exact I12_37_mul_I23_37 (I12_37_mul_R2 hw hr) hy
  have hI23_R3 : ∀ y ∈ I23, ∀ r ∈ R3, y * r ∈ I23 := fun y hy r hr ↦ by
    rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro w hw
    rw [← mul_assoc]; exact I13_37_mul_R3 (I12_37_mul_I23_37 hw hy) hr
  have hI23_star_I23 : ∀ x ∈ I23, ∀ y ∈ I23, x * star y ∈ R2 := fun x hx y hy ↦ by
    rw [← mul_mem_I12_37_iff_mem_R2]; intro w hw
    rw [← mul_assoc]; exact I13_mul_star_I23 (I12_37_mul_I23_37 hw hx) hy
  have hstar_I23_I23 : ∀ x ∈ I23, ∀ y ∈ I23, star x * y ∈ R3 := fun x hx y hy ↦ by
    rw [← j37Conj_mem_R2_iff, j37Conj_mul]
    have hx' : j37Conj (star x) ∈ I23 := by
      have : j37Conj (star x) ∈ I32_37 ↔ star x ∈ I23 := j37Conj_mem_star_I23_iff
      have h2 := j37Conj_mem_star_I23_iff.mpr hx
      rcases h2 with ⟨z, hz, hz_eq⟩
      change star z = j37Conj x at hz_eq
      rw [j37Conj_star, ← hz_eq, star_star]; exact hz
    have hy' : j37Conj y ∈ I32_37 := j37Conj_mem_star_I23_iff.mpr hy
    rcases hy' with ⟨z, hz, hz_eq⟩
    rw [← hz_eq]; exact hI23_star_I23 _ hx' _ hz
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only [bimod37] at ha hb ⊢
  · exact R1.mul_mem ha hb
  · exact R1_mul_mem_I12_37 ha hb
  · exact R1_mul_mem_I13_37 ha hb
  · rcases hb with ⟨y, hy, rfl⟩; exact hI12_star_I12 _ ha _ hy
  · exact I12_37_mul_R2 ha hb
  · exact I12_37_mul_I23_37 ha hb
  · rcases hb with ⟨y, hy, rfl⟩; exact hI13_star_I13 _ ha _ hy
  · rcases hb with ⟨y, hy, rfl⟩; exact I13_mul_star_I23 ha hy
  · exact I13_37_mul_R3 ha hb
  · rcases ha with ⟨x, hx, rfl⟩
    exact ⟨star b * x, R1_mul_mem_I12_37 (star_mem_O37 0 hb) hx, by rw [star_mul, star_star]⟩
  · rcases ha with ⟨x, hx, rfl⟩; exact hstar_I12_I12 _ hx _ hb
  · rcases ha with ⟨x, hx, rfl⟩; exact hstar_I12_I13 _ hx _ hb
  · rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y * star a, I12_37_mul_R2 hy (star_mem_O37 1 ha), by rw [star_mul, star_star]⟩
  · exact R2.mul_mem ha hb
  · exact hR2_I23 _ ha _ hb
  · rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y * star a, I13_mul_star_I23 hy ha, by rw [star_mul, star_star]⟩
  · rcases hb with ⟨y, hy, rfl⟩; exact hI23_star_I23 _ ha _ hy
  · exact hI23_R3 _ ha _ hb
  · rcases ha with ⟨x, hx, rfl⟩
    exact ⟨star b * x, R1_mul_mem_I13_37 (star_mem_O37 0 hb) hx, by rw [star_mul, star_star]⟩
  · rcases ha with ⟨x, hx, rfl⟩
    exact ⟨star b * x, hstar_I12_I13 _ hb _ hx, by rw [star_mul, star_star]⟩
  · rcases ha with ⟨x, hx, rfl⟩; exact hstar_I13_I13 _ hx _ hb
  · rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y * x, I12_37_mul_I23_37 hy hx, by rw [star_mul]⟩
  · rcases ha with ⟨x, hx, rfl⟩
    exact ⟨star b * x, hR2_I23 _ (star_mem_O37 1 hb) _ hx, by rw [star_mul, star_star]⟩
  · rcases ha with ⟨x, hx, rfl⟩; exact hstar_I23_I23 _ hx _ hb
  · rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y * star a, I13_37_mul_R3 hy (star_mem_O37 2 ha), by rw [star_mul, star_star]⟩
  · rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y * star a, hI23_R3 _ hy _ (star_mem_O37 2 ha), by rw [star_mul, star_star]⟩
  · exact R3.mul_mem ha hb



lemma O37_mul_bimod37 (i j : Fin 3) {a b : B37} (ha : a ∈ O37 i) (hb : b ∈ bimod37 i j) :
    a * b ∈ bimod37 i j := by
  simpa using bimod37_mul_mem i j ha hb (O37 j).one_mem

lemma bimod37_mul_O37 (i j : Fin 3) {b a : B37} (hb : b ∈ bimod37 i j) (ha : a ∈ O37 j) :
    b * a ∈ bimod37 i j := by
  simpa using bimod37_mul_mem i j (O37 i).one_mem hb ha


lemma bimod37_mul_j37 (i j : Fin 3) {b : B37} (hb : b ∈ bimod37 i j) :
    b * j37 ∈ bimod37 i (w37 j) := by
  have hR1 : ∀ x ∈ R1, x * j37 ∈ R1 := fun x hx ↦ R1.mul_mem hx j37_mem_R1
  have hI12 : ∀ x ∈ I12, x * j37 ∈ I13 := fun x hx ↦ by
    have h1 : j37 * x ∈ I12 := R1_mul_mem_I12_37 j37_mem_R1 hx
    rw [← j37Conj_mul_j37] at h1
    have h2 : j37Conj (x * j37) ∈ I12 := by
      rw [j37Conj_mul, show j37Conj j37 = j37 by ext <;> simp [j37Conj, j37]]
      exact h1
    have h3 := j37Conj_mem_I13_37_iff.mpr h2
    rwa [j37Conj_invol] at h3
  have hI13 : ∀ x ∈ I13, x * j37 ∈ I12 := fun x hx ↦ by
    rw [← j37Conj_mem_I13_37_iff, j37Conj_mul, show j37Conj j37 = j37 by ext <;> simp [j37Conj, j37]]
    exact hI12 _ (j37Conj_mem_I12_37_iff.mpr hx)
  have hR2 : ∀ x ∈ R2, x * j37 ∈ I23 := fun x hx ↦ by
    rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro w hw
    rw [← mul_assoc]; exact hI12 _ (I12_37_mul_R2 hw hx)
  have hI23 : ∀ x ∈ I23, x * j37 ∈ R2 := fun x hx ↦ by
    rw [← mul_mem_I12_37_iff_mem_R2]; intro w hw
    rw [← mul_assoc]; exact hI13 _ (I12_37_mul_I23_37 hw hx)
  fin_cases i <;> fin_cases j
  · exact hR1 _ hb
  · exact hI12 _ hb
  · exact hI13 _ hb
  · rcases hb with ⟨x, hx, rfl⟩
    exact ⟨-j37 * x, R1_mul_mem_I12_37 (R1.neg_mem j37_mem_R1) hx, by
      rw [star_mul, star_neg, show star j37 = -j37 by ext <;> simp [j37], neg_neg]⟩
  · exact hR2 _ hb
  · exact hI23 _ hb
  · rcases hb with ⟨x, hx, rfl⟩
    exact ⟨-j37 * x, R1_mul_mem_I13_37 (R1.neg_mem j37_mem_R1) hx, by
      rw [star_mul, star_neg, show star j37 = -j37 by ext <;> simp [j37], neg_neg]⟩
  · change b * j37 ∈ R3
    rw [← j37Conj_mem_R2_iff, j37Conj_mul, show j37Conj j37 = j37 by ext <;> simp [j37Conj, j37]]
    change b ∈ I32_37 at hb
    have hb' : j37Conj b ∈ I23 := j37Conj_mem_star_I23_iff.mp (by rw [j37Conj_invol]; exact hb)
    exact hI23 _ hb'
  · change b * j37 ∈ I32_37
    change b ∈ R3 at hb
    have h1 := hR2 _ (j37Conj_mem_R2_iff.mpr hb)
    have h2 := j37Conj_mem_star_I23_iff.mpr h1
    rw [j37Conj_mul, j37Conj_invol, show j37Conj j37 = j37 by ext <;> simp [j37Conj, j37]] at h2
    exact h2

private lemma dvd37_of_sq_add_two_sq {a b : ℤ} (h : (37 : ℤ) ∣ a ^ 2 + 2 * b ^ 2) :
    (37 : ℤ) ∣ a ∧ (37 : ℤ) ∣ b := by
  have hz : ((a : ZMod 37) ^ 2 + 2 * (b : ZMod 37) ^ 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr h
    simpa using this
  have h0 : ∀ x y : ZMod 37, x ^ 2 + 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := h0 (a : ZMod 37) (b : ZMod 37) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 37).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 37).mp hb⟩

private lemma mul_invB37_j37_mem_R1_of_dvd {x : B37} (hx : x ∈ R1)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h37 : (37 : ℤ) ∣ k) :
    x * invB37 j37 ∈ R1 := by
  obtain ⟨v, rfl⟩ := hx
  set r : ℤ := 8 * v 0 + 4 * v 2 + 4 * v 3
  set s : ℤ := 8 * v 1 - 2 * v 2 - 4 * v 3
  have h64 : r ^ 2 + 2 * s ^ 2 + 37 * ((4 * v 3) ^ 2 + 2 * (2 * v 2) ^ 2) = 64 * k := by
    have hq : ((r ^ 2 + 2 * s ^ 2 + 37 * ((4 * v 3) ^ 2 + 2 * (2 * v 2) ^ 2) : ℤ) : ℚ) =
        ((64 * k : ℤ) : ℚ) := by
      push_cast; rw [← hk]; dsimp only [r, s]; simp [nrd_B37, ofCoord_R1]; ring
    exact_mod_cast hq
  have hdvd : (37 : ℤ) ∣ r ^ 2 + 2 * s ^ 2 := by
    have : r ^ 2 + 2 * s ^ 2 = 64 * k - 37 * ((4 * v 3) ^ 2 + 2 * (2 * v 2) ^ 2) := by linarith
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h37 64) (dvd_mul_right 37 _)
  obtain ⟨⟨qr, hqr⟩, ⟨qs, hqs⟩⟩ := dvd37_of_sq_add_two_sq hdvd
  let w0 : ℤ := 14 * qr + 28 * qs - 3 * v 0 - 6 * v 1 + 2 * v 3
  let w1 : ℤ := 23 * qr + 23 * qs - 5 * v 0 - 5 * v 1 - v 2
  let w2 : ℤ := 18 * qs - 4 * v 1 + v 2 + 2 * v 3
  let w3 : ℤ := 9 * qr - 2 * v 0 - v 2 - v 3
  refine ⟨![w0, w1, w2, w3], ?_⟩
  have hw0 : (37 : ℚ) * (w0 : ℚ) = v 0 + 2 * v 1 + 18 * v 3 := by
    exact_mod_cast (by dsimp only [w0]; linarith : 37 * w0 = v 0 + 2 * v 1 + 18 * v 3)
  have hw1 : (37 : ℚ) * (w1 : ℚ) = -v 0 - v 1 + 9 * v 2 := by
    exact_mod_cast (by dsimp only [w1]; linarith : 37 * w1 = -v 0 - v 1 + 9 * v 2)
  have hw2 : (37 : ℚ) * (w2 : ℚ) = -4 * v 1 + v 2 + 2 * v 3 := by
    exact_mod_cast (by dsimp only [w2]; linarith : 37 * w2 = -4 * v 1 + v 2 + 2 * v 3)
  have hw3 : (37 : ℚ) * (w3 : ℚ) = -2 * v 0 - v 2 - v 3 := by
    exact_mod_cast (by dsimp only [w3]; linarith : 37 * w3 = -2 * v 0 - v 2 - v 3)
  rw [invB37_j37_eq]
  ext <;> simp [ofCoord_R1, j37] <;> linarith

private lemma mul_invB37_j37_mem_I23_of_R2_dvd {x : B37} (hx : x ∈ R2)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h37 : (37 : ℤ) ∣ k) :
    x * invB37 j37 ∈ I23 := by
  obtain ⟨v, rfl⟩ := hx
  set r : ℤ := 8 * v 0 + 4 * v 1 + 4 * v 3
  set s : ℤ := 3 * v 1 - 7 * v 2 - 6 * v 3
  have h64 : r ^ 2 + 2 * s ^ 2 + 37 * ((-2 * v 1 - 2 * v 2) ^ 2 + 2 * (-v 1 + v 2 - 2 * v 3) ^ 2) = 64 * k := by
    have hq : ((r ^ 2 + 2 * s ^ 2 + 37 * ((-2 * v 1 - 2 * v 2) ^ 2 + 2 * (-v 1 + v 2 - 2 * v 3) ^ 2) : ℤ) : ℚ) =
        ((64 * k : ℤ) : ℚ) := by
      push_cast; rw [← hk]; dsimp only [r, s]; simp [nrd_B37, ofCoord_R2]; ring
    exact_mod_cast hq
  have hdvd : (37 : ℤ) ∣ r ^ 2 + 2 * s ^ 2 := by
    have : r ^ 2 + 2 * s ^ 2 = 64 * k - 37 * ((-2 * v 1 - 2 * v 2) ^ 2 + 2 * (-v 1 + v 2 - 2 * v 3) ^ 2) := by linarith
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h37 64) (dvd_mul_right 37 _)
  obtain ⟨⟨qr, hqr⟩, ⟨qs, hqs⟩⟩ := dvd37_of_sq_add_two_sq hdvd
  let w0 : ℤ := 25 * qs - 2 * v 1 + 5 * v 2 + 4 * v 3
  let w1 : ℤ := 14 * qr + 5 * qs - 3 * v 0 - 2 * v 1 + v 2 - v 3
  let w2 : ℤ := 23 * qr + 21 * qs - 5 * v 0 - 4 * v 1 + 4 * v 2 + v 3
  let w3 : ℤ := 9 * qr - 2 * v 0 - v 1 - v 3
  refine ⟨![w0, w1, w2, w3], ?_⟩
  have hw0 : (37 : ℚ) * (w0 : ℚ) = v 1 + 10 * v 2 - 2 * v 3 := by
    exact_mod_cast (by dsimp only [w0]; linarith : 37 * w0 = v 1 + 10 * v 2 - 2 * v 3)
  have hw1 : (37 : ℚ) * (w1 : ℚ) = v 0 - 3 * v 1 + 2 * v 2 - 11 * v 3 := by
    exact_mod_cast (by dsimp only [w1]; linarith : 37 * w1 = v 0 - 3 * v 1 + 2 * v 2 - 11 * v 3)
  have hw2 : (37 : ℚ) * (w2 : ℚ) = -v 0 + 7 * v 1 + v 2 + 3 * v 3 := by
    exact_mod_cast (by dsimp only [w2]; linarith : 37 * w2 = -v 0 + 7 * v 1 + v 2 + 3 * v 3)
  have hw3 : (37 : ℚ) * (w3 : ℚ) = -2 * v 0 - v 1 - v 3 := by
    exact_mod_cast (by dsimp only [w3]; linarith : 37 * w3 = -2 * v 0 - v 1 - v 3)
  rw [invB37_j37_eq]
  ext <;> simp [ofCoord_R2, ofCoord_I23_37, j37] <;> linarith

private lemma mul_invB37_j37_mem_R2_of_I23_dvd {x : B37} (hx : x ∈ I23)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h37 : (37 : ℤ) ∣ k) :
    x * invB37 j37 ∈ R2 := by
  obtain ⟨v, rfl⟩ := hx
  set r : ℤ := -6 * v 0 - 2 * v 1 - 10 * v 2 + 4 * v 3
  set s : ℤ := 3 * v 0 + 5 * v 1 - 3 * v 2 + 4 * v 3
  have h64 : r ^ 2 + 2 * s ^ 2 + 37 * ((4 * v 3) ^ 2 + 2 * (v 0 - v 1 - v 2) ^ 2) = 64 * k := by
    have hq : ((r ^ 2 + 2 * s ^ 2 + 37 * ((4 * v 3) ^ 2 + 2 * (v 0 - v 1 - v 2) ^ 2) : ℤ) : ℚ) =
        ((64 * k : ℤ) : ℚ) := by
      push_cast; rw [← hk]; dsimp only [r, s]; simp [nrd_B37, ofCoord_I23_37]; ring
    exact_mod_cast hq
  have hdvd : (37 : ℤ) ∣ r ^ 2 + 2 * s ^ 2 := by
    have : r ^ 2 + 2 * s ^ 2 = 64 * k - 37 * ((4 * v 3) ^ 2 + 2 * (v 0 - v 1 - v 2) ^ 2) := by linarith
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h37 64) (dvd_mul_right 37 _)
  obtain ⟨⟨qr, hqr⟩, ⟨qs, hqs⟩⟩ := dvd37_of_sq_add_two_sq hdvd
  let w0 : ℤ := 23 * qr + 9 * qs + 3 * v 0 + 7 * v 2 - 3 * v 3
  let w1 : ℤ := 35 * qr + 21 * qs + 4 * v 0 - v 1 + 11 * v 2 - 6 * v 3
  let w2 : ℤ := 21 * qr + 16 * qs + 2 * v 0 - v 1 + 7 * v 2 - 4 * v 3
  let w3 : ℤ := 30 * qr + 35 * qs + 2 * v 0 - 3 * v 1 + 11 * v 2 - 7 * v 3
  refine ⟨![w0, w1, w2, w3], ?_⟩
  have hw0 : (37 : ℚ) * (w0 : ℚ) = -v 1 + 2 * v 2 + 17 * v 3 := by
    exact_mod_cast (by dsimp only [w0]; linarith : 37 * w0 = -v 1 + 2 * v 2 + 17 * v 3)
  have hw1 : (37 : ℚ) * (w1 : ℚ) = v 0 - 2 * v 1 - 6 * v 2 + 2 * v 3 := by
    exact_mod_cast (by dsimp only [w1]; linarith : 37 * w1 = v 0 - 2 * v 1 - 6 * v 2 + 2 * v 3)
  have hw2 : (37 : ℚ) * (w2 : ℚ) = -4 * v 0 + v 1 + v 2 := by
    exact_mod_cast (by dsimp only [w2]; linarith : 37 * w2 = -4 * v 0 + v 1 + v 2)
  have hw3 : (37 : ℚ) * (w3 : ℚ) = -v 0 + 4 * v 1 + 2 * v 2 + v 3 := by
    exact_mod_cast (by dsimp only [w3]; linarith : 37 * w3 = -v 0 + 4 * v 1 + 2 * v 2 + v 3)
  rw [invB37_j37_eq]
  ext <;> simp [ofCoord_I23_37, ofCoord_R2, j37] <;> linarith

lemma mul_invB37_j37_mem_bimod37_of_dvd (i j : Fin 3) {x : B37} (hx : x ∈ bimod37 i j)
    {k : ℤ} (hk : nrd x = nrdScale37 i j * (k : ℚ)) (h37 : (37 : ℤ) ∣ k) :
    x * invB37 j37 ∈ bimod37 i (w37 j) := by
  have htwo12 : ∀ y ∈ R1, (2 : ℚ) • y ∈ I12 := fun y hy ↦ by
    have h1 : (⟨-2, 0, 0, 0⟩ : B37) ∈ I12 := ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I12_37]⟩
    have h2 : -(y * (⟨-2, 0, 0, 0⟩ : B37)) = (2 : ℚ) • y := by ext <;> simp <;> ring
    rw [← h2]; exact I12.neg_mem (R1_mul_mem_I12_37 hy h1)
  have htwo13 : ∀ y ∈ R1, (2 : ℚ) • y ∈ I13 := fun y hy ↦ by
    rw [← j37Conj_mem_I12_37_iff]
    have : j37Conj ((2 : ℚ) • y) = (2 : ℚ) • j37Conj y := by ext <;> simp [j37Conj]
    rw [this]; exact htwo12 _ (j37Conj_mem_R1 hy)
  have hI12_step : ∀ y ∈ I12, ∀ m : ℤ, nrd y = 2 * (m : ℚ) → (37 : ℤ) ∣ m → y * invB37 j37 ∈ I13 := by
    intro y hy m hm hm37
    have hyR1 : y * invB37 j37 ∈ R1 :=
      mul_invB37_j37_mem_R1_of_dvd (I12_37_le_R1 hy) (k := 2 * m) (by push_cast; linarith)
        (dvd_mul_of_dvd_right hm37 2)
    have h37y : (37 : ℚ) • (y * invB37 j37) ∈ I13 := by
      have heq : (37 : ℚ) • (y * invB37 j37) = -(y * j37) := by
        rw [invB37_j37_eq, Algebra.mul_smul_comm, smul_smul]; norm_num
      rw [heq]; exact I13.neg_mem (bimod37_mul_j37 0 1 hy)
    have h2y : (2 : ℚ) • (y * invB37 j37) ∈ I13 := htwo13 _ hyR1
    have h1 : y * invB37 j37 = (37 : ℚ) • (y * invB37 j37) - (18 : ℤ) • ((2 : ℚ) • (y * invB37 j37)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 18]; ext <;> simp <;> ring
    rw [h1]; exact I13.sub_mem h37y (I13.zsmul_mem h2y 18)
  have hI13_step : ∀ y ∈ I13, ∀ m : ℤ, nrd y = 2 * (m : ℚ) → (37 : ℤ) ∣ m → y * invB37 j37 ∈ I12 := by
    intro y hy m hm hm37
    rw [← j37Conj_mem_I13_37_iff, j37Conj_mul, show j37Conj (invB37 j37) = invB37 j37 by
      rw [invB37_j37_eq]; ext <;> simp [j37Conj, j37]]
    exact hI12_step _ (j37Conj_mem_I12_37_iff.mpr hy) m (by rwa [nrd_j37Conj]) hm37
  fin_cases i <;> fin_cases j
  · have hk' : nrd x = (k : ℚ) := by simpa [nrdScale37] using hk
    exact mul_invB37_j37_mem_R1_of_dvd hx hk' h37
  · exact hI12_step x hx k (by simpa [nrdScale37] using hk) h37
  · exact hI13_step x hx k (by simpa [nrdScale37] using hk) h37
  · rcases hx with ⟨z, hz, rfl⟩
    have hnz : nrd z = 2 * (k : ℚ) := by
      have hk' : nrd (star z) = 2 * (k : ℚ) := by simpa [nrdScale37] using hk
      rwa [nrd_star_B37] at hk'
    have hzj : z * invB37 j37 ∈ I13 := hI12_step z hz k hnz h37
    have hjz : j37Conj (z * invB37 j37) ∈ I12 := j37Conj_mem_I12_37_iff.mpr hzj
    refine ⟨-j37Conj (z * invB37 j37), I12.neg_mem hjz, ?_⟩
    rw [j37Conj_eq, invB37_j37_eq]; ext <;> simp [j37] <;> ring
  · have hk' : nrd x = (k : ℚ) := by simpa [nrdScale37] using hk
    exact mul_invB37_j37_mem_I23_of_R2_dvd hx hk' h37
  · have hk' : nrd x = (k : ℚ) := by simpa [nrdScale37] using hk
    exact mul_invB37_j37_mem_R2_of_I23_dvd hx hk' h37
  · rcases hx with ⟨z, hz, rfl⟩
    have hnz : nrd z = 2 * (k : ℚ) := by
      have hk' : nrd (star z) = 2 * (k : ℚ) := by simpa [nrdScale37] using hk
      rwa [nrd_star_B37] at hk'
    have hzj : z * invB37 j37 ∈ I12 := hI13_step z hz k hnz h37
    have hjz : j37Conj (z * invB37 j37) ∈ I13 := j37Conj_mem_I13_37_iff.mpr hzj
    refine ⟨-j37Conj (z * invB37 j37), I13.neg_mem hjz, ?_⟩
    rw [j37Conj_eq, invB37_j37_eq]; ext <;> simp [j37] <;> ring
  · have hk' : nrd x = (k : ℚ) := by simpa [nrdScale37] using hk
    change x * invB37 j37 ∈ R3
    rw [← j37Conj_mem_R2_iff, j37Conj_mul, show j37Conj (invB37 j37) = invB37 j37 by
      rw [invB37_j37_eq]; ext <;> simp [j37Conj, j37]]
    exact mul_invB37_j37_mem_R2_of_I23_dvd (j37Conj_mem_star_I23_iff.mp (by rwa [j37Conj_invol]))
      (by rwa [nrd_j37Conj]) h37
  · have hk' : nrd x = (k : ℚ) := by simpa [nrdScale37] using hk
    change x * invB37 j37 ∈ I32_37
    have h1 := mul_invB37_j37_mem_I23_of_R2_dvd (j37Conj_mem_R2_iff.mpr hx) (by rwa [nrd_j37Conj]) h37
    have h2 := j37Conj_mem_star_I23_iff.mpr h1
    rwa [j37Conj_mul, j37Conj_invol, show j37Conj (invB37 j37) = invB37 j37 by
      rw [invB37_j37_eq]; ext <;> simp [j37Conj, j37]] at h2

lemma commutator_mul_invB37_j37_mem_bimod37 (i : Fin 3) {x y : B37}
    (hx : x ∈ O37 i) (hy : y ∈ O37 i) :
    (x * y - y * x) * invB37 j37 ∈ bimod37 i (w37 i) := by
  have hc_O : x * y - y * x ∈ O37 i := (O37 i).sub_mem ((O37 i).mul_mem hx hy) ((O37 i).mul_mem hy hx)
  have hc_bim : x * y - y * x ∈ bimod37 i i := by fin_cases i <;> exact hc_O
  obtain ⟨k, hk⟩ := nrd_O37_int i hc_O
  have h37 : (37 : ℤ) ∣ k := by
    -- `(x * y - y * x).re = 0` and `(x * y - y * x).imI = 2 * 37 * (x.imJ * y.imK - x.imK * y.imJ)`.
    have hden : ∀ z ∈ O37 i, ∃ a b c d : ℤ,
        z = ⟨(a : ℚ) / 8, (b : ℚ) / 8, (c : ℚ) / 8, (d : ℚ) / 8⟩ := by
      intro z hz
      fin_cases i
      · obtain ⟨v, rfl⟩ := hz
        exact ⟨8 * v 0 + 4 * v 2 + 4 * v 3, 8 * v 1 - 2 * v 2 - 4 * v 3, 4 * v 3, 2 * v 2,
          by ext <;> simp [ofCoord_R1] <;> ring⟩
      · obtain ⟨v, rfl⟩ := hz
        exact ⟨8 * v 0 + 4 * v 1 + 4 * v 3, 3 * v 1 - 7 * v 2 - 6 * v 3,
          -2 * v 1 - 2 * v 2, -v 1 + v 2 - 2 * v 3, by ext <;> simp [ofCoord_R2] <;> ring⟩
      · obtain ⟨v, rfl⟩ := hz
        exact ⟨8 * v 0 + 4 * v 1 + 4 * v 3, -(3 * v 1 - 7 * v 2 - 6 * v 3),
          -2 * v 1 - 2 * v 2, -(-v 1 + v 2 - 2 * v 3), by ext <;> simp [ofCoord_R3, ofCoord_R2, j37Conj] <;> ring⟩
    obtain ⟨a1, b1, c1, d1, rfl⟩ := hden x hx
    obtain ⟨a2, b2, c2, d2, rfl⟩ := hden y hy
    have hq : ((4096 * k : ℤ) : ℚ) =
        ((37 * (2 * 37 * (2 * (c1 * d2 - d1 * c2)) ^ 2 +
          (4 * (d1 * b2 - b1 * d2)) ^ 2 + 2 * (2 * (b1 * c2 - c1 * b2)) ^ 2) : ℤ) : ℚ) := by
      push_cast; rw [← hk]; simp [nrd_B37]; ring
    have hz : 4096 * k = 37 * (2 * 37 * (2 * (c1 * d2 - d1 * c2)) ^ 2 +
        (4 * (d1 * b2 - b1 * d2)) ^ 2 + 2 * (2 * (b1 * c2 - c1 * b2)) ^ 2) := by exact_mod_cast hq
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 37 4096 = 1)).dvd_of_dvd_mul_left
      ⟨_, hz⟩
  exact mul_invB37_j37_mem_bimod37_of_dvd i i hc_bim
    (by rw [hk]; fin_cases i <;> simp [nrdScale37]) h37

lemma two_smul_mem_bimod37_of_L37_mul_le (i j : Fin 3) {g : B37}
    (h : (L37 j).map (AddMonoidHom.mulRight g) ≤ L37 i) :
    (2 : ℚ) • g ∈ bimod37 j i := by
  have h2z : ∀ x : B37, (2 : ℚ) • x = (2 : ℤ) • x := fun x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
  have hI12_R1 : ∀ {y : B37}, I12.map (AddMonoidHom.mulRight y) ≤ R1.toAddSubgroup →
      (2 : ℚ) • y ∈ bimod37 1 0 := by
    intro y hy
    let e0 : B37 := ofCoord basisI12_37 ![1, 0, 0, 0]
    let e1 : B37 := ofCoord basisI12_37 ![0, 1, 0, 0]
    have he0 : e0 ∈ I12 := ⟨![1, 0, 0, 0], rfl⟩
    have he1 : e1 ∈ I12 := ⟨![0, 1, 0, 0], rfl⟩
    have h0 : e0 * y ∈ R1 := hy ⟨e0, he0, rfl⟩
    have h1 : e1 * y ∈ R1 := hy ⟨e1, he1, rfl⟩
    have hmul : star e1 * (e1 * y) - star e0 * (e0 * y) = (2 : ℚ) • y := by
      have hs : star e1 * e1 - star e0 * e0 = (⟨2, 0, 0, 0⟩ : B37) := by
        ext <;> simp [e0, e1, ofCoord_I12_37] <;> norm_num
      calc star e1 * (e1 * y) - star e0 * (e0 * y)
          = (star e1 * e1 - star e0 * e0) * y := by rw [← mul_assoc, ← mul_assoc, ← sub_mul]
        _ = (⟨2, 0, 0, 0⟩ : B37) * y := by rw [hs]
        _ = (2 : ℚ) • y := by ext <;> simp
    rw [← hmul]
    exact (bimod37 1 0).sub_mem
      (bimod37_mul_O37 1 0 (star_mem_bimod37 0 1 he1) h1)
      (bimod37_mul_O37 1 0 (star_mem_bimod37 0 1 he0) h0)
  fin_cases i <;> fin_cases j <;> dsimp only [L37, bimod37] at h ⊢
  · rw [h2z]; exact R1.zsmul_mem (h ⟨1, R1.one_mem, one_mul g⟩) 2
  · exact hI12_R1 h
  · have hj : I12.map (AddMonoidHom.mulRight (j37Conj g)) ≤ R1.toAddSubgroup := by
      rintro _ ⟨a, ha, rfl⟩
      have h1 : j37Conj a * g ∈ R1 := h ⟨j37Conj a, j37Conj_mem_I13_37_iff.mpr ha, rfl⟩
      have h2 := j37Conj_mem_R1 h1
      rwa [j37Conj_mul, j37Conj_invol] at h2
    have h3 := j37Conj_mem_bimod37 1 0 (hI12_R1 hj)
    have h4 : j37Conj ((2 : ℚ) • j37Conj g) = (2 : ℚ) • g := by ext <;> simp [j37Conj]
    rwa [h4] at h3
  · rw [h2z]; exact I12.zsmul_mem (h ⟨1, R1.one_mem, one_mul g⟩) 2
  · rw [h2z]; exact R2.zsmul_mem ((mul_mem_I12_37_iff_mem_R2 g).mp fun a ha ↦ h ⟨a, ha, rfl⟩) 2
  · have hj : j37Conj g ∈ I23 := by
      rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro a ha
      have h1 : j37Conj a * g ∈ I12 := h ⟨j37Conj a, j37Conj_mem_I13_37_iff.mpr ha, rfl⟩
      have h2 := j37Conj_mem_I13_37_iff.mpr h1
      rwa [j37Conj_mul, j37Conj_invol] at h2
    have hg : g ∈ I32_37 := by
      have := j37Conj_mem_star_I23_iff.mpr hj
      rwa [j37Conj_invol] at this
    rw [h2z]; exact (I32_37).zsmul_mem hg 2
  · rw [h2z]; exact I13.zsmul_mem (h ⟨1, R1.one_mem, one_mul g⟩) 2
  · rw [h2z]; exact I23.zsmul_mem ((I12_37_mul_mem_I13_37_iff_mem_I23_37 g).mp fun a ha ↦ h ⟨a, ha, rfl⟩) 2
  · rw [h2z]; exact R3.zsmul_mem ((mul_mem_I13_37_iff_mem_R3 g).mp fun a ha ↦ h ⟨a, ha, rfl⟩) 2

lemma not_isSquare_zmod37_of_chiD_neg_one {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ¬ IsSquare (D : ZMod 37) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact (legendreSym.eq_neg_one_iff 37).mp (chiD_eval_eq_legendreSym hD_fund (by decide) hχ37)

private lemma dvd37_of_sq_sub_D_mul_sq {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 37))
    {a b : ℤ} (h : (37 : ℤ) ∣ a ^ 2 - D * b ^ 2) : (37 : ℤ) ∣ a ∧ (37 : ℤ) ∣ b := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hz : (a : ZMod 37) ^ 2 - (D : ZMod 37) * (b : ZMod 37) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr h
    simpa using this
  have hb0 : (b : ZMod 37) = 0 := by
    by_contra hb
    apply hnot_sq
    refine ⟨(a : ZMod 37) * (b : ZMod 37)⁻¹, ?_⟩
    have h1 : (D : ZMod 37) * (b : ZMod 37) ^ 2 = (a : ZMod 37) ^ 2 := (sub_eq_zero.mp hz).symm
    calc (D : ZMod 37) = ((D : ZMod 37) * (b : ZMod 37) ^ 2) * ((b : ZMod 37) ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
      _ = (a : ZMod 37) ^ 2 * ((b : ZMod 37) ^ 2)⁻¹ := by rw [h1]
      _ = ((a : ZMod 37) * (b : ZMod 37)⁻¹) * ((a : ZMod 37) * (b : ZMod 37)⁻¹) := by ring
  have ha0 : (a : ZMod 37) = 0 := by
    rw [hb0, zero_pow two_ne_zero, mul_zero, sub_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 37).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 37).mp hb0⟩

private lemma not_sq_sub_D_mul_sq_eq_37_mul {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 37))
    (r : ℕ) (hr : ¬ 37 ∣ r) :
    ∀ (d : ℕ), 0 < d → ∀ (a b : ℤ), a ^ 2 - D * b ^ 2 ≠ 37 * (r : ℤ) * (d : ℤ) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b heq
    have hdvd37 : (37 : ℤ) ∣ a ^ 2 - D * b ^ 2 := ⟨(r : ℤ) * (d : ℤ) ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd37_of_sq_sub_D_mul_sq hnot_sq hdvd37
    have h1 : 37 * (a' ^ 2 - D * b' ^ 2) = (r : ℤ) * (d : ℤ) ^ 2 := by linarith
    have h37_rd : (37 : ℤ) ∣ (r : ℤ) * (d : ℤ) ^ 2 := ⟨a' ^ 2 - D * b' ^ 2, h1.symm⟩
    have h37_d2 : (37 : ℤ) ∣ (d : ℤ) ^ 2 :=
      ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).dvd_mul.mp h37_rd).resolve_left
        (fun h ↦ hr (Int.ofNat_dvd.mp h))
    have h37_d : 37 ∣ d :=
      Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).dvd_of_dvd_pow h37_d2)
    obtain ⟨d', rfl⟩ := h37_d
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 37 * d' := by omega
    refine ih d' hd'_lt hd'_pos a' b' ?_
    push_cast at h1; linarith

private lemma mem_span_37_of_37_dvd_norm {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 37))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
    (hdvd : (37 : ℤ) ∣ (4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2)).num) :
    α ∈ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  have h4nr : 4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2) = (((2 * m + n * D) ^ 2 - D * n ^ 2 : ℤ) : ℚ) := by
    rw [hmn]; simp [omegaD]; ring
  rw [h4nr, Rat.num_intCast] at hdvd
  obtain ⟨h1, h2⟩ := dvd37_of_sq_sub_D_mul_sq hnot_sq hdvd
  obtain ⟨n', hn'⟩ := h2
  have hm_dvd : (37 : ℤ) ∣ 2 * m := by
    have : 2 * m = (2 * m + n * D) - n * D := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left ⟨n', hn'⟩ D)
  have h37_m : (37 : ℤ) ∣ m :=
    ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).dvd_mul.mp hm_dvd).resolve_left (by decide)
  obtain ⟨m', hm'⟩ := h37_m
  rw [Ideal.mem_span_singleton]
  let β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    ⟨(m' : QuadraticAlgebra ℚ (D : ℚ) 0) + (n' : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D,
      (mem_O_K_iff_exists_int hD_neg hD_fund _).mpr ⟨m', n', rfl⟩⟩
  refine ⟨β, ?_⟩
  ext1
  change (α.1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
    ((37 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m' : _) + (n' : _) * omegaD D)
  rw [hmn, hm', hn']; push_cast; ring

private lemma span_37_isPrime {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hnot_sq : ¬ IsSquare (D : ZMod 37)) :
    (Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨α, hα⟩ := htop
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (37 : ℚ) • ((m : _) + (n : _) * omegaD D) := by
      have h := congrArg Subtype.val hα
      change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((37 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
      rw [h, hmn]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    have him := congrArg QuadraticAlgebra.im h1
    have hre := congrArg QuadraticAlgebra.re h1
    simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
    rw [him] at hre
    simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
    have hm : (37 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((37 * m : ℤ) : ℚ) = 1)
    omega
  · intro x y hxy
    rw [Ideal.mem_span_singleton] at hxy
    obtain ⟨z, hz⟩ := hxy
    have hnr_int : ∀ u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0),
        ∃ k : ℤ, (4 * (u.1.re ^ 2 - (D : ℚ) * u.1.im ^ 2)) = (k : ℚ) := by
      intro u
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund u.1).mp u.2
      exact ⟨(2 * m + n * D) ^ 2 - D * n ^ 2, by rw [hmn]; simp [omegaD]; ring⟩
    obtain ⟨kx, hkx⟩ := hnr_int x
    obtain ⟨ky, hky⟩ := hnr_int y
    obtain ⟨kz, hkz⟩ := hnr_int z
    have hmul : ((kx * ky : ℤ) : ℚ) = ((4 * 1369 * kz : ℤ) : ℚ) := by
      have h1 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          (x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) * (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2) := by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
      have h2 : (x.1 * y.1) = (37 : ℚ) • z.1 := by
        have h := congrArg Subtype.val hz
        change x.1 * y.1 = ((37 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * z.1 at h
        rw [h]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      have h3 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          1369 * (z.1.re ^ 2 - (D : ℚ) * z.1.im ^ 2) := by
        rw [h2]; simp; ring
      push_cast
      linarith [show (kx : ℚ) * (ky : ℚ) = 16 * ((x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) *
          (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2)) by rw [← hkx, ← hky]; ring]
    have hmul_z : kx * ky = 4 * 1369 * kz := by exact_mod_cast hmul
    have h37_dvd : (37 : ℤ) ∣ kx * ky := ⟨4 * 37 * kz, by linarith⟩
    rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)).dvd_mul.mp h37_dvd with hx | hy
    · left; exact mem_span_37_of_37_dvd_norm hD_neg hD_fund hnot_sq x (by rw [hkx, Rat.num_intCast]; exact hx)
    · right; exact mem_span_37_of_37_dvd_norm hD_neg hD_fund hnot_sq y (by rw [hky, Rat.num_intCast]; exact hy)

private lemma exists_classGroup_rep_not_le_37 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 𝔞 = A ∧ ¬ (𝔞.1 ≤ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  suffices h : ∀ n : ℕ, ∀ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      Ideal.absNorm 𝔞.1 = n →
      ∃ 𝔟 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
        ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 ∧
          ¬ (𝔟.1 ≤ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) by
    exact h (Ideal.absNorm 𝔞.1) 𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 hn
    by_cases hle : 𝔞.1 ≤ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    · obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
      let 𝔟0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have h37_ne : ((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
        intro h0
        have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
        change (((37 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re = 0 at hre
        rw [QuadraticAlgebra.re_intCast] at hre; norm_num at hre
      have hmk_eq : ClassGroup.mk0 𝔟0 = ClassGroup.mk0 𝔞 := by
        rw [ClassGroup.mk0_eq_mk0_iff]
        refine ⟨((37 : ℤ) : 𝓞 _), 1, h37_ne, one_ne_zero, ?_⟩
        simp only [Ideal.span_singleton_one, Ideal.top_mul]; exact h𝔟_eq.symm
      have hnorm_pos : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
      have hnorm37 : 1 < Ideal.absNorm (Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
        by_contra hle1
        have hpos : 0 < Ideal.absNorm (Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h37_ne))
        have heq1 : Ideal.absNorm (Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 1 := by omega
        have htop := Ideal.absNorm_eq_one_iff.mp heq1
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        obtain ⟨α, hα⟩ := htop
        obtain ⟨m, k, hmk⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
        have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (37 : ℚ) • ((m : _) + (k : _) * omegaD D) := by
          have h := congrArg Subtype.val hα
          change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((37 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
          rw [h, hmk]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
        have him := congrArg QuadraticAlgebra.im h1
        have hre := congrArg QuadraticAlgebra.re h1
        simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
        rw [him] at hre
        simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
        have hm : (37 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((37 * m : ℤ) : ℚ) = 1)
        omega
      have hlt : Ideal.absNorm 𝔟0.1 < n := by
        rw [← hn, h𝔟_eq, map_mul]
        exact lt_mul_of_one_lt_left hnorm_pos hnorm37
      obtain ⟨𝔠, h𝔠_mk, h𝔠_not⟩ := ih (Ideal.absNorm 𝔟0.1) hlt 𝔟0 rfl
      exact ⟨𝔠, h𝔠_mk.trans hmk_eq, h𝔠_not⟩
    · exact ⟨𝔞, rfl, hle⟩

lemma nrd_algHom_B37 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    nrd (φ α) = α.re ^ 2 - (D : ℚ) * α.im ^ 2 := by
  have hδ : φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : B37) := by
    rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) by ext <;> simp]
    rw [AlgHom.commutes]; ext <;> simp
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
  have hα_decomp : φ α = (α.re : ℚ) • (1 : B37) + (α.im : ℚ) • φ ⟨0, 1⟩ := by
    have hdec : α = (α.re : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + (α.im : ℚ) • ⟨0, 1⟩ := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, map_one]
  rw [hα_decomp]
  have hnr : nrd ((α.re : ℚ) • (1 : B37) + (α.im : ℚ) • φ ⟨0, 1⟩) =
      α.re ^ 2 + α.im ^ 2 * nrd (φ ⟨0, 1⟩) := by
    simp [nrd_B37, hre_δ]; ring
  rw [hnr, hnrd_δ]; ring

lemma tau37_ne_clKAct37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X37 D) :
    tau37 D (clKAct37 hD_neg hD_fund A x) ≠ x := by
  intro hEq
  have hnot_sq : ¬ IsSquare (D : ZMod 37) := not_isSquare_zmod37_of_chiD_neg_one hD_fund hχ37
  have hA2 : A * A = 1 := by
    apply clKAct37_free hD_neg hD_fund (x := x)
    rw [clKAct37_mul]
    have hAx : clKAct37 hD_neg hD_fund A x = tau37 D x := by
      conv_rhs => rw [← hEq]; rw [tau37_invol]
    calc clKAct37 hD_neg hD_fund A (clKAct37 hD_neg hD_fund A x)
        = clKAct37 hD_neg hD_fund A (tau37 D x) := by rw [hAx]
      _ = tau37 D (clKAct37 hD_neg hD_fund A x) := clKAct37_tau37 hD_neg hD_fund A x
      _ = x := hEq
  obtain ⟨𝔞, rfl, h𝔞_not37⟩ := exists_classGroup_rep_not_le_37 hD_neg hD_fund A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have h𝔞2_princ : Submodule.IsPrincipal (𝔞.1 * 𝔞.1) := by
    have h1 : ClassGroup.mk0 (𝔞 * 𝔞) = 1 := by rw [map_mul]; exact hA2
    rwa [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨β, hβ_span⟩ := h𝔞2_princ
  have h𝔞2_eq : 𝔞.1 * 𝔞.1 = Ideal.span {β} := by
    simpa only [Ideal.submodule_span_eq] using hβ_span
  have hβ_not37 : β ∉ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro hmem
    have hle : 𝔞.1 * 𝔞.1 ≤ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
      rw [h𝔞2_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hp := span_37_isPrime hD_neg hD_fund hnot_sq
    rcases hp.mul_le.mp hle with h | h <;> exact h𝔞_not37 h
  rcases x with ⟨⟨i, φ⟩, hφ⟩
  rw [clKAct37_mk0] at hEq
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd37_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
  rw [idealAct37_eq_of_rep (x := ⟨(i, φ), hφ⟩) hD_neg hD_fund 𝔞.1 h𝔞_ne hg hL_eq hφ'] at hEq
  have hij : w37 j = i := congrArg (fun p : X37 D ↦ p.1.1) hEq
  have hhom : j37Conj.toAlgHom.comp ((conjB37 hg).toAlgHom.comp φ) = φ :=
    congrArg (fun p : X37 D ↦ p.1.2) hEq
  -- `g ∈ bimod37 j i` (with `i = w37 j`, so `nrdScale37 j i = 1` and `nrd g ∈ ℤ`)
  have hL_le : (L37 j).map (AddMonoidHom.mulRight g) ≤ L37 i := by
    rw [← hL_eq]
    exact idealProd37_le φ
      (fun γ z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) z hz) 𝔞.1
  have hg_bim : g ∈ bimod37 j i := by
    subst hij
    fin_cases j <;> dsimp only [w37, L37, bimod37] at hL_le ⊢
    · exact hL_le ⟨1, R1.one_mem, one_mul g⟩
    · exact (I12_37_mul_mem_I13_37_iff_mem_I23_37 g).mp fun a ha ↦ hL_le ⟨a, ha, rfl⟩
    · have hj : j37Conj g ∈ I23 := by
        rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro a ha
        have h1 : j37Conj a * g ∈ I12 := hL_le ⟨j37Conj a, j37Conj_mem_I13_37_iff.mpr ha, rfl⟩
        have h2 := j37Conj_mem_I13_37_iff.mpr h1
        rwa [j37Conj_mul, j37Conj_invol] at h2
      have := j37Conj_mem_star_I23_iff.mpr hj
      rwa [j37Conj_invol] at this
  have hscale_one : nrdScale37 j i = 1 := by
    subst hij; fin_cases j <;> rfl
  obtain ⟨n_g, hn_g⟩ := nrd_bimod37_int j i hg_bim
  rw [hscale_one, one_mul] at hn_g
  have hn_g_pos : 0 < n_g := by exact_mod_cast hn_g ▸ nrd_pos_B37 hg
  set r : ℕ := n_g.toNat
  have hr_eq : nrd g = (r : ℚ) := by
    rw [hn_g]; exact_mod_cast (Int.toNat_of_nonneg hn_g_pos.le).symm
  -- `j37 * g` commutes with `φ`, so `j37 * g = φ α`
  have hcomm : ∀ z, (j37 * g) * φ z = φ z * (j37 * g) := by
    intro z
    have hz := AlgHom.congr_fun hhom z
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      j37Conj_eq] at hz
    change j37 * (g * φ z * invB37 g) * invB37 j37 = φ z at hz
    symm
    calc φ z * (j37 * g)
        = (j37 * (g * φ z * invB37 g) * invB37 j37) * (j37 * g) := by rw [hz]
      _ = j37 * (g * φ z * invB37 g) * (invB37 j37 * j37) * g := by simp only [mul_assoc]
      _ = j37 * g * φ z * (invB37 g * g) := by
            rw [invB37_mul j37_ne_zero, mul_one]; simp only [mul_assoc]
      _ = (j37 * g) * φ z := by rw [invB37_mul hg, mul_one]
  obtain ⟨α, hα_eq⟩ := centralizer_K_in_B37 hD_neg φ (hcomm ⟨0, 1⟩)
  have hnrd_α : α.re ^ 2 - (D : ℚ) * α.im ^ 2 = 37 * (r : ℚ) := by
    rw [← nrd_algHom_B37 hD_neg φ α, hα_eq, nrd_mul_B37, nrd_j37, hr_eq]
  -- Compute `nrd (φ β) = r ^ 2` by squaring `idealProd37 φ (L37 i) 𝔞`
  have hL2_1 : idealProd37 φ (L37 i) (𝔞.1 * 𝔞.1) = (L37 i).map (AddMonoidHom.mulRight (φ β.1)) := by
    rw [h𝔞2_eq]
    exact idealProd37_span_singleton φ (L37 i)
      (fun γ z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) z hz) β
  have hL2_2 : idealProd37 φ (L37 i) (𝔞.1 * 𝔞.1) =
      (L37 i).map (AddMonoidHom.mulRight (j37Conj g * g)) := by
    let φ1 := (conjB37 hg).toAlgHom.comp φ
    have hφ1_eq : φ1 = j37Conj.toAlgHom.comp φ := by
      apply AlgHom.ext; intro z
      have hz := AlgHom.congr_fun hhom z
      have h1 := congrArg j37Conj hz
      change j37Conj (j37Conj (φ1 z)) = j37Conj (φ z) at h1
      rw [j37Conj_invol] at h1
      change φ1 z = j37Conj (φ z)
      exact h1
    have hL_φ1 : idealProd37 φ1 (L37 j) 𝔞.1 = (L37 i).map (AddMonoidHom.mulRight (j37Conj g)) := by
      rw [hφ1_eq]
      have hwi : w37 i = j := by rw [← hij, w37_invol]
      have h1 : idealProd37 (j37Conj.toAlgHom.comp φ) (L37 j) 𝔞.1 =
          (idealProd37 φ (L37 i) 𝔞.1).map j37Conj.toAddMonoidHom := by
        refine le_antisymm ?_ ?_
        · rw [idealProd37, AddSubgroup.closure_le]
          rintro _ ⟨z, hz, γ, hγ, rfl⟩
          refine ⟨j37Conj z * φ γ.1,
            AddSubgroup.subset_closure ⟨j37Conj z, (j37Conj_mem_L37_iff i z).mpr (by rwa [hwi]), γ, hγ, rfl⟩, ?_⟩
          change j37Conj (j37Conj z * φ γ.1) = z * j37Conj (φ γ.1)
          rw [j37Conj_mul, j37Conj_invol]
        · rintro _ ⟨w, hw, rfl⟩
          induction hw using AddSubgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨z, hz, γ, hγ, rfl⟩
            refine AddSubgroup.subset_closure ⟨j37Conj z, ?_, γ, hγ, ?_⟩
            · exact (j37Conj_mem_L37_iff j z).mpr (by rwa [hij])
            · change j37Conj (z * φ γ.1) = j37Conj z * j37Conj (φ γ.1)
              rw [j37Conj_mul]
          | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
          | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
          | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
      rw [h1, hL_eq]
      ext z; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨j37Conj a, (j37Conj_mem_L37_iff i a).mpr (by rwa [hwi]), ?_⟩
        change j37Conj a * j37Conj g = j37Conj (a * g)
        rw [j37Conj_mul]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨j37Conj a * g, ⟨j37Conj a, (j37Conj_mem_L37_iff j a).mpr (by rwa [hij]), rfl⟩, ?_⟩
        change j37Conj (j37Conj a * g) = a * j37Conj g
        rw [j37Conj_mul, j37Conj_invol]
    rw [← idealProd37_mul_ideal, hL_eq]
    have hmap : idealProd37 φ ((L37 j).map (AddMonoidHom.mulRight g)) 𝔞.1 =
        (idealProd37 φ1 (L37 j) 𝔞.1).map (AddMonoidHom.mulRight g) := by
      rw [show φ1 = (conjB37 hg).toAlgHom.comp φ from rfl, idealProd37_conjB37, AddSubgroup.map_map]
      ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
      constructor
      · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB37_mul hg, mul_one]⟩
      · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB37_mul hg, mul_one]
    rw [hmap, hL_φ1, AddSubgroup.map_map]
    congr 1; ext1 z; exact mul_assoc z (j37Conj g) g
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, Ideal.span_singleton_zero] at h𝔞2_eq
    exact mul_ne_zero h𝔞_ne h𝔞_ne h𝔞2_eq
  have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
    hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
  have hgg_ne : j37Conj g * g ≠ 0 := fun h0 ↦
    (mul_eq_zero_B37 h0).elim (fun hj0 ↦ hg (by rw [← j37Conj_invol g, hj0]; ext <;> simp [j37Conj])) hg
  obtain ⟨_, hpm⟩ := L37_map_mulRight_eq_iff hφβ_ne hgg_ne (hL2_1.symm.trans hL2_2)
  have hnrd_β : β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 = (r : ℚ) ^ 2 := by
    rw [← nrd_algHom_B37 hD_neg φ β.1]
    rcases hpm with h | h
    · rw [h, nrd_mul_B37, nrd_j37Conj, hr_eq]; ring
    · rw [h, show nrd (-(j37Conj g * g)) = nrd (j37Conj g * g) by simp [nrd_B37]; ring,
        nrd_mul_B37, nrd_j37Conj, hr_eq]; ring
  have hr_not37 : ¬ 37 ∣ r := by
    intro hdvd
    apply hβ_not37
    apply mem_span_37_of_37_dvd_norm hD_neg hD_fund hnot_sq β
    rw [hnrd_β]
    have h4r : (4 * (r : ℚ) ^ 2) = ((4 * (r : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
    rw [h4r, Rat.num_intCast]
    exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hdvd) two_ne_zero) 4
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
  have heq_int : a ^ 2 - D * b ^ 2 = 37 * (r : ℤ) * (d : ℤ) ^ 2 := by
    have hq : ((a ^ 2 - D * b ^ 2 : ℤ) : ℚ) = ((37 * (r : ℤ) * (d : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [← ha, ← hb]; linear_combination (d : ℚ) ^ 2 * hnrd_α
    exact_mod_cast hq
  exact not_sq_sub_D_mul_sq_eq_37_mul hnot_sq r hr_not37 d hd_pos a b heq_int

noncomputable def baseX37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) : X37 D :=
  let h := exists_base_emb_37 hD_neg hD_fund hχ37
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

def X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) : Set (X37 D) :=
  { x | ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37) = x }

noncomputable def clK_equiv_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃ X37Pos hD_neg hD_fund hχ37 :=
  Equiv.ofBijective
    (fun A ↦ ⟨clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37), ⟨A, rfl⟩⟩)
    ⟨fun A B hAB ↦ by
      have h1 : clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37) =
          clKAct37 hD_neg hD_fund B (baseX37 hD_neg hD_fund hχ37) := congrArg Subtype.val hAB
      have h2 : clKAct37 hD_neg hD_fund (A * B⁻¹) (baseX37 hD_neg hD_fund hχ37) =
          baseX37 hD_neg hD_fund hχ37 := by
        rw [clKAct37_mul, h1, ← clKAct37_mul, mul_inv_cancel, clKAct37_one]
      have h3 := clKAct37_free hD_neg hD_fund h2
      exact eq_of_mul_inv_eq_one h3,
     fun ⟨x, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

noncomputable def X37_equiv_sum_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    X37Pos hD_neg hD_fund hχ37 ⊕ X37Pos hD_neg hD_fund hχ37 ≃ X37 D :=
  Equiv.ofBijective
    (Sum.elim Subtype.val (fun x ↦ tau37 D x.1))
    ⟨by
      intro a b hab
      rcases a with ⟨xa, Aa, rfl⟩ | ⟨xa, Aa, rfl⟩ <;> rcases b with ⟨xb, Ab, rfl⟩ | ⟨xb, Ab, rfl⟩
      · exact congrArg Sum.inl (Subtype.ext hab)
      · exfalso
        dsimp only [Sum.elim] at hab
        have h1 : tau37 D (clKAct37 hD_neg hD_fund (Ab * Aa⁻¹) (baseX37 hD_neg hD_fund hχ37)) =
            baseX37 hD_neg hD_fund hχ37 := by
          rw [clKAct37_mul, ← clKAct37_tau37, ← hab, ← clKAct37_mul, mul_inv_cancel, clKAct37_one]
        exact tau37_ne_clKAct37 hD_neg hD_fund hχ37 _ _ h1
      · exfalso
        dsimp only [Sum.elim] at hab
        have h1 : tau37 D (clKAct37 hD_neg hD_fund (Aa * Ab⁻¹) (baseX37 hD_neg hD_fund hχ37)) =
            baseX37 hD_neg hD_fund hχ37 := by
          rw [clKAct37_mul, ← clKAct37_tau37, hab, ← clKAct37_mul, mul_inv_cancel, clKAct37_one]
        exact tau37_ne_clKAct37 hD_neg hD_fund hχ37 _ _ h1
      · exact congrArg Sum.inr (Subtype.ext (by
          have h : tau37 D (tau37 D (clKAct37 hD_neg hD_fund Aa (baseX37 hD_neg hD_fund hχ37))) =
              tau37 D (tau37 D (clKAct37 hD_neg hD_fund Ab (baseX37 hD_neg hD_fund hχ37))) :=
            congrArg (tau37 D) hab
          simpa only [tau37_invol] using h)),
     by
      intro y
      obtain ⟨A, hA | hA⟩ := clKAct37_or_tau37_transitive hD_neg hD_fund (baseX37 hD_neg hD_fund hχ37) y
      · exact ⟨Sum.inl ⟨y, A, hA⟩, rfl⟩
      · exact ⟨Sum.inr ⟨clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37), A, rfl⟩, hA⟩⟩

lemma finite_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (X37Pos hD_neg hD_fund hχ37).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (clK_equiv_X37Pos hD_neg hD_fund hχ37))

lemma finite_X37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    Finite (X37 D) := by
  have : Finite (X37Pos hD_neg hD_fund hχ37) := Set.finite_coe_iff.mp (finite_X37Pos hD_neg hD_fund hχ37)
  exact Finite.of_equiv _ (X37_equiv_sum_X37Pos hD_neg hD_fund hχ37)

lemma card_X37Pos_eq_classNumber {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (X37Pos hD_neg hD_fund hχ37).ncard =
      NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (clK_equiv_X37Pos hD_neg hD_fund hχ37),
    NumberField.classNumber, Nat.card_eq_fintype_card]

lemma not_dvd37_nrd_two_smul_of_idealProd37 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 37))
    {i j : Fin 3} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37} (hφ : φ (omegaD D) ∈ O37 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔞_not37 : ¬ (𝔞 ≤ Ideal.span {((37 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}))
    {g : B37} (hL_eq : idealProd37 φ (L37 i) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g)) :
    ∀ k : ℤ, nrd ((2 : ℚ) • g) = nrdScale37 j i * (k : ℚ) → ¬ (37 : ℤ) ∣ k := by
  intro k hk h37
  have hL_le : (L37 j).map (AddMonoidHom.mulRight g) ≤ L37 i := by
    rw [← hL_eq]
    exact idealProd37_le φ
      (fun γ z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have h2g : (2 : ℚ) • g ∈ bimod37 j i := two_smul_mem_bimod37_of_L37_mul_le i j hL_le
  have h2g_j : ((2 : ℚ) • g) * invB37 j37 ∈ bimod37 j (w37 i) :=
    mul_invB37_j37_mem_bimod37_of_dvd j i h2g hk h37
  apply h𝔞_not37
  intro γ hγ
  apply mem_span_37_of_37_dvd_norm hD_neg hD_fund hnot_sq γ
  let z : B37 := if i = 0 then 1 else (⟨-2, 0, 0, 0⟩ : B37)
  have hz_mem : z ∈ L37 i := by
    fin_cases i
    · exact R1.one_mem
    · exact ⟨![1, 0, 0, 0], by ext <;> simp [z, ofCoord_I12_37]⟩
    · exact ⟨![1, 0, 0, 0], by ext <;> simp [z, ofCoord_I13_37, ofCoord_I12_37, j37Conj]⟩
  have hzγ_mem : z * φ γ.1 ∈ (L37 j).map (AddMonoidHom.mulRight g) := by
    rw [← hL_eq]
    exact AddSubgroup.subset_closure ⟨z, hz_mem, γ, hγ, rfl⟩
  rcases hzγ_mem with ⟨a, ha, ha_eq⟩
  have h2zγ_j : (2 : ℚ) • (z * φ γ.1) * invB37 j37 ∈ bimod37 0 (w37 i) := by
    have ha_eq' : a * g = z * φ γ.1 := ha_eq
    have heq : (2 : ℚ) • (z * φ γ.1) * invB37 j37 = a * (((2 : ℚ) • g) * invB37 j37) := by
      rw [← ha_eq', ← Algebra.mul_smul_comm, mul_assoc]
    rw [heq]
    have ha_bim : a ∈ bimod37 0 j := by fin_cases j <;> exact ha
    exact bimod37_mul_bimod37_le 0 j (w37 i) ha_bim h2g_j
  obtain ⟨m, hm⟩ := nrd_bimod37_int 0 (w37 i) h2zγ_j
  have hnr_eq : nrd ((2 : ℚ) • (z * φ γ.1) * invB37 j37) =
      (4 * nrd z / 37) * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) := by
    rw [nrd_mul_B37, show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd z * nrd (φ γ.1) by
      rw [show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd (z * φ γ.1) by simp [nrd_B37]; ring, nrd_mul_B37]; ring]
    rw [nrd_algHom_B37 hD_neg φ γ.1, invB37_j37_eq,
      show nrd ((-1 / 37 : ℚ) • j37) = 1 / 37 by simp [nrd_B37, j37]; norm_num]
    ring
  have h4γ_int : ∃ t : ℤ, 4 * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) = (t : ℚ) := by
    obtain ⟨u, v, huv⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund γ.1).mp γ.2
    exact ⟨(2 * u + v * D) ^ 2 - D * v ^ 2, by rw [huv]; simp [omegaD]; ring⟩
  obtain ⟨t, ht⟩ := h4γ_int
  rw [ht, Rat.num_intCast]
  fin_cases i
  · have hz1 : z = 1 := rfl
    have hsc : nrd ((2 : ℚ) • (z * φ γ.1) * invB37 j37) = (m : ℚ) := by
      simpa [w37, nrdScale37] using hm
    rw [hz1] at hsc hnr_eq
    rw [show nrd (1 : B37) = 1 by simp [nrd_B37]] at hnr_eq
    have hq : ((t : ℤ) : ℚ) = ((37 * m : ℤ) : ℚ) := by push_cast; linarith
    exact ⟨m, by exact_mod_cast hq⟩
  · have hz2 : z = (⟨-2, 0, 0, 0⟩ : B37) := rfl
    have hsc : nrd ((2 : ℚ) • (z * φ γ.1) * invB37 j37) = 2 * (m : ℚ) := by
      simpa [w37, nrdScale37] using hm
    rw [hz2] at hsc hnr_eq
    rw [show nrd (⟨-2, 0, 0, 0⟩ : B37) = 4 by simp [nrd_B37]; norm_num] at hnr_eq
    have hq : ((4 * t : ℤ) : ℚ) = ((74 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : 4 * t = 74 * m := by exact_mod_cast hq
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 37 4 = 1)).dvd_of_dvd_mul_left
      ⟨2 * m, by linarith⟩
  · have hz2 : z = (⟨-2, 0, 0, 0⟩ : B37) := rfl
    have hsc : nrd ((2 : ℚ) • (z * φ γ.1) * invB37 j37) = 2 * (m : ℚ) := by
      simpa [w37, nrdScale37] using hm
    rw [hz2] at hsc hnr_eq
    rw [show nrd (⟨-2, 0, 0, 0⟩ : B37) = 4 by simp [nrd_B37]; norm_num] at hnr_eq
    have hq : ((4 * t : ℤ) : ℚ) = ((74 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : 4 * t = 74 * m := by exact_mod_cast hq
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 37 4 = 1)).dvd_of_dvd_mul_left
      ⟨2 * m, by linarith⟩

/-- For any two optimal embeddings `x₁, x₂ ∈ X37Pos` and any `b ∈ bimod37 x₁.1.1 x₂.1.1`,
the anti-intertwining part `c₂' = φ₁(ω) * b - b * φ₂(ω)` satisfies
`c₂' * invB37 j37 ∈ bimod37 x₁.1.1 (w37 x₂.1.1)`. -/
lemma antiIntertwine_mul_invB37_j37_mem_bimod37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {x₁ x₂ : X37 D}
    (hx₁ : x₁ ∈ X37Pos hD_neg hD_fund hχ37)
    (hx₂ : x₂ ∈ X37Pos hD_neg hD_fund hχ37)
    {b : B37} (hb : b ∈ bimod37 x₁.1.1 x₂.1.1) :
    (x₁.1.2 (omegaD D) * b - b * x₂.1.2 (omegaD D)) * invB37 j37 ∈ bimod37 x₁.1.1 (w37 x₂.1.1) := by
  have hnot_sq : ¬ IsSquare (D : ZMod 37) := not_isSquare_zmod37_of_chiD_neg_one hD_fund hχ37
  rcases x₁ with ⟨⟨i₁, φ₁⟩, hφ₁⟩
  rcases x₂ with ⟨⟨i₂, φ₂⟩, hφ₂⟩
  dsimp only at hb ⊢
  set c2' := φ₁ (omegaD D) * b - b * φ₂ (omegaD D)
  have hc2'_mem : c2' ∈ bimod37 i₁ i₂ :=
    (bimod37 i₁ i₂).sub_mem (O37_mul_bimod37 i₁ i₂ hφ₁ hb) (bimod37_mul_O37 i₁ i₂ hb hφ₂)
  obtain ⟨k, hk⟩ := nrd_bimod37_int i₁ i₂ hc2'_mem
  suffices h37 : (37 : ℤ) ∣ k from mul_invB37_j37_mem_bimod37_of_dvd i₁ i₂ hc2'_mem hk h37
  obtain ⟨A₁, hA₁⟩ := hx₁
  obtain ⟨A₂, hA₂⟩ := hx₂
  obtain ⟨𝔞₁, rfl, h𝔞₁_not37⟩ := exists_classGroup_rep_not_le_37 hD_neg hD_fund A₁
  obtain ⟨𝔞₂, rfl, h𝔞₂_not37⟩ := exists_classGroup_rep_not_le_37 hD_neg hD_fund A₂
  have h𝔞₁_ne : 𝔞₁.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₁.2
  have h𝔞₂_ne : 𝔞₂.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₂.2
  rcases hbase : baseX37 hD_neg hD_fund hχ37 with ⟨⟨i₀, φ₀⟩, hφ₀⟩
  rw [hbase, clKAct37_mk0] at hA₁ hA₂
  obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁'⟩ := idealProd37_rep hD_neg hD_fund i₀ φ₀ hφ₀ 𝔞₁.1 h𝔞₁_ne
  obtain ⟨j₂, g₂, hg₂, hL₂, hφ₂'⟩ := idealProd37_rep hD_neg hD_fund i₀ φ₀ hφ₀ 𝔞₂.1 h𝔞₂_ne
  rw [idealAct37_eq_of_rep (x := ⟨(i₀, φ₀), hφ₀⟩) hD_neg hD_fund 𝔞₁.1 h𝔞₁_ne hg₁ hL₁ hφ₁'] at hA₁
  rw [idealAct37_eq_of_rep (x := ⟨(i₀, φ₀), hφ₀⟩) hD_neg hD_fund 𝔞₂.1 h𝔞₂_ne hg₂ hL₂ hφ₂'] at hA₂
  have hj₁ : j₁ = i₁ := congrArg (fun p : X37 D ↦ p.1.1) hA₁
  have hj₂ : j₂ = i₂ := congrArg (fun p : X37 D ↦ p.1.1) hA₂
  have hu₁ : (conjB37 hg₁).toAlgHom.comp φ₀ = φ₁ := congrArg (fun p : X37 D ↦ p.1.2) hA₁
  have hu₂ : (conjB37 hg₂).toAlgHom.comp φ₀ = φ₂ := congrArg (fun p : X37 D ↦ p.1.2) hA₂
  subst hj₁; subst hj₂
  have hφ₁_eq : φ₁ (omegaD D) = g₁ * φ₀ (omegaD D) * invB37 g₁ := (AlgHom.congr_fun hu₁ (omegaD D)).symm
  have hφ₂_eq : φ₂ (omegaD D) = g₂ * φ₀ (omegaD D) * invB37 g₂ := (AlgHom.congr_fun hu₂ (omegaD D)).symm
  have hL₁_le : (L37 j₁).map (AddMonoidHom.mulRight g₁) ≤ L37 i₀ := by
    rw [← hL₁]; exact idealProd37_le φ₀
      (fun γ z hz ↦ (mul_mem_L37_iff i₀ _).mpr (algHom_mem_O37 hD_neg hD_fund i₀ φ₀ hφ₀ γ) z hz) 𝔞₁.1
  have hL₂_le : (L37 j₂).map (AddMonoidHom.mulRight g₂) ≤ L37 i₀ := by
    rw [← hL₂]; exact idealProd37_le φ₀
      (fun γ z hz ↦ (mul_mem_L37_iff i₀ _).mpr (algHom_mem_O37 hD_neg hD_fund i₀ φ₀ hφ₀ γ) z hz) 𝔞₂.1
  have h2g₁ : (2 : ℚ) • g₁ ∈ bimod37 j₁ i₀ := two_smul_mem_bimod37_of_L37_mul_le i₀ j₁ hL₁_le
  have h2g₂ : (2 : ℚ) • g₂ ∈ bimod37 j₂ i₀ := two_smul_mem_bimod37_of_L37_mul_le i₀ j₂ hL₂_le
  obtain ⟨m₁, hm₁⟩ := nrd_bimod37_int j₁ i₀ h2g₁
  obtain ⟨m₂, hm₂⟩ := nrd_bimod37_int j₂ i₀ h2g₂
  have hm₁_not37 : ¬ (37 : ℤ) ∣ m₁ :=
    not_dvd37_nrd_two_smul_of_idealProd37 hD_neg hD_fund hnot_sq hφ₀ h𝔞₁_not37 hL₁ m₁ hm₁
  have hm₂_not37 : ¬ (37 : ℤ) ∣ m₂ :=
    not_dvd37_nrd_two_smul_of_idealProd37 hD_neg hD_fund hnot_sq hφ₀ h𝔞₂_not37 hL₂ m₂ hm₂
  -- `y := star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂) ∈ O37 i₀`
  let y : B37 := star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂)
  have hy_O0 : y ∈ O37 i₀ := by
    have h1 := bimod37_mul_bimod37_le i₀ j₁ j₂ (star_mem_bimod37 j₁ i₀ h2g₁) hb
    have h2 := bimod37_mul_bimod37_le i₀ j₂ i₀ h1 h2g₂
    fin_cases i₀ <;> exact h2
  -- Key identity: `star ((2 : ℚ) • g₁) * c2' * ((2 : ℚ) • g₂) = φ₀(ω) * y - y * φ₀(ω)`
  have hkey : star ((2 : ℚ) • g₁) * c2' * ((2 : ℚ) • g₂) =
      φ₀ (omegaD D) * y - y * φ₀ (omegaD D) := by
    have hst1 : star ((2 : ℚ) • g₁) * g₁ = (2 * nrd g₁ : ℚ) • (1 : B37) := by
      ext <;> simp [nrd_B37] <;> ring
    have hinv1 : star ((2 : ℚ) • g₁) * (g₁ * φ₀ (omegaD D) * invB37 g₁) =
        φ₀ (omegaD D) * star ((2 : ℚ) • g₁) := by
      have hg₁_st : invB37 g₁ = (nrd g₁)⁻¹ • star g₁ := rfl
      have h2st : star ((2 : ℚ) • g₁) = (2 : ℚ) • star g₁ := by ext <;> simp
      have hmul : (nrd g₁)⁻¹ * (2 * nrd g₁) = 2 := by
        have hpos := ne_of_gt (nrd_pos_B37 hg₁)
        field_simp [hpos]
      rw [← mul_assoc, ← mul_assoc, hst1, smul_mul_assoc, one_mul, hg₁_st, mul_smul_comm,
        smul_mul_assoc, smul_smul, hmul, h2st, mul_smul_comm]
    have hinv2 : (g₂ * φ₀ (omegaD D) * invB37 g₂) * ((2 : ℚ) • g₂) =
        ((2 : ℚ) • g₂) * φ₀ (omegaD D) := by
      rw [mul_smul_comm, mul_assoc (g₂ * φ₀ (omegaD D)), invB37_mul hg₂, mul_one, smul_mul_assoc]
    dsimp only [c2', y]
    rw [hφ₁_eq, hφ₂_eq, mul_sub, sub_mul]
    have ht1 : star ((2 : ℚ) • g₁) * (g₁ * φ₀ (omegaD D) * invB37 g₁ * b) * ((2 : ℚ) • g₂) =
        φ₀ (omegaD D) * (star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂)) := by
      calc star ((2 : ℚ) • g₁) * (g₁ * φ₀ (omegaD D) * invB37 g₁ * b) * ((2 : ℚ) • g₂)
          = (star ((2 : ℚ) • g₁) * (g₁ * φ₀ (omegaD D) * invB37 g₁)) * b * ((2 : ℚ) • g₂) := by
            simp only [mul_assoc]
        _ = φ₀ (omegaD D) * star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂) := by rw [hinv1]
        _ = φ₀ (omegaD D) * (star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂)) := by simp only [mul_assoc]
    have ht2 : star ((2 : ℚ) • g₁) * (b * (g₂ * φ₀ (omegaD D) * invB37 g₂)) * ((2 : ℚ) • g₂) =
        star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂) * φ₀ (omegaD D) := by
      calc star ((2 : ℚ) • g₁) * (b * (g₂ * φ₀ (omegaD D) * invB37 g₂)) * ((2 : ℚ) • g₂)
          = star ((2 : ℚ) • g₁) * b * ((g₂ * φ₀ (omegaD D) * invB37 g₂) * ((2 : ℚ) • g₂)) := by
            simp only [mul_assoc]
        _ = star ((2 : ℚ) • g₁) * b * (((2 : ℚ) • g₂) * φ₀ (omegaD D)) := by rw [hinv2]
        _ = star ((2 : ℚ) • g₁) * b * ((2 : ℚ) • g₂) * φ₀ (omegaD D) := by simp only [mul_assoc]
    rw [ht1, ht2]
  have hcomm_j : (φ₀ (omegaD D) * y - y * φ₀ (omegaD D)) * invB37 j37 ∈ bimod37 i₀ (w37 i₀) :=
    commutator_mul_invB37_j37_mem_bimod37 i₀ hφ₀ hy_O0
  obtain ⟨t, ht⟩ := nrd_bimod37_int i₀ (w37 i₀) hcomm_j
  have hscale0 : nrdScale37 i₀ (w37 i₀) = 1 := by fin_cases i₀ <;> rfl
  rw [hscale0, one_mul] at ht
  have hnrd_eq : nrd ((φ₀ (omegaD D) * y - y * φ₀ (omegaD D)) * invB37 j37) =
      (nrdScale37 j₁ i₀ * nrdScale37 j₁ j₂ * nrdScale37 j₂ i₀) * (m₁ : ℚ) * (k : ℚ) * (m₂ : ℚ) / 37 := by
    rw [← hkey, nrd_mul_B37, nrd_mul_B37, nrd_mul_B37, nrd_star_B37, hm₁, hk, hm₂,
      invB37_j37_eq, show nrd ((-1 / 37 : ℚ) • j37) = 1 / 37 by simp [nrd_B37, j37]; norm_num]
    ring
  have hS_pow2 : ∃ e : ℕ, nrdScale37 j₁ i₀ * nrdScale37 j₁ j₂ * nrdScale37 j₂ i₀ = ((2 ^ e : ℕ) : ℚ) := by
    have hsc : ∀ a b : Fin 3, nrdScale37 a b = 1 ∨ nrdScale37 a b = 2 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [nrdScale37]
    rcases hsc j₁ i₀ with h1 | h1 <;> rcases hsc j₁ j₂ with h2 | h2 <;> rcases hsc j₂ i₀ with h3 | h3
    · exact ⟨0, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨1, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨1, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨2, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨1, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨2, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨2, by rw [h1, h2, h3]; norm_num⟩
    · exact ⟨3, by rw [h1, h2, h3]; norm_num⟩
  obtain ⟨e, he⟩ := hS_pow2
  rw [he] at hnrd_eq
  have hq : (((2 ^ e : ℤ) * m₁ * k * m₂ : ℤ) : ℚ) = ((37 * t : ℤ) : ℚ) := by
    push_cast at hnrd_eq ⊢; linarith
  have hz : (2 ^ e : ℤ) * m₁ * k * m₂ = 37 * t := by exact_mod_cast hq
  have hp37 : Prime (37 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)
  have h37_prod : (37 : ℤ) ∣ ((2 ^ e : ℤ) * m₁ * k) * m₂ := ⟨t, hz⟩
  have h37_1 : (37 : ℤ) ∣ (2 ^ e : ℤ) * m₁ * k := (hp37.dvd_mul.mp h37_prod).resolve_right hm₂_not37
  have h37_2 : (37 : ℤ) ∣ (2 ^ e : ℤ) * m₁ ∨ (37 : ℤ) ∣ k := hp37.dvd_mul.mp h37_1
  refine h37_2.resolve_left fun h ↦ ?_
  rcases hp37.dvd_mul.mp h with h2 | hm1
  · have h37_2 : (37 : ℤ) ∣ 2 := hp37.dvd_of_dvd_pow h2
    omega
  · exact hm₁_not37 hm1

/-- `tau37 (conjX37 x)` lies in `X37Pos` for every `x ∈ X37Pos`. -/
lemma tau37_conjX37_mem_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {x : X37 D} (hx : x ∈ X37Pos hD_neg hD_fund hχ37) :
    tau37 D (conjX37 D x) ∈ X37Pos hD_neg hD_fund hχ37 := by
  obtain ⟨s, hs⟩ := (X37_equiv_sum_X37Pos hD_neg hD_fund hχ37).surjective (conjX37 D x)
  rcases s with y | y
  · exfalso
    have hconj_pos : conjX37 D x ∈ X37Pos hD_neg hD_fund hχ37 := by
      have : y.1 = conjX37 D x := hs
      rw [← this]; exact y.2
    rcases x with ⟨⟨i₀, φ₀⟩, hφ₀⟩
    have h1_mem : (1 : B37) ∈ bimod37 i₀ i₀ := by
      fin_cases i₀
      · exact R1.one_mem
      · exact R2.one_mem
      · exact R3.one_mem
    have hanti := antiIntertwine_mul_invB37_j37_mem_bimod37 hD_neg hD_fund hχ37 hx hconj_pos h1_mem
    have hdiff : φ₀ (omegaD D) * 1 - 1 * (φ₀.comp (conjK D)) (omegaD D) = φ₀ ⟨0, 1⟩ := by
      rw [mul_one, one_mul, AlgHom.comp_apply, conjK_omegaD, ← map_sub]
      congr 1; ext <;> simp [omegaD] <;> ring
    have hanti' : φ₀ ⟨0, 1⟩ * invB37 j37 ∈ bimod37 i₀ (w37 i₀) := by
      rw [← hdiff]; exact hanti
    obtain ⟨m, hm⟩ := nrd_bimod37_int i₀ (w37 i₀) hanti'
    have hsc : nrdScale37 i₀ (w37 i₀) = 1 := by fin_cases i₀ <;> rfl
    rw [hsc, one_mul] at hm
    have hnrd_δ : nrd (φ₀ ⟨0, 1⟩) = -(D : ℚ) := by rw [nrd_algHom_B37 hD_neg φ₀ ⟨0, 1⟩]; simp
    have hq : (-(D : ℚ)) / 37 = (m : ℚ) := by
      rw [← hm, nrd_mul_B37, hnrd_δ, invB37_j37_eq,
        show nrd ((-1 / 37 : ℚ) • j37) = 1 / 37 by simp [nrd_B37, j37]; norm_num]; ring
    have hD_dvd : (37 : ℤ) ∣ D := ⟨-m, by exact_mod_cast (by push_cast; linarith : (D : ℚ) = ((37 * (-m) : ℤ) : ℚ))⟩
    have h37_zero : (D : ZMod 37) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 37).mpr hD_dvd
    exact not_isSquare_zmod37_of_chiD_neg_one hD_fund hχ37 (h37_zero ▸ ⟨0, by simp⟩)
  · have hy_eq : tau37 D y.1 = conjX37 D x := hs
    rw [← hy_eq, tau37_invol]
    exact y.2

lemma card_X37_ord_eq_two_mul_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) (i : Fin 3) :
    { x : X37 D | x.1.1 = i }.ncard =
      2 * { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i }.ncard := by
  have : Finite (X37 D) := finite_X37 hD_neg hD_fund hχ37
  have hconj_not_pos : ∀ x ∈ X37Pos hD_neg hD_fund hχ37, conjX37 D x ∉ X37Pos hD_neg hD_fund hχ37 := by
    intro x hx hc
    have h1 := tau37_conjX37_mem_X37Pos hD_neg hD_fund hχ37 hx
    obtain ⟨A1, hA1⟩ := hc
    obtain ⟨A2, hA2⟩ := h1
    have h2 : tau37 D (clKAct37 hD_neg hD_fund (A1 * A2⁻¹) (baseX37 hD_neg hD_fund hχ37)) =
        baseX37 hD_neg hD_fund hχ37 := by
      rw [clKAct37_mul, ← clKAct37_tau37, hA1, ← hA2, ← clKAct37_mul, mul_inv_cancel, clKAct37_one]
    exact tau37_ne_clKAct37 hD_neg hD_fund hχ37 _ _ h2
  have hconj_pos_of_not : ∀ x, x ∉ X37Pos hD_neg hD_fund hχ37 → conjX37 D x ∈ X37Pos hD_neg hD_fund hχ37 := by
    intro x hx
    obtain ⟨s, hs⟩ := (X37_equiv_sum_X37Pos hD_neg hD_fund hχ37).surjective x
    rcases s with y | y
    · exfalso; exact hx (hs ▸ y.2)
    · have hy : tau37 D y.1 = x := hs
      rw [← hy]
      have hcomm : conjX37 D (tau37 D y.1) = tau37 D (conjX37 D y.1) := by
        rcases y.1 with ⟨⟨j, φ⟩, hφ⟩
        apply X37.ext rfl; apply AlgHom.ext; intro α; rfl
      rw [hcomm]
      exact tau37_conjX37_mem_X37Pos hD_neg hD_fund hχ37 y.2
  have hdisj : Disjoint { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i }
      { x : X37 D | x ∉ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i } :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1 hx1.1
  have hunion : { x : X37 D | x.1.1 = i } =
      { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i } ∪
      { x : X37 D | x ∉ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i } := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have heq : { x : X37 D | x ∉ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i }.ncard =
      { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i }.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun ⟨x, hx, hi⟩ ↦ ⟨conjX37 D x, hconj_pos_of_not x hx, hi⟩
        invFun := fun ⟨x, hx, hi⟩ ↦ ⟨conjX37 D x, hconj_not_pos x hx, hi⟩
        left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (conjX37_invol D x)
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (conjX37_invol D x) }
  omega

lemma card_X37_ord_eq_embSet {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    { x : X37 D | x.1.1 = 0 }.ncard = embA D ∧
    { x : X37 D | x.1.1 = 1 }.ncard = embC D ∧
    { x : X37 D | x.1.1 = 2 }.ncard = embC D := by
  have : Finite (X37 D) := finite_X37 hD_neg hD_fund hχ37
  have hbij : ∀ (i : Fin 3) (b : Fin 4 → B37)
      (hmem : ∀ q, q ∈ O37 i ↔ ∃ v, ofCoord b v = q)
      (hinj : Function.Injective (ofCoord b)),
      { x : X37 D | x.1.1 = i }.ncard = (embSet b D).ncard := by
    intro i b hmem hinj
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have hto : ∀ x : { x : X37 D | x.1.1 = i },
        ∃ v : Fin 4 → ℤ, ofCoord b v = x.1.1.2 (omegaD D) := by
      rintro ⟨⟨⟨j, φ⟩, hφ⟩, rfl⟩
      exact (hmem _).mp hφ
    refine Nat.card_congr (Equiv.ofBijective
      (fun x ↦ ⟨(hto x).choose, by
        have hv := (hto x).choose_spec
        rcases x with ⟨⟨⟨j, φ⟩, hφ⟩, rfl⟩
        change ofCoord b _ * ofCoord b _ - (D : ℚ) • ofCoord b _ +
          (((D ^ 2 - D) / 4 : ℚ) : B37) = 0
        rw [hv]
        have hsq := congrArg φ (omegaD_sq D)
        rw [map_add, map_sub, map_mul, map_smul, map_zero] at hsq
        have hconst : φ ⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩ = (((D ^ 2 - D) / 4 : ℚ) : B37) := by
          have h1 : (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
              algebraMap ℚ _ (((D ^ 2 - D) / 4 : ℚ)) := by
            ext
            · simp only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
                QuadraticAlgebra.re_one, smul_eq_mul, mul_one]; push_cast; rfl
            · simp only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul,
                QuadraticAlgebra.im_one, smul_eq_mul, mul_zero]
          rw [h1, AlgHom.commutes]; ext <;> simp
        rwa [hconst] at hsq⟩)
      ⟨by
        rintro ⟨⟨⟨j1, φ1⟩, hφ1⟩, h1⟩ ⟨⟨⟨j2, φ2⟩, hφ2⟩, h2⟩ heq
        have h12 : j1 = j2 := h1.trans h2.symm
        subst h12
        have hv : (hto ⟨⟨⟨j1, φ1⟩, hφ1⟩, h1⟩).choose = (hto ⟨⟨⟨j1, φ2⟩, hφ2⟩, h2⟩).choose :=
          congrArg Subtype.val heq
        have hω : φ1 (omegaD D) = φ2 (omegaD D) := by
          rw [← (hto ⟨⟨⟨j1, φ1⟩, hφ1⟩, h1⟩).choose_spec, ← (hto ⟨⟨⟨j1, φ2⟩, hφ2⟩, h2⟩).choose_spec, hv]
        have hδ : φ1 ⟨0, 1⟩ = φ2 ⟨0, 1⟩ := by
          have h1 : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℚ) • omegaD D - (D : ℚ) • 1 := by
            ext <;> simp [omegaD]; ring
          rw [h1, map_sub, map_smul, map_smul, map_one, map_sub, map_smul, map_smul, map_one, hω]
        apply Subtype.ext; refine X37.ext rfl ?_; apply AlgHom.ext; intro α
        have hdec : α = (α.re : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + (α.im : ℚ) • ⟨0, 1⟩ := by
          ext <;> simp
        rw [hdec, map_add, map_smul, map_smul, map_one, map_add, map_smul, map_smul, map_one, hδ],
       by
        rintro ⟨v, hv⟩
        let w : B37 := ofCoord b v
        have hw_root : 2 * w.re = (D : ℚ) ∧ nrd w = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 :=
          (root_iff w (Int.cast_lt_zero.mpr hD_neg)).mp hv
        let δ : B37 := (2 : ℚ) • w - (D : ℚ) • (1 : B37)
        have hδ_re : δ.re = 0 := by simp [δ, hw_root.1]
        have hδ_nrd : nrd δ = -(D : ℚ) := by
          have h1 : nrd δ = 4 * nrd w - 4 * (D : ℚ) * w.re + (D : ℚ) ^ 2 := by
            simp [δ, nrd_B37]; ring
          rw [h1, hw_root.2, show 4 * (D : ℚ) * w.re = 2 * (D : ℚ) * (2 * w.re) by ring, hw_root.1]
          ring
        have hδ_sq : δ * δ = ((D : ℚ) : B37) := by
          have hmul := self_mul_star_B37 δ
          have hst : star δ = -δ := by ext <;> simp [hδ_re]
          rw [hst, mul_neg, hδ_nrd] at hmul
          have : δ * δ = -(⟨-(D : ℚ), 0, 0, 0⟩ : B37) := neg_eq_iff_eq_neg.mp hmul
          rw [this]; ext <;> simp
        let φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37 := algHomOfSq δ hδ_sq
        have hφ_ω : φ (omegaD D) = w := by
          change ((D : ℚ) / 2 : ℚ) • (1 : B37) + (1 / 2 : ℚ) • δ = w
          dsimp only [δ]; ext <;> simp; ring
        have hφ_mem : φ (omegaD D) ∈ O37 i := by rw [hφ_ω]; exact (hmem w).mpr ⟨v, rfl⟩
        refine ⟨⟨⟨⟨i, φ⟩, hφ_mem⟩, rfl⟩, Subtype.ext ?_⟩
        apply hinj
        rw [(hto ⟨⟨⟨i, φ⟩, hφ_mem⟩, rfl⟩).choose_spec]
        exact hφ_ω⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [embA]; exact hbij 0 basisR1 (fun _ ↦ Iff.rfl) ofCoord_R1_37_injective
  · rw [embC]; exact hbij 1 basisR2 (fun _ ↦ Iff.rfl) ofCoord_R2_37_injective
  · have h23 : { x : X37 D | x.1.1 = 2 }.ncard = { x : X37 D | x.1.1 = 1 }.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨tau37 D x, by change w37 x.1.1 = 1; rw [hx]; rfl⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨tau37 D x, by change w37 x.1.1 = 2; rw [hx]; rfl⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (tau37_invol D x)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (tau37_invol D x) }
    rw [h23, embC]; exact hbij 1 basisR2 (fun _ ↦ Iff.rfl) ofCoord_R2_37_injective

lemma card_X37Pos_ord_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }.ncard : ℚ) = (embA D : ℚ) / 2) ∧
    (({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }.ncard : ℚ) = (embC D : ℚ) / 2) ∧
    (({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 }.ncard : ℚ) = (embC D : ℚ) / 2) := by
  obtain ⟨h0, h1, h2⟩ := card_X37_ord_eq_embSet hD_neg hD_fund hχ37
  have hc0 := card_X37_ord_eq_two_mul_X37Pos hD_neg hD_fund hχ37 0
  have hc1 := card_X37_ord_eq_two_mul_X37Pos hD_neg hD_fund hχ37 1
  have hc2 := card_X37_ord_eq_two_mul_X37Pos hD_neg hD_fund hχ37 2
  refine ⟨?_, ?_, ?_⟩
  · have : (embA D : ℚ) = 2 * ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }.ncard : ℚ) := by
      exact_mod_cast (h0.symm.trans hc0)
    linarith
  · have : (embC D : ℚ) = 2 * ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }.ncard : ℚ) := by
      exact_mod_cast (h1.symm.trans hc1)
    linarith
  · have : (embC D : ℚ) = 2 * ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 }.ncard : ℚ) := by
      exact_mod_cast (h2.symm.trans hc2)
    linarith

lemma embA_div2_add_embC {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (embA D : ℚ) / 2 + (embC D : ℚ) / 2 + (embC D : ℚ) / 2 =
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℚ) := by
  obtain ⟨h0, h1, h2⟩ := card_X37Pos_ord_eq hD_neg hD_fund hχ37
  have hsum_q : (({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }.ncard : ℚ) +
      { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }.ncard +
      { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 }.ncard) =
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℚ) := by
    rw [← card_X37Pos_eq_classNumber hD_neg hD_fund hχ37]
    have : Finite (X37 D) := finite_X37 hD_neg hD_fund hχ37
    have hpart : X37Pos hD_neg hD_fund hχ37 =
        ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 } ∪
         { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }) ∪
         { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 } := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rcases Fin.eq_zero_or_eq_succ x.1.1 with h0 | ⟨j, hj⟩
        · exact Or.inl (Or.inl ⟨hx, h0⟩)
        · rcases Fin.eq_zero_or_eq_succ j with h1 | ⟨k, hk⟩
          · exact Or.inl (Or.inr ⟨hx, by rw [hj, h1]; rfl⟩)
          · have hk0 : k = 0 := Fin.eq_zero k
            exact Or.inr ⟨hx, by rw [hj, hk, hk0]; rfl⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd01 : Disjoint { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 } :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        have h01 : (0 : Fin 3) = 1 := h1.2.symm.trans h2.2
        exact absurd h01 (by decide)
    have hd012 : Disjoint ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 } ∪
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 })
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 } :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact absurd (h1.2.symm.trans h2.2) (by decide)
        · exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hsum : (X37Pos hD_neg hD_fund hχ37).ncard =
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }.ncard +
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }.ncard +
        { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 }.ncard := by
      conv_lhs => rw [hpart]
      rw [Set.ncard_union_eq hd012 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _)]
    exact_mod_cast hsum.symm
  linarith



/-- **Eichler's embedding count formula at level 37 for all negative fundamental discriminants `D`**:
for every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`,
`embA D + 2 * embC D = 2 * h(ℚ(√D))`. -/
theorem eichler_count_37_allD {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    embA D + 2 * embC D = 2 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  have h := embA_div2_add_embC hD_neg hD_fund hχ37
  have hq : ((embA D + 2 * embC D : ℕ) : ℚ) =
      ((2 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hq


lemma coeff37_zero_grossTheta_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    coeff37 0 (grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2)) =
      grossTraceRHS 37 hD_fund 0 := by
  rw [grossTheta, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm]
  simp only [Nat.cast_zero, mul_zero, gramA.representationNumber_lattice_zero,
    gramB.representationNumber_lattice_zero, gramC.representationNumber_lattice_zero,
    gramD.representationNumber_lattice_zero, Nat.cast_one, smul_eq_mul, mul_one]
  rw [grossTraceRHS, ite_eq_left rfl]
  have hsum : ((embA D : ℚ) / 2 + (embC D : ℚ) / 2 + (embC D : ℚ) / 2 : ℂ) =
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) := by
    exact_mod_cast embA_div2_add_embC hD_neg hD_fund hχ37
  have hconst : thetaKConstTerm hD_fund =
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) / 2 := by
    have h1 : ((NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) =
        -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 :=
      GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    have h2 := card_units_O_K_eq_two hD_neg hD_fund hχ37
    rw [h2] at h1
    change -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 = _
    rw [← h1]; norm_num
  rw [hconst]
  have hrat : (((((embA D : ℚ) / 2) ^ 2 / 2 : ℚ) : ℂ) +
      (((embA D : ℚ) / 2 * ((embC D : ℚ) / 2 + (embC D : ℚ) / 2) : ℚ) : ℂ) +
      (((((embC D : ℚ) / 2) ^ 2 + ((embC D : ℚ) / 2) ^ 2) / 2 : ℚ) : ℂ) +
      (((embC D : ℚ) / 2 * ((embC D : ℚ) / 2) : ℚ) : ℂ)) =
      (((embA D : ℚ) / 2 + (embC D : ℚ) / 2 + (embC D : ℚ) / 2 : ℂ)) ^ 2 / 2 := by
    push_cast; ring
  rw [hrat, hsum]; ring

lemma repNum_eq_ncard_of_basis37 (c : Gram37)
    (b : Fin 4 → B37) (hb_inj : Function.Injective (ofCoord b))
    (M : AddSubgroup B37) (hM : ∀ q, q ∈ M ↔ ∃ v, ofCoord b v = q)
    (s : ℚ) (hs_ne : s ≠ 0)
    (hs : ∀ v : Fin 4 → ℤ, ((2 / s) * nrd (ofCoord b v) : ℚ) = ((dotProduct (Matrix.vecMul v c.G) v : ℤ) : ℚ))
    (m : ℕ) :
    c.lattice.representationNumber (2 * m) =
      { q : B37 | q ∈ M ∧ nrd q = s * (m : ℚ) }.ncard := by
  rw [TauCeti.IntegralLattice.representationNumber_def]
  let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv c.G c.symm
  refine Set.ncard_congr (fun v _ ↦ ofCoord b (e.symm v)) ?_ ?_ ?_
  · intro v hv
    let x := e.symm v
    have hx_eq : (v : Fin 4 → ℚ) = fun j ↦ (x j : ℚ) := by
      have hve := congrArg (fun z : c.lattice ↦ (z : Fin 4 → ℚ)) (e.apply_symm_apply v)
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply] at hve
      exact hve.symm
    have hnv : c.lattice.norm (v : Fin 4 → ℚ) = 2 * (m : ℚ) := hv
    rw [show c.lattice.norm (v : Fin 4 → ℚ) = ((2 / s) * nrd (ofCoord b x) : ℚ) by
      change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm).norm
        (v : Fin 4 → ℚ) = _
      rw [hx_eq, TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hs x]] at hnv
    refine ⟨(hM _).mpr ⟨x, rfl⟩, ?_⟩
    have hmul := congrArg (s / 2 * ·) hnv
    field_simp [hs_ne] at hmul; linarith
  · intro v₁ v₂ _ _ h
    have hx := hb_inj h
    have hx' := congrArg e hx
    rw [e.apply_symm_apply v₁, e.apply_symm_apply v₂] at hx'
    exact hx'
  · rintro q ⟨hqM, hqnrd⟩
    obtain ⟨x, rfl⟩ := (hM q).mp hqM
    refine ⟨e x, ?_, congrArg (ofCoord b) (e.symm_apply_apply x)⟩
    change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm).norm
      (e x : Fin 4 → ℚ) = 2 * (m : ℚ)
    rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
      TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hs x, hqnrd]
    field_simp [hs_ne]

lemma bimod37_repNum_eq (i j : Fin 3) (m : ℕ) :
    { q : B37 | q ∈ bimod37 i j ∧ nrd q = nrdScale37 i j * (m : ℚ) }.ncard =
      match i, j with
      | 0, 0 => gramA.lattice.representationNumber (2 * m)
      | 0, 1 => gramB.lattice.representationNumber (2 * m)
      | 0, 2 => gramB.lattice.representationNumber (2 * m)
      | 1, 0 => gramB.lattice.representationNumber (2 * m)
      | 1, 1 => gramC.lattice.representationNumber (2 * m)
      | 1, 2 => gramD.lattice.representationNumber (2 * m)
      | 2, 0 => gramB.lattice.representationNumber (2 * m)
      | 2, 1 => gramD.lattice.representationNumber (2 * m)
      | 2, 2 => gramC.lattice.representationNumber (2 * m) := by
  have hstar : ∀ (M M' : AddSubgroup B37), (M' : Set B37) = star '' (M : Set B37) → ∀ (s : ℚ),
      { q : B37 | q ∈ M' ∧ nrd q = s }.ncard =
      { q : B37 | q ∈ M ∧ nrd q = s }.ncard := by
    intro M M' hM' s
    have hmem : ∀ q, q ∈ M' ↔ ∃ x ∈ M, star x = q := fun q ↦ by
      rw [← SetLike.mem_coe, hM']; rfl
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun ⟨q, hqM, hqn⟩ ↦ ⟨star q, by
          rcases (hmem q).mp hqM with ⟨x, hx, hxq⟩
          have : star q = x := by rw [← hxq]; exact star_star x
          rw [this]; exact hx, by rwa [nrd_star_B37]⟩
        invFun := fun ⟨x, hx, hxn⟩ ↦ ⟨star x, (hmem _).mpr ⟨x, hx, rfl⟩, by rwa [nrd_star_B37]⟩
        left_inv := fun ⟨q, _, _⟩ ↦ Subtype.ext (star_star q)
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (star_star x) }
  have hA : ∀ v : Fin 4 → ℤ, ((2 / (1 : ℚ)) * nrd (ofCoord basisR1 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramA.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_R1, gramA, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  have hB12 : ∀ v : Fin 4 → ℤ, ((2 / (2 : ℚ)) * nrd (ofCoord basisI12_37 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramB.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_I12_37, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  have hB13 : ∀ v : Fin 4 → ℤ, ((2 / (2 : ℚ)) * nrd (ofCoord basisI13_37 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramB.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_I13_37, ofCoord_I12_37, j37Conj, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  have hC2 : ∀ v : Fin 4 → ℤ, ((2 / (1 : ℚ)) * nrd (ofCoord basisR2 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramC.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_R2, gramC, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  have hC3 : ∀ v : Fin 4 → ℤ, ((2 / (1 : ℚ)) * nrd (ofCoord basisR3 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramC.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_R3, ofCoord_R2, j37Conj, gramC, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  have hD : ∀ v : Fin 4 → ℤ, ((2 / (1 : ℚ)) * nrd (ofCoord basisI23_37 v) : ℚ) =
      ((dotProduct (Matrix.vecMul v gramD.G) v : ℤ) : ℚ) := fun v ↦ by
    simp [nrd_B37, ofCoord_I23_37, gramD, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
  fin_cases i <;> fin_cases j <;> dsimp only [bimod37, nrdScale37]
  · exact (repNum_eq_ncard_of_basis37 gramA basisR1 ofCoord_R1_37_injective R1.toAddSubgroup
      (fun _ ↦ Iff.rfl) 1 one_ne_zero hA m).symm
  · exact (repNum_eq_ncard_of_basis37 gramB basisI12_37 ofCoord_I12_37_injective I12
      (fun _ ↦ Iff.rfl) 2 two_ne_zero hB12 m).symm
  · exact (repNum_eq_ncard_of_basis37 gramB basisI13_37 ofCoord_I13_37_injective I13
      (fun _ ↦ Iff.rfl) 2 two_ne_zero hB13 m).symm
  · rw [hstar I12 I21_37 rfl]
    exact (repNum_eq_ncard_of_basis37 gramB basisI12_37 ofCoord_I12_37_injective I12
      (fun _ ↦ Iff.rfl) 2 two_ne_zero hB12 m).symm
  · exact (repNum_eq_ncard_of_basis37 gramC basisR2 ofCoord_R2_37_injective R2.toAddSubgroup
      (fun _ ↦ Iff.rfl) 1 one_ne_zero hC2 m).symm
  · exact (repNum_eq_ncard_of_basis37 gramD basisI23_37 ofCoord_I23_37_injective I23
      (fun _ ↦ Iff.rfl) 1 one_ne_zero hD m).symm
  · rw [hstar I13 I31_37 rfl]
    exact (repNum_eq_ncard_of_basis37 gramB basisI13_37 ofCoord_I13_37_injective I13
      (fun _ ↦ Iff.rfl) 2 two_ne_zero hB13 m).symm
  · rw [hstar I23 I32_37 rfl]
    exact (repNum_eq_ncard_of_basis37 gramD basisI23_37 ofCoord_I23_37_injective I23
      (fun _ ↦ Iff.rfl) 1 one_ne_zero hD m).symm
  · exact (repNum_eq_ncard_of_basis37 gramC basisR3 ofCoord_R3_37_injective R3.toAddSubgroup
      (fun _ ↦ Iff.rfl) 1 one_ne_zero hC3 m).symm

lemma coeff37_eq_sum_X37Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) (m : ℕ) :
    coeff37 m (grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2)) =
      (1 / 2 : ℂ) * ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ({ b : B37 | b ∈ bimod37 x₁.1.1 x₂.1.1 ∧
            nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ) }.ncard : ℂ) := by
  classical
  set S := (finite_X37Pos hD_neg hD_fund hχ37).toFinset
  have hS_i : ∀ i : Fin 3, (S.filter (fun x : X37 D ↦ x.1.1 = i)).card =
      { x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = i }.ncard := by
    intro i
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [S]
  have hsplit : ∀ f : Fin 3 → ℂ,
      ∑ x ∈ S, f x.1.1 =
        ((S.filter (fun x : X37 D ↦ x.1.1 = 0)).card : ℂ) * f 0 +
        ((S.filter (fun x : X37 D ↦ x.1.1 = 1)).card : ℂ) * f 1 +
        ((S.filter (fun x : X37 D ↦ x.1.1 = 2)).card : ℂ) * f 2 := by
    intro f
    have h1 := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin 3)))
      (g := fun x : X37 D ↦ x.1.1) (f := fun x : X37 D ↦ f x.1.1) (fun _ _ ↦ Finset.mem_univ _)
    have hfib : ∀ i : Fin 3, ∑ x ∈ S.filter (fun x : X37 D ↦ x.1.1 = i), f x.1.1 =
        ((S.filter (fun x : X37 D ↦ x.1.1 = i)).card : ℂ) * f i := by
      intro i
      rw [Finset.sum_congr rfl (fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2),
        Finset.sum_const, nsmul_eq_mul]
    rw [← h1, Fin.sum_univ_three, hfib 0, hfib 1, hfib 2]
  have hinner : ∀ x₁ : X37 D,
      ∑ x₂ ∈ S, ({ b : B37 | b ∈ bimod37 x₁.1.1 x₂.1.1 ∧
        nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ) }.ncard : ℂ) =
      ((S.filter (fun x : X37 D ↦ x.1.1 = 0)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 x₁.1.1 0 ∧ nrd b = nrdScale37 x₁.1.1 0 * (m : ℚ) }.ncard : ℂ) +
      ((S.filter (fun x : X37 D ↦ x.1.1 = 1)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 x₁.1.1 1 ∧ nrd b = nrdScale37 x₁.1.1 1 * (m : ℚ) }.ncard : ℂ) +
      ((S.filter (fun x : X37 D ↦ x.1.1 = 2)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 x₁.1.1 2 ∧ nrd b = nrdScale37 x₁.1.1 2 * (m : ℚ) }.ncard : ℂ) :=
    fun x₁ ↦ hsplit (fun j ↦ ({ b : B37 | b ∈ bimod37 x₁.1.1 j ∧
      nrd b = nrdScale37 x₁.1.1 j * (m : ℚ) }.ncard : ℂ))
  simp_rw [hinner]
  rw [hsplit (fun i ↦
      ((S.filter (fun x : X37 D ↦ x.1.1 = 0)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 i 0 ∧ nrd b = nrdScale37 i 0 * (m : ℚ) }.ncard : ℂ) +
      ((S.filter (fun x : X37 D ↦ x.1.1 = 1)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 i 1 ∧ nrd b = nrdScale37 i 1 * (m : ℚ) }.ncard : ℂ) +
      ((S.filter (fun x : X37 D ↦ x.1.1 = 2)).card : ℂ) *
        ({ b : B37 | b ∈ bimod37 i 2 ∧ nrd b = nrdScale37 i 2 * (m : ℚ) }.ncard : ℂ))]
  obtain ⟨hc0, hc1, hc2⟩ := card_X37Pos_ord_eq hD_neg hD_fund hχ37
  rw [hS_i 0, hS_i 1, hS_i 2]
  have hc0' : ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 0 }.ncard : ℂ) =
      (((embA D : ℚ) / 2 : ℚ) : ℂ) := by exact_mod_cast hc0
  have hc1' : ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 1 }.ncard : ℂ) =
      (((embC D : ℚ) / 2 : ℚ) : ℂ) := by exact_mod_cast hc1
  have hc2' : ({ x : X37 D | x ∈ X37Pos hD_neg hD_fund hχ37 ∧ x.1.1 = 2 }.ncard : ℂ) =
      (((embC D : ℚ) / 2 : ℚ) : ℂ) := by exact_mod_cast hc2
  rw [hc0', hc1', hc2',
    bimod37_repNum_eq 0 0 m, bimod37_repNum_eq 0 1 m, bimod37_repNum_eq 0 2 m,
    bimod37_repNum_eq 1 0 m, bimod37_repNum_eq 1 1 m, bimod37_repNum_eq 1 2 m,
    bimod37_repNum_eq 2 0 m, bimod37_repNum_eq 2 1 m, bimod37_repNum_eq 2 2 m]
  rw [grossTheta, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm, coeff37_thetaForm]
  push_cast; ring


end OptimalEmbeddings37

end TauTrack.GrossZagier.GrossHeight37
