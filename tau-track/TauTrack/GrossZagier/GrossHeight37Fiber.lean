module

public import TauTrack.GrossZagier.GrossHeight37ClK
public import TauTrack.GrossZagier.GrossGenusTheory
import all Mathlib.LinearAlgebra.StdBasis
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.Ideal.Norm.AbsNorm
import all TauTrack.GrossZagier.Brandt37
import all TauTrack.GrossZagier.Embeddings
import all TauTrack.GrossZagier.GrossGenus
import all TauTrack.GrossZagier.GrossHeight37ClK
import all TauTrack.GrossZagier.GrossHeight37Orders
import all TauTrack.GrossZagier.GrossTraceLocal
import all TauTrack.GrossZagier.Orders37
import all TauTrack.GrossZagier.QuadFieldConj
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.S52.Theta37
import all TauTrack.S54.Gauss32
import all TauTrack.S75.TwistFricke
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeight11Fiber

/-!
# Intertwining Bijection, `CW37`, Boundary Sums, and Level-37 Genus Theory

Part 3 of the level-37 Gross Proposition 6.4 proof (`GrossHeight37`):
establishes the reduced-norm formula and intertwining ideal bijection (`card_intertwining_37_eq`),
defines the Atkin–Lehner class `CW37 ∈ Cl(K)` and its conjugation action (`tau37_conjX37_clKAct37`),
splits each bimodule norm shell into the two boundary sums and interior `GluingSet37` fibers,
evaluates the `n₂ = 0` and `n₁ = 0` boundary sums, computes the genus characters of `CW37`
(`genusChar_CW37_eq_chiD_neg37`), and delegates the class-pair rewriting of `grossTraceInterior 37`
to `GrossGenusTheory.grossTraceInterior_eq_sum_classPairs`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossHeight37

open TauCeti IsDedekindDomain NumberField Quaternion
open TauTrack.GrossZagier (B37 nrd ofCoord basisR1 basisR2 R1 R2 ofCoord_R1 ofCoord_R2
  ofCoord_mul_R1 ofCoord_mul_R2 two_mul_nrd_R1 two_mul_nrd_R2 mulR1 mulR2 embSet embA embC
  coeff37 grossTheta coeff37_thetaForm)
open TauTrack.GrossZagier.Orders37
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S52 (Gram37 gramA gramB gramC gramD qf)
open scoped NumberField Matrix

section OptimalEmbeddings37

/-! ## Section 4: Orthogonal splitting, intertwining bijection, boundary sums, and genus theory -/

/-! ### Section 4a: Reduced norm of `idealProd37_rep` and the intertwining ideal bijection -/

def nrdL37 (i : Fin 3) : ℚ := if i = 0 then 1 else 2

lemma nrdL37_ne_zero (i : Fin 3) : nrdL37 i ≠ 0 := by
  fin_cases i <;> simp [nrdL37]

lemma nrdScale37_w37_right (i j : Fin 3) : nrdScale37 i (w37 j) = nrdScale37 i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma idealProd37_mono {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (L : AddSubgroup B37)
    {𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h : 𝔞 ≤ 𝔟) :
    idealProd37 φ L 𝔞 ≤ idealProd37 φ L 𝔟 := by
  rw [idealProd37, AddSubgroup.closure_le]
  rintro _ ⟨z, hz, α, hα, rfl⟩
  exact AddSubgroup.subset_closure ⟨z, hz, α, h hα, rfl⟩

lemma idealProd37_mul_right {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37) (L : AddSubgroup B37)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {x : B37} (hx : x ∈ idealProd37 φ L 𝔞) (γ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    x * φ γ.1 ∈ idealProd37 φ L 𝔞 := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    rw [mul_assoc, ← map_mul]
    exact AddSubgroup.subset_closure ⟨z, hz, α * γ, Ideal.mul_mem_right γ 𝔞 hα, rfl⟩
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha

lemma mem_ideal_iff_L37_mul_le_idealProd37 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i : Fin 3} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37} (hφ : φ (omegaD D) ∈ O37 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (∀ z ∈ L37 i, z * φ α.1 ∈ idealProd37 φ (L37 i) 𝔞) ↔ α ∈ 𝔞 := by
  constructor
  · intro hle
    by_contra hnot
    let 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := 𝔞 ⊔ Ideal.span {α}
    have h𝔞_le_𝔟 : 𝔞 ≤ 𝔟 := le_sup_left
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔟))
    have hL_eq : idealProd37 φ (L37 i) 𝔟 = idealProd37 φ (L37 i) 𝔞 := by
      refine le_antisymm ?_ (idealProd37_mono φ (L37 i) h𝔞_le_𝔟)
      rw [idealProd37, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, γ, hγ, rfl⟩
      rw [Submodule.mem_sup] at hγ
      rcases hγ with ⟨a, ha, b, hb, rfl⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      have h1 : z * φ (a.1 + α.1 * c.1) = z * φ a.1 + (z * φ α.1) * φ c.1 := by
        rw [map_add, map_mul, mul_add, mul_assoc]
      change z * φ (a.1 + α.1 * c.1) ∈ idealProd37 φ (L37 i) 𝔞
      rw [h1]
      exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨z, hz, a, ha, rfl⟩)
        (idealProd37_mul_right φ (L37 i) 𝔞 (hle z hz) c)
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
    have hL_𝔡 : idealProd37 φ (L37 i) 𝔡 = L37 i := by
      have h1 : idealProd37 φ (L37 i) (𝔞 * 𝔠0.1) = idealProd37 φ (L37 i) (𝔟 * 𝔠0.1) := by
        rw [← idealProd37_mul_ideal, ← idealProd37_mul_ideal, hL_eq]
      rw [h𝔡_eq, h𝔟𝔠_eq, mul_comm (Ideal.span {β}) 𝔡, ← idealProd37_mul_ideal,
        idealProd37_span_singleton φ (L37 i)
          (fun γ z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) z hz) β,
        idealProd37_span_singleton φ (idealProd37 φ (L37 i) 𝔡)
          (fun γ z hz ↦ idealProd37_mul_right φ (L37 i) 𝔡 hz γ) β] at h1
      have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
        hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
      ext z
      have hiff := congrArg (fun S : AddSubgroup B37 ↦ z * φ β.1 ∈ S) h1
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight] at hiff
      constructor
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mp ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB37 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB37 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mpr ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB37 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB37 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
    have h𝔡_ne : 𝔡 ≠ ⊥ := fun h0 ↦
      (Ideal.mul_eq_bot.mp (by rw [h𝔡_eq, h0, Ideal.mul_bot])).elim h𝔞 h𝔠_ne
    have h𝔡_top : 𝔡 = ⊤ := idealProd37_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔡 h𝔡_ne hL_𝔡
    rw [h𝔡_top, Ideal.mul_top, ← h𝔟𝔠_eq] at h𝔡_eq
    have h𝔞_eq_𝔟 : 𝔞 = 𝔟 := mul_right_cancel₀ h𝔠_ne h𝔡_eq
    exact hnot (h𝔞_eq_𝔟 ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton α)))
  · intro hα z hz
    exact AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩

lemma nrd_idealProd37_rep_nat {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i j : Fin 3} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37} (hφ : φ (omegaD D) ∈ O37 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    {g : B37} (hg : g ≠ 0)
    (hL_eq : idealProd37 φ (L37 i) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g)) :
    ∃ r : ℕ, 0 < r ∧ nrd g * nrdL37 j = (r : ℚ) * nrdL37 i ∧ (r = 1 ↔ 𝔞 = ⊤) := by
  have hL_le : (L37 j).map (AddMonoidHom.mulRight g) ≤ L37 i := by
    rw [← hL_eq]
    exact idealProd37_le φ
      (fun γ z hz ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have hng_pos : 0 < nrd g := nrd_pos_B37 hg
  have htop_iff : (∀ z, z ∈ (L37 j).map (AddMonoidHom.mulRight g) ↔ z ∈ L37 i) ↔ 𝔞 = ⊤ := by
    constructor
    · intro hiff
      by_cases h𝔞0 : 𝔞 = ⊥
      · exfalso
        have h1 : (L37 j).map (AddMonoidHom.mulRight g) = ⊥ := by
          rw [← hL_eq, h𝔞0, idealProd37, eq_bot_iff, AddSubgroup.closure_le]
          rintro _ ⟨z, _, γ, hγ, rfl⟩; rw [Ideal.mem_bot] at hγ; simp [hγ]
        have hmem_bot : (if i = 0 then (1 : B37) else ⟨-2, 0, 0, 0⟩) ∈ (⊥ : AddSubgroup B37) := by
          rw [← h1, hiff]
          fin_cases i
          · exact R1.one_mem
          · exact ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I12_37]⟩
          · exact ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I13_37, ofCoord_I12_37, j37Conj]⟩
        rw [AddSubgroup.mem_bot] at hmem_bot
        fin_cases i
        · have := congrArg QuaternionAlgebra.re hmem_bot; simp at this
        · have := congrArg QuaternionAlgebra.re hmem_bot; simp at this
        · have := congrArg QuaternionAlgebra.re hmem_bot; simp at this
      · exact idealProd37_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔞 h𝔞0 (hL_eq.trans (AddSubgroup.ext hiff))
    · intro htop z
      rw [← hL_eq, htop]
      have htop_eq : idealProd37 φ (L37 i) ⊤ = L37 i :=
        idealProd37_top φ (fun γ w hw ↦ (mul_mem_L37_iff i _).mpr (algHom_mem_O37 hD_neg hD_fund i φ hφ γ) w hw)
      rw [htop_eq]
  -- helper for `i = j`
  have hsame : ∀ (k : Fin 3), (L37 k).map (AddMonoidHom.mulRight g) ≤ L37 k →
      ∃ r : ℕ, 0 < r ∧ nrd g = (r : ℚ) ∧
        (r = 1 ↔ ∀ z, z ∈ (L37 k).map (AddMonoidHom.mulRight g) ↔ z ∈ L37 k) := by
    intro k hk_le
    have hgO : g ∈ O37 k := (mul_mem_L37_iff k g).mp fun a ha ↦ hk_le ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := nrd_O37_int k hgO
    have hn_pos : 0 < n := by exact_mod_cast hn ▸ hng_pos
    refine ⟨n.toNat, by omega, by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg hn_pos.le).symm, ?_⟩
    constructor
    · intro h1
      have hn1 : n = 1 := by omega
      have hng1 : nrd g = 1 := by rw [hn, hn1, Int.cast_one]
      have hst : star g * g = 1 := by
        have := self_mul_star_B37 (star g)
        rw [star_star, nrd_star_B37, hng1] at this; simpa using this
      intro z
      refine ⟨fun hz ↦ hk_le hz, fun hz ↦ ⟨z * star g, (mul_mem_L37_iff k _).mpr (star_mem_O37 k hgO) z hz, ?_⟩⟩
      change z * star g * g = z; rw [mul_assoc, hst, mul_one]
    · intro hiff
      have h1 : (L37 k).map (AddMonoidHom.mulRight (1 : B37)) = (L37 k).map (AddMonoidHom.mulRight g) := by
        rw [AddSubgroup.ext hiff]; ext z; simp
      obtain ⟨_, hpm⟩ := L37_map_mulRight_eq_iff (i₁ := k) (i₂ := k) one_ne_zero hg h1
      have hng1 : nrd g = 1 := by
        rcases hpm with h | h
        · rw [← h]; simp [nrd_B37]
        · have : g = -1 := neg_eq_iff_eq_neg.mp h.symm
          rw [this]; simp [nrd_B37]
      have hn1 : n = 1 := by exact_mod_cast (hn.symm.trans hng1)
      omega
  have hneq_top : ∀ {a b : Fin 3}, a ≠ b →
      ¬ (∀ z, z ∈ (L37 b).map (AddMonoidHom.mulRight g) ↔ z ∈ L37 a) := by
    intro a b hab hiff
    have h1 : (L37 a).map (AddMonoidHom.mulRight (1 : B37)) = (L37 b).map (AddMonoidHom.mulRight g) := by
      rw [AddSubgroup.ext hiff]; ext z; simp
    obtain ⟨hEq_ab, _⟩ := L37_map_mulRight_eq_iff (i₁ := a) (i₂ := b) one_ne_zero hg h1
    exact hab hEq_ab
  have hnrd_I13_ne_two : ∀ x ∈ I13, nrd x ≠ 2 := fun x hx h2 ↦
    nrd_I12_ne_two (j37Conj_mem_I12_37_iff.mpr hx) (by rwa [nrd_j37Conj])
  have hnrd_star_I23_ne_one : ∀ x ∈ I32_37, nrd x ≠ 1 := by
    rintro _ ⟨y, hy, rfl⟩ h1
    exact nrd_I23_ne_one hy (by rwa [nrd_star_B37] at h1)
  fin_cases i <;> fin_cases j
  · obtain ⟨r, hr_pos, hr_eq, hr_iff⟩ := hsame 0 hL_le
    exact ⟨r, hr_pos, by simp [nrdL37, hr_eq], hr_iff.trans htop_iff⟩
  · have h2g : (2 : ℚ) • g ∈ bimod37 1 0 := two_smul_mem_bimod37_of_L37_mul_le 0 1 hL_le
    obtain ⟨k, hk⟩ := nrd_bimod37_int 1 0 h2g
    have hk' : 4 * nrd g = 2 * (k : ℚ) := by
      have h4 : nrd ((2 : ℚ) • g) = 4 * nrd g := by simp [nrd_B37]; ring
      rw [← h4]; simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 2 = (k.toNat : ℚ) * 1
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      rcases h2g with ⟨x, hx, hx_eq⟩
      exact nrd_I12_ne_two hx (by
        have hst : nrd (star x) = nrd x := nrd_star_B37 x
        rw [← hst, show star x = (2 : ℚ) • g from hx_eq]; rw [hk, hk1]; norm_num [nrdScale37])
  · have h2g : (2 : ℚ) • g ∈ bimod37 2 0 := two_smul_mem_bimod37_of_L37_mul_le 0 2 hL_le
    obtain ⟨k, hk⟩ := nrd_bimod37_int 2 0 h2g
    have hk' : 4 * nrd g = 2 * (k : ℚ) := by
      have h4 : nrd ((2 : ℚ) • g) = 4 * nrd g := by simp [nrd_B37]; ring
      rw [← h4]; simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 2 = (k.toNat : ℚ) * 1
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      rcases h2g with ⟨x, hx, hx_eq⟩
      exact hnrd_I13_ne_two x hx (by
        have hst : nrd (star x) = nrd x := nrd_star_B37 x
        rw [← hst, show star x = (2 : ℚ) • g from hx_eq]; rw [hk, hk1]; norm_num [nrdScale37])
  · have hgI12 : g ∈ I12 := hL_le ⟨1, R1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_bimod37_int 0 1 hgI12
    have hk' : nrd g = 2 * (k : ℚ) := by simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 1 = (k.toNat : ℚ) * 2
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      exact nrd_I12_ne_two hgI12 (by rw [hk', hk1]; norm_num)
  · obtain ⟨r, hr_pos, hr_eq, hr_iff⟩ := hsame 1 hL_le
    exact ⟨r, hr_pos, by simp [nrdL37, hr_eq], hr_iff.trans htop_iff⟩
  · have hg_bim : g ∈ bimod37 2 1 := by
      have hj : j37Conj g ∈ I23 := by
        rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro a ha
        have h1 : j37Conj a * g ∈ I12 := hL_le ⟨j37Conj a, j37Conj_mem_I13_37_iff.mpr ha, rfl⟩
        have h2 := j37Conj_mem_I13_37_iff.mpr h1
        rwa [j37Conj_mul, j37Conj_invol] at h2
      have := j37Conj_mem_star_I23_iff.mpr hj
      rwa [j37Conj_invol] at this
    obtain ⟨k, hk⟩ := nrd_bimod37_int 2 1 hg_bim
    have hk' : nrd g = (k : ℚ) := by simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast hk' ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 2 = (k.toNat : ℚ) * 2
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      exact hnrd_star_I23_ne_one g hg_bim (by rw [hk', hk1]; norm_num)
  · have hgI13 : g ∈ I13 := hL_le ⟨1, R1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_bimod37_int 0 2 hgI13
    have hk' : nrd g = 2 * (k : ℚ) := by simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 1 = (k.toNat : ℚ) * 2
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      exact hnrd_I13_ne_two g hgI13 (by rw [hk', hk1]; norm_num)
  · have hgI23 : g ∈ I23 := (I12_37_mul_mem_I13_37_iff_mem_I23_37 g).mp fun a ha ↦ hL_le ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := nrd_bimod37_int 1 2 hgI23
    have hk' : nrd g = (k : ℚ) := by simpa [nrdScale37] using hk
    have hk_pos : 0 < k := by exact_mod_cast hk' ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · change nrd g * 2 = (k.toNat : ℚ) * 2
      have hk_eq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      linarith
    · rw [← htop_iff]; refine ⟨fun h1 ↦ ?_, fun hiff ↦ absurd hiff (hneq_top (by decide))⟩
      exfalso; have hk1 : k = 1 := by omega
      exact nrd_I23_ne_one hgI23 (by rw [hk', hk1]; norm_num)
  · obtain ⟨r, hr_pos, hr_eq, hr_iff⟩ := hsame 2 hL_le
    exact ⟨r, hr_pos, by simp [nrdL37, hr_eq], hr_iff.trans htop_iff⟩

lemma nrd_idealProd37_rep {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∀ {i j : Fin 3} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37} (_hφ : φ (omegaD D) ∈ O37 i)
      {g : B37} (_hg : g ≠ 0)
      (_hL_eq : idealProd37 φ (L37 i) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g)),
      nrd g * nrdL37 j = (Ideal.absNorm 𝔞 : ℚ) * nrdL37 i := by
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n →
      ∀ {i j : Fin 3} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37} (_hφ : φ (omegaD D) ∈ O37 i)
        {g : B37} (_hg : g ≠ 0)
        (_hL_eq : idealProd37 φ (L37 i) 𝔞 = (L37 j).map (AddMonoidHom.mulRight g)),
        nrd g * nrdL37 j = (Ideal.absNorm 𝔞 : ℚ) * nrdL37 i by
    intro i j φ hφ g hg hL_eq
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl hφ hg hL_eq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 h𝔞 hn i j φ hφ g hg hL_eq
    by_cases htop : 𝔞 = ⊤
    · subst htop
      obtain ⟨r, _, hr_eq, hr_top⟩ := nrd_idealProd37_rep_nat hD_neg hD_fund hφ hg hL_eq
      rw [hr_top.mpr rfl] at hr_eq
      rw [Ideal.absNorm_top]; simpa using hr_eq
    · obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      have h𝔭_formula : ∀ {i' j' : Fin 3} {φ' : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B37}
          (_hφ' : φ' (omegaD D) ∈ O37 i') {g' : B37} (_hg' : g' ≠ 0)
          (_hL' : idealProd37 φ' (L37 i') 𝔭 = (L37 j').map (AddMonoidHom.mulRight g')),
          nrd g' * nrdL37 j' = (Ideal.absNorm 𝔭 : ℚ) * nrdL37 i' := by
        intro i' j' φ' hφ' g' hg' hL'
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          by_contra hle1
          exact h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hnorm_nat : ∀ m : ℕ, Ideal.absNorm (Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = m ^ 2 := by
          intro m
          rw [Ideal.absNorm_span_singleton]
          have hfin : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = 2 := by
            have := NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ (D : ℚ) 0)
            have h2 : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
              QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
            omega
          have h1 : Algebra.norm ℤ ((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = (m : ℤ) ^ 2 := by
            rw [show ((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ _ (m : ℤ) by simp,
              Algebra.norm_algebraMap, hfin]
          rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hm1
                rw [Nat.cast_mul] at hmem
                rcases h𝔭_prime.mem_or_mem hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k (lt_mul_of_one_lt_left hk_pos hp.one_lt) hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by exact_mod_cast hp₀_mem))
          have hdvd_norm := Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          rw [hnorm_nat p₀] at hdvd_norm
          have hq_eq : q = p₀ :=
            (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hdvd_norm))
          rw [hq_eq]; exact_mod_cast hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        have hnorm_q := hnorm_nat q
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        obtain ⟨r₁, hr₁_pos, hr₁_eq, hr₁_top⟩ := nrd_idealProd37_rep_nat hD_neg hD_fund hφ' hg' hL'
        have hr₁_gt1 : 1 < r₁ := by have : r₁ ≠ 1 := fun h1 ↦ h𝔭_ne_top (hr₁_top.mp h1); omega
        have hq_ne_B : ((q : ℚ) : B37) ≠ 0 := by
          intro h0; have := congrArg QuaternionAlgebra.re h0; simp at this; exact hq_prime.ne_zero this
        have hL_span_q : idealProd37 φ' (L37 i') (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
            (L37 i').map (AddMonoidHom.mulRight ((q : ℚ) : B37)) := by
          have hsp := idealProd37_span_singleton φ' (L37 i')
            (fun γ z hz ↦ (mul_mem_L37_iff i' _).mpr (algHom_mem_O37 hD_neg hD_fund i' φ' hφ' γ) z hz)
            ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
          have hφq : φ' (((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B37) := by
            change φ' ((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B37)
            rw [map_intCast]; ext <;> simp
          rwa [hφq] at hsp
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          have hL_q : idealProd37 φ' (L37 i') 𝔭 = (L37 i').map (AddMonoidHom.mulRight ((q : ℚ) : B37)) := by
            rw [← hq_eq]; exact hL_span_q
          obtain ⟨hij', hpm⟩ := L37_map_mulRight_eq_iff hq_ne_B hg' (hL_q.symm.trans hL')
          subst hij'
          have hng' : nrd g' = (q : ℚ) ^ 2 := by
            rcases hpm with h | h
            · rw [← h]; simp [nrd_B37]
            · have : g' = -((q : ℚ) : B37) := neg_eq_iff_eq_neg.mp h.symm
              rw [this]; simp [nrd_B37]
          rw [hng', ← hq_eq, hnorm_q]; push_cast; ring
        · have h𝔮_ne : 𝔮 ≠ ⊥ := by
            intro h0; rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          set φ'' := (conjB37 hg').toAlgHom.comp φ'
          have hφ'' : φ'' (omegaD D) ∈ O37 j' := by
            rw [← mul_mem_L37_iff j']; intro a ha
            have ha' : a * g' ∈ idealProd37 φ' (L37 i') 𝔭 := hL' ▸ ⟨a, ha, rfl⟩
            have hmul := idealProd37_mul_right φ' (L37 i') 𝔭 ha' ⟨omegaD D, omegaD_isIntegral hD_fund⟩
            rw [hL'] at hmul; rcases hmul with ⟨b, hb, hb_eq⟩
            have hbeq : a * φ'' (omegaD D) = b := by
              change a * (g' * φ' (omegaD D) * invB37 g') = b
              have := congrArg (· * invB37 g') (show b * g' = a * g' * φ' (omegaD D) from hb_eq)
              rw [mul_assoc b, mul_invB37 hg', mul_one] at this; rw [this]; simp only [mul_assoc]
            rwa [hbeq]
          obtain ⟨k', g'', hg'', hL'', _⟩ := idealProd37_rep hD_neg hD_fund j' φ'' hφ'' 𝔮 h𝔮_ne
          obtain ⟨r₂, hr₂_pos, hr₂_eq, hr₂_top⟩ := nrd_idealProd37_rep_nat hD_neg hD_fund hφ'' hg'' hL''
          have hr₂_gt1 : 1 < r₂ := by have : r₂ ≠ 1 := fun h1 ↦ h𝔮_top (hr₂_top.mp h1); omega
          have hL_prod : idealProd37 φ' (L37 i') (𝔭 * 𝔮) = (L37 k').map (AddMonoidHom.mulRight (g'' * g')) := by
            rw [← idealProd37_mul_ideal, hL']
            have hmap : idealProd37 φ' ((L37 j').map (AddMonoidHom.mulRight g')) 𝔮 =
                (idealProd37 φ'' (L37 j') 𝔮).map (AddMonoidHom.mulRight g') := by
              rw [show φ'' = (conjB37 hg').toAlgHom.comp φ' from rfl, idealProd37_conjB37, AddSubgroup.map_map]
              ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
              constructor
              · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB37_mul hg', mul_one]⟩
              · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB37_mul hg', mul_one]
            rw [hmap, hL'', AddSubgroup.map_map]
            congr 1; ext1 z; exact mul_assoc z g'' g'
          have hL_q : idealProd37 φ' (L37 i') (𝔭 * 𝔮) = (L37 i').map (AddMonoidHom.mulRight ((q : ℚ) : B37)) := by
            rw [← hq_eq]; exact hL_span_q
          have hgg_ne : g'' * g' ≠ 0 := fun h0 ↦ (mul_eq_zero_B37 h0).elim hg'' hg'
          obtain ⟨hik', hpm⟩ := L37_map_mulRight_eq_iff hq_ne_B hgg_ne (hL_q.symm.trans hL_prod)
          subst hik'
          have hnrd_prod : nrd g'' * nrd g' = (q : ℚ) ^ 2 := by
            rcases hpm with h | h
            · rw [← nrd_mul_B37, ← h]; simp [nrd_B37]
            · rw [← nrd_mul_B37, show g'' * g' = -((q : ℚ) : B37) from neg_eq_iff_eq_neg.mp h.symm]; simp [nrd_B37]
          have hr12_q : ((r₁ * r₂ : ℕ) : ℚ) = ((q ^ 2 : ℕ) : ℚ) := by
            have hmul : (nrd g' * nrdL37 j') * (nrd g'' * nrdL37 i') =
                ((r₁ : ℚ) * nrdL37 i') * ((r₂ : ℚ) * nrdL37 j') := by rw [hr₁_eq, hr₂_eq]
            have hmul2 : (nrd g'' * nrd g') * (nrdL37 i' * nrdL37 j') =
                ((r₁ : ℚ) * (r₂ : ℚ)) * (nrdL37 i' * nrdL37 j') := by linarith
            have hcancel := mul_right_cancel₀ (mul_ne_zero (nrdL37_ne_zero i') (nrdL37_ne_zero j')) hmul2
            push_cast; linarith
          have hr12 : r₁ * r₂ = q ^ 2 := by exact_mod_cast hr12_q
          have hr₁_eq_q : r₁ = q := by
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨r₂, hr12.symm⟩ with ⟨e, he_le, rfl⟩
            have he1 : e = 1 := by
              by_contra hne; interval_cases e
              · simp at hr₁_gt1
              · exact hne rfl
              · rw [pow_two] at hr12; have : r₂ = 1 := by nlinarith [hq_prime.pos]
                omega
            rw [he1, pow_one]
          have hnorm_p_eq : Ideal.absNorm 𝔭 = q := by
            have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
              rw [← map_mul, ← hq_eq, hnorm_q]
            have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
              have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
              by_contra hle; exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
            have hgt1_q : 1 < Ideal.absNorm 𝔮 := by
              have hpos_q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
              by_contra hle; exact h𝔮_top (Ideal.absNorm_eq_one_iff.mp (by omega))
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩ with ⟨e, he_le, he_eq⟩
            have he1 : e = 1 := by
              by_contra hne; interval_cases e
              · rw [pow_zero] at he_eq; omega
              · exact hne rfl
              · rw [he_eq, pow_two] at hprod_norm
                have hq1 : Ideal.absNorm 𝔮 = 1 := by nlinarith [hq_prime.pos]
                omega
            rw [he_eq, he1, pow_one]
          rw [hr₁_eq, hr₁_eq_q, hnorm_p_eq]
      -- Now combine `𝔭` and `𝔟` using the induction hypothesis on `𝔟`.
      obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁⟩ := idealProd37_rep hD_neg hD_fund i φ hφ 𝔭 h𝔭_ne_bot
      let φ₁ := (conjB37 hg₁).toAlgHom.comp φ
      obtain ⟨j₂, g₂, hg₂, hL₂, _⟩ := idealProd37_rep hD_neg hD_fund j₁ φ₁ hφ₁ 𝔟 h𝔟_ne
      have hL_prod : idealProd37 φ (L37 i) (𝔭 * 𝔟) = (L37 j₂).map (AddMonoidHom.mulRight (g₂ * g₁)) := by
        rw [← idealProd37_mul_ideal, hL₁]
        have hmap : idealProd37 φ ((L37 j₁).map (AddMonoidHom.mulRight g₁)) 𝔟 =
            (idealProd37 φ₁ (L37 j₁) 𝔟).map (AddMonoidHom.mulRight g₁) := by
          rw [show φ₁ = (conjB37 hg₁).toAlgHom.comp φ from rfl, idealProd37_conjB37, AddSubgroup.map_map]
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
          constructor
          · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB37_mul hg₁, mul_one]⟩
          · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB37_mul hg₁, mul_one]
        rw [hmap, hL₂, AddSubgroup.map_map]
        congr 1; ext1 z; exact mul_assoc z g₂ g₁
      rw [← h𝔞_eq] at hL_prod
      have hg₂₁ : g₂ * g₁ ≠ 0 := fun h0 ↦ (mul_eq_zero_B37 h0).elim hg₂ hg₁
      obtain ⟨hj₂, hpm⟩ := L37_map_mulRight_eq_iff hg hg₂₁ (hL_eq.symm.trans hL_prod)
      subst hj₂
      have hnrd_g : nrd g = nrd g₂ * nrd g₁ := by
        rcases hpm with h | h
        · rw [h, nrd_mul_B37]
        · rw [h, show nrd (-(g₂ * g₁)) = nrd (g₂ * g₁) by simp [nrd_B37]; ring, nrd_mul_B37]
      have hpos_b : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
      have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
        have hpos_p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        by_contra hle; exact h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
      have hlt_b : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]; exact lt_mul_of_one_lt_left hpos_b hgt1_p
      have h1 := h𝔭_formula hφ hg₁ hL₁
      have h2 := ih (Ideal.absNorm 𝔟) hlt_b 𝔟 h𝔟_ne rfl hφ₁ hg₂ hL₂
      rw [hnrd_g, h𝔞_eq, map_mul, Nat.cast_mul]
      have hne1 : nrdL37 j₁ ≠ 0 := nrdL37_ne_zero j₁
      apply mul_right_cancel₀ hne1
      calc (nrd g₂ * nrd g₁ * nrdL37 j) * nrdL37 j₁
          = (nrd g₂ * nrdL37 j) * (nrd g₁ * nrdL37 j₁) := by ring
        _ = ((Ideal.absNorm 𝔟 : ℚ) * nrdL37 j₁) * ((Ideal.absNorm 𝔭 : ℚ) * nrdL37 i) := by rw [h1, h2]
        _ = ((Ideal.absNorm 𝔭 : ℚ) * (Ideal.absNorm 𝔟 : ℚ) * nrdL37 i) * nrdL37 j₁ := by ring


lemma card_intertwining_37_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {x₁ x₂ : X37 D}
    (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (hC : clKAct37 hD_neg hD_fund C x₁ = x₂)
    {k : ℕ} (hk : 0 < k) :
    {c ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
      x₁.1.2 ⟨0, 1⟩ * c = c * x₂.1.2 ⟨0, 1⟩ ∧ nrd c = nrdScale37 x₁.1.1 x₂.1.1 * (k : ℚ)}.ncard =
      2 * GrossGenus.idealClassCount C⁻¹ k := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  rcases x₁ with ⟨⟨i₁, φ₁⟩, hφ₁⟩
  rcases x₂ with ⟨⟨i₂, φ₂⟩, hφ₂⟩
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective C
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  rw [clKAct37_mk0] at hC
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd37_rep hD_neg hD_fund i₁ φ₁ hφ₁ 𝔞.1 h𝔞_ne
  rw [idealAct37_eq_of_rep (x := ⟨(i₁, φ₁), hφ₁⟩) hD_neg hD_fund 𝔞.1 h𝔞_ne hg hL_eq hφ'] at hC
  have hj : j = i₂ := congrArg (fun p : X37 D ↦ p.1.1) hC
  have hu : (conjB37 hg).toAlgHom.comp φ₁ = φ₂ := congrArg (fun p : X37 D ↦ p.1.2) hC
  subst hj
  have hφ₂_eq : ∀ z, φ₂ z = g * φ₁ z * invB37 g := fun z ↦ (AlgHom.congr_fun hu z).symm
  have hnrd_g : nrd g * nrdL37 j = (Ideal.absNorm 𝔞.1 : ℚ) * nrdL37 i₁ :=
    nrd_idealProd37_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ₁ hg hL_eq
  have h2_ne_OK : ((2 : ℤ) : 𝓞 K) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : 𝓞 K ↦ (x : K).re) h0
    change (((2 : ℤ) : K)).re = 0 at hre
    rw [QuadraticAlgebra.re_intCast] at hre; norm_num at hre
  let ideal2 : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨Ideal.span {((2 : ℤ) : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.span_singleton_eq_bot.mp h2_ne_OK)⟩
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 K)) := if i₁ ≠ 0 ∧ j = 0 then ideal2 * 𝔞 else 𝔞
  have h𝔞'_ne : 𝔞'.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞'.2
  have h𝔞'_cls : ClassGroup.mk0 𝔞' = ClassGroup.mk0 𝔞 := by
    dsimp only [𝔞']; split_ifs
    · rw [map_mul, show ClassGroup.mk0 ideal2 = 1 from by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨((2 : ℤ) : 𝓞 K), by simp [Ideal.submodule_span_eq]⟩, one_mul]
    · rfl
  have hnorm2 : Ideal.absNorm ideal2.1 = 4 := by
    have hq : (Ideal.absNorm ideal2.1 : ℚ) = 4 := by
      rw [show ideal2.1 = Ideal.span {((2 : ℤ) : 𝓞 K)} from rfl, absNorm_span_singleton_eq_norm_K hD_neg]
      change (((2 : ℤ) : K)).re ^ 2 - (D : ℚ) * (((2 : ℤ) : K)).im ^ 2 = 4
      rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; norm_num
    exact_mod_cast hq
  have hnrd_scale_g : nrdScale37 i₁ j * nrd g = (Ideal.absNorm 𝔞'.1 : ℚ) := by
    have h4a : (Ideal.absNorm (ideal2.1 * 𝔞.1) : ℚ) = 4 * (Ideal.absNorm 𝔞.1 : ℚ) := by
      rw [map_mul, hnorm2, Nat.cast_mul]; push_cast; ring
    fin_cases i₁ <;> fin_cases j
    · have h1 : nrd g * 1 = (Ideal.absNorm 𝔞.1 : ℚ) * 1 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 1 * nrd g = _; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 1 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 2 * nrd g = _; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 1 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 2 * nrd g = _; linarith
    · have h1 : nrd g * 1 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = ideal2 * 𝔞 := ite_eq_left (by decide)
      rw [h2]; change 2 * nrd g = (Ideal.absNorm (ideal2.1 * 𝔞.1) : ℚ); rw [h4a]; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 1 * nrd g = _; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 1 * nrd g = _; linarith
    · have h1 : nrd g * 1 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = ideal2 * 𝔞 := ite_eq_left (by decide)
      rw [h2]; change 2 * nrd g = (Ideal.absNorm (ideal2.1 * 𝔞.1) : ℚ); rw [h4a]; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 1 * nrd g = _; linarith
    · have h1 : nrd g * 2 = (Ideal.absNorm 𝔞.1 : ℚ) * 2 := hnrd_g
      have h2 : 𝔞' = 𝔞 := ite_eq_right (by decide)
      rw [h2]; change 1 * nrd g = _; linarith
  have hL_𝔞' : idealProd37 φ₁ (L37 i₁) 𝔞'.1 =
      (L37 j).map (AddMonoidHom.mulRight ((if i₁ ≠ 0 ∧ j = 0 then (2 : ℚ) else 1) • g)) := by
    dsimp only [𝔞']; split_ifs with htf
    · change idealProd37 φ₁ (L37 i₁) (Ideal.span {((2 : ℤ) : 𝓞 K)} * 𝔞.1) = _
      rw [mul_comm, ← idealProd37_mul_ideal, hL_eq,
        idealProd37_span_singleton φ₁ ((L37 j).map (AddMonoidHom.mulRight g))
          (fun γ z hz ↦ by rw [← hL_eq] at hz ⊢; exact idealProd37_mul_right φ₁ (L37 i₁) 𝔞.1 hz γ)
          ((2 : ℤ) : 𝓞 K),
        AddSubgroup.map_map]
      congr 1; ext1 z
      change z * g * φ₁ ((2 : ℤ) : K) = z * ((2 : ℚ) • g)
      have h2K : ((2 : ℤ) : K) = (2 : ℚ) • (1 : K) := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h2K, map_smul, map_one, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
    · rw [one_smul]; exact hL_eq
  let Sα : Set (𝓞 K) := { α : 𝓞 K | α ∈ 𝔞'.1 ∧ Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k }
  have hbij_α : {c ∈ (bimod37 i₁ j : Set B37) |
      φ₁ ⟨0, 1⟩ * c = c * φ₂ ⟨0, 1⟩ ∧ nrd c = nrdScale37 i₁ j * (k : ℚ)}.ncard = Sα.ncard := by
    symm
    refine Set.ncard_congr (fun α _ ↦ φ₁ α.1 * invB37 g) ?_ ?_ ?_
    · rintro α ⟨hα_mem, hα_norm⟩
      have hcomm : φ₁ ⟨0, 1⟩ * (φ₁ α.1 * invB37 g) = (φ₁ α.1 * invB37 g) * φ₂ ⟨0, 1⟩ := by
        rw [hφ₂_eq ⟨0, 1⟩]
        calc φ₁ ⟨0, 1⟩ * (φ₁ α.1 * invB37 g)
            = φ₁ (⟨0, 1⟩ * α.1) * invB37 g := by rw [map_mul, mul_assoc]
          _ = φ₁ (α.1 * ⟨0, 1⟩) * invB37 g := by rw [mul_comm]
          _ = φ₁ α.1 * (invB37 g * g) * φ₁ ⟨0, 1⟩ * invB37 g := by
              rw [invB37_mul hg, mul_one, map_mul, mul_assoc]
          _ = (φ₁ α.1 * invB37 g) * (g * φ₁ ⟨0, 1⟩ * invB37 g) := by simp only [mul_assoc]
      have hnrd_c : nrd (φ₁ α.1 * invB37 g) = nrdScale37 i₁ j * (k : ℚ) := by
        have hng_pos : 0 < nrd g := nrd_pos_B37 hg
        rw [nrd_mul_B37, nrd_invB37 hg, nrd_algHom_B37 hD_neg φ₁ α.1,
          ← absNorm_span_singleton_eq_norm_K hD_neg α, hα_norm, Nat.cast_mul, ← hnrd_scale_g]
        field_simp [hng_pos.ne']
      have hc_bim : φ₁ α.1 * invB37 g ∈ bimod37 i₁ j := by
        have hle : ∀ z ∈ L37 i₁, z * φ₁ α.1 ∈
            (L37 j).map (AddMonoidHom.mulRight ((if i₁ ≠ 0 ∧ j = 0 then (2 : ℚ) else 1) • g)) := by
          intro z hz; rw [← hL_𝔞']; exact AddSubgroup.subset_closure ⟨z, hz, α, hα_mem, rfl⟩
        have hmul_le_1 : (i₁ = 0 ∨ j ≠ 0) → (L37 i₁).map (AddMonoidHom.mulRight (φ₁ α.1 * invB37 g)) ≤ L37 j := by
          intro hcond
          have hnot : ¬ (i₁ ≠ 0 ∧ j = 0) := by rcases hcond with h | h <;> tauto
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨a, ha, ha_eq⟩ := hle z hz
          rw [ite_eq_right hnot, one_smul] at ha_eq
          change z * (φ₁ α.1 * invB37 g) ∈ L37 j
          have heq : z * (φ₁ α.1 * invB37 g) = a := by
            rw [← mul_assoc, ← show a * g = z * φ₁ α.1 from ha_eq, mul_assoc, mul_invB37 hg, mul_one]
          rwa [heq]
        have hmul_le_2 : (i₁ ≠ 0 ∧ j = 0) →
            (L37 i₁).map (AddMonoidHom.mulRight ((1 / 2 : ℚ) • (φ₁ α.1 * invB37 g))) ≤ L37 j := by
          intro hcond
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨a, ha, ha_eq⟩ := hle z hz
          rw [ite_eq_left hcond] at ha_eq
          change z * ((1 / 2 : ℚ) • (φ₁ α.1 * invB37 g)) ∈ L37 j
          have heq : z * ((1 / 2 : ℚ) • (φ₁ α.1 * invB37 g)) = a := by
            rw [Algebra.mul_smul_comm, ← mul_assoc, ← show a * ((2 : ℚ) • g) = z * φ₁ α.1 from ha_eq,
              Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc, mul_invB37 hg, mul_one, smul_smul]
            norm_num
          rwa [heq]
        fin_cases i₁ <;> fin_cases j
        · exact hmul_le_1 (Or.inl (by decide)) ⟨1, R1.one_mem, one_mul _⟩
        · exact hmul_le_1 (Or.inl (by decide)) ⟨1, R1.one_mem, one_mul _⟩
        · exact hmul_le_1 (Or.inl (by decide)) ⟨1, R1.one_mem, one_mul _⟩
        · have h2 := two_smul_mem_bimod37_of_L37_mul_le 0 1 (hmul_le_2 ⟨by decide, by decide⟩)
          rwa [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul] at h2
        · exact (mul_mem_I12_37_iff_mem_R2 _).mp fun z hz ↦ hmul_le_1 (Or.inr (by decide)) ⟨z, hz, rfl⟩
        · exact (I12_37_mul_mem_I13_37_iff_mem_I23_37 _).mp fun z hz ↦ hmul_le_1 (Or.inr (by decide)) ⟨z, hz, rfl⟩
        · have h2 := two_smul_mem_bimod37_of_L37_mul_le 0 2 (hmul_le_2 ⟨by decide, by decide⟩)
          rwa [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul] at h2
        · have hj' : j37Conj (φ₁ α.1 * invB37 g) ∈ I23 := by
            rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]; intro a ha
            have h1 : j37Conj a * (φ₁ α.1 * invB37 g) ∈ I12 :=
              hmul_le_1 (Or.inr (by decide)) ⟨j37Conj a, j37Conj_mem_I13_37_iff.mpr ha, rfl⟩
            have h2 := j37Conj_mem_I13_37_iff.mpr h1
            rwa [j37Conj_mul, j37Conj_invol] at h2
          have := j37Conj_mem_star_I23_iff.mpr hj'
          rwa [j37Conj_invol] at this
        · exact (mul_mem_I13_37_iff_mem_R3 _).mp fun z hz ↦ hmul_le_1 (Or.inr (by decide)) ⟨z, hz, rfl⟩
      exact ⟨hc_bim, hcomm, hnrd_c⟩
    · intro α₁ α₂ _ _ heq
      have h1 := congrArg (· * g) heq
      rw [mul_assoc, mul_assoc, invB37_mul hg, mul_one, mul_one] at h1
      exact Subtype.ext (RingHom.injective φ₁.toRingHom h1)
    · rintro c ⟨hc_bim, hcomm, hnrd_c⟩
      have hcg_comm : (c * g) * φ₁ ⟨0, 1⟩ = φ₁ ⟨0, 1⟩ * (c * g) := by
        have h1 : g * φ₁ ⟨0, 1⟩ = φ₂ ⟨0, 1⟩ * g := by
          rw [hφ₂_eq ⟨0, 1⟩, mul_assoc (g * _), invB37_mul hg, mul_one]
        rw [mul_assoc, h1, ← mul_assoc, ← hcomm, mul_assoc]
      obtain ⟨αK, hαK⟩ := centralizer_K_in_B37 hD_neg φ₁ hcg_comm
      have hle_𝔞' : ∀ z ∈ L37 i₁, z * φ₁ αK ∈ idealProd37 φ₁ (L37 i₁) 𝔞'.1 := by
        intro z hz
        rw [hL_𝔞', hαK, ← mul_assoc]
        fin_cases i₁ <;> fin_cases j
        · exact ⟨z * c, R1.mul_mem hz hc_bim, by simp⟩
        · exact ⟨z * c, R1_mul_mem_I12_37 hz hc_bim, by simp⟩
        · exact ⟨z * c, R1_mul_mem_I13_37 hz hc_bim, by simp⟩
        · rcases hc_bim with ⟨y, hy, rfl⟩
          refine ⟨(1 / 2 : ℚ) • (z * star y), I12_mul_star_I12_div2 hz hy, ?_⟩
          have hif : (if ¬ (⟨1, by decide⟩ : Fin 3) = 0 ∧ (⟨0, by decide⟩ : Fin 3) = 0 then (2 : ℚ) else 1) = 2 := by decide
          change ((1 / 2 : ℚ) • (z * star y)) * ((if ¬ (⟨1, by decide⟩ : Fin 3) = 0 ∧ (⟨0, by decide⟩ : Fin 3) = 0 then (2 : ℚ) else 1) • g) = (z * star y) * g
          rw [hif, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
        · exact ⟨z * c, I12_37_mul_R2 hz hc_bim, by simp⟩
        · exact ⟨z * c, I12_37_mul_I23_37 hz hc_bim, by simp⟩
        · rcases hc_bim with ⟨y, hy, rfl⟩
          refine ⟨(1 / 2 : ℚ) • (z * star y), I13_mul_star_I13_div2 hz hy, ?_⟩
          have hif : (if ¬ (⟨2, by decide⟩ : Fin 3) = 0 ∧ (⟨0, by decide⟩ : Fin 3) = 0 then (2 : ℚ) else 1) = 2 := by decide
          change ((1 / 2 : ℚ) • (z * star y)) * ((if ¬ (⟨2, by decide⟩ : Fin 3) = 0 ∧ (⟨0, by decide⟩ : Fin 3) = 0 then (2 : ℚ) else 1) • g) = (z * star y) * g
          rw [hif, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
        · rcases hc_bim with ⟨y, hy, rfl⟩
          exact ⟨z * star y, I13_mul_star_I23 hz hy, by simp⟩
        · exact ⟨z * c, I13_37_mul_R3 hz hc_bim, by simp⟩
      have hφ_O : φ₁ αK ∈ O37 i₁ := by
        rw [← mul_mem_L37_iff i₁]; intro z hz
        exact idealProd37_le φ₁
          (fun γ w hw ↦ (mul_mem_L37_iff i₁ _).mpr (algHom_mem_O37 hD_neg hD_fund i₁ φ₁ hφ₁ γ) w hw)
          𝔞'.1 (hle_𝔞' z hz)
      have hα_int : IsIntegral ℤ αK := by
        obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_O37 i₁ hφ_O
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ₁.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ₁.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B37 := RingHom.ext fun n ↦ by simp
        rw [← hφ_z]; exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ₁.toRingHom αK
      let α : 𝓞 K := ⟨αK, hα_int⟩
      have hα_mem : α ∈ 𝔞'.1 :=
        (mem_ideal_iff_L37_mul_le_idealProd37 hD_neg hD_fund hφ₁ h𝔞'_ne α).mp hle_𝔞'
      have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k := by
        have hq : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞'.1 * k : ℕ) : ℚ) := by
          rw [absNorm_span_singleton_eq_norm_K hD_neg α, ← nrd_algHom_B37 hD_neg φ₁ α.1,
            show φ₁ α.1 = c * g from hαK, nrd_mul_B37, hnrd_c, Nat.cast_mul, ← hnrd_scale_g]
          ring
        exact_mod_cast hq
      refine ⟨α, ⟨hα_mem, hα_norm⟩, ?_⟩
      rw [show φ₁ α.1 = c * g from hαK, mul_assoc, mul_invB37 hg, mul_one]
  rw [hbij_α, ← card_units_O_K_eq_two hD_neg hD_fund hχ37]
  let SI : Finset (nonZeroDivisors (Ideal (𝓞 K))) :=
    (Ideal.absNormFiber (𝓞 K) k).filter (fun I ↦ ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹)
  change Sα.ncard = Nat.card (𝓞 K)ˣ * SI.card
  have hgen : ∀ I ∈ SI, ∃ α : 𝓞 K, Ideal.span {α} = 𝔞'.1 * I.1 := by
    intro I hI
    simp only [SI, Finset.mem_filter] at hI
    have h1 : ClassGroup.mk0 (𝔞' * I) = 1 := by rw [map_mul, h𝔞'_cls, hI.2, mul_inv_cancel]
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
      obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem))
      have h𝔞'_pos : 0 < Ideal.absNorm 𝔞'.1 :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞'_ne)
      have h𝔟_norm : Ideal.absNorm 𝔟 = k :=
        mul_left_cancel₀ h𝔞'_pos.ne' (by rw [← map_mul, ← h𝔟_eq, hα_norm])
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ by rw [h0, Ideal.absNorm_bot] at h𝔟_norm; omega
      let I : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have hI_cls : ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← h𝔞'_cls, ← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, by simpa only [Ideal.submodule_span_eq, Submonoid.coe_mul] using h𝔟_eq.symm⟩
      exact ⟨I, ⟨h𝔟_norm, hI_cls⟩, h𝔟_eq⟩
    · rintro ⟨I, ⟨hI_norm, _⟩, hα_eq⟩
      exact ⟨(by rw [hα_eq]; exact Ideal.mul_le_left : Ideal.span {α} ≤ 𝔞'.1)
        (Ideal.subset_span (Set.mem_singleton α)), by rw [hα_eq, map_mul, hI_norm]⟩
  have hdisj : Set.PairwiseDisjoint (SI : Set (nonZeroDivisors (Ideal (𝓞 K)))) fib := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α h1 h2
    exact hne (Subtype.ext (mul_left_cancel₀ h𝔞'_ne (h1.symm.trans h2)))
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
    have : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_O_K_eq_two hD_neg hD_fund hχ37]; omega)
    rw [hfib_eq]; exact ⟨Set.finite_range _, Set.ncard_range_of_injective hinj⟩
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
          (by rw [Set.disjoint_iUnion₂_right]; intro I hI
              exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hI) (fun h ↦ ha (h ▸ hI)))
          (hf a (Finset.mem_insert_self a s)).1
          (s.finite_toSet.biUnion fun I hI ↦ (hf I (Finset.mem_insert_of_mem hI)).1),
        ih (hd.subset (Finset.subset_insert a s)) (fun I hI ↦ hf I (Finset.mem_insert_of_mem hI)),
        (hf a (Finset.mem_insert_self a s)).2]
      ring
  exact hbi SI hdisj hfib_card


/-! ### Section 4b: Conjugation on `Cl(K)` and `CW37` -/

lemma conjX37_clKAct37 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X37 D) :
    conjX37 D (clKAct37 hD_neg hD_fund A x) = clKAct37 hD_neg hD_fund A⁻¹ (conjX37 D x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have hconj_ne : conjIdeal 𝔞.1 ≠ ⊥ := conjIdeal_ne_bot h𝔞_ne
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
    ⟨conjIdeal 𝔞.1, mem_nonZeroDivisors_iff_ne_zero.mpr hconj_ne⟩
  rw [← classGroup_mk0_conjIdeal hD_neg 𝔞, clKAct37_mk0, clKAct37_mk0]
  rcases x with ⟨⟨i, φ⟩, hφ⟩
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd37_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
  rw [idealAct37_eq_of_rep (x := ⟨(i, φ), hφ⟩) hD_neg hD_fund 𝔞.1 h𝔞_ne hg hL_eq hφ']
  have hL_conj : idealProd37 (φ.comp (conjK D)) (L37 i) 𝔞'.1 = (L37 j).map (AddMonoidHom.mulRight g) := by
    rw [← hL_eq]
    refine le_antisymm ?_ ?_
    · rw [idealProd37, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, α, hα, rfl⟩
      have hα' : conjOK α ∈ 𝔞.1 := (mem_conjIdeal_iff 𝔞.1 α).mp hα
      exact AddSubgroup.subset_closure ⟨z, hz, conjOK α, hα', rfl⟩
    · rw [idealProd37, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, α, hα, rfl⟩
      have hα' : conjOK α ∈ 𝔞'.1 := (mem_conjIdeal_iff 𝔞.1 _).mpr (by rwa [conjOK_invol])
      refine AddSubgroup.subset_closure ⟨z, hz, conjOK α, hα', ?_⟩
      change z * φ α.1 = z * φ (conjK D (conjK D α.1))
      rw [conjK_invol]
  have hφ_conj : (φ.comp (conjK D)) (omegaD D) ∈ O37 i := (conjX37 D ⟨(i, φ), hφ⟩).2
  have hφ'_conj : ((conjB37 hg).toAlgHom.comp (φ.comp (conjK D))) (omegaD D) ∈ O37 j := by
    change (((conjB37 hg).toAlgHom.comp φ).comp (conjK D)) (omegaD D) ∈ O37 j
    exact (conjX37 D ⟨(j, (conjB37 hg).toAlgHom.comp φ), hφ'⟩).2
  have heq := idealAct37_eq_of_rep (x := ⟨(i, φ.comp (conjK D)), hφ_conj⟩) hD_neg hD_fund 𝔞'.1 hconj_ne hg hL_conj hφ'_conj
  exact (X37.ext rfl (AlgHom.ext fun _ ↦ rfl)).trans heq.symm

/-- The canonical class `CW37 ∈ Cl(K)` with `clKAct37 CW37 baseX37 = tau37 (conjX37 baseX37)`. -/
noncomputable def CW37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  (clK_equiv_X37Pos hD_neg hD_fund hχ37).symm
    ⟨tau37 D (conjX37 D (baseX37 hD_neg hD_fund hχ37)),
      tau37_conjX37_mem_X37Pos hD_neg hD_fund hχ37 ⟨1, clKAct37_one hD_neg hD_fund _⟩⟩

lemma clKAct37_CW37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    clKAct37 hD_neg hD_fund (CW37 hD_neg hD_fund hχ37) (baseX37 hD_neg hD_fund hχ37) =
      tau37 D (conjX37 D (baseX37 hD_neg hD_fund hχ37)) :=
  congrArg Subtype.val ((clK_equiv_X37Pos hD_neg hD_fund hχ37).apply_symm_apply _)

lemma tau37_conjX37_clKAct37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    (B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    tau37 D (conjX37 D (clKAct37 hD_neg hD_fund B (baseX37 hD_neg hD_fund hχ37))) =
      clKAct37 hD_neg hD_fund (CW37 hD_neg hD_fund hχ37 * B⁻¹) (baseX37 hD_neg hD_fund hχ37) := by
  rw [conjX37_clKAct37, ← clKAct37_tau37, ← clKAct37_CW37, ← clKAct37_mul]


/-! ### Section 4c: Orthogonal splitting partition and the two boundary sums -/

/-- The gluing set of pairs `(c₁, c₂)` of intertwiners (`c₁ ∈ bimod37 i₁ i₂`, `c₂ ∈ bimod37 i₁ (w37 i₂)`)
of norms `(n₁, n₂)` that glue to an element `b ∈ bimod37 i₁ i₂` via `δ₁ * b = c₁ + c₂ * j37`. -/
def GluingSet37 {D : ℤ} (x₁ x₂ : X37 D) (n₁ n₂ : ℕ) : Set (B37 × B37) :=
  { p | p.1 ∈ bimod37 x₁.1.1 x₂.1.1 ∧ p.2 ∈ bimod37 x₁.1.1 (w37 x₂.1.1) ∧
    x₁.1.2 ⟨0, 1⟩ * p.1 = p.1 * x₂.1.2 ⟨0, 1⟩ ∧
    x₁.1.2 ⟨0, 1⟩ * (p.2 * j37) = -(p.2 * j37) * x₂.1.2 ⟨0, 1⟩ ∧
    nrd p.1 = nrdScale37 x₁.1.1 x₂.1.1 * (n₁ : ℚ) ∧
    nrd p.2 = nrdScale37 x₁.1.1 (w37 x₂.1.1) * (n₂ : ℚ) ∧
    ∃ b ∈ bimod37 x₁.1.1 x₂.1.1, x₁.1.2 ⟨0, 1⟩ * b = p.1 + p.2 * j37 }


lemma bimod37_shell_finite (i₁ i₂ : Fin 3) (m : ℕ) :
    {b ∈ (bimod37 i₁ i₂ : Set B37) | nrd b = nrdScale37 i₁ i₂ * (m : ℚ)}.Finite := by
  have hfin_of_gram : ∀ (c : Gram37) (b : Fin 4 → B37) (M : AddSubgroup B37)
      (_hM : ∀ q, q ∈ M ↔ ∃ v, ofCoord b v = q) (s : ℚ)
      (_hs : ∀ v : Fin 4 → ℤ, ((2 / s) * nrd (ofCoord b v) : ℚ) = ((dotProduct (Matrix.vecMul v c.G) v : ℤ) : ℚ))
      (_hs_ne : s ≠ 0),
      {q ∈ (M : Set B37) | nrd q = s * (m : ℚ)}.Finite := by
    intro c b M hM s hs hs_ne
    have h1 := c.isPosDef_lattice.finite_vectorsOfNorm (2 * (m : ℚ))
    let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv c.G c.symm
    have hsub : {q ∈ (M : Set B37) | nrd q = s * (m : ℚ)} ⊆
        (fun v : c.lattice ↦ ofCoord b (e.symm v)) '' (c.lattice.vectorsOfNorm (2 * (m : ℚ))) := by
      rintro q ⟨hqM, hqn⟩
      obtain ⟨x, rfl⟩ := (hM q).mp hqM
      refine ⟨e x, ?_, congrArg (ofCoord b) (e.symm_apply_apply x)⟩
      change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm).norm
        (e x : Fin 4 → ℚ) = 2 * (m : ℚ)
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
        TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hs x, hqn]
      field_simp [hs_ne]
    exact (h1.image _).subset hsub
  have hstar_fin : ∀ (M M' : AddSubgroup B37), (M' : Set B37) = star '' (M : Set B37) → ∀ (s : ℚ),
      {q ∈ (M : Set B37) | nrd q = s}.Finite →
      {q ∈ (M' : Set B37) | nrd q = s}.Finite := by
    intro M M' hM' s hfin
    refine (hfin.image star).subset ?_
    intro b ⟨hbM', hnb⟩
    rw [hM'] at hbM'
    rcases hbM' with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, by rwa [← nrd_star_B37 x]⟩, rfl⟩
  fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [bimod37, nrdScale37]
  · exact hfin_of_gram gramA basisR1 R1.toAddSubgroup (fun _ ↦ Iff.rfl) 1
      (fun v ↦ by simp [nrd_B37, ofCoord_R1, gramA, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) one_ne_zero
  · exact hfin_of_gram gramB basisI12_37 I12 (fun _ ↦ Iff.rfl) 2
      (fun v ↦ by simp [nrd_B37, ofCoord_I12_37, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) two_ne_zero
  · exact hfin_of_gram gramB basisI13_37 I13 (fun _ ↦ Iff.rfl) 2
      (fun v ↦ by simp [nrd_B37, ofCoord_I13_37, ofCoord_I12_37, j37Conj, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) two_ne_zero
  · exact hstar_fin I12 I21_37 rfl (2 * (m : ℚ)) (hfin_of_gram gramB basisI12_37 I12 (fun _ ↦ Iff.rfl) 2
      (fun v ↦ by simp [nrd_B37, ofCoord_I12_37, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) two_ne_zero)
  · exact hfin_of_gram gramC basisR2 R2.toAddSubgroup (fun _ ↦ Iff.rfl) 1
      (fun v ↦ by simp [nrd_B37, ofCoord_R2, gramC, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) one_ne_zero
  · exact hfin_of_gram gramD basisI23_37 I23 (fun _ ↦ Iff.rfl) 1
      (fun v ↦ by simp [nrd_B37, ofCoord_I23_37, gramD, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) one_ne_zero
  · exact hstar_fin I13 I31_37 rfl (2 * (m : ℚ)) (hfin_of_gram gramB basisI13_37 I13 (fun _ ↦ Iff.rfl) 2
      (fun v ↦ by simp [nrd_B37, ofCoord_I13_37, ofCoord_I12_37, j37Conj, gramB, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) two_ne_zero)
  · exact hstar_fin I23 I32_37 rfl (1 * (m : ℚ)) (hfin_of_gram gramD basisI23_37 I23 (fun _ ↦ Iff.rfl) 1
      (fun v ↦ by simp [nrd_B37, ofCoord_I23_37, gramD, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) one_ne_zero)
  · exact hfin_of_gram gramC basisR3 R3.toAddSubgroup (fun _ ↦ Iff.rfl) 1
      (fun v ↦ by simp [nrd_B37, ofCoord_R3, ofCoord_R2, j37Conj, gramC, dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring) one_ne_zero

/-- Orthogonal splitting of the shell `{b ∈ bimod37 x₁.1.1 x₂.1.1 | nrd b = nrdScale37 * m}` for `m > 0`
into Boundary 1 (`c₂ = 0`), Boundary 2 (`c₁ = 0`), and the interior gluing sum. -/
lemma bimod37_ncard_eq_boundary_add_interior {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {x₁ x₂ : X37 D}
    (hx₁ : x₁ ∈ X37Pos hD_neg hD_fund hχ37)
    (hx₂ : x₂ ∈ X37Pos hD_neg hD_fund hχ37)
    {m : ℕ} (hm : 0 < m) :
    {b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) | nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard =
      {b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
        x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧ nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard +
      {b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
        x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧ nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard +
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
        (GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard := by
  classical
  set i₁ := x₁.1.1
  set i₂ := x₂.1.1
  set φ₁ := x₁.1.2
  set φ₂ := x₂.1.2
  set δ₁ := φ₁ ⟨0, 1⟩
  set δ₂ := φ₂ ⟨0, 1⟩
  set ω₁ := φ₁ (omegaD D)
  set ω₂ := φ₂ (omegaD D)
  have h2ω₁ : (2 : ℚ) • ω₁ - ((D : ℚ) : B37) = δ₁ := by
    have := congrArg φ₁ (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₁ ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B37) := by
      change φ₁ (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have h2ω₂ : (2 : ℚ) • ω₂ - ((D : ℚ) : B37) = δ₂ := by
    have := congrArg φ₂ (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₂ ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B37) := by
      change φ₂ (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have hδ₁_sq : δ₁ * δ₁ = ((D : ℚ) : B37) := phi_delta_sq φ₁
  have hδ₂_sq : δ₂ * δ₂ = ((D : ℚ) : B37) := phi_delta_sq φ₂
  have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2
  have hnrd_δ₁ : nrd δ₁ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B37 hD_neg φ₁ ⟨0, 1⟩]; simp [hD_abs_q]
  have hnrd_δ₂ : nrd δ₂ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B37 hD_neg φ₂ ⟨0, 1⟩]; simp [hD_abs_q]
  let c1 : B37 → B37 := fun b ↦ ω₁ * b + b * ω₂ - (D : ℚ) • b
  let c2 : B37 → B37 := fun b ↦ (ω₁ * b - b * ω₂) * invB37 j37
  have hc1_eq : ∀ b : B37, (2 : ℚ) • c1 b = δ₁ * b + b * δ₂ := fun b ↦ by
    dsimp only [c1]
    have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B37, x * ((D : ℚ) : B37) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hc2j_eq : ∀ b : B37, (2 : ℚ) • (c2 b * j37) = δ₁ * b - b * δ₂ := fun b ↦ by
    dsimp only [c2]
    rw [mul_assoc, invB37_mul j37_ne_zero, mul_one]
    have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B37, x * ((D : ℚ) : B37) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hsum_c : ∀ b : B37, c1 b + c2 b * j37 = δ₁ * b := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· + ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_add, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) + (δ₁ * b - b * δ₂)) = δ₁ * b := by ext <;> simp <;> ring
    rw [h1, h2]
  have hsub_c : ∀ b : B37, c1 b - c2 b * j37 = b * δ₂ := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· - ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_sub, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) - (δ₁ * b - b * δ₂)) = b * δ₂ := by ext <;> simp <;> ring
    rw [h1, h2]
  have hnrd_split : ∀ b : B37, nrd (c1 b) + 37 * nrd (c2 b) = (D.natAbs : ℚ) * nrd b := fun b ↦ by
    have hpara : ∀ x y : B37, nrd (x + y) + nrd (x - y) = 2 * (nrd x + nrd y) := fun x y ↦ by
      simp [nrd_B37]; ring
    have h1 := hpara (c1 b) (c2 b * j37)
    rw [hsum_c b, hsub_c b, nrd_mul_B37, nrd_mul_B37, hnrd_δ₁, hnrd_δ₂, nrd_mul_B37, nrd_j37] at h1
    linarith
  have hc1_comm : ∀ b : B37, δ₁ * c1 b = c1 b * δ₂ := fun b ↦ by
    have h1 : δ₁ * ((2 : ℚ) • c1 b) = ((2 : ℚ) • c1 b) * δ₂ := by
      rw [hc1_eq b, mul_add, add_mul, ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq]
      have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = x * ((D : ℚ) : B37) := fun x ↦ by ext <;> simp <;> ring
      rw [hD_mul b, add_comm, mul_assoc]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using h2
  have hc2j_anti : ∀ b : B37, δ₁ * (c2 b * j37) = -(c2 b * j37) * δ₂ := fun b ↦ by
    have h1 : δ₁ * ((2 : ℚ) • (c2 b * j37)) = -((2 : ℚ) • (c2 b * j37)) * δ₂ := by
      rw [hc2j_eq b, mul_sub, neg_sub, sub_mul, ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq]
      have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = x * ((D : ℚ) : B37) := fun x ↦ by ext <;> simp <;> ring
      rw [hD_mul b, mul_assoc]
    rw [Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc, ← smul_neg] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul, neg_mul] using h2
  have hc1_mem : ∀ {b : B37}, b ∈ bimod37 i₁ i₂ → c1 b ∈ bimod37 i₁ i₂ := by
    intro b hb
    dsimp only [c1]
    have hDb : (D : ℚ) • b ∈ bimod37 i₁ i₂ := by
      rw [show (D : ℚ) • b = (D : ℤ) • b from (Int.cast_smul_eq_zsmul ℚ D b).symm]
      exact (bimod37 i₁ i₂).zsmul_mem hb D
    exact (bimod37 i₁ i₂).sub_mem
      ((bimod37 i₁ i₂).add_mem (O37_mul_bimod37 i₁ i₂ x₁.2 hb) (bimod37_mul_O37 i₁ i₂ hb x₂.2)) hDb
  have hc2_mem : ∀ {b : B37}, b ∈ bimod37 i₁ i₂ → c2 b ∈ bimod37 i₁ (w37 i₂) := fun hb ↦
    antiIntertwine_mul_invB37_j37_mem_bimod37 hD_neg hD_fund hχ37 hx₁ hx₂ hb
  have hsc_pos : (0 : ℚ) < nrdScale37 i₁ i₂ := by
    have h : ∀ a b : Fin 3, (0 : ℚ) < nrdScale37 a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [nrdScale37]
    exact h i₁ i₂
  set S : Set B37 := {b ∈ (bimod37 i₁ i₂ : Set B37) | nrd b = nrdScale37 i₁ i₂ * (m : ℚ)}
  set B1 : Set B37 := {b ∈ (bimod37 i₁ i₂ : Set B37) | δ₁ * b = b * δ₂ ∧ nrd b = nrdScale37 i₁ i₂ * (m : ℚ)}
  set B2 : Set B37 := {b ∈ (bimod37 i₁ i₂ : Set B37) | δ₁ * b = -b * δ₂ ∧ nrd b = nrdScale37 i₁ i₂ * (m : ℚ)}
  set idxSet : Finset ℕ := (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁)
  let IntS : ℕ → Set B37 := fun n₁ ↦
    {b ∈ S | nrd (c1 b) = nrdScale37 i₁ i₂ * (n₁ : ℚ) ∧
      nrd (c2 b) = nrdScale37 i₁ (w37 i₂) * (((m * D.natAbs - n₁) / 37 : ℕ) : ℚ)}
  have hfin_S : S.Finite := bimod37_shell_finite i₁ i₂ m
  have hB1_sub : B1 ⊆ S := fun _ hb ↦ ⟨hb.1, hb.2.2⟩
  have hB2_sub : B2 ⊆ S := fun _ hb ↦ ⟨hb.1, hb.2.2⟩
  have hInt_sub : ∀ n₁, IntS n₁ ⊆ S := fun _ _ hb ↦ hb.1
  have hδ₁_ne : δ₁ ≠ 0 := by
    intro h0; have := nrd_pos_B37 (q := δ₁); rw [h0, show nrd (0 : B37) = 0 by simp [nrd_B37]] at hnrd_δ₁
    have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
    exact absurd hnrd_δ₁.symm (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hdisj_B12 : Disjoint B1 B2 := by
    rw [Set.disjoint_left]; rintro b ⟨_, h1, hn⟩ ⟨_, h2, _⟩
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      rw [h0, show nrd (0 : B37) = 0 by simp [nrd_B37]] at hn
      exact absurd hn.symm (mul_ne_zero hsc_pos.ne' (Nat.cast_ne_zero.mpr hm.ne'))
    have h2δb : (2 : ℚ) • (δ₁ * b) = 0 := by
      have : δ₁ * b + δ₁ * b = 0 := by
        calc δ₁ * b + δ₁ * b = b * δ₂ + (-b * δ₂) := congrArg₂ (· + ·) h1 h2
          _ = 0 := by simp
      have h2eq : (2 : ℚ) • (δ₁ * b) = δ₁ * b + δ₁ * b := by ext <;> simp <;> ring
      rw [h2eq, this]
    have hδb0 : δ₁ * b = 0 := by
      have := congrArg ((1 / 2 : ℚ) • ·) h2δb; simpa [smul_smul] using this
    exact (mul_eq_zero_B37 hδb0).elim hδ₁_ne hb_ne
  have hdisj_B_Int : Disjoint (B1 ∪ B2) (⋃ n₁ ∈ (idxSet : Set ℕ), IntS n₁) := by
    rw [Set.disjoint_left]
    rintro b (⟨_, h1, _⟩ | ⟨_, h2, _⟩) hInt
    · simp only [Set.mem_iUnion, Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hInt
      obtain ⟨n₁, ⟨⟨_, hn1_le⟩, h37⟩, _, _, hnc2⟩ := hInt
      have hc2_0 : c2 b = 0 := by
        have h := hc2j_eq b; rw [h1, sub_self] at h
        have h0 : c2 b * j37 = 0 := by have := congrArg ((1 / 2 : ℚ) • ·) h; simpa [smul_smul] using this
        exact (mul_eq_zero_B37 h0).resolve_right j37_ne_zero
      rw [hc2_0, show nrd (0 : B37) = 0 by simp [nrd_B37], nrdScale37_w37_right] at hnc2
      have hpos_n2 : 0 < (m * D.natAbs - n₁) / 37 := by
        have hpos_diff : 0 < m * D.natAbs - n₁ := by omega
        exact Nat.div_pos (Nat.le_of_dvd hpos_diff h37) (by norm_num)
      exact absurd hnc2.symm (mul_ne_zero hsc_pos.ne' (Nat.cast_ne_zero.mpr hpos_n2.ne'))
    · simp only [Set.mem_iUnion, Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hInt
      obtain ⟨n₁, ⟨⟨hn1_ge, _⟩, _⟩, _, hnc1, _⟩ := hInt
      have hc1_0 : c1 b = 0 := by
        have h := hc1_eq b; rw [h2, neg_mul, neg_add_cancel] at h
        have := congrArg ((1 / 2 : ℚ) • ·) h; simpa [smul_smul] using this
      rw [hc1_0, show nrd (0 : B37) = 0 by simp [nrd_B37]] at hnc1
      exact absurd hnc1.symm (mul_ne_zero hsc_pos.ne' (Nat.cast_ne_zero.mpr (by omega)))
  have hS_union : S = (B1 ∪ B2) ∪ (⋃ n₁ ∈ (idxSet : Set ℕ), IntS n₁) := by
    refine le_antisymm ?_ (Set.union_subset (Set.union_subset hB1_sub hB2_sub) (Set.iUnion₂_subset fun _ _ ↦ hInt_sub _))
    rintro b ⟨hb_mem, hb_nrd⟩
    obtain ⟨k₁, hk₁⟩ := nrd_bimod37_int i₁ i₂ (hc1_mem hb_mem)
    obtain ⟨k₂, hk₂⟩ := nrd_bimod37_int i₁ (w37 i₂) (hc2_mem hb_mem)
    rw [nrdScale37_w37_right] at hk₂
    have hk₁_nn : 0 ≤ k₁ := by exact_mod_cast (show (0 : ℚ) ≤ (k₁ : ℚ) by
      have := nrd_nonneg_B37 (c1 b); rw [hk₁] at this; nlinarith)
    have hk₂_nn : 0 ≤ k₂ := by exact_mod_cast (show (0 : ℚ) ≤ (k₂ : ℚ) by
      have := nrd_nonneg_B37 (c2 b); rw [hk₂] at this; nlinarith)
    set n₁ : ℕ := k₁.toNat
    set n₂ : ℕ := k₂.toNat
    have hn₁_eq : nrd (c1 b) = nrdScale37 i₁ i₂ * (n₁ : ℚ) := by
      rw [hk₁]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk₁_nn).symm
    have hn₂_eq : nrd (c2 b) = nrdScale37 i₁ i₂ * (n₂ : ℚ) := by
      rw [hk₂]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk₂_nn).symm
    have hsplit_nat : n₁ + 37 * n₂ = m * D.natAbs := by
      have hsp := hnrd_split b
      rw [hn₁_eq, hn₂_eq, hb_nrd] at hsp
      have hq : ((n₁ + 37 * n₂ : ℕ) : ℚ) = ((m * D.natAbs : ℕ) : ℚ) := by
        apply mul_left_cancel₀ hsc_pos.ne'; push_cast; linarith
      exact_mod_cast hq
    by_cases hn₂0 : n₂ = 0
    · left; left; refine ⟨hb_mem, ?_, hb_nrd⟩
      have hc2_0 : c2 b = 0 := nrd_eq_zero_iff_B37.mp (by rw [hn₂_eq, hn₂0]; simp)
      have h := hc2j_eq b; rw [hc2_0, zero_mul, smul_zero] at h
      exact sub_eq_zero.mp h.symm
    · by_cases hn₁0 : n₁ = 0
      · left; right; refine ⟨hb_mem, ?_, hb_nrd⟩
        have hc1_0 : c1 b = 0 := nrd_eq_zero_iff_B37.mp (by rw [hn₁_eq, hn₁0]; simp)
        have h := hc1_eq b; rw [hc1_0, smul_zero] at h
        have := eq_neg_of_add_eq_zero_left h.symm; rwa [neg_mul]
      · right
        simp only [Set.mem_iUnion, Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨n₁, ⟨⟨by omega, by omega⟩, ⟨n₂, by omega⟩⟩, ⟨hb_mem, hb_nrd⟩, hn₁_eq, ?_⟩
        rw [nrdScale37_w37_right, hn₂_eq]
        congr 2; omega
  have hdisj_Int : Set.PairwiseDisjoint (idxSet : Set ℕ) IntS := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, ha, _⟩ ⟨_, hb, _⟩
    have hq : (a : ℚ) = (b : ℚ) := mul_left_cancel₀ hsc_pos.ne' (ha.symm.trans hb)
    exact hab (by exact_mod_cast hq)
  have hfin_Int : ∀ n₁ ∈ idxSet, (IntS n₁).Finite := fun n₁ _ ↦ hfin_S.subset (hInt_sub n₁)
  have hInt_eq : ∀ n₁ ∈ idxSet, (IntS n₁).ncard = (GluingSet37 x₁ x₂ n₁ ((m * D.natAbs - n₁) / 37)).ncard := by
    intro n₁ hn₁
    simp only [idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
    refine Set.ncard_congr (fun b _ ↦ (c1 b, c2 b)) ?_ ?_ ?_
    · rintro b ⟨⟨hb_mem, _⟩, hnc1, hnc2⟩
      exact ⟨hc1_mem hb_mem, hc2_mem hb_mem, hc1_comm b, hc2j_anti b, hnc1, hnc2, b, hb_mem, (hsum_c b).symm⟩
    · intro b₁ b₂ _ _ heq
      have h1 : c1 b₁ = c1 b₂ := congrArg Prod.fst heq
      have h2 : c2 b₁ = c2 b₂ := congrArg Prod.snd heq
      have h3 : δ₁ * b₁ = δ₁ * b₂ := by rw [← hsum_c b₁, ← hsum_c b₂, h1, h2]
      have h4 := congrArg (invB37 δ₁ * ·) h3
      rwa [← mul_assoc, ← mul_assoc, invB37_mul hδ₁_ne, one_mul, one_mul] at h4
    · rintro ⟨p1, p2⟩ ⟨hp1, hp2, hp1_comm, hp2_anti, hp1_nrd, hp2_nrd, b, hb_mem, hb_eq⟩
      have h_eq1 : c1 b = p1 := by
        have hsum : δ₁ * b + b * δ₂ = (2 : ℚ) • p1 := by
          have hbδ2 : b * δ₂ = p1 - p2 * j37 := by
            have h1 : δ₁ * (δ₁ * b) = δ₁ * (p1 + p2 * j37) := congrArg (δ₁ * ·) hb_eq
            rw [← mul_assoc, hδ₁_sq, mul_add, hp1_comm, hp2_anti] at h1
            have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
            rw [hD_mul] at h1
            have h2 := congrArg (· * δ₂) h1
            rw [Algebra.smul_mul_assoc, add_mul, mul_assoc p1, hδ₂_sq, mul_assoc (-(p2 * j37)), hδ₂_sq] at h2
            have hmul_D : ∀ x : B37, x * ((D : ℚ) : B37) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
            rw [hmul_D, hmul_D, ← smul_add] at h2
            have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
            have h3 := congrArg ((D : ℚ)⁻¹ • ·) h2
            rw [smul_smul, smul_smul, inv_mul_cancel₀ hDq, one_smul, one_smul] at h3
            rw [h3]; ext <;> simp <;> ring
          rw [hb_eq, hbδ2]; ext <;> simp <;> ring
        have h2 := (hc1_eq b).trans hsum
        have h3 := congrArg ((1 / 2 : ℚ) • ·) h2; simpa [smul_smul] using h3
      have h_eq2 : c2 b = p2 := by
        have h1 : c2 b * j37 = p2 * j37 := by
          have h2 := hsum_c b; rw [h_eq1, hb_eq] at h2; exact add_left_cancel h2
        have h2 := congrArg (· * invB37 j37) h1
        have hl : c2 b * j37 * invB37 j37 = c2 b := by rw [mul_assoc, mul_invB37 j37_ne_zero, mul_one]
        have hr : p2 * j37 * invB37 j37 = p2 := by rw [mul_assoc, mul_invB37 j37_ne_zero, mul_one]
        rw [← hl, ← hr]; exact h2
      refine ⟨b, ⟨⟨hb_mem, ?_⟩, h_eq1.symm ▸ hp1_nrd, h_eq2.symm ▸ hp2_nrd⟩, Prod.ext h_eq1 h_eq2⟩
      have hsp := hnrd_split b
      rw [h_eq1, h_eq2, hp1_nrd, hp2_nrd, nrdScale37_w37_right] at hsp
      have hD_pos : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
      have hnat : n₁ + 37 * ((m * D.natAbs - n₁) / 37) = m * D.natAbs := by
        have hmul : 37 * ((m * D.natAbs - n₁) / 37) = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁.2
        omega
      have hq : (n₁ : ℚ) + 37 * (((m * D.natAbs - n₁) / 37 : ℕ) : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by
        exact_mod_cast hnat
      apply mul_left_cancel₀ hD_pos.ne'
      linear_combination -hsp + nrdScale37 i₁ i₂ * hq
  have hbi : ∀ (s : Finset ℕ), Set.PairwiseDisjoint (s : Set ℕ) IntS → (∀ a ∈ s, (IntS a).Finite) →
      (⋃ a ∈ (s : Set ℕ), IntS a).ncard = ∑ a ∈ s, (IntS a).ncard := by
    intro s; induction s using Finset.induction with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro hd hf
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha,
        Set.ncard_union_eq
          (by rw [Set.disjoint_iUnion₂_right]; intro b hb
              exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb)))
          (hf a (Finset.mem_insert_self a s))
          (s.finite_toSet.biUnion fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih (hd.subset (Finset.subset_insert a s)) (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]
  rw [hS_union,
    Set.ncard_union_eq hdisj_B_Int ((hfin_S.subset hB1_sub).union (hfin_S.subset hB2_sub))
      (idxSet.finite_toSet.biUnion hfin_Int),
    Set.ncard_union_eq hdisj_B12 (hfin_S.subset hB1_sub) (hfin_S.subset hB2_sub),
    hbi idxSet hdisj_Int hfin_Int,
    Finset.sum_congr rfl hInt_eq]

/-- Boundary 1 sum (`c₂ = 0`): equals `2 * thetaKConstTerm * rK m`. -/
lemma sum_boundary_n2_zero_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℂ) *
      ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
            x₁.1.2 ⟨0, 1⟩ * b = b * x₂.1.2 ⟨0, 1⟩ ∧
            nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) =
      2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
  classical
  have : Finite (X37Pos hD_neg hD_fund hχ37) := Set.finite_coe_iff.mp (finite_X37Pos hD_neg hD_fund hχ37)
  let : Fintype (X37Pos hD_neg hD_fund hχ37) := Fintype.ofFinite _
  let e := clK_equiv_X37Pos hD_neg hD_fund hχ37
  have hsum_eq : ∀ f : X37 D → ℂ,
      ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
        ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), f (e A).1 := by
    intro f
    have h1 : ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
        ∑ x : X37Pos hD_neg hD_fund hχ37, f x.1 := by
      rw [← Finset.sum_attach (finite_X37Pos hD_neg hD_fund hχ37).toFinset]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, (Set.Finite.mem_toFinset _).mpr y.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, ← Equiv.sum_comp e]
  rw [hsum_eq]; simp_rw [hsum_eq]
  have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ({b ∈ (bimod37 (e A).1.1.1 (e B).1.1.1 : Set B37) |
        (e A).1.1.2 ⟨0, 1⟩ * b = b * (e B).1.1.2 ⟨0, 1⟩ ∧
        nrd b = nrdScale37 (e A).1.1.1 (e B).1.1.1 * (m : ℚ)}.ncard : ℂ) =
      2 * (GrossGenus.idealClassCount (B⁻¹ * A) m : ℂ) := by
    intro A B
    have hC : clKAct37 hD_neg hD_fund (A⁻¹ * B) (e A).1 = (e B).1 := by
      change clKAct37 hD_neg hD_fund (A⁻¹ * B) (clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37)) =
        clKAct37 hD_neg hD_fund B (baseX37 hD_neg hD_fund hχ37)
      rw [← clKAct37_mul, mul_inv_cancel_left]
    have hcard := card_intertwining_37_eq hD_neg hD_fund hχ37 (A⁻¹ * B) hC hm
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
    rw [h1]; exact sum_idealClassCount_eq_rK hD_neg hD_fund hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
      (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) / 2 := by
    have h1 : ((NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) =
        -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 :=
      GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    rw [card_units_O_K_eq_two hD_neg hD_fund hχ37, NumberField.classNumber] at h1
    change -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 = _
    rw [← h1]; norm_num
  rw [htheta]; ring

/-- Boundary 2 sum (`c₁ = 0`): equals `if 37 ∣ m then 2 * thetaKConstTerm * rK (m / 37) else 0`. -/
lemma sum_boundary_n1_zero_37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℂ) *
      ∑ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∑ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
          ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
            x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
            nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) =
      if 37 ∣ m then
        2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / 37)
      else 0 := by
  classical
  have : Finite (X37Pos hD_neg hD_fund hχ37) := Set.finite_coe_iff.mp (finite_X37Pos hD_neg hD_fund hχ37)
  let : Fintype (X37Pos hD_neg hD_fund hχ37) := Fintype.ofFinite _
  have hb_div37 : ∀ {x₁ x₂ : X37 D},
      x₁ ∈ X37Pos hD_neg hD_fund hχ37 → x₂ ∈ X37Pos hD_neg hD_fund hχ37 →
      ∀ b ∈ bimod37 x₁.1.1 x₂.1.1,
        x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ →
        b * invB37 j37 ∈ bimod37 x₁.1.1 (w37 x₂.1.1) := by
    intro x₁ x₂ hx₁ hx₂ b hb hanti
    have hanti_j := antiIntertwine_mul_invB37_j37_mem_bimod37 hD_neg hD_fund hχ37 hx₁ hx₂ hb
    have h1 : x₁.1.2 (omegaD D) * b - b * x₂.1.2 (omegaD D) = x₁.1.2 ⟨0, 1⟩ * b := by
      have h2ω₁ : (2 : ℚ) • x₁.1.2 (omegaD D) - ((D : ℚ) : B37) = x₁.1.2 ⟨0, 1⟩ := by
        have := congrArg x₁.1.2 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₁.1.2 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B37) := by
          change x₁.1.2 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have h2ω₂ : (2 : ℚ) • x₂.1.2 (omegaD D) - ((D : ℚ) : B37) = x₂.1.2 ⟨0, 1⟩ := by
        have := congrArg x₂.1.2 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₂.1.2 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B37) := by
          change x₂.1.2 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37); rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have hD_mul : ∀ x : B37, ((D : ℚ) : B37) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
      have hmul_D : ∀ x : B37, x * ((D : ℚ) : B37) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
      have h2 : (2 : ℚ) • (x₁.1.2 (omegaD D) * b - b * x₂.1.2 (omegaD D)) =
          (2 : ℚ) • (x₁.1.2 ⟨0, 1⟩ * b) := by
        rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
        have h3 : (2 : ℚ) • x₁.1.2 (omegaD D) * b - b * (2 : ℚ) • x₂.1.2 (omegaD D) =
            x₁.1.2 ⟨0, 1⟩ * b - b * x₂.1.2 ⟨0, 1⟩ := by
          rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, hD_mul, hmul_D]; ext <;> simp
        rw [h3, show b * x₂.1.2 ⟨0, 1⟩ = -(x₁.1.2 ⟨0, 1⟩ * b) by rw [hanti]; simp]
        ext <;> simp <;> ring
      have h3 := congrArg ((1 / 2 : ℚ) • ·) h2; simpa [smul_smul] using h3
    rw [h1] at hanti_j
    obtain ⟨k, hk⟩ := nrd_bimod37_int x₁.1.1 x₂.1.1 hb
    obtain ⟨k', hk'⟩ := nrd_bimod37_int x₁.1.1 (w37 x₂.1.1) hanti_j
    rw [nrdScale37_w37_right] at hk'
    have hD_not37 : ¬ (37 : ℤ) ∣ D := by
      intro hdvd
      have h0 : (D : ZMod 37) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 37).mpr hdvd
      exact not_isSquare_zmod37_of_chiD_neg_one hD_fund hχ37 (h0 ▸ ⟨0, by simp⟩)
    have hnrd_δ₁ : nrd (x₁.1.2 ⟨0, 1⟩) = -(D : ℚ) := by rw [nrd_algHom_B37 hD_neg x₁.1.2 ⟨0, 1⟩]; simp
    have h37_Dk : (-D) * k = 37 * k' := by
      have hsc_pos : (0 : ℚ) < nrdScale37 x₁.1.1 x₂.1.1 := by
        have h : ∀ a b : Fin 3, (0 : ℚ) < nrdScale37 a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [nrdScale37]
        exact h x₁.1.1 x₂.1.1
      have hq : nrd (x₁.1.2 ⟨0, 1⟩ * b * invB37 j37) =
          (-(D : ℚ)) * (nrdScale37 x₁.1.1 x₂.1.1 * (k : ℚ)) / 37 := by
        rw [nrd_mul_B37, nrd_mul_B37, hnrd_δ₁, hk, invB37_j37_eq,
          show nrd ((-1 / 37 : ℚ) • j37) = 1 / 37 by simp [nrd_B37, j37]; norm_num]; ring
      rw [hk'] at hq
      have hq2 : (((-D) * k : ℤ) : ℚ) = ((37 * k' : ℤ) : ℚ) := by
        push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
      exact_mod_cast hq2
    have h37_k : (37 : ℤ) ∣ k := by
      have hp37 : Prime (37 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)
      rcases hp37.dvd_mul.mp ⟨k', h37_Dk⟩ with h | h
      · exact absurd (dvd_neg.mp h) hD_not37
      · exact h
    exact mul_invB37_j37_mem_bimod37_of_dvd x₁.1.1 x₂.1.1 hb hk h37_k
  split_ifs with h37m
  · have hm37_pos : 0 < m / 37 := Nat.div_pos (Nat.le_of_dvd hm h37m) (by norm_num)
    let e := clK_equiv_X37Pos hD_neg hD_fund hχ37
    have hsum_eq : ∀ f : X37 D → ℂ,
        ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
          ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), f (e A).1 := by
      intro f
      have h1 : ∑ x ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset, f x =
          ∑ x : X37Pos hD_neg hD_fund hχ37, f x.1 := by
        rw [← Finset.sum_attach (finite_X37Pos hD_neg hD_fund hχ37).toFinset]
        exact Finset.sum_bij (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.1, (Set.Finite.mem_toFinset _).mpr y.2⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1, ← Equiv.sum_comp e]
    rw [hsum_eq]; simp_rw [hsum_eq]
    have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ({b ∈ (bimod37 (e A).1.1.1 (e B).1.1.1 : Set B37) |
          (e A).1.1.2 ⟨0, 1⟩ * b = -b * (e B).1.1.2 ⟨0, 1⟩ ∧
          nrd b = nrdScale37 (e A).1.1.1 (e B).1.1.1 * (m : ℚ)}.ncard : ℂ) =
        2 * (GrossGenus.idealClassCount ((CW37 hD_neg hD_fund hχ37 * B⁻¹)⁻¹ * A) (m / 37) : ℂ) := by
      intro A B
      set y₂ : X37 D := tau37 D (conjX37 D (e B).1)
      have hbij : {b ∈ (bimod37 (e A).1.1.1 (e B).1.1.1 : Set B37) |
            (e A).1.1.2 ⟨0, 1⟩ * b = -b * (e B).1.1.2 ⟨0, 1⟩ ∧
            nrd b = nrdScale37 (e A).1.1.1 (e B).1.1.1 * (m : ℚ)}.ncard =
          {c ∈ (bimod37 (e A).1.1.1 y₂.1.1 : Set B37) |
            (e A).1.1.2 ⟨0, 1⟩ * c = c * y₂.1.2 ⟨0, 1⟩ ∧
            nrd c = nrdScale37 (e A).1.1.1 y₂.1.1 * ((m / 37 : ℕ) : ℚ)}.ncard := by
        refine Set.ncard_congr (fun b _ ↦ b * invB37 j37) ?_ ?_ ?_
        · rintro b ⟨hb, hanti, hnrd⟩
          refine ⟨hb_div37 (e A).2 (e B).2 b hb hanti, ?_, ?_⟩
          · change (e A).1.1.2 ⟨0, 1⟩ * (b * invB37 j37) =
              (b * invB37 j37) * j37Conj ((e B).1.1.2 (conjK D ⟨0, 1⟩))
            have hconjδ : conjK D (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by
              ext <;> simp [conjK]
            rw [hconjδ, map_neg, j37Conj_neg, j37Conj_eq, ← mul_assoc, hanti, mul_neg, neg_mul, neg_mul,
              mul_assoc b (invB37 j37), mul_assoc j37 _ (invB37 j37), ← mul_assoc (invB37 j37) j37,
              invB37_mul j37_ne_zero, one_mul, mul_assoc]
          · rw [nrd_mul_B37, hnrd, nrd_invB37 j37_ne_zero, nrd_j37, show y₂.1.1 = w37 (e B).1.1.1 from rfl,
              nrdScale37_w37_right]
            have hm37q : (m : ℚ) = 37 * ((m / 37 : ℕ) : ℚ) := by
              exact_mod_cast (Nat.mul_div_cancel' h37m).symm
            rw [hm37q]; ring
        · intro b₁ b₂ _ _ heq
          have := congrArg (· * j37) heq
          rwa [mul_assoc, mul_assoc, invB37_mul j37_ne_zero, mul_one, mul_one] at this
        · rintro c ⟨hc, hcomm, hnrd⟩
          refine ⟨c * j37, ⟨?_, ?_, ?_⟩, by rw [mul_assoc, mul_invB37 j37_ne_zero, mul_one]⟩
          · have h1 := bimod37_mul_j37 (e A).1.1.1 (w37 (e B).1.1.1) hc
            rwa [w37_invol] at h1
          · change (e A).1.1.2 ⟨0, 1⟩ * c = c * j37Conj ((e B).1.1.2 (conjK D ⟨0, 1⟩)) at hcomm
            have hconjδ : conjK D (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by
              ext <;> simp [conjK]
            rw [hconjδ, map_neg, j37Conj_neg, j37Conj_eq] at hcomm
            calc (e A).1.1.2 ⟨0, 1⟩ * (c * j37)
                = ((e A).1.1.2 ⟨0, 1⟩ * c) * j37 := by rw [mul_assoc]
              _ = (c * -(j37 * (e B).1.1.2 ⟨0, 1⟩ * invB37 j37)) * j37 := by rw [hcomm]
              _ = -(c * j37) * (e B).1.1.2 ⟨0, 1⟩ := by
                  rw [mul_neg, neg_mul, neg_mul]; simp only [mul_assoc, invB37_mul j37_ne_zero, mul_one]
          · rw [nrd_mul_B37, hnrd, nrd_j37, show y₂.1.1 = w37 (e B).1.1.1 from rfl, nrdScale37_w37_right]
            have hm37q : (m : ℚ) = 37 * ((m / 37 : ℕ) : ℚ) := by
              exact_mod_cast (Nat.mul_div_cancel' h37m).symm
            rw [hm37q]; ring
      rw [hbij]
      have hC : clKAct37 hD_neg hD_fund (A⁻¹ * (CW37 hD_neg hD_fund hχ37 * B⁻¹)) (e A).1 = y₂ := by
        dsimp only [y₂, e]
        change clKAct37 hD_neg hD_fund (A⁻¹ * (CW37 hD_neg hD_fund hχ37 * B⁻¹))
            (clKAct37 hD_neg hD_fund A (baseX37 hD_neg hD_fund hχ37)) =
          tau37 D (conjX37 D (clKAct37 hD_neg hD_fund B (baseX37 hD_neg hD_fund hχ37)))
        rw [tau37_conjX37_clKAct37, ← clKAct37_mul, mul_inv_cancel_left]
      have hcard := card_intertwining_37_eq hD_neg hD_fund hχ37 _ hC hm37_pos
      rw [mul_inv_rev, inv_inv] at hcard
      exact_mod_cast hcard
    simp_rw [hterm, ← Finset.mul_sum]
    have hinner : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          (GrossGenus.idealClassCount ((CW37 hD_neg hD_fund hχ37 * B⁻¹)⁻¹ * A) (m / 37) : ℂ) =
        RankinSelbergOne.rK hD_fund (m / 37) := by
      intro A
      let eqv : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
          ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
        ((Equiv.inv _).trans (Equiv.mulLeft (CW37 hD_neg hD_fund hχ37))).trans
          ((Equiv.inv _).trans (Equiv.mulRight A))
      have h1 := Equiv.sum_comp eqv (fun C ↦ (GrossGenus.idealClassCount C (m / 37) : ℂ))
      change ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount (eqv B) (m / 37) : ℂ) = _
      rw [h1]; exact sum_idealClassCount_eq_rK hD_neg hD_fund hm37_pos
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
        (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) / 2 := by
      have h1 : ((NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) /
          (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) =
          -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 :=
        GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
      rw [card_units_O_K_eq_two hD_neg hD_fund hχ37, NumberField.classNumber] at h1
      change -((TauTrack.S75.TwistFricke.chiD hD_fund).generalizedBernoulli 1) / 2 = _
      rw [← h1]; norm_num
    rw [htheta]; ring
  · have hzero : ∀ x₁ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ∀ x₂ ∈ (finite_X37Pos hD_neg hD_fund hχ37).toFinset,
        ({b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
          x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
          nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)}.ncard : ℂ) = 0 := by
      intro x₁ hx₁ x₂ hx₂
      have hempty : {b ∈ (bimod37 x₁.1.1 x₂.1.1 : Set B37) |
          x₁.1.2 ⟨0, 1⟩ * b = -b * x₂.1.2 ⟨0, 1⟩ ∧
          nrd b = nrdScale37 x₁.1.1 x₂.1.1 * (m : ℚ)} = ∅ := by
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hb, hanti, hnrd⟩
        have hbj := hb_div37 ((Set.Finite.mem_toFinset _).mp hx₁) ((Set.Finite.mem_toFinset _).mp hx₂) b hb hanti
        obtain ⟨k, hk⟩ := nrd_bimod37_int x₁.1.1 (w37 x₂.1.1) hbj
        rw [nrdScale37_w37_right] at hk
        have hsc_pos : (0 : ℚ) < nrdScale37 x₁.1.1 x₂.1.1 := by
          have h : ∀ a b : Fin 3, (0 : ℚ) < nrdScale37 a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [nrdScale37]
          exact h x₁.1.1 x₂.1.1
        have hq : ((m : ℤ) : ℚ) = ((37 * k : ℤ) : ℚ) := by
          rw [nrd_mul_B37, hnrd, nrd_invB37 j37_ne_zero, nrd_j37] at hk
          push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
        have hz : (m : ℤ) = 37 * k := by exact_mod_cast hq
        exact h37m (Int.ofNat_dvd.mp ⟨k, hz⟩)
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
    rw [Finset.sum_eq_zero fun x₁ hx₁ ↦ Finset.sum_eq_zero fun x₂ hx₂ ↦ hzero x₁ hx₁ x₂ hx₂, mul_zero]


/-! ### Section 4d: Level-37 genus theory (delegating to `GrossGenusTheory`) -/

set_option maxHeartbeats 1200000 in
lemma genusChar_CW37_eq_chiD_neg37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (CW37 hD_neg hD_fund hχ37) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) := by
  intro hP_fund
  classical
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  obtain ⟨hp_prime, _, _, hp_dvd_D, hcop_P_iff, hp_ne37⟩ :=
    primeDiscrsOf_props 37 hD_neg hD_fund hχ37 hP
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  set C_W := CW37 hD_neg hD_fund hχ37
  obtain ⟨I_W, hIW_cls, hIW_cop⟩ := coprime_rep_of_classGroup hD_neg hD_fund hP C_W
  set x₀ := baseX37 hD_neg hD_fund hχ37
  set i₀ := x₀.1.1
  set φ₀ := x₀.1.2
  have htau_eq : tau37 D (conjX37 D x₀) = clKAct37 hD_neg hD_fund C_W x₀ :=
    (clKAct37_CW37 hD_neg hD_fund hχ37).symm
  have hI_pos : 0 < Ideal.absNorm I_W.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I_W.2))
  have hcnt_pos : 0 < GrossGenus.idealClassCount (D := D) C_W⁻¹ (Ideal.absNorm I_W.1) :=
    idealClassCount_inv_pos_of_mk0 hD_neg I_W hIW_cls
  set xW : X37 D := tau37 D (conjX37 D x₀)
  have hcard_int := card_intertwining_37_eq hD_neg hD_fund hχ37 (x₁ := x₀) (x₂ := xW) C_W htau_eq.symm hI_pos
  have hset_ne : {b ∈ (bimod37 i₀ (w37 i₀) : Set B37) |
      φ₀ ⟨0, 1⟩ * b = b * xW.1.2 ⟨0, 1⟩ ∧
      nrd b = nrdScale37 i₀ (w37 i₀) * (Ideal.absNorm I_W.1 : ℚ)}.Nonempty := by
    have hpos : 0 < {b ∈ (bimod37 x₀.1.1 xW.1.1 : Set B37) |
        x₀.1.2 ⟨0, 1⟩ * b = b * xW.1.2 ⟨0, 1⟩ ∧
        nrd b = nrdScale37 x₀.1.1 xW.1.1 * (Ideal.absNorm I_W.1 : ℚ)}.ncard := by
      rw [hcard_int]; exact Nat.mul_pos (by decide) hcnt_pos
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨c, hc_mem, hc_comm, hc_nrd⟩ := hset_ne
  have hsc1 : nrdScale37 i₀ (w37 i₀) = 1 := by
    rw [nrdScale37_w37_right]
    have : ∀ i : Fin 3, nrdScale37 i i = 1 := fun i ↦ by fin_cases i <;> rfl
    exact this i₀
  rw [hsc1, one_mul] at hc_nrd
  set δ₀ := φ₀ ⟨0, 1⟩
  set z := c * j37
  have hz_O37 : z ∈ O37 i₀ := by
    have h1 := bimod37_mul_j37 i₀ (w37 i₀) hc_mem
    rw [w37_invol] at h1
    have hmem : ∀ (i : Fin 3) (x : B37), x ∈ bimod37 i i → x ∈ O37 i := fun i x hx ↦ by
      fin_cases i <;> simpa [bimod37, O37] using hx
    exact hmem i₀ z h1
  have hδ₀_O37 : δ₀ ∈ O37 i₀ := by
    have h2ω : (2 : ℚ) • φ₀ (omegaD D) - ((D : ℚ) : B37) = δ₀ := by
      have := congrArg φ₀ (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : φ₀ ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B37) := by
        change φ₀ (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B37)
        rw [AlgHom.commutes]; ext <;> simp
      rwa [hD_map] at this
    rw [← h2ω]
    have h2 : (2 : ℚ) • φ₀ (omegaD D) = (2 : ℤ) • φ₀ (omegaD D) := by norm_cast
    have hD_mem : ((D : ℚ) : B37) ∈ O37 i₀ := by
      have : ((D : ℚ) : B37) = (D : B37) := by norm_cast
      rw [this]; exact intCast_mem (O37 i₀) D
    rw [h2]; exact (O37 i₀).sub_mem ((O37 i₀).zsmul_mem x₀.2 2) hD_mem
  have hδ₀_re : δ₀.re = 0 := by
    have hsq := phi_delta_sq φ₀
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
    rw [nrd_algHom_B37 hD_neg φ₀ ⟨0, 1⟩]; simp [hD_abs_q]
  have hz_nrd : nrd z = 37 * (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B37, hc_nrd, nrd_j37]; ring
  have hδ₀_z_anti : δ₀ * z = -(z * δ₀) := by
    have htau_δ : xW.1.2 ⟨0, 1⟩ = j37Conj (-δ₀) := by
      show j37Conj (φ₀ (conjK D ⟨0, 1⟩)) = j37Conj (-δ₀)
      have hneg : conjK D (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by ext <;> simp [conjK]
      rw [hneg, map_neg]
    rw [htau_δ] at hc_comm
    have hj_conj : ∀ x : B37, j37Conj x * j37 = j37 * x := fun x ↦ by
      rw [j37Conj_eq, mul_assoc, invB37_mul j37_ne_zero, mul_one]
    calc δ₀ * z = (δ₀ * c) * j37 := (mul_assoc _ _ _).symm
      _ = c * (j37Conj (-δ₀) * j37) := by rw [hc_comm, mul_assoc]
      _ = c * (j37 * (-δ₀)) := by rw [hj_conj]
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
    have hsq : z.re ^ 2 * (2 * δ₀.imI ^ 2 + 37 * δ₀.imJ ^ 2 + 74 * δ₀.imK ^ 2) = 0 := by
      linear_combination (2 * z.re * δ₀.imI) * h1 + (37 * z.re * δ₀.imJ) * h2 + (74 * z.re * δ₀.imK) * h3
    have hdn : 2 * δ₀.imI ^ 2 + 37 * δ₀.imJ ^ 2 + 74 * δ₀.imK ^ 2 = (D.natAbs : ℚ) := by
      have := hδ₀_nrd; rw [nrd_B37, hδ₀_re] at this; linarith
    rw [hdn] at hsq
    have hDne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hDne)
  -- Every `x ∈ O37 i₀` with `x.re = 0` has `8 • x = ⟨0, a, b, c⟩` for integers `a, b, c`!
  have h8_int : ∀ x ∈ O37 i₀, x.re = 0 → ∃ a b c : ℤ, (8 : ℚ) • x = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    have h8_gen : ∀ (i : Fin 3) (x : B37), x ∈ O37 i → x.re = 0 →
        ∃ a b c : ℤ, (8 : ℚ) • x = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
      intro i x hx hre
      fin_cases i
      · obtain ⟨w, rfl⟩ := hx
        rw [ofCoord_R1] at hre
        refine ⟨8 * w 1 - 2 * w 2 - 4 * w 3, 4 * w 3, 2 * w 2, ?_⟩
        ext
        · simp [ofCoord_R1]; linarith
        · simp [ofCoord_R1]; ring
        · simp [ofCoord_R1]; ring
        · simp [ofCoord_R1]; ring
      · obtain ⟨w, rfl⟩ := hx
        rw [ofCoord_R2] at hre
        refine ⟨3 * w 1 - 7 * w 2 - 6 * w 3, -2 * w 1 - 2 * w 2, -w 1 + w 2 - 2 * w 3, ?_⟩
        ext
        · simp [ofCoord_R2]; linarith
        · simp [ofCoord_R2]; ring
        · simp [ofCoord_R2]; ring
        · simp [ofCoord_R2]; ring
      · have hx2 : j37Conj x ∈ R2 := (j37Conj_mem_O37_iff 1 x).mpr hx
        obtain ⟨w, hw⟩ := hx2
        have hx_eq : x = j37Conj (ofCoord basisR2 w) := by rw [hw, j37Conj_invol]
        rw [hx_eq] at hre ⊢
        rw [ofCoord_R2] at hre
        refine ⟨-(3 * w 1 - 7 * w 2 - 6 * w 3), -2 * w 1 - 2 * w 2, -(-w 1 + w 2 - 2 * w 3), ?_⟩
        ext
        · simp [ofCoord_R2, j37Conj] at hre ⊢; linarith
        · simp [ofCoord_R2, j37Conj]; ring
        · simp [ofCoord_R2, j37Conj]; ring
        · simp [ofCoord_R2, j37Conj]; ring
    exact h8_gen i₀
  have mul_star_eq_nrd_B37 : ∀ x : B37, x * star x = ⟨nrd x, 0, 0, 0⟩ := fun x ↦ by
    ext <;> simp [nrd_B37] <;> ring
  have hchi_IW_eq : TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) := by
    by_cases hp2 : p = 2
    · set a : ℤ := 37 * (Ideal.absNorm I_W.1 : ℤ)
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
        exact ⟨37 * r + 18, by omega⟩
      have ha_pos : 0 < a := by positivity
      obtain ⟨u₁, u₂, u₃, h8δ⟩ := h8_int δ₀ hδ₀_O37 hδ₀_re
      obtain ⟨v₁, v₂, v₃, h8z⟩ := h8_int z hz_O37 hz_re
      set M : ℕ := 64 * D.natAbs * a.natAbs
      have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hD_neg.ne)) (Int.natAbs_pos.mpr ha_pos.ne')
      let v2M : ℕ := M.factorization 2
      obtain ⟨t, ht_odd, ht_dvd⟩ := hensel_sq_add_39 (2 * v2M + 10)
      let q₀ : B37 := ⟨(t : ℚ), 1, 1, 0⟩
      have hδz_re_zero : (δ₀ * z).re = 0 := by
        have h1 := congrArg QuaternionAlgebra.re hδ₀_z_anti
        have hcomm : (z * δ₀).re = (δ₀ * z).re := by simp; ring
        rw [QuaternionAlgebra.re_neg, hcomm] at h1; linarith
      have horth_re : ∀ (r₀ r₁ r₂ r₃ : ℚ),
          nrd ((⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2 := by
        intro r₀ r₁ r₂ r₃
        have h1 : star ((⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            (⟨r₀, 0, 0, 0⟩ : B37) - r₁ • δ₀ - r₂ • z - r₃ • (δ₀ * z) := by
          have hre_dz : (δ₀ * z).re = 0 := hδz_re_zero
          ext
          · simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
              QuaternionAlgebra.re_smul, smul_eq_mul, hδ₀_re, hz_re, hre_dz]; ring
          · simp; ring
          · simp; ring
          · simp; ring
        have hprod : ((⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) *
            star ((⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            ⟨r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2, 0, 0, 0⟩ := by
          rw [h1]
          have hδ2 : δ₀ * δ₀ = ⟨-(D.natAbs : ℚ), 0, 0, 0⟩ := by
            rw [phi_delta_sq φ₀, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B37 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨37 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          have hδz2 : (δ₀ * z) * (δ₀ * z) = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by
            calc (δ₀ * z) * (δ₀ * z) = δ₀ * (z * δ₀) * z := by simp only [mul_assoc]
              _ = δ₀ * (-(δ₀ * z)) * z := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]
              _ = -((δ₀ * δ₀) * (z * z)) := by simp only [mul_neg, neg_mul, mul_assoc]
              _ = -(⟨-(D.natAbs : ℚ), 0, 0, 0⟩ * ⟨-(a : ℚ), 0, 0, 0⟩) := by rw [hδ2, hz2]
              _ = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by ext <;> simp
          have hcomm_r : ∀ (c : ℚ) (x : B37), (⟨c, 0, 0, 0⟩ : B37) * x = c • x := fun c x ↦ by ext <;> simp
          have hcomm_r' : ∀ (c : ℚ) (x : B37), x * (⟨c, 0, 0, 0⟩ : B37) = c • x := fun c x ↦ by ext <;> simp <;> ring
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
        rw [mul_star_eq_nrd_B37] at hre
        simpa using hre
      let r₀ : ℚ := q₀.re
      let r₁ : ℚ := -(q₀ * δ₀).re / (D.natAbs : ℚ)
      let r₂ : ℚ := -(q₀ * z).re / (a : ℚ)
      let r₃ : ℚ := -(q₀ * (δ₀ * z)).re / ((D.natAbs : ℚ) * (a : ℚ))
      have hq₀_exp : q₀ = (⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z) := by
        set e : B37 := q₀ - ((⟨r₀, 0, 0, 0⟩ : B37) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z))
        have hδz_re : (δ₀ * z).re = 0 := hδz_re_zero
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have hδ2_re : (δ₀ * δ₀).re = -(D.natAbs : ℚ) := by
          rw [phi_delta_sq φ₀]; simp [hD_abs_q]
        have hz2_re : (z * z).re = -(a : ℚ) := by
          have hmul := mul_star_eq_nrd_B37 z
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
            rw [phi_delta_sq φ₀, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B37 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨37 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          rw [hδ2, hz2]; simp
        have he0 : e.re = 0 := by simp [e, r₀, hδ₀_re, hz_re, hδz_re]
        have he1 : (e * δ₀).re = 0 := by
          have h1 : (z * δ₀).re = 0 := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]; simp [hδz_re]
          have h2 : ((δ₀ * z) * δ₀).re = 0 := by
            rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, mul_neg, ← mul_assoc, phi_delta_sq φ₀]
            simp [hz_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδ2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B37) * δ₀).re = 0 := by simp [hδ₀_re]
          rw [h3]; dsimp only [r₁]; field_simp [hD_ne]; ring
        have he2 : (e * z).re = 0 := by
          have h1 : ((δ₀ * z) * z).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B37 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨37 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hz2_re, hδz_re, h1]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B37) * z).re = 0 := by simp [hz_re]
          rw [h3]; dsimp only [r₂]; field_simp [ha_ne]; ring
        have he3 : (e * (δ₀ * z)).re = 0 := by
          have h1 : (δ₀ * (δ₀ * z)).re = 0 := by
            rw [← mul_assoc, phi_delta_sq φ₀]; simp [hz_re]
          have h2 : (z * (δ₀ * z)).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B37 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨37 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, neg_mul, mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδz2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B37) * (δ₀ * z)).re = 0 := by simp [hδz_re]
          rw [h3]; dsimp only [r₃]; field_simp [hD_ne, ha_ne]; ring
        have he_zero : e = 0 := by
          by_contra hne
          have hdot : ∀ x y : B37, x.re = 0 → y.re = 0 → (x * y).re = 0 →
              2 * x.imI * y.imI + 37 * x.imJ * y.imJ + 74 * x.imK * y.imK = 0 := by
            intro x y hx hy hxy; simp [hx, hy] at hxy; linarith
          have hd1 := hdot e δ₀ he0 hδ₀_re he1
          have hd2 := hdot e z he0 hz_re he2
          have hd3 := hdot e (δ₀ * z) he0 hδz_re he3
          have h12 := hdot δ₀ z hδ₀_re hz_re hδz_re
          have hlag : (2 * e.imI ^ 2 + 37 * e.imJ ^ 2 + 74 * e.imK ^ 2) *
              ((2 * δ₀.imI ^ 2 + 37 * δ₀.imJ ^ 2 + 74 * δ₀.imK ^ 2) *
                (2 * z.imI ^ 2 + 37 * z.imJ ^ 2 + 74 * z.imK ^ 2) -
                (2 * δ₀.imI * z.imI + 37 * δ₀.imJ * z.imJ + 74 * δ₀.imK * z.imK) ^ 2) =
              (2 * e.imI * (δ₀ * z).imI + 37 * e.imJ * (δ₀ * z).imJ + 74 * e.imK * (δ₀ * z).imK) ^ 2 +
              (2 * δ₀.imI ^ 2 + 37 * δ₀.imJ ^ 2 + 74 * δ₀.imK ^ 2) *
                (2 * e.imI * z.imI + 37 * e.imJ * z.imJ + 74 * e.imK * z.imK) ^ 2 +
              (2 * z.imI ^ 2 + 37 * z.imJ ^ 2 + 74 * z.imK ^ 2) *
                (2 * e.imI * δ₀.imI + 37 * e.imJ * δ₀.imJ + 74 * e.imK * δ₀.imK) ^ 2 -
              2 * (2 * δ₀.imI * z.imI + 37 * δ₀.imJ * z.imJ + 74 * δ₀.imK * z.imK) *
                (2 * e.imI * δ₀.imI + 37 * e.imJ * δ₀.imJ + 74 * e.imK * δ₀.imK) *
                (2 * e.imI * z.imI + 37 * e.imJ * z.imJ + 74 * e.imK * z.imK) := by
            simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
              hδ₀_re, hz_re]
            ring
          rw [h12, hd1, hd2, hd3] at hlag
          have hne_e : 0 < 2 * e.imI ^ 2 + 37 * e.imJ ^ 2 + 74 * e.imK ^ 2 := by
            have := nrd_pos_B37 hne; rw [nrd_B37, he0] at this; linarith
          have hne_d : 0 < 2 * δ₀.imI ^ 2 + 37 * δ₀.imJ ^ 2 + 74 * δ₀.imK ^ 2 := by
            have := hδ₀_nrd; rw [nrd_B37, hδ₀_re] at this
            have : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
            linarith
          have hne_z : 0 < 2 * z.imI ^ 2 + 37 * z.imJ ^ 2 + 74 * z.imK ^ 2 := by
            have := hz_nrd; rw [nrd_B37, hz_re] at this
            have : (0 : ℚ) < 37 * (Ideal.absNorm I_W.1 : ℚ) := by positivity
            linarith
          nlinarith [mul_pos hne_e (mul_pos hne_d hne_z)]
        exact (sub_eq_zero.mp he_zero)
      have hMr : ∃ B₀ B₁ B₂ B₃ : ℤ,
          (M : ℚ) * r₀ = B₀ ∧ (M : ℚ) * r₁ = B₁ ∧ (M : ℚ) * r₂ = B₂ ∧ (M : ℚ) * r₃ = B₃ ∧
          B₀ = (M : ℤ) * t := by
        have hδ_eq : δ₀ = ⟨0, (u₁ : ℚ) / 8, (u₂ : ℚ) / 8, (u₃ : ℚ) / 8⟩ := by
          have h1 := congrArg ((1 / 8 : ℚ) • ·) h8δ
          rw [smul_smul, show (1 / 8 : ℚ) * 8 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have hz_eq : z = ⟨0, (v₁ : ℚ) / 8, (v₂ : ℚ) / 8, (v₃ : ℚ) / 8⟩ := by
          have h1 := congrArg ((1 / 8 : ℚ) • ·) h8z
          rw [smul_smul, show (1 / 8 : ℚ) * 8 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have ha_abs : (a.natAbs : ℚ) = (a : ℚ) := by
          have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
          have h2 : ((a.natAbs : ℤ) : ℚ) = (a : ℚ) := by rw [h1]
          simpa using h2
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have huv_orth : 2 * (u₁ : ℚ) * v₁ + 37 * u₂ * v₂ + 74 * u₃ * v₃ = 0 := by
          have h1 := hδz_re_zero
          rw [hδ_eq, hz_eq] at h1; simp at h1; linarith
        have hD_abs_ne : |(D : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hD_neg.ne)
        refine ⟨(M : ℤ) * t,
          8 * (a : ℤ) * (2 * u₁ + 37 * u₂),
          8 * (D.natAbs : ℤ) * (2 * v₁ + 37 * v₂),
          74 * (u₂ * v₃ - u₃ * v₂) + 74 * (u₃ * v₁ - u₁ * v₃),
          ?_, ?_, ?_, ?_, rfl⟩
        · dsimp only [r₀, q₀]; push_cast; ring
        · dsimp only [r₁, q₀, M]; rw [hδ_eq]; simp [ha_abs]; field_simp [hD_abs_ne]; ring
        · dsimp only [r₂, q₀, M]; rw [hz_eq]; simp [ha_abs]; field_simp [ha_ne]; ring
        · dsimp only [r₃, q₀, M]; rw [hδ_eq, hz_eq]; simp [ha_abs]; field_simp [hD_abs_ne, ha_ne]
          linear_combination 64 * (t : ℚ) * huv_orth
      obtain ⟨B₀, B₁, B₂, B₃, hB₀, hB₁, hB₂, hB₃, hB₀_eq⟩ := hMr
      have hB_norm : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 = (M : ℤ) ^ 2 * (t ^ 2 + 39) := by
        have h1 : nrd q₀ = (t : ℚ) ^ 2 + 39 := by simp [q₀, nrd_B37]; ring
        have h2 := horth_re r₀ r₁ r₂ r₃
        rw [← hq₀_exp, h1] at h2
        have h3 : ((M : ℚ) * r₀) ^ 2 + (D.natAbs : ℚ) * ((M : ℚ) * r₁) ^ 2 +
            (a : ℚ) * ((M : ℚ) * r₂) ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * ((M : ℚ) * r₃) ^ 2 =
            (M : ℚ) ^ 2 * ((t : ℚ) ^ 2 + 39) := by
          linear_combination -(M : ℚ) ^ 2 * h2
        rw [hB₀, hB₁, hB₂, hB₃, hD_abs_q] at h3
        exact_mod_cast (by push_cast; linear_combination h3 :
          ((B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 : ℤ) : ℚ) =
          (((M : ℤ) ^ 2 * (t ^ 2 + 39) : ℤ) : ℚ))
      have hchi_neg_a : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) = 1 :=
        even_genus_chiD_neg_eq_one_of_norm_dvd hD_fund hP hp2 hM_pos ha_odd ht_odd hB₀_eq ht_dvd hB_norm
      have h37_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by
          rw [Int.natAbs_neg, show (37 : ℤ).natAbs = 37 by decide, hcop_P_iff, hp2]; decide)
      have hmul : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by
        have : (-a : ℤ) = (-37 : ℤ) * (Ideal.absNorm I_W.1 : ℤ) := by dsimp only [a]; ring
        rw [this, Int.cast_mul, map_mul]; simp
      rw [hmul] at hchi_neg_a
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [h37_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) := by rw [hchi_neg_a, mul_one]
    · have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hP_natAbs : P.natAbs = p := odd_primeDiscr_natAbs hD_fund hP hp2
      obtain ⟨a, b, c', h8δ⟩ := h8_int δ₀ hδ₀_O37 hδ₀_re
      obtain ⟨d, e, f, h8z⟩ := h8_int z hz_O37 hz_re
      have habc_sum : 2 * a ^ 2 + 37 * b ^ 2 + 74 * c' ^ 2 = 64 * (D.natAbs : ℤ) := by
        have h1 : nrd ((8 : ℚ) • δ₀) = 64 * nrd δ₀ := by simp [nrd_B37]; ring
        rw [h8δ, nrd_B37, hδ₀_nrd] at h1; dsimp only at h1
        have hq : ((2 * a ^ 2 + 37 * b ^ 2 + 74 * c' ^ 2 : ℤ) : ℚ) = ((64 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
          rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
            Int.cast_pow, Int.cast_pow, Int.cast_pow, Int.cast_mul,
            Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat, Int.cast_natCast]
          linarith
        exact_mod_cast hq
      have hdef_sum : 2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2 = 64 * 37 * (Ideal.absNorm I_W.1 : ℤ) := by
        have h1 : nrd ((8 : ℚ) • z) = 64 * nrd z := by simp [nrd_B37]; ring
        rw [h8z, nrd_B37, hz_nrd] at h1; dsimp only at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2 : ℤ) : ℚ) = ((64 * 37 * (Ideal.absNorm I_W.1 : ℤ) : ℤ) : ℚ))
      have horth : 2 * a * d + 37 * b * e + 74 * c' * f = 0 := by
        have hsum0 : ((8 : ℚ) • δ₀) * ((8 : ℚ) • z) + ((8 : ℚ) • z) * ((8 : ℚ) • δ₀) = 0 := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_smul, smul_smul, ← smul_add, hδ₀_z_anti, neg_add_cancel, smul_zero]
        have hre := congrArg QuaternionAlgebra.re hsum0
        rw [h8δ, h8z] at hre; simp at hre
        exact_mod_cast (by push_cast; linarith : ((2 * a * d + 37 * b * e + 74 * c' * f : ℤ) : ℚ) = 0)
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
        have hp2z : (p : ℤ) * (p : ℤ) ∣ 64 * (D.natAbs : ℤ) :=
          ⟨2 * a' ^ 2 + 37 * b' ^ 2 + 74 * c'' ^ 2, by linarith⟩
        have hp2n : p * p ∣ 64 * D.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2z)
        have hcop64 : Nat.Coprime (p * p) 64 :=
          (Nat.Coprime.mul_left ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
            ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)).pow_right 6
        exact hp2_ndvd_D (hcop64.dvd_of_dvd_mul_left hp2n)
      have hcong : ∃ x y : ℤ, ¬ ((p : ℤ) ∣ x) ∧
          (p : ℤ) ∣ x ^ 2 * (64 * 37 * (Ideal.absNorm I_W.1 : ℤ)) + y ^ 2 := by
        have hpD_z : (p : ℤ) ∣ 64 * (D.natAbs : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_D) 64
        have hcop2 : IsCoprime (p : ℤ) 2 :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa using (Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
        have hcop37 : IsCoprime (p : ℤ) 37 :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa using (Nat.coprime_primes hp_prime (by decide : Nat.Prime 37)).mpr hp_ne37)
        have hcop74 : IsCoprime (p : ℤ) 74 := by
          have : (74 : ℤ) = 2 * 37 := by norm_num
          rw [this]; exact hcop2.mul_right hcop37
        by_cases ha : (p : ℤ) ∣ a
        · by_cases hb : (p : ℤ) ∣ b
          · have hc : ¬ (p : ℤ) ∣ c' := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
            refine ⟨c', a * e - b * d, hc, ?_⟩
            have hid : 74 * (c' ^ 2 * (2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2) + (a * e - b * d) ^ 2) =
                (2 * a ^ 2 + 37 * b ^ 2 + 74 * c' ^ 2) * (2 * d ^ 2 + 37 * e ^ 2) +
                  (2 * a * d + 37 * b * e + 74 * c' * f) * (74 * c' * f - 2 * a * d - 37 * b * e) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop74.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
          · refine ⟨b, 2 * (a * f - c' * d), hb, ?_⟩
            have hid : 37 * (b ^ 2 * (2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2) + (2 * (a * f - c' * d)) ^ 2) =
                (2 * a ^ 2 + 37 * b ^ 2 + 74 * c' ^ 2) * (2 * d ^ 2 + 74 * f ^ 2) +
                  (2 * a * d + 37 * b * e + 74 * c' * f) * (37 * b * e - 2 * a * d - 74 * c' * f) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop37.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
        · refine ⟨a, 37 * (b * f - c' * e), ha, ?_⟩
          have hid : 2 * (a ^ 2 * (2 * d ^ 2 + 37 * e ^ 2 + 74 * f ^ 2) + (37 * (b * f - c' * e)) ^ 2) =
              37 * (2 * a ^ 2 + 37 * b ^ 2 + 74 * c' ^ 2) * (e ^ 2 + 2 * f ^ 2) +
                (2 * a * d + 37 * b * e + 74 * c' * f) * (2 * a * d - 37 * b * e - 74 * c' * f) := by ring
          rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
          exact hcop2.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpD_z 37) _)
      obtain ⟨x, y, hx_ndvd, hdvd_xy⟩ := hcong
      have hmod : (((-64 * 37 * (Ideal.absNorm I_W.1 : ℤ)) * x ^ 2 : ℤ) : ZMod P.natAbs) =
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
      have h37_cop : Nat.Coprime (37 : ℤ).natAbs P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes (by decide : Nat.Prime 37) hp_prime).mpr (Ne.symm hp_ne37)
      have hy_cop : Nat.Coprime y.natAbs P.natAbs := by
        rw [hP_natAbs]
        refine (hp_prime.coprime_iff_not_dvd.mpr fun hy ↦ ?_).symm
        have hy_z : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hy
        have hprod_dvd : (p : ℤ) ∣ x ^ 2 * (64 * 37 * (Ideal.absNorm I_W.1 : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd_xy
          obtain ⟨r, rfl⟩ := hy_z
          exact ⟨k - (p : ℤ) * r ^ 2, by linarith⟩
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
        rcases hp_int.dvd_or_dvd hprod_dvd with hx2 | h64N
        · rcases hp_int.dvd_or_dvd (by simpa [sq] using hx2) with hx' | hx' <;> exact hx_ndvd hx'
        · rcases hp_int.dvd_or_dvd h64N with h64_37 | hN
          · rcases hp_int.dvd_or_dvd h64_37 with h64 | h37
            · have h64' : p ∣ 64 := Int.natCast_dvd_natCast.mp h64
              exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from h64')) |>.resolve_left hp_prime.ne_one)
            · have h37' : p ∣ 37 := Int.natCast_dvd_natCast.mp h37
              exact hp_ne37 ((Nat.dvd_prime (by decide : Nat.Prime 37)).mp h37' |>.resolve_left hp_prime.ne_one)
          · have hN' : p ∣ Ideal.absNorm I_W.1 := Int.natCast_dvd_natCast.mp hN
            exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hN'))
      have hx_sq : (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hx_cop
      have hy_sq : (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hy_cop
      have h8_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (8 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by simpa using h2_cop.pow_left 3)
      have hneg37_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by simpa [Int.natAbs_neg] using h37_cop)
      have h64_eq : TauTrack.S75.TwistFricke.chiD hP_fund (-64 * 37 : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) := by
        have : (-64 * 37 : ℤ) = (8 : ℤ) ^ 2 * (-37 : ℤ) := by norm_num
        rw [this, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
        have : TauTrack.S75.TwistFricke.chiD hP_fund ((8 : ℤ) : ZMod P.natAbs) ^ 2 = 1 := h8_sq
        rw [this, one_mul]
      have hprod1 : TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
          TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
        have h1 : TauTrack.S75.TwistFricke.chiD hP_fund (-64 * 37 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) *
            (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 =
            (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 := by
          have h64m : TauTrack.S75.TwistFricke.chiD hP_fund (-64 * 37 : ℤ) =
              TauTrack.S75.TwistFricke.chiD hP_fund (-64 : ℤ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (37 : ℤ) := by
            rw [Int.cast_mul, map_mul]
          rw [h64m]
          simpa [map_neg, map_ofNat] using hchi_eq
        rw [h64_eq, hx_sq, hy_sq, mul_one] at h1; exact h1
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [hneg37_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-37 : ℤ) := by rw [hprod1, mul_one]
  rw [← hIW_cls, genusChar_mk0_eq_chiD hD_neg hD_fund hP I_W hIW_cop, hchi_IW_eq]



open Classical in
lemma grossTraceInterior_37_eq_sum_classPairs {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW37 hD_neg hD_fund hχ37
    GrossTraceLocal.grossTraceInterior 37 hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 37 ∣ m * D.natAbs - n₁),
        let n₂ := (m * D.natAbs - n₁) / 37
        let T := (GrossGenus.primeDiscrsOf hD_fund).filter
          (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W) then
              (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
            else 0 :=
  GrossGenusTheory.grossTraceInterior_eq_sum_classPairs 37 hD_neg hD_fund
    (CW37 hD_neg hD_fund hχ37) (fun _ hP ↦ genusChar_CW37_eq_chiD_neg37 hD_neg hD_fund hχ37 hP) hm


end OptimalEmbeddings37

end TauTrack.GrossZagier.GrossHeight37
