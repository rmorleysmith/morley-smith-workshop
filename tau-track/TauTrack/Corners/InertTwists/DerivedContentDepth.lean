/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedContentInjective

/-!
# Exact divisibility of the mixed relative class

The coefficient retraction controls every digit. One can test
divisibility of the mixed class by checking every fibre moment.
At odd modulus the full range of rebased cubics gives the same test.
-/

open Finset
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Content
open PicGrid
variable {G B : Type} [CommGroup G] [CommGroup B] [Fintype B] {l r d : ℕ}
    {ρ : G →* B} (e : Axis l × Axis r ≃* ρ.ker) (σ : Origins ρ)
    (a : d ∣ l+1) (b : d ∣ r+1)

include a b in
theorem mixed_divisible (x : MonoidAlgebra (ZMod d) B) (n : ℕ) :
    (n : MonoidAlgebra (ZMod d) G ⧸ (rel d ρ)^3) ∣ mixedClass e σ x ↔
      ∀ A, (n : ZMod d) ∣ x.coeff A := by
  constructor
  · rintro ⟨y,hy⟩ A
    refine ⟨projection e σ a b A y,?_⟩
    rw [← projection_mixed e σ a b A x,hy,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  intro h
  choose r hr using h
  have hpack : x = n • pack r := by
    refine MonoidAlgebra.ext (Finsupp.ext fun A => ?_)
    rw [MonoidAlgebra.coeff_smul,Finsupp.smul_apply,coeff_pack,nsmul_eq_mul,hr]
  exact ⟨mixedClass e σ (pack r),by rw [hpack,map_nsmul,nsmul_eq_mul]⟩

end TauTrack.Corners.InertTwists.Derived.Content

open Finset
open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

namespace Pair

variable {hn hf hi} (P : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ}
    {ψ : Fin h → ℤ} {d : ℕ}

open PicGrid Content
variable [NeZero l] [NeZero r]

local notation "QK" => QuadraticAlgebra ℚ (D : ℚ) 0
local notation "π" => forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)
local notation "H" => RC QK (l*r)
local notation "U" => MonoidAlgebra.of (ZMod d) H

variable (e : Axis l × Axis r ≃* (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)).ker)
  (σ τ : Origins (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)))


theorem picTheta_dvd_iff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) (n : ℕ) :
    (n : MonoidAlgebra (ZMod d) H ⧸ (rel d π)^3) ∣
      Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e σ ψ d) ↔
      ∀ A, (n : ZMod d) ∣ P.fibreMoment ψ hl hr A := by
  rw [P.picTheta_mixedClass e σ hl hr el er,mixed_divisible e σ hl.order hr.order]
  simp only [classTheta_coeff]

theorem picTheta_dvd_cubics (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (n : ℕ) :
    (n : MonoidAlgebra (ZMod d) H ⧸ (rel d π)^3) ∣
      Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e σ ψ d) ↔
      ∀ t : Cl → ZMod (l+1), (n : ZMod d) ∣ ((P.rebase t).polynomial ψ d).coeff Jet.twoOne := by
  rw [P.picTheta_dvd_iff e σ hl hr (g.eigen hl) (g.eigen hr)]
  constructor
  · intro h t
    obtain ⟨u,hu⟩ := (P.cubic_range hl hr h2 g _).mp ⟨t,rfl⟩
    rw [hu]
    exact dvd_sum fun A _ => dvd_mul_of_dvd_right (h A) _
  intro h A
  have hm : P.fibreMoment ψ hl hr A ∈ content (P.classTheta ψ hl hr) :=
    Ideal.subset_span ⟨A,P.classTheta_coeff hl hr A⟩
  obtain ⟨t,ht⟩ := (P.classTheta_content hl hr h2 g _).mp hm
  rw [← ht]
  exact h t

end Pair
end TauTrack.Corners.InertTwists.Derived
