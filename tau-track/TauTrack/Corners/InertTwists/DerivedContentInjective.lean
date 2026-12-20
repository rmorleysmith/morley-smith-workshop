/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedContentPic

/-!
# A coefficient retraction on the mixed relative component

The quadratic weight in one fibre kills the third power of the
relative augmentation ideal. Applied to a lift times the two
augmentation differences it recovers exactly one base coefficient.
No division by the class number, or even by 2, enters the argument.
-/

open Finset
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Content
open PicGrid
variable {G B : Type} [CommGroup G] [CommGroup B] {l r d : ℕ}
    {ρ : G →* B} (e : Axis l × Axis r ≃* ρ.ker) (σ : Origins ρ)

local notation "M" => MonoidAlgebra (ZMod d) G
local notation "U" => MonoidAlgebra.of (ZMod d) G
local notation "J" => rel d ρ
local notation "V" => MonoidAlgebra.mapDomainRingHom (ZMod d) ρ

include e σ in
theorem rel_induction {P : M → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (sub : ∀ i j g (c : ZMod d), P ((U (PicGrid.step e i j)-1) * MonoidAlgebra.single g c))
    {a : M} (ha : a ∈ J) : P a := by
  have h (x : M) : P (x - MonoidAlgebra.mapDomain σ.val (V x)) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simpa only [map_zero,MonoidAlgebra.mapDomain_zero,sub_zero] using zero
    | add x y hx hy =>
      rw [map_add,MonoidAlgebra.mapDomain_add,add_sub_add_comm]
      exact add _ _ hx hy
    | single g c =>
      obtain ⟨⟨b,i,j⟩,rfl⟩ := (chart e σ).surjective g
      rw [MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.mapDomain_single,chart_over]
      have h := sub i j (σ.val b) c
      rw [sub_mul,one_mul,MonoidAlgebra.of_apply,MonoidAlgebra.single_mul_single,one_mul] at h
      exact h
  rw [rel,RingHom.mem_ker] at ha
  simpa only [ha,MonoidAlgebra.mapDomain_zero,sub_zero] using h a

include e σ in
theorem kill {n : ℕ} (f : M → ZMod d) (h0 : f 0 = 0)
    (hadd : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ i j x, x ∈ J^n → f ((U (PicGrid.step e i j)-1)*x) = 0)
    {z : M} (hz : z ∈ J^(n+1)) : f z = 0 := by
  rw [pow_succ'] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha x hx
    refine rel_induction e σ (P := fun b => f (b*x) = 0) ?_ ?_ ?_ ha
    · rwa [zero_mul]
    · intro b c hb hc
      rw [add_mul,hadd,hb,hc,add_zero]
    · intro i j g c
      rw [mul_assoc]
      exact h _ _ _ (Ideal.mul_mem_left _ _ hx)
  · intro x y hx hy
    rw [hadd,hx,hy,add_zero]

variable (a : d ∣ l+1) (b : d ∣ r+1) (A : B)
open scoped Classical

local notation "L" => ZMod.castHom a (ZMod d)
local notation "R" => ZMod.castHom b (ZMod d)

def extract : M →+ ZMod d :=
  MonoidAlgebra.liftNC (AddMonoidHom.id (ZMod d)) fun g =>
    let t := (chart e σ).symm g
    if t.1 = A then L t.2.1 * R t.2.2 else 0

theorem extract_single (B₀ : B) (i : ZMod (l+1)) (j : ZMod (r+1)) (c : ZMod d) :
    extract e σ a b A (MonoidAlgebra.single (chart e σ (B₀,i,j)) c) =
      c * if B₀ = A then L i * R j else 0 := by
  simp only [extract,MonoidAlgebra.liftNC_single,Equiv.symm_apply_apply,AddMonoidHom.id_apply]

theorem step_chart (B₀ : B) (i k : ZMod (l+1)) (j t : ZMod (r+1)) :
    PicGrid.step e i j * chart e σ (B₀,k,t) = chart e σ (B₀,i+k,j+t) := by
  change PicGrid.step e i j * (PicGrid.step e k t * σ.val B₀) =
    PicGrid.step e (i+k) (j+t) * σ.val B₀
  rw [step_add,mul_assoc]

theorem polarize (i k : ZMod (l+1)) (j t : ZMod (r+1)) (x : M) :
    extract e σ a b A ((U (PicGrid.step e i j)-1) * ((U (PicGrid.step e k t)-1) * x)) =
      (L i * R t + L k * R j) * (V x).coeff A := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,mul_add,map_add,hx,hy,map_add,MonoidAlgebra.coeff_add,
      Finsupp.add_apply,mul_add]
  | single g c =>
    obtain ⟨⟨B₀,u,v⟩,rfl⟩ := (chart e σ).surjective g
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      chart_over, MonoidAlgebra.coeff_single,Finsupp.single_apply]
    simp only [sub_mul,mul_sub,one_mul,MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single,step_chart,map_sub,extract_single,map_add]
    by_cases h : B₀ = A <;> simp only [h,ite_true,ite_false] <;> ring

theorem extract_kills {x : M} (hx : x ∈ J^3) : extract e σ a b A x = 0 := by
  refine kill e σ (n := 2) (extract e σ a b A) (map_zero _) (map_add _) ?_ hx
  intro i j y hy
  refine kill e σ (n := 1) (fun t => extract e σ a b A ((U (PicGrid.step e i j)-1)*t))
    (by simp) (by intros; simp only [mul_add,map_add]) ?_ hy
  intro k t z hz
  rw [pow_one,rel,RingHom.mem_ker] at hz
  rw [polarize,hz]
  simp

/-- Project from the third-order quotient to an individual mixed
coefficient over A. -/
def projection : (M ⧸ J^3) →+ ZMod d :=
  QuotientAddGroup.lift (J^3).toAddSubgroup (extract e σ a b A)
    (fun _ hx => AddMonoidHom.mem_ker.mpr (extract_kills e σ a b A hx))

theorem projection_mk (x : M) :
    projection e σ a b A (Ideal.Quotient.mk (J^3) x) = extract e σ a b A x := rfl

local notation "base" => MonoidAlgebra (ZMod d) B
local notation "mulXY" =>
  ((U (PicGrid.step e 1 0)-1) * (U (PicGrid.step e 0 1)-1))

theorem projection_mul (x : M) :
    projection e σ a b A (Ideal.Quotient.mk (J^3) (x * mulXY)) = (V x).coeff A := by
  rw [projection_mk,mul_comm x,mul_assoc,polarize]
  simp only [map_one,map_zero,one_mul,zero_mul,add_zero]

/-- Embed the base group ring into the third-order quotient via the
product of the two relative differences. -/
def mixedClass : base →+ (M ⧸ J^3) where
  toFun x := Ideal.Quotient.mk (J^3) (MonoidAlgebra.mapDomain σ.val x * mulXY)
  map_zero' := by simp
  map_add' x y := by rw [MonoidAlgebra.mapDomain_add,add_mul,map_add]

theorem project_lift (x : base) : V (MonoidAlgebra.mapDomain σ.val x) = x := by
  rw [MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.mapDomain_mapDomain,
    show ρ ∘ σ.val = id from funext σ.property,MonoidAlgebra.mapDomain_id]

theorem mixed_lift (x : M) :
    mixedClass e σ (V x) = Ideal.Quotient.mk (J^3) (x * mulXY) := by
  apply Ideal.Quotient.eq.mpr
  exact lift_unique ρ (forget_step e 1 0) (forget_step e 0 1) (project_lift σ (V x))

theorem mixed_independent (τ : Origins ρ) :
    mixedClass (d := d) e σ = mixedClass e τ := by
  refine AddMonoidHom.ext fun x => ?_
  exact Ideal.Quotient.eq.mpr (lift_unique ρ (forget_step e 1 0) (forget_step e 0 1)
    ((project_lift σ x).trans (project_lift τ x).symm))

theorem mixed_mem (x : base) :
    MonoidAlgebra.mapDomain σ.val x * mulXY ∈ J^2 := by
  rw [sq]
  exact Ideal.mul_mem_left _ _
    (Ideal.mul_mem_mul (rel_step ρ (forget_step e 1 0)) (rel_step ρ (forget_step e 0 1)))

theorem projection_mixed (x : base) :
    projection e σ a b A (mixedClass e σ x) = x.coeff A := by
  change projection e σ a b A (Ideal.Quotient.mk _ (MonoidAlgebra.mapDomain σ.val x * mulXY)) = _
  rw [projection_mul,project_lift]

include a b in
theorem mixed_injective : Function.Injective (mixedClass (d := d) e σ) := by
  intro x y h
  refine MonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  rw [← projection_mixed e σ a b t x,h,projection_mixed]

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


/-- Equality in the actual conductor group ring modulo J³. -/
theorem picTheta_mixedClass (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e σ ψ d) =
      mixedClass e σ (P.classTheta ψ hl hr) := by
  have h := P.liftTheta_map (ψ := ψ) hl hr π σ.val σ.property
  have eq := (P.relative hl hr el er π (forget_step e 1 0)
    (forget_step e 0 1) σ.val σ.property h).2
  exact (Ideal.Quotient.eq.mpr eq).trans ((mixed_lift e σ _).symm.trans (congrArg _ h))

theorem picTheta_project (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) (A : Cl) :
    projection e τ hl.order hr.order A
      (Ideal.Quotient.mk (rel d π ^ 3) (P.picTheta e σ ψ d)) =
      P.fibreMoment ψ hl hr A := by
  rw [P.picTheta_mixedClass e σ hl hr el er,mixed_independent e σ τ,projection_mixed,
    classTheta_coeff]

theorem picTheta_cube_iff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    P.picTheta e σ ψ d ∈ rel d π ^ 3 ↔ P.classTheta ψ hl hr = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,P.picTheta_mixedClass e σ hl hr el er]
  exact (map_eq_zero_iff _ (mixed_injective e σ hl.order hr.order))

theorem picTheta_exact_iff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    (P.picTheta e σ ψ d ∈ rel d π ^ 2 ∧ P.picTheta e σ ψ d ∉ rel d π ^ 3) ↔
      ∃ A, P.fibreMoment ψ hl hr A ≠ 0 := by
  have hmem : P.picTheta e σ ψ d ∈ rel d π ^ 2 :=
    (P.relative_section hl hr el er π (forget_step e 1 0)
      (forget_step e 0 1) σ.val σ.val σ.property σ.property).1
  rw [and_iff_right hmem,P.picTheta_cube_iff e σ hl hr el er]
  constructor
  · intro h
    by_contra! hn
    refine h (MonoidAlgebra.ext (Finsupp.ext fun A => ?_))
    rw [classTheta_coeff,hn,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  · rintro ⟨A,hA⟩ h
    apply hA
    rw [← P.classTheta_coeff hl hr A,h,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]

/-- At odd modulus, a nonzero mixed class is equivalent to the
existence of a first-axis rebase with nonzero cubic trace. -/
theorem picTheta_cubic_iff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) :
    (P.picTheta e σ ψ d ∈ rel d π ^ 2 ∧ P.picTheta e σ ψ d ∉ rel d π ^ 3) ↔
      ∃ t : Cl → ZMod (l+1), ((P.rebase t).polynomial ψ d).coeff Jet.twoOne ≠ 0 := by
  rw [P.picTheta_exact_iff e σ hl hr (g.eigen hl) (g.eigen hr)]
  constructor
  · rintro ⟨A,hA⟩
    have hm : P.fibreMoment ψ hl hr A ∈ content (P.classTheta ψ hl hr) :=
      Ideal.subset_span ⟨A,P.classTheta_coeff hl hr A⟩
    obtain ⟨t,ht⟩ := (P.classTheta_content hl hr h2 g _).mp hm
    exact ⟨t,ht.trans_ne hA⟩
  · rintro ⟨t,ht⟩
    obtain ⟨u,hu⟩ := (P.cubic_range hl hr h2 g _).mp ⟨t,rfl⟩
    by_contra! he
    apply ht
    rw [hu]
    exact sum_eq_zero fun A _ => mul_eq_zero_of_right _ (he A)

end Pair
end TauTrack.Corners.InertTwists.Derived
