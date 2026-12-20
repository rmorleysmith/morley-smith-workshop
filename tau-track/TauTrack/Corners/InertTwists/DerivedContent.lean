/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedCubic

/-!
# The class variable of the conductor derivative

Retain one mixed moment per positive CM class in the class group
ring. Its coefficient ideal records what the movable cubic sees.
The augmentation is the usual scalar trace. Joint reflection of
the two walks imposes a second-order condition on this group ring.
-/

open Finset
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Content

variable {R G : Type*} [CommRing R] [CommGroup G]

def aug (R G : Type*) [CommRing R] [CommGroup G] : MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G 1

def ideal (R G : Type*) [CommRing R] [CommGroup G] : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (aug R G)

def content (x : MonoidAlgebra R G) : Ideal R := Ideal.span (Set.range x.coeff)

theorem aug_single (g : G) (r : R) :
    aug R G (MonoidAlgebra.single g r) = r := by simp [aug]

def pack [Fintype G] (m : G → R) : MonoidAlgebra R G :=
  ∑ g, MonoidAlgebra.single g (m g)

theorem aug_pack [Fintype G] (m : G → R) :
    aug R G (pack m) = ∑ g, m g := by simp [pack,aug_single]

omit [CommGroup G] in
theorem coeff_pack [Fintype G] (m : G → R) (g : G) :
    (pack m).coeff g = m g := by
  classical
  simp [pack,MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [CommGroup G] in
theorem content_pack [Fintype G] (m : G → R) (z : R) :
    z ∈ content (pack m) ↔ ∃ u : G → R, z = ∑ A, u A * m A := by
  unfold content Ideal.span
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [smul_eq_mul,coeff_pack,eq_comm]

section Reflection
local notation "u" => MonoidAlgebra.of R G

theorem aug_of (g : G) : aug R G (u g) = 1 := aug_single _ _

theorem reflection [Fintype G] (m : G → R) (c : G)
    (h : ∀ g, m (c * g⁻¹) = m g) :
    ((∑ g, m g) • (1 + u c) - (pack m + pack m)) ∈ ideal R G ^ 2 := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft c)
  have basis (g : G) : u g - 1 ∈ ideal R G := by
    rw [ideal,RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]
  have same : pack m = ∑ g, m g • u (e g) := by
    have h₀ (g : G) : m g • u (e g) = MonoidAlgebra.single (e g) (m (e g)) := by
      rw [show m (e g) = m g from h g,MonoidAlgebra.of_apply,MonoidAlgebra.smul_single,
        smul_eq_mul,mul_one]
    simp_rw [h₀]
    exact (e.sum_comp (fun g => MonoidAlgebra.single g (m g))).symm
  nth_rw 2 [same]
  rw [pack,sum_smul,← sum_add_distrib,← sum_sub_distrib,sq]
  refine Ideal.sum_mem _ fun i _ => ?_
  have hi := Ideal.mul_mem_mul (basis i) (basis (e i))
  have eq : u i * u (e i) = u c := by rw [← map_mul]; simp [e,mul_left_comm]
  have hg : MonoidAlgebra.single i (m i) = m i • u i := by
    rw [MonoidAlgebra.of_apply,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  rw [hg,← smul_add,← smul_sub,show 1 + u c - (u i + u (e i)) = (u i-1)*(u (e i)-1) by rw [← eq]; ring,
    Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hi

theorem reflection_sq [Fintype G] (m : G → R) (c : G) (h : ∀ g, m (c * g⁻¹) = m g)
    (h2 : IsUnit (2 : R)) (hz : ∑ g, m g = 0) :
    pack m ∈ ideal R G ^ 2 := by
  have hmem := reflection m c h
  rw [hz,zero_smul,zero_sub,neg_mem_iff,← two_mul] at hmem
  obtain ⟨a,ha⟩ := (h2.map (algebraMap R (MonoidAlgebra R G))).exists_left_inv
  rw [map_ofNat] at ha
  simpa only [← mul_assoc,ha,one_mul] using Ideal.mul_mem_left _ a hmem

end Reflection

/-- The second class-group moment is an actual detector on I²/I³.
The additive character may exist even when all field-valued
multiplicative characters are trivial. -/
def read (χ : G →* Multiplicative R) (n : ℕ) : MonoidAlgebra R G →+ R :=
  MonoidAlgebra.liftNC (AddMonoidHom.id R) (fun g => (χ g).toAdd ^ n)

variable (χ : G →* Multiplicative R)

theorem read_single (n : ℕ) (g : G) (r : R) :
    read χ n (MonoidAlgebra.single g r) = r * (χ g).toAdd ^ n := by
  rw [read,MonoidAlgebra.liftNC_single]; rfl

theorem read_pack [Fintype G] (m : G → R) (n : ℕ) :
    read χ n (pack m) = ∑ g, m g * (χ g).toAdd ^ n := by
  simp only [pack,map_sum,read_single]

theorem read_mul (x y : MonoidAlgebra R G) :
    read χ 1 (x*y) = read χ 1 x * aug R G y + aug R G x * read χ 1 y ∧
    read χ 2 (x*y) = read χ 2 x * aug R G y +
      2 * read χ 1 x * read χ 1 y + aug R G x * read χ 2 y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul,map_add,hx.1,hx.2,hz.1,hz.2]
    constructor <;> ring
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [mul_add,map_add,hy.1,hy.2,hz.1,hz.2]
      constructor <;> ring
    | single b s =>
      simp only [MonoidAlgebra.single_mul_single,read_single,aug_single,map_mul]
      change _ * ((χ a).toAdd + (χ b).toAdd) ^ 1 = _ ∧
        _ * ((χ a).toAdd + (χ b).toAdd) ^ 2 = _
      constructor <;> ring

theorem read_sq {x : MonoidAlgebra R G} (hx : x ∈ ideal R G ^ 2) :
    aug R G x = 0 ∧ read χ 1 x = 0 := by
  rw [sq] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x hx y hy
    simp only [ideal,RingHom.mem_ker] at hx hy
    simp [(read_mul χ x y).1,hx,hy]
  · intro x y hx hy
    simp [map_add,hx.1,hx.2,hy.1,hy.2]

theorem read_cube {x : MonoidAlgebra R G} (hx : x ∈ ideal R G ^ 3) :
    read χ 2 x = 0 := by
  rw [pow_succ] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x hx y hy
    simp only [ideal,RingHom.mem_ker] at hy
    simp [(read_mul χ x y).2,(read_sq χ hx).1,(read_sq χ hx).2,hy]
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]

/-- At three, the sum over **each** fibre of an additive character is
minus its second moment whenever the group ring element lies in I². -/
theorem three_fibre [Fintype G] (χ : G →* Multiplicative (ZMod 3))
    (m : G → ZMod 3) (h : pack m ∈ ideal (ZMod 3) G ^ 2) (a : ZMod 3) :
    (∑ g ∈ univ.filter (fun g => (χ g).toAdd = a), m g) = -read χ 2 (pack m) := by
  obtain ⟨u,v⟩ := read_sq χ h
  rw [aug_pack] at u
  rw [read_pack] at v
  have phi : ∀ x y : ZMod 3, (if x = y then (1:ZMod 3) else 0) = 1 - (x-y)^2 := by decide
  rw [sum_filter,read_pack]
  calc
    _ = (1-a^2) * ∑ g, m g + (2*a) * ∑ g, m g * (χ g).toAdd^1 -
        ∑ g, m g * (χ g).toAdd^2 := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro g _
      have e := congrArg (fun z => m g * z) (phi (χ g).toAdd a)
      simp only [mul_ite,mul_one,mul_zero] at e
      rw [e]; ring
    _ = _ := by rw [u,v]; ring

theorem three_exact [Fintype G] (χ : G →* Multiplicative (ZMod 3))
    (inj : Function.Injective χ) (m : G → ZMod 3)
    (h : pack m ∈ ideal (ZMod 3) G ^ 2) (hne : ∃ A, m A ≠ 0) :
    pack m ∉ ideal (ZMod 3) G ^ 3 := by
  obtain ⟨a,ha⟩ := hne
  have e := three_fibre χ m h (χ a).toAdd
  have hs : univ.filter (fun g => (χ g).toAdd = (χ a).toAdd) = {a} := by
    ext g
    simp [inj.eq_iff]
  intro h3
  rw [hs,sum_singleton,read_cube χ h3,neg_zero] at e
  exact ha e

end TauTrack.Corners.InertTwists.Derived.Content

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

open Content

/-- Keep the class variable in the leading coefficient. -/
def fibreMoment (ψ : Fin h → ℤ) (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (A : Cl) : ZMod d := moment hl.order hr.order (fun i j => P.theta ψ A i j)

def classTheta (ψ : Fin h → ℤ) (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) :
    MonoidAlgebra (ZMod d) Cl := pack (P.fibreMoment ψ hl hr)

theorem classTheta_coeff (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) (A : Cl) :
    (P.classTheta ψ hl hr).coeff A = P.fibreMoment ψ hl hr A :=
  coeff_pack _ _

theorem classTheta_aug (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) :
    aug (ZMod d) Cl (P.classTheta ψ hl hr) = P.derived ψ hl hr :=
  aug_pack _

theorem classTheta_content (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (z : ZMod d) :
    z ∈ content (P.classTheta ψ hl hr) ↔
      ∃ t : Cl → ZMod (l+1), ((P.rebase t).polynomial ψ d).coeff Jet.twoOne = z :=
  (content_pack _ z).trans (P.cubic_range hl hr h2 g z).symm

/-- Uniform change of generators multiplies the entire class-group
element by one unit. The coordinate shifts may vary by class. -/
theorem classTheta_associate (Q : Pair hn hf hi C l r)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    ∃ u : (ZMod d)ˣ, u.val • P.classTheta ψ hl hr = Q.classTheta ψ hl hr := by
  obtain ⟨u,x,hx⟩ := common_multiplier 1 (point hn hf hi C) P.X Q.X P.sameX Q.sameX el
  obtain ⟨v,y,hy⟩ := common_multiplier 1 (point hn hf hi C) P.Y Q.Y P.sameY Q.sameY er
  obtain ⟨c,hc⟩ := (u.isUnit.map (ZMod.castHom hl.order (ZMod d))).mul
    (v.isUnit.map (ZMod.castHom hr.order (ZMod d)))
  refine ⟨c,MonoidAlgebra.ext (Finsupp.ext fun A => ?_)⟩
  rw [MonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul,classTheta_coeff,
    classTheta_coeff,mul_comm,hc]
  obtain ⟨a,b⟩ := margins (Q.X A) (Q.Y A) Q.coprime hl hr el er
  have ht (i j) := P.theta_eq Q (ψ := ψ) A (hx A i) (hy A j)
  unfold fibreMoment
  simp_rw [ht]
  exact affine hl.order hr.order (fun i j => Q.theta ψ A i j) a b u v (x A) (y A)

theorem content_independent (Q : Pair hn hf hi C l r)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    content (P.classTheta ψ hl hr) = content (Q.classTheta ψ hl hr) := by
  obtain ⟨k,hk⟩ := P.classTheta_associate Q hl hr el er
  rw [← hk]
  let T := P.classTheta ψ hl hr
  have h₀ (A : Cl) : (k.val • T).coeff A = k.val * T.coeff A := by
    rw [MonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨A,rfl⟩
    apply (Ideal.unit_mul_mem_iff_mem _ k.isUnit).mp
    exact Ideal.subset_span ⟨A,h₀ A⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨A,rfl⟩
    rw [h₀]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨A,rfl⟩)

theorem fibre_reflection (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (g : Positive C ψ E) (A : Cl) :
    let c := CW C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi)
    P.fibreMoment ψ hl hr (c * A⁻¹) = P.fibreMoment ψ hl hr A := by
  intro c
  obtain ⟨x,y,hxy⟩ := g.central P hl hr A
  let B := c * A⁻¹
  obtain ⟨u,v⟩ := margins (P.X B) (P.Y B) P.coprime hl hr (g.eigen hl) (g.eigen hr)
  have a := affine hl.order hr.order (fun i j => P.theta ψ B i j) u v (-1) (-1) x y
  have e (i j) : P.theta ψ B (-i+x) (-j+y) = P.theta ψ A i j := by
    rw [← sub_eq_neg_add, ← sub_eq_neg_add]
    exact hxy i j
  simp only [Units.val_neg,Units.val_one,map_neg,map_one,neg_one_mul,e,neg_neg,mul_one] at a
  exact a.symm

theorem classTheta_square (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (h2 : IsUnit (2 : ZMod d)) (g : Positive C ψ E) (hz : P.derived ψ hl hr = 0) :
    P.classTheta ψ hl hr ∈ ideal (ZMod d) Cl ^ 2 :=
  reflection_sq _ _ (P.fibre_reflection hl hr g) h2 hz

theorem classTheta_exact_three (hl : PrimeAt E N D 3 l) (hr : PrimeAt E N D 3 r)
    (g : Positive C ψ E) (hz : P.derived ψ hl hr = 0)
    (hCl : Nat.card Cl = 3) (hne : ∃ A, P.fibreMoment ψ hl hr A ≠ 0) :
    P.classTheta ψ hl hr ∉ ideal (ZMod 3) Cl ^ 3 := by
  let χ : Cl ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq hCl (Nat.card_zmod 3)
  exact three_exact χ.toMonoidHom χ.injective _
    (P.classTheta_square hl hr (by decide) g hz) hne

end Pair
end TauTrack.Corners.InertTwists.Derived
