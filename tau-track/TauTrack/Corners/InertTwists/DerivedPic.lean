/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedTrace
import TauTrack.Kolyvagin.RingClassDihedral

/-!
# The two relative Artin coordinates

Use the restriction isomorphisms in `RingClassDihedral` to put the two-prime
grid over the actual class group.  Only the kernel is split as a group.
The origins of the fibres are an arbitrary section of a surjection of sets.
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.NumberFieldOrder IsDedekindDomain NumberField
  TauTrack.Kolyvagin
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived
namespace PicGrid

abbrev Axis (l : ℕ) := Multiplicative (ZMod (l + 1))

section
variable {G H B : Type} [CommGroup G] [CommGroup H] [CommGroup B] {l r : ℕ}

private def assemble (ρ : G →* B) (π : G →* H) (β : H →* B)
    (h : ∀ g, β (π g) = ρ g)
    (X : Axis l ≃* (π).ker) (Y : Axis r →* G)
    (Z : Axis r ≃* β.ker) (hy : ∀ j, π (Y j) = (Z j).val) :
    Axis l × Axis r ≃* ρ.ker := by
  let f : Axis l × Axis r →* ρ.ker :=
    { toFun := fun z => ⟨(X z.1).val * Y z.2, by
        rw [MonoidHom.mem_ker, ← h, map_mul, MonoidHom.mem_ker.mp (X z.1).property,
          one_mul, hy]
        exact (Z z.2).property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by simp [mul_mul_mul_comm]) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have he' : (X i).val * Y j = (X i').val * Y j' := congrArg Subtype.val he
    have hp := congrArg π he'
    rw [map_mul, map_mul, MonoidHom.mem_ker.mp (X i).property,
      MonoidHom.mem_ker.mp (X i').property, one_mul, one_mul, hy, hy] at hp
    obtain rfl := Z.injective (Subtype.ext hp)
    obtain rfl := X.injective (Subtype.ext (mul_right_cancel he'))
    rfl
  · rintro ⟨g,hg⟩
    obtain ⟨j, hj⟩ := Z.surjective ⟨π g, by rw [MonoidHom.mem_ker,h]; exact hg⟩
    have hyj : π (Y j) = π g := (hy j).trans (congrArg Subtype.val hj)
    obtain ⟨i, hi⟩ := X.surjective ⟨g / Y j, by rw [MonoidHom.mem_ker,map_div,hyj,div_self']⟩
    refine ⟨(i,j), Subtype.ext ?_⟩
    change (X i).val * Y j = g
    rw [hi]
    exact div_mul_cancel _ _

private def transport {G' B' : Type} [CommGroup G'] [CommGroup B']
    (a : G' ≃* G) (b : B ≃* B') (ρ : G →* B) :
    ρ.ker ≃* (b.toMonoidHom.comp (ρ.comp a.toMonoidHom)).ker where
  toFun x := ⟨a.symm x.val, by simp [MonoidHom.mem_ker.mp x.property]⟩
  invFun y := ⟨a y.val, by
    apply b.injective
    exact (MonoidHom.mem_ker.mp y.property).trans (map_one b).symm⟩
  left_inv x := Subtype.ext (a.apply_symm_apply _)
  right_inv y := Subtype.ext (a.symm_apply_apply _)
  map_mul' x y := Subtype.ext (map_mul a.symm _ _)

end

variable {K : Type} [Field K] [NumberField K]

abbrev RC (K : Type) [Field K] [NumberField K] (m : ℕ) [NeZero m] :=
  Pic (intAddMulOrder K m)

def artin (K : Type) [Field K] [NumberField K] (m : ℕ) [NeZero m] :
    RC K m ≃* AbelianGal K (ringClassFieldOf K m) :=
  (ringClassArtinEquiv (intAddMulOrder K m)).trans (AbelianGal.mulEquiv K _).symm

def base (K : Type) [Field K] [NumberField K] :
    AbelianGal K (ringClassFieldOf K 1) ≃* ClassGroup (𝓞 K) := by
  refine (AbelianGal.mulEquiv K _).trans ?_
  rw [ringClassFieldOf_one]
  exact (hilbertClassArtinEquiv K).symm

def forget (hK : Module.finrank ℚ K = 2) (m : ℕ) [NeZero m] :
    RC K m →* ClassGroup (𝓞 K) :=
  (base K).toMonoidHom.comp ((abelianGalProj (ringClassFieldOf_le hK (one_dvd m))).comp
    (artin K m).toMonoidHom)

theorem forget_surjective (hK : Module.finrank ℚ K = 2) (m : ℕ) [NeZero m] :
    Function.Surjective (forget hK m) :=
  (base K).surjective.comp ((abelianGalProj_surjective _).comp (artin K m).surjective)



section
variable [IsTotallyComplex K]

private def axesOfPair (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {ι : Type} [DecidableEq ι] {p : ι → ℕ} [∀ q, NeZero (p q)]
    (hp : ∀ q, (p q).Prime) (hinj : Function.Injective p)
    (v : ι → HeightOneSpectrum (𝓞 K))
    (hv : ∀ q, (v q).asIdeal = Ideal.span {(p q : 𝓞 K)})
    (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (he : s.erase i = {j}) :
    Axis (p i) × Axis (p j) ≃* (forget hK (conductorOf p s)).ker := by
  let Z (t : ι) : Axis (p t) ≃*
      (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf p {t})))).ker :=
    zmodMulEquivOfGenerator
      (g := ringClassSingletonGen hK hp v hv t)
      (fun x => by rw [zpowers_ringClassSingletonGen_eq_top]; exact Subgroup.mem_top _)
      (natCard_ker_abelianGalProj_singleton hK hd hp v hv t)
  let π := abelianGalProj (ringClassFieldOf_le hK
    (conductorOf_dvd_of_subset p (Finset.singleton_subset_iff.mpr hj)))
  let X : Axis (p i) ≃* (π).ker := by
    let X₀ := (Z i).trans (ringClassRelGalEquiv hK hd hp hinj v hv s hi).symm
    have aux : ∀ t : Finset ι, ∀ ht : t ⊆ s, s.erase i = t → Axis (p i) ≃*
        (abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset p ht))).ker := by
      intro t ht ht'
      subst t
      exact X₀
    exact aux _ (Finset.singleton_subset_iff.mpr hj) he
  let e := ringClassRelGalEquiv hK hd hp hinj v hv s hj
  let Y := (abelianGalProj (ringClassFieldOf_le hK
    (conductorOf_dvd_of_subset p (Finset.erase_subset j s)))).ker.subtype.comp
      ((Z j).trans e.symm).toMonoidHom
  let ρ := abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf p s)))
  let β := abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf p {j})))
  refine (assemble ρ π β (abelianGalProj_comp _ _) X Y (Z j) ?_).trans
    (transport (artin K _) (base K) ρ)
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply (Z j x))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
/-- Relative Artin coordinates of conductor `l * r`. The two factors come
from the kernels of forgetting one prime, via restriction to that prime. -/
def axes (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {l r : ℕ} [NeZero l] [NeZero r] (hl : l.Prime) (hr : r.Prime) (hne : l ≠ r)
    (il : (Ideal.span {(l : 𝓞 K)}).IsPrime)
    (ir : (Ideal.span {(r : 𝓞 K)}).IsPrime) :
    Axis l × Axis r ≃* (forget hK (l*r)).ker := by
  let p : Bool → ℕ := fun b => if b then l else r
  have hp : ∀ t, (p t).Prime := by rintro (_|_); exact hr; exact hl
  letI : ∀ t, NeZero (p t) := fun t => ⟨(hp t).ne_zero⟩
  have hinj : Function.Injective p := by
    rintro (_|_) (_|_) <;> simp [p, hne, Ne.symm hne]
  have hin : ∀ t, (Ideal.span {(p t : 𝓞 K)}).IsPrime := by
    rintro (_|_); exact ir; exact il
  let v (t : Bool) : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {(p t : 𝓞 K)}, hin t, by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast (hp t).ne_zero⟩
  let s : Finset Bool := {true,false}
  let e := axesOfPair hK hd hp hinj v (fun _ => rfl) s
    (i := true) (j := false) (by simp [s]) (by simp [s]) (by simp [s])
  have hm : conductorOf p s = l*r := by simp [s,conductorOf,p]
  have aux : ∀ m : ℕ, ∀ [NeZero m], conductorOf p s = m →
      Axis l × Axis r ≃* (forget hK m).ker := by
    intro m inst he
    subst m
    exact e
  exact aux _ hm

end


section
variable {G B : Type} [CommGroup G] [CommGroup B] {l r : ℕ}
    {ρ : G →* B} (e : Axis l × Axis r ≃* ρ.ker)

/-- A section is only a map of sets. -/
abbrev Origins (ρ : G →* B) := {σ : B → G // Function.RightInverse σ ρ}

def origins (hK : Module.finrank ℚ K = 2) (m : ℕ) [NeZero m] :
    Origins (forget hK m) :=
  ⟨Function.surjInv (forget_surjective hK m), Function.rightInverse_surjInv _⟩

def step (x : ZMod (l+1)) (y : ZMod (r+1)) : G :=
  (e (Multiplicative.ofAdd x, Multiplicative.ofAdd y)).val

theorem step_add (x u : ZMod (l+1)) (y v : ZMod (r+1)) :
    step e (x+u) (y+v) = step e x y * step e u v := by
  exact congrArg Subtype.val (map_mul e
    (Multiplicative.ofAdd x, Multiplicative.ofAdd y)
    (Multiplicative.ofAdd u, Multiplicative.ofAdd v))

theorem forget_step (x : ZMod (l+1)) (y : ZMod (r+1)) :
    ρ (step e x y) = 1 :=
  (e (Multiplicative.ofAdd x, Multiplicative.ofAdd y)).property

theorem step_pow (x : ZMod (l+1)) (y : ZMod (r+1)) (n : ℕ) :
    step e x y ^ n = step e (n • x) (n • y) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, zero_smul]
    exact (congrArg Subtype.val (map_one e)).symm
  | succ n ih => rw [pow_succ, ih, succ_nsmul, succ_nsmul, step_add]

theorem step_eq_pow_mul_pow (x : ZMod (l+1)) (y : ZMod (r+1)) :
    step e x y = step e 1 0 ^ x.val * step e 0 1 ^ y.val := by
  rw [step_pow, step_pow, ← step_add]
  simp

variable (σ τ : Origins ρ)

/-- A bijection over the base. The inverse divides by the origin at the
projected class before reading the two cyclic coordinates. -/
def chart : B × ZMod (l+1) × ZMod (r+1) ≃ G :=
  let offset (g : G) : ρ.ker :=
    ⟨g / σ.val (ρ g), by rw [MonoidHom.mem_ker, map_div, σ.property _, div_self']⟩
  { toFun := fun z => step e z.2.1 z.2.2 * σ.val z.1
    invFun := fun g =>
      (ρ g, (e.symm (offset g)).1.toAdd, (e.symm (offset g)).2.toAdd)
    left_inv := by
      rintro ⟨b,x,y⟩
      have hp : ρ (step e x y * σ.val b) = b := by
        rw [map_mul, forget_step, one_mul, σ.property b]
      have ho : offset (step e x y * σ.val b) =
          e (Multiplicative.ofAdd x, Multiplicative.ofAdd y) := by
        apply Subtype.ext
        change step e x y * σ.val b / σ.val (ρ (step e x y * σ.val b)) = step e x y
        rw [hp, mul_div_cancel_right]
      simp only [ho, hp, e.symm_apply_apply]
      rfl
    right_inv := by
      intro g
      change (e (e.symm (offset g))).val * σ.val (ρ g) = g
      rw [e.apply_symm_apply]
      exact div_mul_cancel _ _ }

theorem chart_eq (b : B) (x : ZMod (l+1)) (y : ZMod (r+1)) :
    chart e σ (b,x,y) = step e 1 0 ^ x.val * step e 0 1 ^ y.val * σ.val b := by
  rw [← step_eq_pow_mul_pow]
  rfl

theorem chart_over (b : B) (x : ZMod (l+1)) (y : ZMod (r+1)) :
    ρ (chart e σ (b,x,y)) = b := by
  change ρ (step e x y * σ.val b) = b
  rw [map_mul, forget_step, one_mul, σ.property b]

theorem change_origins :
    ∃ (u : B → ZMod (l+1)) (v : B → ZMod (r+1)),
      ∀ b x y, chart e τ (b,x,y) = chart e σ (b,x+u b,y+v b) := by
  have ho : ∀ b, ∃ x y, τ.val b = step e x y * σ.val b := by
    intro b
    obtain ⟨⟨c,x,y⟩,h⟩ := (chart e σ).surjective (τ.val b)
    have hb := chart_over e σ c x y
    rw [h, τ.property b] at hb
    subst c
    exact ⟨x,y,h.symm⟩
  choose u v huv using ho
  refine ⟨u,v,fun b x y => ?_⟩
  change step e x y * τ.val b = step e (x+u b) (y+v b) * σ.val b
  rw [huv, step_add, mul_assoc]

end

end PicGrid

open PicGrid TauTrack.S75.TwistFricke TauTrack.TernarySplit.General
  TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit TauTrack.GrossPrime
open TauTrack.MassFormula TauTrack.MassFormula.Residue TauTrack.Siegel
open TauTrack.TernarySplit.QuatZ TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {l r d : ℕ} {E : WeierstrassCurve ℚ}
    [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    {hn : D < 0} {hf : Int.IsFundamentalDiscr D}
    {hi : chiD hf (N : ZMod D.natAbs) = -1}

local notation "QK" => QuadraticAlgebra ℚ (D : ℚ) 0
local notation "rankTwo" => (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0)

omit [NeZero D.natAbs] in
private theorem span_prime (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hl : PrimeAt E N D d l) : (Ideal.span {(l : 𝓞 QK)}).IsPrime := by
  let : Fact (¬ IsSquare D) := ⟨by rintro ⟨z,hz⟩; nlinarith [sq_nonneg z]⟩
  have hd : NumberField.discr QK = D :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hf
  have ht : l ≠ 2 := by
    intro he
    apply hl.away
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let : Fact l.Prime := ⟨hl.prime⟩
  rw [← TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime rankTwo l,
    ← Int.cast_natCast, TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr rankTwo)
      (hl.prime.odd_of_ne_two ht), hd]
  exact hl.inert

namespace Pair
variable [NeZero l] [NeZero r] (P : Pair hn hf hi C l r)

local notation "π" => forget rankTwo (l*r)

/-- The only additional restriction on D excludes the two extra-unit fields. -/
def picAxes (P : Pair hn hf hi C l r) (hd : D ≠ -4 ∧ D ≠ -3)
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) :
    Axis l × Axis r ≃* (π).ker := by
  letI : NumberField.IsTotallyComplex QK :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hn)
  let : Fact (¬ IsSquare D) := ⟨by rintro ⟨z,hz⟩; nlinarith [sq_nonneg z]⟩
  have he : NumberField.discr QK = D :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hf
  have hne : l ≠ r := by
    intro h
    have hc := P.coprime
    rw [← h, Nat.coprime_self] at hc
    exact hl.prime.ne_one hc
  exact axes rankTwo (by rw [he]; exact hd) hl.prime hr.prime hne
    (span_prime hn hf hl) (span_prime hn hf hr)

variable (e : Axis l × Axis r ≃* (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)).ker)
  (σ τ : Origins (forget (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (l*r)))

/-- Transport of the actual two-walk Brandt coefficients. This is a
definition in chosen coordinates. Its compatibility with a separately
constructed oriented Gross orbit is a further geometric assertion. -/
def onPic (ψ : Fin h → ℤ) (g : RC QK (l*r)) : ℤ :=
  let z := (chart e σ).symm g
  P.theta ψ z.1 z.2.1 z.2.2

theorem onPic_apply (ψ : Fin h → ℤ) (A : ClassGroup (𝓞 QK))
    (x : ZMod (l+1)) (y : ZMod (r+1)) :
    P.onPic e σ ψ (chart e σ (A,x,y)) = P.theta ψ A x y := by
  simp only [onPic, Equiv.symm_apply_apply]

/-- Evaluating the transported table with **any** origins recovers the
same mixed moment, even when the characteristic divides the class number. -/
theorem onPic_moment {ψ : Fin h → ℤ}
    (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r)
    (el : Eigen C ψ l (E.LFunction l)) (er : Eigen C ψ r (E.LFunction r)) :
    (∑ A : ClassGroup (𝓞 QK), moment hl.order hr.order
      (fun x y => P.onPic e σ ψ (chart e τ (A,x,y)))) = P.derived ψ hl hr := by
  obtain ⟨u,v,h⟩ := change_origins e σ τ
  simp only [h, onPic_apply]
  exact P.origins hl hr el er u v

end Pair
end TauTrack.Corners.InertTwists.Derived
