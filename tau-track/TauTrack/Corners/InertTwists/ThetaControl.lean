/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.LatticeShape
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Integral theta coinvariants and the finite dual in the control statement -/

open MonoidAlgebra
noncomputable section
namespace TauTrack.Corners.InertTwists.ThetaControl
variable {G : Type} [CommGroup G]
variable (θ : (MonoidAlgebra ℤ G))
abbrev ModTheta := (MonoidAlgebra ℤ G) ⧸ Ideal.span ({θ} : Set (MonoidAlgebra ℤ G))
variable {N : Type} [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N]

/-- Coinvariants of the underlying additive group. -/
def differences (G : Type) [CommGroup G] (N : Type) [AddCommGroup N]
    [Module (MonoidAlgebra ℤ G) N] : AddSubgroup N :=
  AddSubgroup.closure {y | ∃ (g : G) (x : N), y = single g (1 : ℤ) • x - x}

abbrev Coin (G : Type) [CommGroup G] (N : Type) [AddCommGroup N]
    [Module (MonoidAlgebra ℤ G) N] := N ⧸ differences G N

variable (e : N ≃ₗ[(MonoidAlgebra ℤ G)] ModTheta θ)

def proj : (MonoidAlgebra ℤ G) →+ Coin G N :=
  (QuotientAddGroup.mk' (differences G N)).comp
    (e.symm.toAddMonoidHom.comp (Ideal.Quotient.mk _).toAddMonoidHom)

theorem collapse (x : (MonoidAlgebra ℤ G)) : proj θ e x = ((augmentation ℤ G) x) • proj θ e 1 := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | single g z =>
    rw [augmentation_single]
    have he : proj θ e (single g 1) = proj θ e 1 := by
      apply sub_eq_zero.mp
      change QuotientAddGroup.mk' _ (e.symm (Ideal.Quotient.mk _ (single g 1))) -
        QuotientAddGroup.mk' _ (e.symm (Ideal.Quotient.mk _ 1)) = 0
      rw [← map_sub, map_one (Ideal.Quotient.mk _)]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply AddSubgroup.subset_closure
      refine ⟨g,e.symm 1,?_⟩
      rw [← e.symm.map_smul]
      change _ = e.symm (Ideal.Quotient.mk _ (single g 1) * 1) - e.symm 1
      rw [mul_one]
    have hs : single g z = z • (single g (1 : ℤ)) := by simp
    rw [hs,map_zsmul,he]

def read : ModTheta θ →+* ZMod ((augmentation ℤ G) θ).natAbs :=
  Ideal.Quotient.lift _ ((Int.castRingHom _).comp (augmentation ℤ G)) (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    have hz : (((augmentation ℤ G) θ : ℤ) : ZMod ((augmentation ℤ G) θ).natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
    simp [hz])

def back : Coin G N →+ ZMod ((augmentation ℤ G) θ).natAbs :=
  QuotientAddGroup.lift _ ((read θ).toAddMonoidHom.comp e.toAddMonoidHom) (by
    rw [differences,AddSubgroup.closure_le]
    rintro _ ⟨g,x,rfl⟩
    change read θ (e (single g (1 : ℤ) • x - x)) = 0
    rw [map_sub,map_smul]
    change read θ (Ideal.Quotient.mk _ (single g 1) * e x - e x) = 0
    rw [map_sub,map_mul]
    change (((augmentation ℤ G) (single g 1) : ℤ) : ZMod (augmentation ℤ G θ).natAbs) * read θ (e x) - read θ (e x) = 0
    simp)

def forward : ℤ →+ Coin G N := (zmultiplesHom _ (proj θ e 1))

theorem onto : Function.Surjective (forward θ e) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (differences G N) z
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (e x)
  refine ⟨(augmentation ℤ G) y,?_⟩
  change (augmentation ℤ G) y • proj θ e 1 = _
  rw [← collapse]
  change QuotientAddGroup.mk' _ (e.symm (Ideal.Quotient.mk _ y)) = _
  rw [hy, e.symm_apply_apply]

theorem kernel : (forward θ e).ker = AddSubgroup.zmultiples ((augmentation ℤ G) θ) := by
  ext z
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hz
    have h := congrArg (back θ e) hz
    change back θ e (z • proj θ e 1) = _ at h
    rw [map_zsmul, map_zero] at h
    have hb : back θ e (proj θ e 1) = 1 := by
      change read θ (e (e.symm (Ideal.Quotient.mk _ 1))) = _
      rw [e.apply_symm_apply,map_one,map_one]
    rw [hb, zsmul_eq_mul, mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,
      abs_dvd] at h
    obtain ⟨w,hw⟩ := h
    exact ⟨w,by rw [zsmul_eq_mul,Int.cast_id,mul_comm,← hw]⟩
  · rintro ⟨w,rfl⟩
    rw [map_zsmul]
    change w • ((augmentation ℤ G) θ • proj θ e 1) = 0
    rw [← collapse]
    have h : Ideal.Quotient.mk (Ideal.span ({θ} : Set (MonoidAlgebra ℤ G))) θ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change w • (QuotientAddGroup.mk' _ (e.symm (Ideal.Quotient.mk _ θ))) = 0
    rw [h,map_zero,map_zero,smul_zero]

/-- Integral coinvariants for any group-ring module isomorphic to the quotient. -/
def coinEquiv : Coin G N ≃+ ZMod (augmentation ℤ G θ).natAbs :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto θ e)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (kernel θ e)).trans
      (Int.quotientZMultiplesEquivZMod _))

open AddCommGroup

private def evalAt {A : Type} [AddCommGroup A] {n : ℕ}
    (f : ZMod n →+ A) : AddChar A ℂ →+ AddChar (ZMod n) ℂ where
  toFun χ := χ.compAddMonoidHom f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A finite dual which is a square of cyclic groups determines the original group. -/
def dualSquare {S : Type} [AddCommGroup S] [Finite S] {n : ℕ} [NeZero n]
    (u : AddChar S ℂ ≃+ ZMod n × ZMod n) : S ≃+ ZMod n × ZMod n := by
  let l : ZMod n →+ AddChar S ℂ := u.symm.toAddMonoidHom.comp (.inl _ _)
  let r : ZMod n →+ AddChar S ℂ := u.symm.toAddMonoidHom.comp (.inr _ _)
  let F : S →+ AddChar (ZMod n) ℂ × AddChar (ZMod n) ℂ :=
    ((evalAt l).prod (evalAt r)).comp AddChar.doubleDualEquiv.toAddMonoidHom
  have inj : Function.Injective F := by
    intro x y h
    have L := congrArg Prod.fst h
    have R := congrArg Prod.snd h
    apply AddChar.doubleDualEquiv.injective
    apply AddChar.ext
    intro χ
    have hχ : χ = l (u χ).1 + r (u χ).2 := by
      apply u.injective
      simp [l,r]
    rw [hχ, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun L _) (DFunLike.congr_fun R _)
  letI := Fintype.ofFinite S
  have bij := Fintype.bijective_iff_injective_and_card F |>.mpr
    ⟨inj, by simpa using Fintype.card_congr u.toEquiv⟩
  exact (AddEquiv.ofBijective F bij).trans
    (AddChar.zmodAddEquiv.symm.prodCongr AddChar.zmodAddEquiv.symm)

abbrev Part (p : ℕ) (A : Type) [AddCommGroup A] := ↥(primaryComponent A p)

/-- The control input is on the dual side, using integral coinvariants
followed by the primary projection. -/
def primaryShape {S : Type} [AddCommGroup S] [Finite S] {p : ℕ} (hp : p.Prime)
    (hn : augmentation ℤ G θ ≠ 0)
    (control : AddChar S ℂ ≃+ Part p (Coin G N) × Part p (Coin G N)) :
    S ≃+ ZMod (p ^ (augmentation ℤ G θ).natAbs.factorization p) ×
      ZMod (p ^ (augmentation ℤ G θ).natAbs.factorization p) := by
  let u := coinEquiv θ e
  letI : NeZero (augmentation ℤ G θ).natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  letI : Finite (Coin G N) := Finite.of_equiv _ u.symm.toEquiv
  letI : IsAddCyclic (Coin G N) := u.isAddCyclic.mpr inferInstance
  have hc : Nat.card (Part p (Coin G N)) = p ^ (augmentation ℤ G θ).natAbs.factorization p := by
    rw [Part, TauCeti.AddCommGroup.natCard_primaryComponent _ hp, Nat.card_congr u.toEquiv,
      Nat.card_zmod]
  letI : NeZero p := ⟨hp.ne_zero⟩
  let v := (zmodAddCyclicAddEquiv (G := Part p (Coin G N)) inferInstance).symm.trans
    (ZMod.ringEquivCongr hc).toAddEquiv
  exact dualSquare (control.trans (v.prodCongr v))

/-- Transfer through a separate finite Selmer comparison and read off the order. -/
theorem twistShape (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ)
    (ha : augmentation ℤ G θ = A / 2) (hn : A / 2 ≠ 0)
    {S : Type} [AddCommGroup S] [Finite S] {p : ℕ} (hp : p.Prime)
    (cmp : Part p W.sha ≃+ S)
    (control : AddChar S ℂ ≃+ Part p (Coin G N) × Part p (Coin G N))
    (model : N ≃ₗ[MonoidAlgebra ℤ G] ModTheta θ) :
    let m := p ^ (A / 2).natAbs.factorization p
    Nonempty (Part p W.sha ≃+ ZMod m × ZMod m) ∧ Nat.card (Part p W.sha) = m^2 := by
  have u := primaryShape θ model hp (ha ▸ hn) control
  rw [ha] at u
  refine ⟨⟨cmp.trans u⟩, ?_⟩
  rw [Nat.card_congr (cmp.trans u).toEquiv, Nat.card_prod, Nat.card_zmod, sq]

end TauTrack.Corners.InertTwists.ThetaControl
