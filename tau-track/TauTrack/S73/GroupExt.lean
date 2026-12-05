import TauTrack.S73.CobarExt
import TauTrack.S73.DirichletCoalgebra
import TauTrack.GaloisSelmer.RibetClass

/-!
# Group cohomology `H¹(G, κ(ψ))` as comodule `Ext¹` over the functions on `G`

S73 (`docs/S73-PLAN.md` §8.8), round 4. For a finite group `G` the decomposition coalgebra of
`TauTrack/S73/DirichletCoalgebra.lean` is the coalgebra `𝒪(G)` of functions on `G`:
`Δ e_m = ∑_{ab = m} e_a ⊗ e_b` is `(Δf)(a, b) = f(ab)` (`ev2_comul`). The same construction that
gave the Dirichlet algebra for `ℕ+` gives `𝒪(G)` for a finite group.

* `instHasMulAntidiagonal`: a finite group has the factorisations `(a, a⁻¹ m)`.
* `charElem ψ`: a character `ψ : G →* κ` is a grouplike element of `𝒪(G)` (`isGroupLike_charElem`).
* **`mem_cocycles₁_iff_mem_skewPrimitive`**: `c` is a 1-cocycle of Mathlib's `κ(ψ)` (S74's
  `charRep ψ`) iff `c` is a `(ψ, 1)`-skew-primitive element of `𝒪(G)`. The cocycle law
  `c(ab) = ψ(a) c(b) + c(a)` is the equation `Δc = ψ ⊗ c + c ⊗ 1` read in coordinates.
* **`mem_coboundaries₁_iff`**: the coboundaries are the multiples of `ψ − 1`, the image of `d⁰`.
* **`H1π_eq_zero_iff_ext1`**, **`h1EquivExt1`**: `H¹(G, κ(ψ)) ≅ Ext¹_{𝒪(G)}(κ, κ_ψ)`.
* **`ribet_ext1`**: for finite `G`, S74's Ribet class (`TauTrack/GaloisSelmer/RibetClass.lean`,
  imported read-only) is a nonzero comodule `Ext¹` class: the non-split lattice is a non-split
  extension of `𝒪(G)`-comodules.

Where this sits. A finite quotient `G` of `Gal(ℚ̄/ℚ)` through which `ρ̄` factors gives the Hopf
algebra `𝒪(G)`, and Tannakian duality identifies representations of `G` with `𝒪(G)`-comodules
(Saavedra Rivano; Deligne–Milne, *Tannakian categories*, from memory). Mixed Tate motives are
comodules over a graded Hopf algebra (Deligne–Goncharov 2005, Brown 2012), whose `Ext¹` carries the
classes of `K`-theory and of the logarithm; that the Ribet extensions of `V_f` (weight 4) come
from motives is conjectural (Bloch–Kato, Beilinson), and nothing here bears on it.

Credits: `𝒪(G)` and its comodules are classical; the identification of `H¹` with comodule `Ext¹`
is the standard one (Jantzen, *Representations of algebraic groups*, I.4, from memory). Mathlib
supplies group cohomology in low degree (Livingston) and skew-primitives (Hawkins).
-/

namespace TauTrack.S73.GroupExt

open Finset TensorProduct Coalgebra groupCohomology
open TauTrack.S73.DirichletCoalgebra TauTrack.S73.DirichletCoalgebra.DecompCoalg
open TauTrack.S73.CobarExt
open TauTrack.GaloisSelmer (charRep charRep_ρ_apply)

universe u

noncomputable section

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- **A finite group has finite factorisations**: those of `m` are the pairs `(a, a⁻¹ m)`. -/
instance instHasMulAntidiagonal : HasMulAntidiagonal G where
  mulAntidiagonal m := univ.map ⟨fun a => (a, a⁻¹ * m), fun _ _ h => (Prod.mk.inj h).1⟩
  mem_mulAntidiagonal {m p} := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, -, rfl⟩
      exact mul_inv_cancel_left a m
    · intro h
      subst h
      exact ⟨p.1, mem_univ _, Prod.ext rfl (inv_mul_cancel_left p.1 p.2)⟩

omit [DecidableEq G] in
theorem sum_mulAntidiagonal {A : Type*} [AddCommMonoid A] (m : G) (F : G × G → A) :
    ∑ p ∈ mulAntidiagonal m, F p = ∑ a, F (a, a⁻¹ * m) :=
  Finset.sum_map _ _ _

variable {κ : Type u} [Field κ]

instance : AddCommGroup (DecompCoalg G κ) := inferInstanceAs (AddCommGroup (G →₀ κ))

/-- The coordinates of `𝒪(G) = DecompCoalg G κ`: an element is a function `G → κ`. -/
def toFun : DecompCoalg G κ ≃ₗ[κ] (G → κ) := Finsupp.linearEquivFunOnFinite κ κ G

omit [Group G] in
theorem toFun_e (m a : G) : toFun (e m : DecompCoalg G κ) a = if m = a then 1 else 0 :=
  Finsupp.single_apply

/-- The coordinate functional `x ⊗ y ↦ x(a) y(b)` on `𝒪(G) ⊗ 𝒪(G)`. -/
def ev2 (a b : G) : DecompCoalg G κ ⊗[κ] DecompCoalg G κ →ₗ[κ] κ :=
  TensorProduct.lift ((LinearMap.mul κ κ).compl₁₂ ((LinearMap.proj a).comp toFun.toLinearMap)
    ((LinearMap.proj b).comp toFun.toLinearMap))

omit [Group G] [DecidableEq G] in
@[simp]
theorem ev2_tmul (a b : G) (x y : DecompCoalg G κ) :
    ev2 a b (x ⊗ₜ[κ] y) = toFun x a * toFun y b := by
  simp [ev2]

/-- **`(Δf)(a, b) = f(ab)`.** -/
theorem ev2_comul (a b : G) (f : DecompCoalg G κ) :
    ev2 a b (comul (R := κ) f) = toFun f (a * b) := by
  have h : (ev2 a b).comp (comul (R := κ) (A := DecompCoalg G κ)) =
      (LinearMap.proj (a * b)).comp toFun.toLinearMap := by
    refine hom_ext fun m => ?_
    simp only [LinearMap.comp_apply, comul_e, map_sum, ev2_tmul, sum_mulAntidiagonal, toFun_e,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      LinearEquiv.coe_coe, LinearMap.coe_proj, Function.eval, inv_mul_eq_iff_eq_mul]
  exact LinearMap.congr_fun h f

/-- `ε f = f(1)`. -/
theorem counit_eq (f : DecompCoalg G κ) : counit (R := κ) f = toFun f 1 := by
  have h : (counit (R := κ) (A := DecompCoalg G κ)) =
      (LinearMap.proj (1 : G)).comp toFun.toLinearMap := by
    refine hom_ext fun m => ?_
    simp only [counit_e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_proj,
      Function.eval, toFun_e]
  exact LinearMap.congr_fun h f

/-- The tensor `Φ : 𝒪(G) ⊗ 𝒪(G) ≃ 𝒪(G × G)`. -/
def Φ : DecompCoalg G κ ⊗[κ] DecompCoalg G κ ≃ₗ[κ] (G × G →₀ κ) := finsuppTensorFinsupp' κ G G

omit [Group G] [DecidableEq G] in
theorem ev2_eq_Φ (a b : G) (t : DecompCoalg G κ ⊗[κ] DecompCoalg G κ) : ev2 a b t = Φ t (a, b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [ev2_tmul]
    exact (finsuppTensorFinsupp'_apply_apply κ G G x y a b).symm
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]

omit [Group G] [DecidableEq G] in
/-- Tensors in `𝒪(G) ⊗ 𝒪(G)` are determined by their coordinates. -/
theorem tensor_ext {t t' : DecompCoalg G κ ⊗[κ] DecompCoalg G κ}
    (h : ∀ a b, ev2 a b t = ev2 a b t') : t = t' :=
  Φ.injective (Finsupp.ext fun p => by simpa only [ev2_eq_Φ] using h p.1 p.2)

/-! ## Characters are grouplike -/

/-- A character `ψ : G →* κ` as an element of `𝒪(G)`. -/
def charElem (ψ : G →* κ) : DecompCoalg G κ := toFun.symm ψ

omit [DecidableEq G] in
@[simp]
theorem toFun_charElem (ψ : G →* κ) : toFun (charElem ψ) = ψ := toFun.apply_symm_apply _

theorem isGroupLike_charElem (ψ : G →* κ) : IsGroupLikeElem κ (charElem ψ) where
  counit_eq_one := by rw [counit_eq, toFun_charElem, map_one]
  comul_eq_tmul_self := tensor_ext fun a b => by
    rw [ev2_comul, ev2_tmul, toFun_charElem, map_mul]

/-! ## Cocycles and coboundaries -/

/-- **Skew-primitive elements of `𝒪(G)` in coordinates.** -/
theorem mem_skewPrimitive_iff (ψ : G →* κ) (f : DecompCoalg G κ) :
    f ∈ skewPrimitive κ (charElem ψ) (charElem 1) ↔
      ∀ a b, toFun f (a * b) = ψ a * toFun f b + toFun f a := by
  rw [mem_skewPrimitive, isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul
    (isGroupLike_charElem ψ).counit_eq_one (isGroupLike_charElem 1).counit_eq_one]
  constructor
  · intro h a b
    have := congrArg (ev2 a b) h
    rwa [ev2_comul, map_add, ev2_tmul, ev2_tmul, toFun_charElem, toFun_charElem,
      MonoidHom.one_apply, mul_one] at this
  · intro h
    refine tensor_ext fun a b => ?_
    rw [ev2_comul, map_add, ev2_tmul, ev2_tmul, toFun_charElem, toFun_charElem,
      MonoidHom.one_apply, mul_one]
    exact h a b

/-- **1-cocycles of `κ(ψ)` are `(ψ, 1)`-skew-primitive elements of `𝒪(G)`.** -/
theorem mem_cocycles₁_iff_mem_skewPrimitive (ψ : G →* κ) (c : G → κ) :
    c ∈ cocycles₁ (charRep.{u} ψ) ↔ toFun.symm c ∈ skewPrimitive κ (charElem ψ) (charElem 1) := by
  rw [mem_cocycles₁_iff, mem_skewPrimitive_iff, LinearEquiv.apply_symm_apply]
  exact forall₂_congr fun g h =>
    Iff.of_eq (congrArg (c (g * h) = · + c g) (charRep_ρ_apply ψ g (c h)))

omit [DecidableEq G] in
/-- **1-coboundaries of `κ(ψ)` are the multiples of `ψ − 1`.** -/
theorem mem_coboundaries₁_iff (ψ : G →* κ) (c : G → κ) :
    c ∈ coboundaries₁ (charRep.{u} ψ) ↔ ∃ r : κ, r • (charElem ψ - charElem 1) = toFun.symm c := by
  rw [coboundaries₁, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, toFun.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply, ← hx]
    funext g
    rw [map_smul, map_sub, toFun_charElem, toFun_charElem, d₀₁_hom_apply, charRep_ρ_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, MonoidHom.one_apply, smul_eq_mul]
    ring
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have := congrArg toFun hr
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this]
    funext g
    rw [map_smul, map_sub, toFun_charElem, toFun_charElem, d₀₁_hom_apply, charRep_ρ_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, MonoidHom.one_apply, smul_eq_mul]
    ring

/-! ## `H¹(G, κ(ψ)) ≅ Ext¹_{𝒪(G)}(κ, κ_ψ)` -/

/-- The comodule `Ext¹` class of a 1-cocycle. -/
def toExt1 (ψ : G →* κ) :
    cocycles₁ (charRep.{u} ψ) →ₗ[κ] Ext1 κ (charElem ψ) (charElem (1 : G →* κ)) :=
  Ext1.mk ∘ₗ (toFun.symm.toLinearMap.restrict fun c hc =>
    (mem_cocycles₁_iff_mem_skewPrimitive ψ c).1 hc)

theorem toExt1_apply (ψ : G →* κ) (z : cocycles₁ (charRep.{u} ψ)) :
    toExt1 ψ z = Ext1.mk ⟨toFun.symm z, (mem_cocycles₁_iff_mem_skewPrimitive ψ z).1 z.2⟩ :=
  rfl

/-- **A class vanishes in `H¹` iff it vanishes in `Ext¹`.** -/
theorem H1π_eq_zero_iff_ext1 (ψ : G →* κ) (z : cocycles₁ (charRep.{u} ψ)) :
    H1π (charRep.{u} ψ) z = 0 ↔ toExt1 ψ z = 0 := by
  rw [H1π_eq_zero_iff, toExt1_apply, Ext1.mk_eq_zero_iff, mem_coboundaries₁_iff]

theorem toExt1_surjective (ψ : G →* κ) : Function.Surjective (toExt1 ψ) := by
  intro x
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨⟨toFun f, (mem_cocycles₁_iff_mem_skewPrimitive ψ _).2 ?_⟩, ?_⟩
  · rwa [LinearEquiv.symm_apply_apply]
  · rw [toExt1_apply]
    congr 1
    exact Subtype.ext (LinearEquiv.symm_apply_apply _ _)

theorem ker_H1π_eq_ker_toExt1 (ψ : G →* κ) :
    LinearMap.ker (H1π (charRep.{u} ψ)).hom = LinearMap.ker (toExt1 ψ) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact H1π_eq_zero_iff_ext1 ψ z

/-- **`H¹(G, κ(ψ)) ≅ Ext¹_{𝒪(G)}(κ, κ_ψ)`** for a finite group `G`. -/
def h1EquivExt1 (ψ : G →* κ) :
    H1 (charRep.{u} ψ) ≃ₗ[κ] Ext1 κ (charElem ψ) (charElem (1 : G →* κ)) :=
  ((H1π (charRep.{u} ψ)).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_H1π_eq_ker_toExt1 ψ)).trans
      ((toExt1 ψ).quotKerEquivOfSurjective (toExt1_surjective ψ)))

theorem h1EquivExt1_H1π (ψ : G →* κ) (z : cocycles₁ (charRep.{u} ψ)) :
    h1EquivExt1 ψ (H1π (charRep.{u} ψ) z) = toExt1 ψ z := by
  rw [h1EquivExt1, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  erw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-! ## The Ribet class as a comodule extension -/

section Ribet

open IsLocalRing Matrix TauTrack.GaloisSelmer

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

/-- **The Ribet class is a nonzero comodule `Ext¹` class.** For a finite group `G`, the lattice
of S74's `ribet_class` has extension function `c = b̄/d̄`, a `(ψ, 1)`-skew-primitive element of
`𝒪(G)` over the residue field, whose class in `Ext¹_{𝒪(G)}(k, k_ψ)` is nonzero: the reduction is
a non-split extension of `𝒪(G)`-comodules. -/
theorem ribet_ext1 (hϖ : Irreducible ϖ) (ρ : G →* Matrix (Fin 2) (Fin 2) O)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ σ : G →* Matrix (Fin 2) (Fin 2) O,
      ∃ hσ : toFun.symm (extFun σ) ∈
          skewPrimitive (ResidueField O) (charElem (extChar hϖ ρ hc)) (charElem 1),
        Ext1.mk ⟨_, hσ⟩ ≠ 0 := by
  obtain ⟨-, σ, -, -, z, hz, hne⟩ := ribet_class hϖ ρ hc hb hspan
  refine ⟨σ, hz ▸ (mem_cocycles₁_iff_mem_skewPrimitive _ _).1 z.2, ?_⟩
  have h := (H1π_eq_zero_iff_ext1 _ z).not.1 hne
  rw [toExt1_apply] at h
  convert h using 3
  exact congrArg _ hz.symm

end Ribet

end

end TauTrack.S73.GroupExt
