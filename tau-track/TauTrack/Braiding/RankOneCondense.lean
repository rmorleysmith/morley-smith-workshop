module

public import TauTrack.Braiding.RankOnePlus
public import TauTrack.Braiding.HurwitzGammaZero
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauTrack.Braiding.HarmonicTheta
import Aesop.Search.Queue
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.AffineLagrangian
import TauCeti.LinearAlgebra.Orientation.Prod
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# The Jacobi pairing as a condensation (S76)

`RankOnePlus.lean` reads a Jacobi form of index `N` through its theta components `(F_μ)_μ`, an
invariant vector for the dual Weil representation of `⟨2N⟩`, which is the Weil representation of
`⟨−2N⟩`. The Jacobi form is the pairing `φ = Σ_μ F_μ θ_μ`. Here that pairing is the condensation
(`Condensation.lean`, `HurwitzGammaZero.isotropicRes_comp_weilRep`) of `⟨2N⟩ ⊕ ⟨−2N⟩` along its
diagonal, and the argument works for every nondegenerate finite quadratic module `A`.

* **`A ⊕ B` carries `ρ_A ⊗ ρ_B`.** On `u ⊗ v` the Weil `T`, the Weil `S` and the phase factor
  (`weilT_tensor`, `weilS_tensor`, `phase_prod`), so `ρ_{A⊕B}(g)(u ⊗ v) = ρ_A(g)u ⊗ ρ_B(g)v` for
  every `g ∈ Mp₂(ℤ)` (`weilRep_tensor`).
* **The diagonal is Lagrangian.** In `A ⊕ A(−1)` (`negMod A`, the negated form) the diagonal `Δ`
  is isotropic (`isIsotropic_diag`) and, for `A` nondegenerate, contains its orthogonal
  (`mem_diag_of_mem_orthogonalComplement`). So `Δ^⊥/Δ` is trivial
  (`subsingleton_orthogonalQuotient_diag`), and so is its Weil representation
  (`weilRep_apply_of_subsingleton`).
* **The pairing is invariant.** Condensing `u ⊗ v` along `Δ` gives `Σ_a u(a)v(a)`
  (`isotropicRes_diag_tensor`). Condensation intertwines the Weil representations, so
  **`Σ_a (ρ_A(g)u)(a) (ρ_{A(−1)}(g)v)(a) = Σ_a u(a)v(a)`** (`diagPair_weilRep`): `ρ_{A(−1)}` is the
  contragredient of `ρ_A` for the bilinear pairing. Also `S_A S_{A(−1)} = 1`
  (`weilS_weilS_negMod`).
* **Pairing forms.** A form of weight `a/2` for `ρ_A` paired with a form of weight `b/2` for
  `ρ_{A(−1)}` is a scalar form of weight `(a + b)/2` (`mslash_pair`).
* **The theta vector of index `N`.** With `ρ = posRep N`, the Weil representation of `⟨2N⟩`:
  `θ(τ + 1, z) = ρ(t)θ(τ, z)` (`thetaIndex_add_one`, `thetaVec_T`) and
  `θ(−1/τ, z/τ) = √τ e(Nz²/τ) ρ(s)θ(τ, z)` (`thetaVec_S`). The second is the corpus's
  `sum_thetaIndex_S` inverted by `S_{⟨2N⟩}S_{⟨−2N⟩} = 1`. At `z = 0` the theta-null vector is a
  form of weight `½` for `ρ` (`mslash_thetaVec_zero`).
* **The Jacobi `S`-law is the condensation.** For components invariant in weight `k + ½`,
  `φ(−1/τ, z/τ) = τ^{k+1} e(Nz²/τ) φ(τ, z)` follows from the two transformation laws and
  `diagPair_weilRep` at `g = s` (`jacobiFun_S_of_mslash`). This builds the Jacobi form
  (`jacobiFormOfMslash`), equal to the corpus's `CompData.toJacobiForm`, which reaches the same law
  by a direct Fourier computation (`jacobiFormOfMslash_eq`). At `z = 0` and every `g ∈ Mp₂(ℤ)`,
  `φ(τ, 0)` is a modular form of weight `k + 1` (`mslash_jacobiFun_zero`).

Classical: Eichler and Zagier, *The theory of Jacobi forms* (1985), Theorem 5.1, for the theta
decomposition; Borcherds, *Invent. Math.* 132 (1998), §4, and Bruinier, *Borcherds products on
O(2, l)*, LNM 1780 (2002), for the Weil representation of a discriminant form, its dual and its
orthogonal sums; Scheithauer, *IMRN* (2009), for invariants from self-dual isotropic subgroups.
No novelty is claimed.
-/

@[expose] public section

open Complex TauCeti FiniteQuadraticModule
open scoped Real UpperHalfPlane

namespace TauTrack.Braiding.RankOneCondense

open TauTrack.Braiding.WeilOwn
open Metaplectic HalfIntegralBridge RankOnePlus

/-! ### `A ⊕ A(−1)` and its diagonal -/

section General

variable (A : FiniteQuadraticModule)

/-- `A(−1)`, the negated form, with the carrier of `A` reducibly. -/
noncomputable abbrev negMod : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.neg
  quadratic := -A.quadratic
  polar_eq_pairing' := A.neg.polar_eq_pairing'

theorem negMod_eq : negMod A = A.neg := rfl

variable {A}

theorem isNondegenerate_negMod (hA : A.IsNondegenerate) : (negMod A).IsNondegenerate := by
  rw [negMod_eq]
  exact (isNondegenerate_neg _).2 hA

variable [Fintype A] {B : FiniteQuadraticModule} [Fintype B]

/-- `u ⊗ v` on `A ⊕ B`. -/
def tensor (u : A → ℂ) (v : B → ℂ) : A.prod B → ℂ := fun x ↦ u x.1 * v x.2

omit [Fintype A] [Fintype B] in
theorem tensor_apply (u : A → ℂ) (v : B → ℂ) (a : A) (b : B) :
    tensor u v ((a, b) : A.prod B) = u a * v b := rfl

omit [Fintype A] [Fintype B] in
theorem weilT_tensor (u : A → ℂ) (v : B → ℂ) :
    weilT (A.prod B) (tensor u v) = tensor (weilT A u) (weilT B v) := by
  funext ⟨a, b⟩
  rw [weilT_apply, tensor_apply, tensor_apply, weilT_apply, weilT_apply, prod_quadratic,
    AddChar.map_add_eq_mul]
  ring

theorem weilS_tensor (u : A → ℂ) (v : B → ℂ) :
    weilS (A.prod B) (tensor u v) = tensor (weilS A u) (weilS B v) := by
  funext ⟨a, b⟩
  rw [weilS_def, weilS_def, weilS_def, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Pi.smul_apply, tensor_apply, Pi.smul_apply, Pi.smul_apply,
    weilFourier_apply_eq_sum, weilFourier_apply_eq_sum, weilFourier_apply_eq_sum, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Nat.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul, mul_inv, Fintype.sum_prod_type, mul_mul_mul_comm _ (∑ y : A, _),
    Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [tensor_apply, prod_pairing, neg_add, AddChar.map_add_eq_mul]
  ring

omit [Fintype A] [Fintype B] in
theorem phase_prod (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    phase (A.prod B) = phase A * phase B := by
  rw [phase, phase, phase, gaussSign_prod hA hB, map_add, AddChar.map_add_eq_mul]

theorem weilSMp_tensor (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (u : A → ℂ)
    (v : B → ℂ) : weilSMp (A.prod B) (tensor u v) = tensor (weilSMp A u) (weilSMp B v) := by
  rw [weilSMp, weilSMp, weilSMp, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, weilS_tensor, phase_prod hA hB]
  funext ⟨a, b⟩
  simp only [Pi.smul_apply, tensor_apply, smul_eq_mul, mul_inv]
  ring

/-- **The Weil representation of `A ⊕ B` is `ρ_A ⊗ ρ_B`.** -/
theorem weilRep_tensor (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (hAB : (A.prod B).IsNondegenerate) (g : Mp2Z) (u : A → ℂ) (v : B → ℂ) :
    (weilRep (A.prod B) hAB g : Module.End ℂ (A.prod B → ℂ)) (tensor u v) =
      tensor ((weilRep A hA g : Module.End ℂ (A → ℂ)) u)
        ((weilRep B hB g : Module.End ℂ (B → ℂ)) v) := by
  refine mp_induction (P := fun g ↦ ∀ u v,
    (weilRep (A.prod B) hAB g : Module.End ℂ (A.prod B → ℂ)) (tensor u v) =
      tensor ((weilRep A hA g : Module.End ℂ (A → ℂ)) u)
        ((weilRep B hB g : Module.End ℂ (B → ℂ)) v)) ?_ ?_ ?_ ?_ g u v
  · intro u v
    simp only [map_one, Units.val_one, one_apply_eq_self]
  · intro u v
    simp only [weilRep_s]
    exact weilSMp_tensor hA hB u v
  · intro u v
    rw [weilRep_r, weilRep_r, weilRep_r, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, weilT_tensor, weilSMp_tensor hA hB]
  · intro a b ha hb u v
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp, hb, ha]

variable (A) in
/-- **The diagonal** `Δ = {(a, a)}` of `A ⊕ A(−1)`. -/
def diag : AddSubgroup (A.prod (negMod A)) where
  carrier := {x | x.1 = x.2}
  add_mem' {x y} hx hy := by
    change x.1 + y.1 = x.2 + y.2
    rw [show x.1 = x.2 from hx, show y.1 = y.2 from hy]
  zero_mem' := rfl
  neg_mem' {x} hx := by
    change -x.1 = -x.2
    rw [show x.1 = x.2 from hx]

omit [Fintype A] in
theorem mem_diag {x : A.prod (negMod A)} : x ∈ diag A ↔ x.1 = x.2 := Iff.rfl

noncomputable instance : Fintype (diag A) := Fintype.ofFinite _

variable (A) in
/-- `a ↦ (a, a)`. -/
def diagEquiv : A ≃ diag A where
  toFun a := ⟨(a, a), rfl⟩
  invFun h := h.1.1
  left_inv _ := rfl
  right_inv h := Subtype.ext (Prod.ext rfl h.2)

omit [Fintype A] in
variable (A) in
/-- The diagonal is isotropic: `q(a) − q(a) = 0`. -/
theorem isIsotropic_diag : (A.prod (negMod A)).IsIsotropic (diag A) := by
  rintro ⟨a, b⟩ (h : a = b)
  change A.quadratic a + -A.quadratic b = 0
  rw [h, add_neg_cancel]

omit [Fintype A] in
/-- **The diagonal is Lagrangian**: `Δ^⊥ = Δ`, by nondegeneracy of `A`. -/
theorem mem_diag_of_mem_orthogonalComplement (hA : A.IsNondegenerate) {x : A.prod (negMod A)}
    (hx : x ∈ (A.prod (negMod A)).toFiniteBilinearModule.orthogonalComplement (diag A)) :
    x ∈ diag A := by
  rw [FiniteBilinearModule.mem_orthogonalComplement_iff] at hx
  obtain ⟨a, b⟩ := x
  change a = b
  have h : A.toFiniteBilinearModule.pairing (a - b) = 0 := by
    ext c
    have hc := hx ((c, c) : A.prod (negMod A)) rfl
    change A.toFiniteBilinearModule.pairing a c + -A.toFiniteBilinearModule.pairing b c = 0 at hc
    rw [map_sub]
    change A.toFiniteBilinearModule.pairing a c - A.toFiniteBilinearModule.pairing b c = 0
    rw [sub_eq_add_neg]
    exact hc
  exact sub_eq_zero.mp
    ((FiniteBilinearModule.isNondegenerate_iff_injective _).mp hA (h.trans (map_zero _).symm))

omit [Fintype A] in
/-- The condensation of `A ⊕ A(−1)` along the diagonal is trivial. -/
theorem subsingleton_orthogonalQuotient_diag (hA : A.IsNondegenerate) :
    Subsingleton ((A.prod (negMod A)).orthogonalQuotient (diag A) (isIsotropic_diag A)) := by
  have hz : ∀ x, (A.prod (negMod A)).orthogonalQuotientMk (diag A) (isIsotropic_diag A) x = 0 :=
    fun x ↦ (orthogonalQuotientMk_eq_zero_iff _ _ _ x).2
      (mem_diag_of_mem_orthogonalComplement hA x.2)
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := orthogonalQuotientMk_surjective _ _ _ p
  obtain ⟨y, rfl⟩ := orthogonalQuotientMk_surjective _ _ _ q
  rw [hz, hz]

/-- On a trivial module the Weil representation is trivial. -/
theorem weilRep_apply_of_subsingleton {C : FiniteQuadraticModule} [Subsingleton C]
    (hC : C.IsNondegenerate) (g : Mp2Z) (w : C → ℂ) :
    (weilRep C hC g : Module.End ℂ (C → ℂ)) w = w := by
  have := Fintype.ofFinite C
  have hc : Nat.card C = 1 := Nat.card_of_subsingleton (0 : C)
  have hq : ∀ x : C, C.quadratic x = 0 := fun x ↦ by
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero]
  have hph : phase C = 1 := by
    have h := hC.gaussSum_eq
    rw [gaussSum_eq_sum, Fintype.sum_subsingleton _ 0, hq, AddChar.map_zero_eq_one, hc,
      Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul] at h
    rw [phase, ← h]
  have hS : ∀ w : C → ℂ, weilS C w = w := fun w ↦ funext fun x ↦ by
    rw [weilS_def, LinearMap.smul_apply, Pi.smul_apply, weilFourier_apply_eq_sum,
      Fintype.sum_subsingleton _ x, smul_eq_mul, hc, Subsingleton.elim x 0, map_zero,
      neg_zero, AddChar.map_zero_eq_one, one_mul]
    simp
  have hT : ∀ w : C → ℂ, weilT C w = w := fun w ↦ funext fun x ↦ by
    rw [weilT_apply, hq, AddChar.map_zero_eq_one, one_mul]
  have hSMp : ∀ w : C → ℂ, weilSMp C w = w := fun w ↦ by
    rw [weilSMp, LinearMap.smul_apply, hph, inv_one, one_smul, hS]
  refine mp_induction (P := fun g ↦ ∀ w, (weilRep C hC g : Module.End ℂ (C → ℂ)) w = w)
    ?_ ?_ ?_ ?_ g w
  · intro w
    rw [map_one, Units.val_one, one_apply_eq_self]
  · intro w
    rw [weilRep_s, hSMp]
  · intro w
    rw [weilRep_r, mul_apply_eq_comp, hT, hSMp]
  · intro a b ha hb w
    rw [map_mul, Units.val_mul, mul_apply_eq_comp, hb, ha]

/-- **Condensing `u ⊗ v` along the diagonal is the pairing** `Σ_a u(a)v(a)`. -/
theorem isotropicRes_diag_tensor (hA : A.IsNondegenerate) (u : A → ℂ) (v : negMod A → ℂ)
    (q : (A.prod (negMod A)).orthogonalQuotient (diag A) (isIsotropic_diag A)) :
    isotropicRes (A.prod (negMod A)) (isIsotropic_diag A) (tensor u v) q =
      ∑ a : A, u a * v a := by
  have := subsingleton_orthogonalQuotient_diag hA
  rw [Subsingleton.elim q
      ((A.prod (negMod A)).orthogonalQuotientMk (diag A) (isIsotropic_diag A) 0),
    isotropicRes_orthogonalQuotientMk_eq_sum]
  refine (Fintype.sum_equiv (diagEquiv A).symm _ _ fun h ↦ ?_)
  rw [ZeroMemClass.coe_zero, zero_add]
  show u h.1.1 * v h.1.2 = u h.1.1 * v h.1.1
  rw [← h.2]

/-- **The diagonal pairing is invariant**: `⟨ρ_A(g)u, ρ_{A(−1)}(g)v⟩ = ⟨u, v⟩` for every
`g ∈ Mp₂(ℤ)`, because `A ⊕ A(−1)` condenses along its diagonal Lagrangian onto the trivial
module. -/
theorem diagPair_weilRep (hA : A.IsNondegenerate) (g : Mp2Z) (u : A → ℂ) (v : negMod A → ℂ) :
    ∑ a : A, (weilRep A hA g : Module.End ℂ (A → ℂ)) u a *
        (weilRep (negMod A) (isNondegenerate_negMod hA) g : Module.End ℂ (negMod A → ℂ)) v a =
      ∑ a : A, u a * v a := by
  have hP : (A.prod (negMod A)).IsNondegenerate :=
    (isNondegenerate_prod (A := A) (negMod A)).2 ⟨hA, isNondegenerate_negMod hA⟩
  have := subsingleton_orthogonalQuotient_diag hA
  have h := LinearMap.congr_fun
    (HurwitzGammaZero.isotropicRes_comp_weilRep hP (isIsotropic_diag A) g) (tensor u v)
  have h' := congrFun h ((A.prod (negMod A)).orthogonalQuotientMk (diag A) (isIsotropic_diag A) 0)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weilRep_tensor hA (isNondegenerate_negMod hA) hP,
    weilRep_apply_of_subsingleton
      (C := (A.prod (negMod A)).orthogonalQuotient (diag A) (isIsotropic_diag A)),
    isotropicRes_diag_tensor hA, isotropicRes_diag_tensor hA] at h'
  exact h'

/-- `S_{A(−1)} = S_A ∘ C`: the Fourier kernel of `A(−1)` is the conjugate one. -/
theorem weilS_negMod_apply (w : negMod A → ℂ) :
    weilS (negMod A) w = weilS A (chargeConj A w) := by
  funext x
  rw [weilS_def, weilS_def, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply,
    Pi.smul_apply, weilFourier_apply_eq_sum, weilFourier_apply_eq_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg A) _ _ fun y ↦ ?_
  rw [Equiv.neg_apply, chargeConj_apply, neg_neg, map_neg (A.toFiniteBilinearModule.pairing x) y,
    neg_neg]
  show expCircle (-(-A.toFiniteBilinearModule.pairing x y)) * w y = _
  rw [neg_neg]

/-- **Fourier inversion between `A` and `A(−1)`**: `S_A S_{A(−1)} = 1`. -/
theorem weilS_weilS_negMod (hA : A.IsNondegenerate) (w : negMod A → ℂ) :
    weilS A (weilS (negMod A) w) = w := by
  rw [weilS_negMod_apply, ← LinearMap.comp_apply (f := weilS A), weilS_comp_weilS hA,
    chargeConj_chargeConj]

end General

/-! ### Pairing modular forms -/

section Pair

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An invariant `F` moves by `ρ(g)F(τ) = m(g, τ) F(gτ)`. -/
theorem rep_apply_eq_of_mslash {k : ℕ} {ρ : Mp2Z →* (Module.End ℂ V)ˣ} {F : ℍ → V} {g : Mp2Z}
    (hF : mslash k ρ g F = F) (τ : ℍ) :
    (ρ g : Module.End ℂ V) (F τ) = mAut k g τ • F (toSL g • τ) := by
  have h := congrFun hF τ
  rw [mslash_apply] at h
  rw [← h, map_smul, units_apply_inv_apply]

/-- Invariance under `s` and `t` is invariance under `Mp₂(ℤ)`. -/
theorem mslash_eq_self_of_s_t {k : ℕ} {ρ : Mp2Z →* (Module.End ℂ V)ˣ} {F : ℍ → V}
    (hs : mslash k ρ s F = F) (ht : mslash k ρ t F = F) (g : Mp2Z) : mslash k ρ g F = F := by
  refine mslash_eq_self k ρ ((mslash_s _ _ _).symm.trans hs) ?_ g
  rw [← mslash_r, r_eq_s_mul_t, mslash_mul, hs, ht]

variable {A : FiniteQuadraticModule} [Fintype A]

/-- **Pairing forms for `ρ_A` and `ρ_{A(−1)}`**: if `f` is invariant in weight `a/2` for the Weil
representation of `A` and `h` in weight `b/2` for that of `A(−1)`, then `Σ_x f_x h_x` is a scalar
form of weight `(a + b)/2`. -/
theorem mslash_pair (hA : A.IsNondegenerate) {a b : ℕ} {f : ℍ → (A → ℂ)}
    {h : ℍ → (negMod A → ℂ)} (g : Mp2Z) (hf : mslash a (weilRep A hA) g f = f)
    (hh : mslash b (weilRep (negMod A) (isNondegenerate_negMod hA)) g h = h) :
    mslash (a + b) (1 : Mp2Z →* (Module.End ℂ ℂ)ˣ) g (fun τ ↦ ∑ x : A, f τ x * h τ x) =
      fun τ ↦ ∑ x : A, f τ x * h τ x := by
  funext τ
  rw [mslash_one_apply]
  rw [← diagPair_weilRep hA g (f τ) (h τ), rep_apply_eq_of_mslash hf,
    rep_apply_eq_of_mslash hh, mAut_pow (a + b), mAut_pow a, mAut_pow b, pow_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Pair

/-! ### `⟨2N⟩ ⊕ ⟨−2N⟩`: the Jacobi pairing -/

section RankOne

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

variable {N : ℕ} [NeZero N]

theorem dualModule_eq_negMod : dualModule N = negMod (posModule N) := rfl

theorem isNondegenerate_posModule : (posModule N).IsNondegenerate :=
  isNondegenerate_zmodStandard _ _

variable (N) in
/-- **The Weil representation of `⟨2N⟩`.** -/
noncomputable abbrev posRep : Mp2Z →* (Module.End ℂ (posModule N → ℂ))ˣ :=
  weilRep (posModule N) isNondegenerate_posModule

theorem phase_posModule : phase (posModule N) = cexp (2 * π * I / 8) := by
  rw [phase, gaussSign_posModule, ZMod.toRatAddCircle_one, expCircle_coe]
  push_cast
  ring_nf

/-- **The Weil `T` of `⟨2N⟩`** is `e(μ²/4N)` on the diagonal. -/
theorem weilT_posModule_apply (f : ZMod (2 * N) → ℂ) (μ : ZMod (2 * N)) :
    weilT (posModule N) f μ = phase4N N ((μ.val : ℤ) ^ 2) * f μ := by
  rw [weilT_apply, zmodStandard_quadratic, zmodStandardMap_val, expCircle_coe, phase4N]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 2
  push_cast
  field_simp
  ring

theorem posRep_t_apply (f : ZMod (2 * N) → ℂ) (μ : ZMod (2 * N)) :
    (posRep N t : Module.End ℂ (posModule N → ℂ)) f μ = phase4N N ((μ.val : ℤ) ^ 2) * f μ := by
  rw [weilRep_t, weilT_posModule_apply]

variable (N) in
/-- The theta vector `(θ_μ(τ, z))_μ` of index `N`. -/
noncomputable def thetaVec (z : ℂ) : ℍ → (posModule N → ℂ) := fun τ μ ↦ thetaIndex N μ.val τ z

/-- `θ_μ(τ + 1, z) = e(μ²/4N) θ_μ(τ, z)`. -/
theorem thetaIndex_add_one (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaIndex N μ (τ + 1) z = phase4N N (μ ^ 2) * thetaIndex N μ τ z := by
  have h1 := hasSum_thetaIndex N μ (τ := τ + 1) (by simpa using hτ) z
  refine h1.unique ?_
  convert (hasSum_thetaIndex N μ hτ z).mul_left (phase4N N (μ ^ 2)) using 1
  funext n
  have hph : phase4N N ((μ + 2 * N * n) ^ 2) = phase4N N (μ ^ 2) :=
    phase4N_congr N ⟨μ * n + N * n ^ 2, by ring⟩
  rw [← hph]
  unfold thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 1
  push_cast
  field_simp
  ring

/-- **The theta vector is `t`-covariant**: `θ(τ + 1, z) = ρ_{⟨2N⟩}(t) θ(τ, z)`. -/
theorem thetaVec_T (z : ℂ) (τ : ℍ) :
    thetaVec N z (ModularGroup.T • τ) =
      (posRep N t : Module.End ℂ (posModule N → ℂ)) (thetaVec N z τ) := by
  funext μ
  show thetaIndex N μ.val ((ModularGroup.T • τ : ℍ) : ℂ) z = _
  rw [coe_T_smul, posRep_t_apply, thetaIndex_add_one _ τ.im_pos]
  rfl

/-- **The theta vector is `s`-covariant**:
`θ(−1/τ, z/τ) = √τ e(Nz²/τ) ρ_{⟨2N⟩}(s) θ(τ, z)`. -/
theorem thetaVec_S (z : ℂ) (τ : ℍ) :
    thetaVec N (z / τ) (ModularGroup.S • τ) =
      (halfPow τ * cexp (2 * π * I * (N * z ^ 2 / τ))) •
        (posRep N s : Module.End ℂ (posModule N → ℂ)) (thetaVec N z τ) := by
  have hτ := τ.im_pos
  have hC0 : (-I * (2 * N * (τ : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 :=
    PlusCuspFormLevel.cpow_ne_zero_level (N := N) hτ
  -- the branch: `(2N)^{−1/2}(−2Niτ)^{1/2} e(1/8) = √τ`
  have hC : (√(2 * N : ℝ) : ℂ)⁻¹ * (-I * (2 * N * (τ : ℂ))) ^ (1 / 2 : ℂ) *
      cexp (2 * π * I / 8) = halfPow τ := by
    have hsf := sFactorLevel_eq_halfPow (N := N) 0 τ
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_one, sFactorLevel, zpow_one] at hsf
    have hh : halfPow τ ≠ 0 := halfPow_ne_zero hτ
    have hhh : halfPow τ * halfPow τ = τ := by rw [← sq, halfPow_sq]
    rw [div_eq_iff hC0] at hsf
    refine mul_left_cancel₀ hh ?_
    rw [hhh]
    conv_rhs => rw [hsf]
    ring
  -- the `S`-law of the corpus is `S_{⟨−2N⟩} θ(−1/τ, z/τ) = (2N)^{−1/2}(−2Niτ)^{1/2} e(Nz²/τ) θ`
  have h1 : weilS (dualModule N) (thetaVec N (z / τ) (ModularGroup.S • τ)) =
      ((√(2 * N : ℝ) : ℂ)⁻¹ * (-I * (2 * N * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        cexp (2 * π * I * (N * z ^ 2 / τ))) • thetaVec N z τ := by
    funext ν
    rw [weilS_dualModule_apply, zFourier, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ μ : ZMod (2 * N), phase4N N (2 * ν.val * μ.val) *
        thetaVec N (z / τ) (ModularGroup.S • τ) μ =
        (-I * (2 * N * (τ : ℂ))) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (N * z ^ 2 / τ)) *
          thetaVec N z τ ν := by
      refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (sum_thetaIndex_S N (ν.val : ℤ) hτ z)
      show _ * thetaIndex N μ.val ((ModularGroup.S • τ : ℍ) : ℂ) (z / τ) = _
      rw [coe_S_smul, neg_div, one_div, mul_right_comm (2 : ℤ)]
    rw [hsum]
    ring
  -- invert with `S_{⟨2N⟩}`
  have h2 : thetaVec N (z / τ) (ModularGroup.S • τ) =
      ((√(2 * N : ℝ) : ℂ)⁻¹ * (-I * (2 * N * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        cexp (2 * π * I * (N * z ^ 2 / τ))) • weilS (posModule N) (thetaVec N z τ) := by
    conv_lhs => rw [← weilS_weilS_negMod isNondegenerate_posModule
      (thetaVec N (z / τ) (ModularGroup.S • τ))]
    show weilS (posModule N) (weilS (dualModule N) _) = _
    rw [h1, map_smul]
  rw [h2]
  funext μ
  rw [Pi.smul_apply, Pi.smul_apply, weilRep_s, weilSMp, LinearMap.smul_apply, Pi.smul_apply,
    phase_posModule, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hC]
  have hE := Complex.exp_ne_zero (2 * π * I / 8)
  field_simp

/-- **`⟨2N⟩` paired with `⟨−2N⟩`**: `Σ_μ (ρ(g)θ)_μ (ρ*(g)F)_μ = Σ_μ θ_μ F_μ`. -/
theorem pair_posRep_dualRep (g : Mp2Z) (u v : ZMod (2 * N) → ℂ) :
    ∑ μ : ZMod (2 * N), (posRep N g : Module.End ℂ (posModule N → ℂ)) u μ *
        (dualRep N g : Module.End ℂ (dualModule N → ℂ)) v μ = ∑ μ, u μ * v μ :=
  diagPair_weilRep isNondegenerate_posModule g u v

/-- `φ = Σ_μ θ_μ F_μ`, read as the diagonal pairing. -/
theorem jacobiFun_eq_pair (F : CompData N) (τ : ℍ) (z : ℂ) :
    F.jacobiFun τ z = ∑ μ, thetaVec N z τ μ * vec N F.comp τ μ :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **The Jacobi `S`-law from the condensation**: if the components are invariant under `s` in
weight `k + ½` for the dual Weil representation, then
`φ(−1/τ, z/τ) = τ^{k+1} e(Nz²/τ) φ(τ, z)`, since `θ` moves by `√τ e(Nz²/τ) ρ(s)`, the components by
`(√τ)^{2k+1} ρ*(s)`, and the diagonal pairing of `ρ(s)` with `ρ*(s)` is invariant. -/
theorem jacobiFun_S_of_mslash (F : CompData N) {k : ℕ}
    (hF : mslash (2 * k + 1) (dualRep N) s (vec N F.comp) = vec N F.comp) (τ : ℍ) (z : ℂ) :
    F.jacobiFun (-1 / τ) (z / τ) =
      (τ : ℂ) ^ ((k : ℤ) + 1) * cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) *
        F.jacobiFun τ z := by
  have hτ := τ.im_pos
  have hh : halfPow τ ≠ 0 := halfPow_ne_zero hτ
  have hv := rep_apply_eq_of_mslash hF τ
  rw [mAut_s, toSL_s] at hv
  have hv' : vec N F.comp (ModularGroup.S • τ) =
      halfPow τ ^ (2 * k + 1) •
        (dualRep N s : Module.End ℂ (dualModule N → ℂ)) (vec N F.comp τ) := by
    rw [hv, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hh), one_smul]
  have hpow : (τ : ℂ) ^ ((k : ℤ) + 1) = halfPow τ * halfPow τ ^ (2 * k + 1) := by
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_succ',
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, halfPow_sq]
  have hE : cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) =
      cexp (2 * π * I * (N * z ^ 2 / τ)) := by
    congr 1
    push_cast
    ring
  have hS : (-1 / (τ : ℂ)) = ((ModularGroup.S • τ : ℍ) : ℂ) := by
    rw [coe_S_smul]
    ring
  rw [hS, jacobiFun_eq_pair, jacobiFun_eq_pair, thetaVec_S, hv', hpow, hE,
    ← pair_posRep_dualRep s (thetaVec N z τ) (vec N F.comp τ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Jacobi form of an invariant vector, built through the condensation**: the `S`-law comes
from `jacobiFun_S_of_mslash`, not from the Fourier computation of the corpus. -/
noncomputable def jacobiFormOfMslash (F : CompData N) (k : ℕ)
    (hF : ∀ g, mslash (2 * k + 1) (dualRep N) g (vec N F.comp) = vec N F.comp) :
    JacobiForm ((k : ℤ) + 1) N where
  toFun := F.jacobiFun
  holo := F.differentiableAt_jacobiFun
  modular := modular_of_S_T (fun τ hτ z ↦ jacobiFun_S_of_mslash F (hF s) ⟨τ, hτ⟩ z)
    (fun τ hτ z ↦ F.jacobiFun_T hτ z)
  elliptic := F.jacobiFun_elliptic
  expansion := ⟨fun n r ↦ F.jc n r, fun n r h ↦ by
    by_contra hlt
    push Not at hlt
    exact h (F.jc_eq_zero (by linarith)), fun _ hτ z ↦ F.hasSum_jacobiFun hτ z⟩

/-- The two routes give the same Jacobi form. -/
theorem jacobiFormOfMslash_eq (F : CompData N) (k : ℕ)
    (hF : ∀ g, mslash (2 * k + 1) (dualRep N) g (vec N F.comp) = vec N F.comp) :
    jacobiFormOfMslash F k hF = F.toJacobiForm ((compData_sLaw_iff_mslash F k).2 hF) := rfl

/-- **The theta-null vector is a form of weight `½` for the Weil representation of `⟨2N⟩`.** -/
theorem mslash_thetaVec_zero (g : Mp2Z) :
    mslash 1 (posRep N) g (thetaVec N 0) = thetaVec N 0 := by
  refine mslash_eq_self_of_s_t ?_ ?_ g
  · funext τ
    have hh : halfPow τ ≠ 0 := halfPow_ne_zero τ.im_pos
    have hθ := thetaVec_S (N := N) 0 τ
    rw [zero_div, show 2 * π * I * (N * (0 : ℂ) ^ 2 / τ) = 0 by ring, Complex.exp_zero,
      mul_one] at hθ
    rw [mslash_apply, mAut_s, toSL_s, hθ, map_smul, smul_smul, pow_one, inv_mul_cancel₀ hh,
      one_smul]
    generalize posRep N s = u
    exact units_inv_apply_apply u _
  · funext τ
    rw [mslash_t_apply, thetaVec_T]
    generalize posRep N t = u
    exact units_inv_apply_apply u _

/-- **`φ(τ, 0)` is a modular form of weight `k + 1`**: the pairing of the theta-null vector with
the components, invariant under every `g ∈ Mp₂(ℤ)` by the condensation. -/
theorem mslash_jacobiFun_zero (F : CompData N) {k : ℕ}
    (hF : ∀ g, mslash (2 * k + 1) (dualRep N) g (vec N F.comp) = vec N F.comp) (g : Mp2Z) :
    mslash (2 * k + 2) (1 : Mp2Z →* (Module.End ℂ ℂ)ˣ) g (fun τ : ℍ ↦ F.jacobiFun τ 0) =
      fun τ : ℍ ↦ F.jacobiFun τ 0 := by
  have h := mslash_pair isNondegenerate_posModule (a := 1) (b := 2 * k + 1)
    (f := thetaVec N 0) (h := vec N F.comp) g (mslash_thetaVec_zero g) (hF g)
  have hφ : (fun τ : ℍ ↦ ∑ x, thetaVec N 0 τ x * vec N F.comp τ x) =
      fun τ : ℍ ↦ F.jacobiFun τ 0 := funext fun τ ↦ (jacobiFun_eq_pair F τ 0).symm
  rw [hφ, show 1 + (2 * k + 1) = 2 * k + 2 by ring] at h
  exact h

end RankOne

end TauTrack.Braiding.RankOneCondense
