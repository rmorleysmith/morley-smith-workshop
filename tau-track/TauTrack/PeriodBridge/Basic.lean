/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.PeriodBridge.EichlerFricke

/-!
# Period bridges: a modular parametrisation through the Eichler integral, at any level

A `ModularBridge N W` (`HeegnerBridge/Bridge.lean`) carries the coordinates `x(τ), y(τ)` of a
parametrisation `X₀(N) → W` as holomorphic functions on `ℍ`, with the Weierstrass equation at every
`τ`. That is right when every preimage of `O` is a cusp: at genus one, and at 37a1. In general `x`
has poles at points of `ℍ`.

A `PeriodBridge N W` carries instead what the central-value argument uses, and nothing that needs
holomorphic coordinates:

* `f`, a cusp form of weight 2 on `Γ₀(N)` with the `L`-series of `W` (`coeff_eq`);
* `param : ℍ → W(ℂ)`, the parametrisation, equal to `exp_W ∘ 𝓔_f` (`param_eq`), where `exp_W` is the
  complex uniformisation `ℂ → ℂ/Λ_W ≅ W(ℂ)` (`expCurve`) and `𝓔_f(τ) = 2πi ∫_{i∞}^τ f(z) dz`: the
  Néron differential pulls back to `2πi f(z) dz` (Manin constant 1);
* `param_smul`: `param` factors through `X₀(N)`.

A `FrickeRelation ε` adds `param(w_N τ) = ε·param(τ) + T₀` with `T₀ ∈ W(ℚ)` of finite order, the image
of the cusp `0`, as for a `ModularBridge`.

## Main results

* `period_mem_periodLattice`, `omegaLattice_le`: **`2πi·Λ_f ⊆ Λ_W`**: `param_smul` says exactly that
  every period `∫_{i∞}^{γ i∞} f(z) dz`, `γ ∈ Γ₀(N)`, is carried by `2πi` into the period lattice of `W`
  (`Manin.LevelN.periodLattice`); `ofLattice` is the converse construction.
* `ofModularBridge`, `FrickeRelation.ofModularBridge`: a `ModularBridge` whose point is `exp_W ∘ 𝓔_f`
  gives a period bridge, and its Fricke relation carries over unchanged.
* `FrickeRelation.frickeEigen`: **the Fricke relation forces `f ∣₂ W_N = ε f`**: `𝓔_f(w_N τ) − ε 𝓔_f(τ)`
  takes values in one coset of the discrete group `Λ_W`, so it is constant on the connected `ℍ`.
* `FrickeRelation.expCurve_L_one`: **for `ε = −1`, `exp_W(L(f, 1)) = T₀`**, from the fixed point
  `i/√N` of `w_N` and `L(f, 1) = 2 𝓔_f(i/√N)`.
* `FrickeRelation.ofFrickeEigen`: conversely, `f ∣₂ W_N = −f` and `exp_W(L(f, 1)) = T₀` give the
  Fricke relation with sign `−1`.

Classical sources: B. Mazur and H. P. F. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent.
Math. 25 (1974); Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad.
Nauk SSSR 36 (1972) (recalled).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open TauCeti TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.EichlerFricke
open scoped MatrixGroups Manifold ModularForm

noncomputable section

namespace TauTrack

/-- **A period bridge at level `N`** for an elliptic curve `W/ℚ`: a weight-two cusp form `f` on
`Γ₀(N)` with the `L`-series of `W`, and a parametrisation `ℍ → W(ℂ)` that factors through `X₀(N)` and
is the composite of the Eichler integral `𝓔_f(τ) = 2πi ∫_{i∞}^τ f(z) dz` with the complex
uniformisation `exp_W : ℂ → W(ℂ)`. No coordinate is asked to be holomorphic on `ℍ`. -/
structure PeriodBridge (N : ℕ) [NeZero N] (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  /-- The cusp form of weight 2 on `Γ₀(N)`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- `f` has the `L`-series of `W`: `aₙ(W) = aₙ(f)`. -/
  coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n
  /-- The parametrisation `ℍ → W(ℂ)`. -/
  param : ℍ → (W.baseChange ℂ).toAffine.Point
  /-- `param = exp_W ∘ 𝓔_f`. -/
  param_eq : ∀ τ : ℍ, param τ = expCurve W (eichler f τ)
  /-- `param` factors through `X₀(N)`. -/
  param_smul : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, param (γ • τ) = param τ

namespace PeriodBridge

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-! ### The period lattice of `f` and the period lattice of `W` -/

/-- The lattice `2πi·Λ_f` of the differential `2πi f(z) dz` on `X₀(N)`. -/
def omegaLattice (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) : AddSubgroup ℂ :=
  (Manin.LevelN.periodLattice f).map (AddMonoidHom.mulLeft (2 * π * I : ℂ))

theorem mem_omegaLattice_iff {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} {z : ℂ} :
    z ∈ omegaLattice f ↔ ∃ γ ∈ Gamma0 N, 2 * π * I * Manin.LevelN.period f γ = z := by
  rw [omegaLattice, AddSubgroup.mem_map]
  constructor
  · rintro ⟨w, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩

variable (B : PeriodBridge N W)

/-- The coefficients of `f` are real (they are the integers `aₙ(W)`). -/
theorem coeff_im_eq_zero (n : ℕ) : ((qExpansion 1 B.f).coeff n).im = 0 := by
  rw [← B.coeff_eq]
  simp

/-- **`2πi·∫_{i∞}^{γ i∞} f(z) dz ∈ Λ_W`** for every `γ ∈ Γ₀(N)`. -/
theorem period_mem_periodLattice {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    2 * π * I * Manin.LevelN.period B.f γ ∈ (W.baseChange ℂ).periodLattice := by
  rw [← GenusOneBSD.expCurve_eq_zero_iff]
  have h := B.param_smul γ hγ UpperHalfPlane.I
  rw [B.param_eq, B.param_eq, eichler_smul B.f hγ, map_add] at h
  exact (add_eq_left).mp h

/-- **`2πi·Λ_f ⊆ Λ_W`.** -/
theorem omegaLattice_le : omegaLattice B.f ≤ (W.baseChange ℂ).periodLattice.toAddSubgroup := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := mem_omegaLattice_iff.mp hz
  exact B.period_mem_periodLattice hγ

/-- **A period bridge from the lattice inclusion `2πi·Λ_f ⊆ Λ_W`**, with `param = exp_W ∘ 𝓔_f`. -/
def ofLattice (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n)
    (hΛ : ∀ γ ∈ Gamma0 N, 2 * π * I * Manin.LevelN.period f γ ∈ (W.baseChange ℂ).periodLattice) :
    PeriodBridge N W where
  f := f
  coeff_eq := coeff_eq
  param := fun τ ↦ expCurve W (eichler f τ)
  param_eq := fun _ ↦ rfl
  param_smul := fun γ hγ τ ↦ by
    show expCurve W (eichler f (γ • τ)) = expCurve W (eichler f τ)
    rw [eichler_smul f hγ, map_add, (GenusOneBSD.expCurve_eq_zero_iff W _).mpr (hΛ γ hγ), add_zero]

/-! ### From a `ModularBridge` -/

/-- **A `ModularBridge` whose point is `exp_W ∘ 𝓔_f` is a period bridge**, with `param` its point. -/
def ofModularBridge (B : ModularBridge N W) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n)
    (hexp : ∀ τ : ℍ, B.pointC τ = expCurve W (eichler f τ)) : PeriodBridge N W where
  f := f
  coeff_eq := coeff_eq
  param := B.pointC
  param_eq := hexp
  param_smul := fun γ hγ τ ↦ by
    rw [ModularBridge.pointC, ModularBridge.pointC]
    congr 1
    · exact B.hx.inv γ hγ τ
    · exact B.hy.inv γ hγ τ

@[simp]
theorem ofModularBridge_param (B : ModularBridge N W) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n)
    (hexp : ∀ τ : ℍ, B.pointC τ = expCurve W (eichler f τ)) :
    (ofModularBridge B f coeff_eq hexp).param = B.pointC := rfl

/-! ### The Fricke relation -/

/-- **The Fricke relation of a period bridge**: `param(w_N τ) = ε • param(τ) + T₀` on `W(ℂ)`, with
`T₀` the image of a rational torsion point (for the parametrisation of an optimal curve, the image of
the cusp `0`). -/
structure FrickeRelation (ε : ℤ) where
  /-- The rational point `T₀`, image of the cusp `0`. -/
  T₀ : W.toAffine.Point
  isOfFinAddOrder_T₀ : IsOfFinAddOrder T₀
  /-- `param(w_N τ) = ε • param(τ) + T₀`. -/
  param_fricke : ∀ τ : ℍ, B.param (fricke N τ) = ε • B.param τ + ratPointC W T₀

/-- **The Fricke relation of a `ModularBridge` is the Fricke relation of its period bridge.** -/
def FrickeRelation.ofModularBridge {B : ModularBridge N W}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    {coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n}
    {hexp : ∀ τ : ℍ, B.pointC τ = expCurve W (eichler f τ)} {ε : ℤ}
    (F : B.FrickeRelation ε) : (ofModularBridge B f coeff_eq hexp).FrickeRelation ε where
  T₀ := F.T₀
  isOfFinAddOrder_T₀ := F.isOfFinAddOrder_T₀
  param_fricke := F.pointC_fricke

@[simp]
theorem FrickeRelation.ofModularBridge_T₀ {B : ModularBridge N W}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    {coeff_eq : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 f).coeff n}
    {hexp : ∀ τ : ℍ, B.pointC τ = expCurve W (eichler f τ)} {ε : ℤ}
    (F : B.FrickeRelation ε) : (FrickeRelation.ofModularBridge (coeff_eq := coeff_eq)
      (hexp := hexp) F).T₀ = F.T₀ := rfl

variable {B}

/-- `exp_W(𝓔_f(w_N τ) − ε 𝓔_f(τ)) = T₀` for every `τ`. -/
theorem FrickeRelation.expCurve_eichler_fricke_sub {ε : ℤ} (F : B.FrickeRelation ε) (τ : ℍ) :
    expCurve W (eichler B.f (fricke N τ) - ε * eichler B.f τ) = ratPointC W F.T₀ := by
  have h := F.param_fricke τ
  rw [B.param_eq, B.param_eq] at h
  rw [map_sub, ← zsmul_eq_mul, map_zsmul, h]
  abel

/-- **The Fricke relation makes `𝓔_f(w_N τ) − ε 𝓔_f(τ)` constant**: its values lie in one coset of
the discrete group `Λ_W`, and `ℍ` is connected. -/
theorem FrickeRelation.exists_eichler_fricke_sub_eq {ε : ℤ} (F : B.FrickeRelation ε) :
    ∃ κ : ℂ, ∀ τ : ℍ, eichler B.f (fricke N τ) - ε * eichler B.f τ = κ := by
  set Λ := (periodPair W).lattice
  have hlat : Λ = (W.baseChange ℂ).periodLattice :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose_spec.1
  set g : ℍ → ℂ := fun τ ↦ eichler B.f (fricke N τ) - ε * eichler B.f τ
  set τ₁ : ℍ := UpperHalfPlane.I
  have hmem : ∀ τ : ℍ, g τ - g τ₁ ∈ Λ := by
    intro τ
    rw [hlat, ← GenusOneBSD.expCurve_eq_zero_iff, map_sub, F.expCurve_eichler_fricke_sub τ,
      F.expCurve_eichler_fricke_sub τ₁, sub_self]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let φ : ℂ → ℂ := fun z ↦
    (eichler B.f ∘ ofComplex) (-1 / ((N : ℂ) * z)) - (ε : ℂ) * (eichler B.f ∘ ofComplex) z - g τ₁
  have hφ_of : ∀ z ∈ U, φ z = g (ofComplex z) - g τ₁ := by
    intro z hz
    have h2 := coe_fricke_ofComplex (N := N) hz
    simp only [φ, g, Function.comp_apply, ← h2, ofComplex_apply]
  have hφc : ContinuousOn φ U := fun z hz ↦
    (((hasDerivAt_eichler_fricke B.f hz).sub ((hasDerivAt_eichler B.f hz).const_mul (ε : ℂ))).sub
      (hasDerivAt_const z (g τ₁))).continuousAt.continuousWithinAt
  have hmaps : MapsTo φ U (Λ : Set ℂ) := fun z hz ↦ by
    rw [hφ_of z hz]
    exact hmem _
  have hdisc : IsDiscrete (Λ : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology Λ))
  refine ⟨g τ₁, fun τ ↦ ?_⟩
  have h := hUc.constant_of_mapsTo hdisc hφc hmaps (x := (τ : ℂ)) (y := (τ₁ : ℂ)) τ.im_pos
    τ₁.im_pos
  rw [hφ_of _ τ.im_pos, hφ_of _ τ₁.im_pos, ofComplex_apply, ofComplex_apply, sub_self] at h
  exact sub_eq_zero.mp h

/-- **The Fricke relation forces the Fricke eigenvalue of `f`**: `f ∣₂ W_N = ε f`. -/
theorem FrickeRelation.frickeEigen {ε : ℤ} (F : B.FrickeRelation ε) : FrickeEigen B.f ε := by
  obtain ⟨κ, hκ⟩ := F.exists_eichler_fricke_sub_eq
  exact frickeEigen_of_eichler_fricke_sub_eq B.f hκ

/-- With sign `−1`: `f ∣₂ W_N = −f`. -/
theorem FrickeRelation.frickeEigen_neg_one (F : B.FrickeRelation (-1)) : FrickeEigen B.f (-1) := by
  have h := F.frickeEigen
  simpa using h

/-- **The image of the cusp `0`**: with sign `−1`, `exp_W(L(f, 1)) = T₀`. -/
theorem FrickeRelation.expCurve_L_one (F : B.FrickeRelation (-1)) :
    expCurve W (ModularForm.L two_pos B.f 1) = ratPointC W F.T₀ := by
  have hf := F.frickeEigen_neg_one
  have h := F.expCurve_eichler_fricke_sub (GenusOneBSD.frickeFixedPoint N)
  rw [GenusOneBSD.fricke_frickeFixedPoint] at h
  rw [L_one_eq_two_mul_eichler B.f hf, ← h]
  congr 1
  push_cast
  ring

/-- `L(f, 1)` is real. -/
theorem FrickeRelation.L_one_eq_re (F : B.FrickeRelation (-1)) :
    ModularForm.L two_pos B.f 1 = (((ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) :=
  EichlerFricke.L_one_eq_re B.f F.frickeEigen_neg_one B.coeff_im_eq_zero

variable (B) in
/-- **The Fricke relation with sign `−1` from the Fricke eigenvalue and the image of the cusp `0`**:
if `f ∣₂ W_N = −f` and `exp_W(L(f, 1)) = T₀` with `T₀ ∈ W(ℚ)` of finite order, then
`param(w_N τ) = −param(τ) + T₀`. -/
def FrickeRelation.ofFrickeEigen (hf : FrickeEigen B.f (-1)) (T₀ : W.toAffine.Point)
    (hT₀ : IsOfFinAddOrder T₀) (hL : expCurve W (ModularForm.L two_pos B.f 1) = ratPointC W T₀) :
    B.FrickeRelation (-1) where
  T₀ := T₀
  isOfFinAddOrder_T₀ := hT₀
  param_fricke := fun τ ↦ by
    rw [B.param_eq, B.param_eq, ← hL, ← eichler_fricke_add_eq_L_one B.f hf τ, map_add,
      neg_one_zsmul]
    abel

end PeriodBridge

end TauTrack
