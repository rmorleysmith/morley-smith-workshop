module

public import TauTrack.BSDLadder.GenusOneHonda
public import TauTrack.BSDLadder.GenusOnePositive

/-!
# Analytic rank 0 for a curve `X₀(N)` of genus one parametrized by two theta series

Let `N` be a prime, `D : HalfDiffData N` with newform `f = (θ_a − θ_b)/2`, `W` a curve with
`H : GenusOneCurve D P W` (`GenusOneHonda.lean`: modularity `aₙ(W) = aₙ(f)`) and
`Hp : HalfDiffPositive D` (`GenusOnePositive.lean`: `L(f, 1) > 0`).

* `H.continuation_one_pos`: **every continuation of `L(W, s)` to an open set containing `1` takes
  a positive real value at `1`**, namely `L(f, 1) = 2π∫₀^∞ f(it) dt`.
* `H.analyticOrderAt_continuation`: its order of vanishing at `s = 1` is `0`.
* `D.L_newform_eq`: the `L`-function of the TauCeti newform (a form on `Γ₁(N)`) is that of the
  cusp form on `Γ₀(N)`.
* `D.analyticRank_newform`: **the analytic rank of the newform is `0`.**

No named inputs.
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti HeckeRing.GL2 WeierstrassCurve

noncomputable section

namespace TauTrack.BSDLadder

open TauTrack.BSDLadder.GenusOne

namespace GenusOneCurve

variable {N : ℕ} [NeZero N] [Fact N.Prime] {D : HalfDiffData N} {P : Params}
  {W : WeierstrassCurve ℤ} (H : GenusOneCurve D P W) (Hp : HalfDiffPositive D)
include H Hp

/-- **`L(W, 1) > 0`**: every continuation of `L(W, s)` to an open set containing `1` takes there
the positive real value `L(f, 1)`. -/
theorem continuation_one_pos {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ F 1 = r :=
  ⟨_, HalfDiffData.L_one_re_pos Hp, by rw [H.eq_L_one hF h₁]; exact HalfDiffData.L_one_eq_re Hp⟩

/-- **The order of vanishing of `L(W, s)` at `s = 1` is `0`**, for every continuation to an open
set containing `1`. -/
theorem analyticOrderAt_continuation {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = 0 := by
  rw [(hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, H.eq_L_one hF h₁]
  exact HalfDiffData.L_one_ne_zero Hp

end GenusOneCurve

namespace HalfDiffData

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-- The `L`-function of the newform, a form on `Γ₁(N)`, is the `L`-function of the cusp form
`f` on `Γ₀(N)`: two entire functions with the same Dirichlet series. -/
theorem L_newform_eq :
    ModularForm.L two_pos D.newform.toCuspForm = ModularForm.L two_pos D.cusp := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff D.cusp
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  obtain ⟨F, hF⟩ := h.exists_isContinuationOn_univ
  have e1 : Set.EqOn F (ModularForm.L two_pos D.cusp) Set.univ := by
    refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
      (CuspForm.differentiable_L two_pos D.cusp) (c := 2) fun {s} hs ↦ ?_
    have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos D.cusp (s := s)
      (by norm_num; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
    simpa using hL.symm
  have e2 : Set.EqOn F (ModularForm.L two_pos D.newform.toCuspForm) Set.univ := by
    refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
      (CuspForm.differentiable_L two_pos D.newform.toCuspForm) (c := 2) fun {s} hs ↦ ?_
    have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos D.newform.toCuspForm (s := s)
      (by norm_num; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
    rw [D.coe_newform] at hL
    simpa using hL.symm
  funext s
  rw [← e1 (Set.mem_univ s), ← e2 (Set.mem_univ s)]

/-- **The analytic rank of the newform is `0`.** -/
theorem analyticRank_newform (Hp : HalfDiffPositive D) : D.newform.analyticRank two_pos = 0 := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, D.L_newform_eq,
    analyticOrderNatAt,
    ((CuspForm.differentiable_L two_pos D.cusp).analyticAt 1).analyticOrderAt_eq_zero.2
      (L_one_ne_zero Hp)]
  rfl

end HalfDiffData

end TauTrack.BSDLadder
