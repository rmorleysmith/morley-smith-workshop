module

public import TauTrack.RankTwoTwist.Rule

/-!
# The rank-zero rule: weak BSD for `f ⊗ χ_D` from `L(f ⊗ χ_D, 1) ≠ 0` and the rank

Let `f ∈ S₂(Γ₀(N))`, `D` a fundamental discriminant, and `E/ℚ` a curve with
`aₙ(E) = χ_D(n) aₙ(f)`. Then `L(E, s) = L(f ⊗ χ_D, s)` on `Re s > 2`, so every continuation of
`L(E, s)` is the entire function `L(f ⊗ χ_D, s)` on its domain; if `L(f ⊗ χ_D, 1) ≠ 0` (here: read
off the corner of the modular triangle by Gross's formula, `Corners/Twists/Rule.lean`) it vanishes
to order 0 at `s = 1`, and weak BSD for `E` is `rank E(ℚ) = 0`.

* `RankZeroTwistCertificate`: the per-curve data: `N`, `f`, `D`, `L(f ⊗ χ_D, 1) ≠ 0`, the curve
  with its coefficient identity, and `rank E(ℚ) = 0`.
* `RankZeroTwistCertificate.analyticOrderAt_continuation`: **every continuation of `L(E, s)` to an
  open set containing `1` has order 0 there**.
* `weakBSD_of_rankZeroTwistCertificate`: **weak BSD for `E`**.
* `weakBSD_iff_finrank_eq_zero_of_twist`: without the rank, **weak BSD for `E` is equivalent to
  `rank E(ℚ) = 0`**.

This is the rank-two rule `RankTwoTwist.Rule.weakBSD_of_grossTwistCertificate` with the second
derivative replaced by the value: the continuation argument is the same.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex TauCeti ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)

namespace TauTrack.Corners.Twists

/-- **The per-curve data of the rank-zero rule.** A cusp form `f` of level `N`, a fundamental
discriminant `D` with `L(f ⊗ χ_D, 1) ≠ 0`, and a curve `E` with `aₙ(E) = χ_D(n) aₙ(f)`. -/
structure AnalyticRankZeroTwist where
  /-- The level. -/
  N : ℕ
  [neZero_N : NeZero N]
  /-- The weight-two cusp form of level `N`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- The fundamental discriminant. -/
  D : ℤ
  [neZero_D : NeZero D.natAbs]
  hD : Int.IsFundamentalDiscr D
  /-- `L(f ⊗ χ_D, 1) ≠ 0`. -/
  hL : ModularForm.L two_pos (twistChiD N hD f) 1 ≠ 0
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n

namespace AnalyticRankZeroTwist

attribute [instance] neZero_N neZero_D

variable (C : AnalyticRankZeroTwist)

instance neZero_level : NeZero (C.N * C.D.natAbs ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩

/-- The twisted form `F = f ⊗ χ_D ∈ S₂(Γ₁(N D²))`. -/
noncomputable abbrev F : CuspForm ((Gamma1 (C.N * C.D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  twistChiD C.N C.hD C.f

/-- `aₙ(E)` is the `n`-th coefficient of `F`. -/
theorem coeff_F (n : ℕ) : (C.E.LFunction n : ℂ) = (qExpansion 1 C.F).coeff n := by
  rw [qExpansion_twistChiD_coeff, C.hcoeff]

/-- **`L(E, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ :
    ∃ G, LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff C.F
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 C.F).coeff m) = ((↑) ∘ C.E.LFunction : ℕ → ℂ) := by
    funext m
    exact (C.coeff_F m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(E, s)` agrees with `L(F, s)` on its domain.** -/
theorem continuation_eq_L {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) :
    Set.EqOn G (ModularForm.L two_pos C.F) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hG
    (CuspForm.differentiable_L two_pos C.F) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos C.F (s := s) (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos C.F s = LSeries (fun m ↦ (qExpansion 1 C.F).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (C.coeff_F m).symm

/-- **Every continuation of `L(E, s)` to an open set containing `1` has order 0 there**:
`L(F, 1) ≠ 0`. -/
theorem analyticOrderAt_continuation {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt G 1 = 0 := by
  have hev : G =ᶠ[nhds 1] ModularForm.L two_pos C.F :=
    Filter.eventuallyEq_of_mem (hG.isOpen.mem_nhds h₁) (C.continuation_eq_L hG)
  rw [analyticOrderAt_congr hev]
  exact ((CuspForm.differentiable_L two_pos C.F).analyticAt 1).analyticOrderAt_eq_zero.mpr C.hL

/-- The entire continuation has meromorphic order 0 at `s = 1`. -/
theorem meromorphicOrderAt_continuation {G : ℂ → ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G Set.univ) :
    meromorphicOrderAt G 1 = 0 := by
  have h := TauTrack.BSDBridge.meromorphicOrderAt_eq_natCast_of_analyticAt (n := 0)
    (hG.analyticOnNhd 1 (Set.mem_univ 1))
    (by rw [Nat.cast_zero]; exact C.analyticOrderAt_continuation hG (Set.mem_univ 1))
  rw [h]
  rfl

/-- `L(E, s)` has a meromorphic continuation of order 0 at `s = 1`. -/
theorem exists_hasMeromorphicContinuation :
    ∃ L, TauTrack.BSDBridge.FormalConjectures.HasMeromorphicContinuation C.E L ∧
      meromorphicOrderAt L 1 = 0 := by
  obtain ⟨G, hG⟩ := C.exists_isContinuationOn_univ
  refine ⟨G, TauTrack.BSDBridge.hasMeromorphicContinuation_of_isContinuationOn_univ hG, ?_⟩
  exact C.meromorphicOrderAt_continuation hG

end AnalyticRankZeroTwist

/-- **The rank-zero rule**: if `L(f ⊗ χ_D, 1) ≠ 0` and `rank E(ℚ) = 0`, weak BSD holds for `E`:
every continuation of `L(E, s)` to an open set containing `1` vanishes there to order
`rank E(ℚ) = 0`. -/
theorem weakBSD_of_analyticRankZeroTwist (C : AnalyticRankZeroTwist)
    (hrank : Module.finrank ℤ C.E.toAffine.Point = 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine :=
  TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank C.E C.exists_isContinuationOn_univ
    fun _ _ hG h₁ ↦ by rw [C.analyticOrderAt_continuation hG h₁, hrank]; rfl

/-- **Weak BSD for `E` is `rank E(ℚ) = 0`**, when `L(f ⊗ χ_D, 1) ≠ 0`. -/
theorem weakBSD_iff_finrank_eq_zero_of_twist (C : AnalyticRankZeroTwist) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine ↔
      Module.finrank ℤ C.E.toAffine.Point = 0 := by
  constructor
  · rintro ⟨L, hL, hord⟩
    obtain ⟨G, hG⟩ := C.exists_isContinuationOn_univ
    have hG' := TauTrack.BSDBridge.hasMeromorphicContinuation_of_isContinuationOn_univ hG
    have h0 : meromorphicOrderAt G 1 = 0 := C.meromorphicOrderAt_continuation hG
    have heq := (meromorphicOrderAt_congr (hG'.unique hL 1)).trans hord
    rw [h0] at heq
    have h := WithTop.coe_inj.mp heq
    exact_mod_cast h.symm
  · exact weakBSD_of_analyticRankZeroTwist C

end TauTrack.Corners.Twists
