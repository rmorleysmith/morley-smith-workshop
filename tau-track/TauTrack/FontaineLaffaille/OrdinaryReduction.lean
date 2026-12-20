module

public import TauTrack.FontaineLaffaille.HasseBridge
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity

/-!
# Good ordinary reduction: `#Ê[p] = p` and the étale quotient

For `E/ℤ` with good ordinary reduction at `p ≠ 2`, over `K̄ = PadicAlgCl p` with valuation ring
`O`, residue field `k = 𝔽̄_p`:

  `0 → Ê[p] → E[p](K̄) → Ẽ[p](k) → 0`,

with `Ê[p] = ordConn` (the `p`-torsion points reducing to `O`, from `OrdinaryFormal`).

* Teichmüller points: every residue of `K̄` is `0` or a root of unity of order prime to `p`
  (`exists_pow_eq_one_residue`), so every `x ∈ O` is within `< 1` of `0` or such a root
  (`exists_root_near`). Hence **inertia acts trivially on `k`** (`norm_inertia_sub_lt_one`) and an
  **arithmetic Frobenius lift induces `x ↦ x^p` on `k`** (`norm_frob_sub_pow_lt_one`).
* Reduction: `redFp : E(K̄) →+ (E⁄𝔽_p)(k)`, TauCeti's `reductionHom` on the integral model, with
  kernel `{O} ∪ {‖x‖ > 1}` (`redFp_eq_zero_iff`). It commutes with inertia (`redFp_map_inertia`)
  and turns a Frobenius lift into the `p`-power Frobenius of `k` (`redFp_map_frob`), which acts
  on `Ẽ[p]` by `a_p` (`frobRed_eq_trace_smul`, from `Fr² − a_p Fr + p = 0`).
* **`nat_card_ordConn`**: `#Ê[p] = p`. The count: `#E[p] = p² = #ker · #image` with
  `ker = Ê[p]` (`ker_redTors`), `#Ê[p] ≤ p` (`exists_ord_comparison`) and `#Ẽ[p] ≤ p`
  (TauCeti's `natCard_torsionBy_le`), so both are `p`.
* **`exists_ord_comparison_bijective`**: `Ê[p] ≅ T*(M_1(−ā⁻¹))`, Galois-equivariantly.
* **`nat_card_etale`**, **`range_redTors`**: `E[p]/Ê[p]` has order `p`, and reduction maps
  `E[p]` onto `Ẽ[p](k)`.
* **`inertia_sub_mem_ordConn`**, **`arithFrob_sub_mem_ordConn`**: on `E[p]/Ê[p]` inertia acts
  trivially and a Frobenius lift acts by the unit root `a_p`.
* **`det_arithFrob`**: `ζ̄(σ) ā⁻¹ · a_p = ω(σ)` (`ā = ā_p`, `HasseBridge`), so the characters on
  `Ê[p]` (`ordConn_arithFrob`) and on `E[p]/Ê[p]` multiply to `ω`.

Classical: Silverman, *AEC* VII.2.1–VII.3.1 (reduction on torsion, the kernel of reduction is
the formal group); Serre (1972), §1.11 (`E[p] = (ω ⊗ unr(ā_p⁻¹), unr(ā_p))` for ordinary
reduction) `[memory]`.
-/

@[expose] public section

open WeierstrassCurve PowerSeries CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open IsLocalRing
open scoped Valued NNReal

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Teichmüller points and the Galois action on residues -/

section teichmuller

/-- **Every nonzero residue of `K̄` is a root of unity of order prime to `p`**: it lies in a
finite subfield of `𝔽̄_p`. -/
theorem exists_pow_eq_one_residue {r : 𝓀[PadicAlgCl p]} (hr : r ≠ 0) :
    ∃ m : ℕ, ¬ p ∣ m ∧ r ^ m = 1 := by
  have hint : IsIntegral (ZMod p) r := Algebra.IsIntegral.isIntegral r
  let F := IntermediateField.adjoin (ZMod p) {r}
  have : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hint
  have : Finite F := Module.finite_of_finite (ZMod p)
  have : Fintype F := Fintype.ofFinite F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hs : IntermediateField.AdjoinSimple.gen (ZMod p) r ≠ 0 := by
    intro h
    apply hr
    have h' := congrArg (fun x : F ↦ (x : 𝓀[PadicAlgCl p])) h
    simpa using h'
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  refine ⟨Fintype.card F - 1, ?_, ?_⟩
  · rw [hn]
    intro h
    have h1 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
    have h2 := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos)] at h2
    exact hp.out.not_dvd_one h2
  · have h := FiniteField.pow_card_sub_one_eq_one _ hs
    have h' := congrArg (fun x : F ↦ (x : 𝓀[PadicAlgCl p])) h
    simpa using h'

/-- **Teichmüller points**: every `x ∈ 𝒪_{K̄}` lies within `‖x − ζ‖ < 1` of `0` or of a root of
unity `ζ` of order prime to `p` (henselian lifting, `Valued.rootsOfUnityResidueEquiv`). -/
theorem exists_root_near {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    ∃ ζ : PadicAlgCl p, ‖x - ζ‖ < 1 ∧ (ζ = 0 ∨ ∃ m : ℕ, ¬ p ∣ m ∧ ζ ^ m = 1) := by
  rcases hx.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt, Or.inl rfl⟩
  set y : 𝒪[PadicAlgCl p] := ⟨x, Valued.integer.mem_iff.2 hx⟩
  have hr : residue 𝒪[PadicAlgCl p] y ≠ 0 := by
    rw [Ne, Valued.integer.residue_eq_zero_iff_norm_lt_one]
    exact fun h ↦ (lt_irrefl 1) (heq ▸ h)
  obtain ⟨m, hm, hrm⟩ := exists_pow_eq_one_residue hr
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hmu : IsUnit (m : 𝒪[PadicAlgCl p]) :=
    isUnit_natCast_iff_not_dvd.mpr (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p])
  set u : rootsOfUnity m 𝓀[PadicAlgCl p] :=
    ⟨Units.mk0 _ hr, by rw [mem_rootsOfUnity]; ext; simpa using hrm⟩
  set ζ' := (Valued.rootsOfUnityResidueEquiv hmu).symm u
  set ζ : PadicAlgCl p := ((ζ' : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hζm : ζ ^ m = 1 := by
    have h := ζ'.prop
    rw [mem_rootsOfUnity] at h
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hζ1 : ‖ζ‖ ≤ 1 :=
    (norm_eq_one_of_pow_eq hm0 (by rw [hζm, norm_one])).le
  refine ⟨ζ, ?_, Or.inr ⟨m, hm, hζm⟩⟩
  have hres := Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq hmu ζ'
    (x := ⟨ζ, Valued.integer.mem_iff.2 hζ1⟩) rfl
  rw [MulEquiv.apply_symm_apply] at hres
  have hyz : residue 𝒪[PadicAlgCl p] y = residue 𝒪[PadicAlgCl p] ⟨ζ, _⟩ := hres
  exact Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.1 hyz

/-- `‖x − y‖ < 1` gives `‖x^n − y^n‖ < 1` on `𝒪_{K̄}`. -/
theorem norm_pow_sub_pow_lt_one {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  have h := (Valued.integer.residue_eq_residue_iff_norm_sub_lt_one
    (x := (⟨x, Valued.integer.mem_iff.2 hx⟩ : 𝒪[PadicAlgCl p]))
    (y := ⟨y, Valued.integer.mem_iff.2 hy⟩)).2 hxy
  have h' := congrArg (· ^ n) h
  simp only [← map_pow] at h'
  exact Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.1 h'

/-- **Inertia acts trivially on the residue field of `K̄`**: `‖σ x − x‖ < 1` on `𝒪_{K̄}`. -/
theorem norm_inertia_sub_lt_one {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  obtain ⟨ζ, hxζ, hζ⟩ := exists_root_near hx
  have hσζ : σ ζ = ζ := by
    rcases hζ with rfl | ⟨m, hm, hζm⟩
    · exact map_zero σ
    · exact inertia_apply_eq_self hσ hm hζm
  have e : σ x - x = σ (x - ζ) + (ζ - x) := by rw [map_sub, hσζ]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rwa [AlgEquiv.norm_apply]
  · rwa [norm_sub_rev]

/-- **An arithmetic Frobenius lift is a Frobenius element of `K̄`**: `‖σ x − x^p‖ < 1` on
`𝒪_{K̄}`. -/
theorem norm_frob_sub_pow_lt_one {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    ‖σ x - x ^ p‖ < 1 := by
  obtain ⟨ζ, hxζ, hζ⟩ := exists_root_near hx
  have hσζ : σ ζ = ζ ^ p := by
    rcases hζ with rfl | ⟨m, hm, hζm⟩
    · rw [map_zero, zero_pow hp.out.ne_zero]
    · exact apply_eq_pow_of_isArithFrobeniusLift hσ hm hζm
  have hζ1 : ‖ζ‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (ζ - x) x
    rw [sub_add_cancel, norm_sub_rev] at h
    exact h.trans (max_le hxζ.le hx)
  have e : σ x - x ^ p = σ (x - ζ) + (ζ ^ p - x ^ p) := by rw [map_sub, hσζ]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rwa [AlgEquiv.norm_apply]
  · rw [norm_sub_rev] at hxζ
    exact norm_pow_sub_pow_lt_one hζ1 hx hxζ p

end teichmuller

/-! ## Reduction of `E(K̄)` at good reduction -/

section reduction

open scoped Classical

/-- The valuation of `K̄`, `v(x) = ‖x‖`. -/
noncomputable abbrev vAlg (p : ℕ) [Fact p.Prime] : Valuation (PadicAlgCl p) ℝ≥0 := Valued.v

theorem vAlg_apply (x : PadicAlgCl p) : vAlg p x = ‖x‖₊ := rfl

theorem vAlg_le_one_iff {x : PadicAlgCl p} : vAlg p x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [vAlg_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]

theorem vAlg_lt_one_iff {x : PadicAlgCl p} : vAlg p x < 1 ↔ ‖x‖ < 1 := by
  rw [vAlg_apply, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

theorem one_lt_vAlg_iff {x : PadicAlgCl p} : 1 < vAlg p x ↔ 1 < ‖x‖ := by
  rw [vAlg_apply, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

theorem norm_coe_vAlg_le_one (z : (vAlg p).valuationSubring) : ‖(z : PadicAlgCl p)‖ ≤ 1 :=
  vAlg_le_one_iff.1 (((vAlg p).mem_valuationSubring_iff _).1 z.prop)

/-- The residue field `k̄` of `v` has characteristic `p`. -/
instance charP_residue_vAlg : CharP (ResidueField (vAlg p).valuationSubring) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (residue (vAlg p).valuationSubring), residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u : (vAlg p).valuationSubring) : PadicAlgCl p) *
      ((↑u⁻¹ : (vAlg p).valuationSubring) : PadicAlgCl p) = 1 := by
    exact congrArg Subtype.val u.mul_inv
  have hup : ((u : (vAlg p).valuationSubring) : PadicAlgCl p) = p := by rw [hu]; simp
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one, hup] at h2
  have h3 := norm_coe_vAlg_le_one (↑u⁻¹ : (vAlg p).valuationSubring)
  nlinarith [norm_natCast_p_lt_one (p := p), norm_nonneg (p : PadicAlgCl p)]

noncomputable instance algebraZModResidue_vAlg :
    Algebra (ZMod p) (ResidueField (vAlg p).valuationSubring) :=
  ZMod.algebra _ p

variable (W : WeierstrassCurve ℤ)

theorem baseChange_baseChange_padic : (W⁄ℚ_[p])⁄(PadicAlgCl p) = W⁄(PadicAlgCl p) := by
  simp only [baseChange, map_map]
  congr 1

instance isIntegral_vAlg :
    IsIntegral (vAlg p).valuationSubring ((W⁄ℚ_[p])⁄(PadicAlgCl p)) := by
  rw [baseChange_baseChange_padic]
  exact isIntegral_of_exists_lift (vAlg p).valuationSubring
    ⟨(W.a₁ : (vAlg p).valuationSubring), by simp [baseChange]⟩
    ⟨(W.a₂ : (vAlg p).valuationSubring), by simp [baseChange]⟩
    ⟨(W.a₃ : (vAlg p).valuationSubring), by simp [baseChange]⟩
    ⟨(W.a₄ : (vAlg p).valuationSubring), by simp [baseChange]⟩
    ⟨(W.a₆ : (vAlg p).valuationSubring), by simp [baseChange]⟩

/-- The integral model `E_O` over `O = 𝒪_{K̄}` has unit discriminant: good reduction. -/
theorem isElliptic_integralModel_vAlg (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (integralModel (vAlg p).valuationSubring ((W⁄ℚ_[p])⁄(PadicAlgCl p))).IsElliptic := by
  set D := (integralModel (vAlg p).valuationSubring ((W⁄ℚ_[p])⁄(PadicAlgCl p))).Δ
  have hD : (D : PadicAlgCl p) = W.Δ := by
    rw [← ValuationSubring.algebraMap_apply, integralModel_Δ_eq, baseChange_baseChange_padic]
    simp [baseChange]
  have hn : ‖(D : PadicAlgCl p)‖ = 1 := by rw [hD]; exact norm_intCast_algCl_eq_one hΔ
  have hD0 : (D : PadicAlgCl p) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨IsUnit.of_mul_eq_one (a := D) ⟨(D : PadicAlgCl p)⁻¹, ?_⟩ ?_⟩
  · rw [Valuation.mem_valuationSubring_iff, vAlg_le_one_iff, norm_inv, hn, inv_one]
  · exact Subtype.ext (mul_inv_cancel₀ hD0)

/-- Points of `E/K̄` as points of `(E/ℚ_p)/K̄`. -/
noncomputable def ptQ :
    (W⁄(PadicAlgCl p)).toAffine.Point ≃+ ((W⁄ℚ_[p])⁄(PadicAlgCl p)).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve (PadicAlgCl p) ↦ V.toAffine.Point)
    (baseChange_baseChange_padic (p := p) W).symm

theorem ptQ_some {x y : PadicAlgCl p} (h : (W⁄(PadicAlgCl p)).toAffine.Nonsingular x y) :
    ptQ W (.some x y h) = .some x y ((baseChange_baseChange_padic (p := p) W).symm ▸ h) := by
  rw [ptQ, AddEquiv.cast_apply]
  exact Affine.Point.cast_some (baseChange_baseChange_padic (p := p) W).symm h

theorem xCoord_ptQ (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    (ptQ W P).xCoord = P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [ptQ_some, Affine.Point.xCoord_some, Affine.Point.xCoord_some]

theorem ptQ_map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    ptQ W (Affine.Point.map τ P) = Affine.Point.map τ (ptQ W P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [Affine.Point.map_some, ptQ_some, ptQ_some, Affine.Point.map_some]

/-- **Reduction** `E(K̄) → Ẽ(k̄)` (TauCeti's `reductionHom` at good reduction). -/
noncomputable def redAlg (hΔ : ¬ (p : ℤ) ∣ W.Δ) : (W⁄(PadicAlgCl p)).toAffine.Point →+
    ((integralModel (vAlg p).valuationSubring ((W⁄ℚ_[p])⁄(PadicAlgCl p))).map
      (residue (vAlg p).valuationSubring)).toAffine.Point :=
  haveI := isElliptic_integralModel_vAlg W hΔ
  (Affine.Point.reductionHom (vAlg p)
    (W := ((W⁄ℚ_[p])⁄(PadicAlgCl p)).toAffine)).comp (ptQ W).toAddMonoidHom

/-- **The kernel of reduction**: `O` and the points with `‖x‖ > 1`. -/
theorem redAlg_eq_zero_iff (hΔ : ¬ (p : ℤ) ∣ W.Δ) (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    redAlg W hΔ P = 0 ↔ P = 0 ∨ 1 < ‖P.xCoord‖ := by
  have := isElliptic_integralModel_vAlg W hΔ
  rw [redAlg, AddMonoidHom.comp_apply, Affine.Point.reductionHom_eq_zero_iff,
    AddEquiv.coe_toAddMonoidHom, AddEquivClass.map_eq_zero_iff, xCoord_ptQ, one_lt_vAlg_iff]

/-- **The reduced curve is `(E/𝔽_p)/k̄`.** -/
theorem reducedCurve_eq :
    (integralModel (vAlg p).valuationSubring ((W⁄ℚ_[p])⁄(PadicAlgCl p))).map
        (residue (vAlg p).valuationSubring) =
      (W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring) := by
  have key : ∀ (z : (vAlg p).valuationSubring) (c : ℤ), (z : PadicAlgCl p) = c →
      residue (vAlg p).valuationSubring z =
        algebraMap (ZMod p) _ (algebraMap ℤ (ZMod p) c) := by
    intro z c h
    have hz : z = c := Subtype.ext (by simpa using h)
    rw [hz, map_intCast, eq_intCast, map_intCast]
  have hc : ∀ c : ℤ, ((c : ℚ_[p]) : PadicAlgCl p) = (c : PadicAlgCl p) := fun c ↦ by
    simp
  ext
  · refine key _ W.a₁ ?_
    rw [← ValuationSubring.algebraMap_apply, integralModel_a₁_eq, baseChange_baseChange_padic]
    simp [baseChange]
  · refine key _ W.a₂ ?_
    rw [← ValuationSubring.algebraMap_apply, integralModel_a₂_eq, baseChange_baseChange_padic]
    simp [baseChange]
  · refine key _ W.a₃ ?_
    rw [← ValuationSubring.algebraMap_apply, integralModel_a₃_eq, baseChange_baseChange_padic]
    simp [baseChange]
  · refine key _ W.a₄ ?_
    rw [← ValuationSubring.algebraMap_apply, integralModel_a₄_eq, baseChange_baseChange_padic]
    simp [baseChange]
  · refine key _ W.a₆ ?_
    rw [← ValuationSubring.algebraMap_apply, integralModel_a₆_eq, baseChange_baseChange_padic]
    simp [baseChange]

/-- Reduction, read on `(E/𝔽_p)/k̄`. -/
noncomputable def redFp (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (W⁄(PadicAlgCl p)).toAffine.Point →+
      ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point :=
  (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) (reducedCurve_eq (p := p) W)).toAddMonoidHom.comp
    (redAlg W hΔ)

theorem redFp_eq_zero_iff (hΔ : ¬ (p : ℤ) ∣ W.Δ) (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    redFp W hΔ P = 0 ↔ P = 0 ∨ 1 < ‖P.xCoord‖ := by
  rw [redFp, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquivClass.map_eq_zero_iff, redAlg_eq_zero_iff]

end reduction

/-! ## Galois on reductions -/

section galois

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- The `p`-power map on `Ẽ(k̄)`, `Ẽ = (E/𝔽_p)/k̄`. -/
noncomputable abbrev frobRed (W : WeierstrassCurve ℤ) :
    ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point →+
      ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point :=
  Affine.Point.map (W' := W⁄(ZMod p))
    (FiniteField.frobeniusAlgHom (ZMod p) (ResidueField (vAlg p).valuationSubring))

theorem frobRed_injective : Function.Injective (frobRed (p := p) W) :=
  Affine.Point.map_injective _

/-- **Reduction takes a Frobenius element to the `p`-power map** (TauCeti's
`cast_reductionHom_map_eq_map_frobeniusAlgHom`). -/
theorem redFp_map_frob (hΔ : ¬ (p : ℤ) ∣ W.Δ) {τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p}
    (hτ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖τ x - x ^ p‖ < 1)
    (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    redFp W hΔ (Affine.Point.map τ P) = frobRed W (redFp W hΔ P) := by
  have := isElliptic_integralModel_vAlg W hΔ
  simp only [redFp, redAlg, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [ptQ_map]
  exact Affine.Point.cast_reductionHom_map_eq_map_frobeniusAlgHom (vAlg p)
    (reducedCurve_eq (p := p) W)
    (fun x hx ↦ by rw [ZMod.card, vAlg_lt_one_iff]; exact hτ x (vAlg_le_one_iff.1 hx)) (ptQ W P)

/-- **Inertia does not change reductions**: `τσ` is again a Frobenius element for a Frobenius
lift `τ`, and the `p`-power map is injective on `Ẽ(k̄)`. -/
theorem redFp_map_inertia (hΔ : ¬ (p : ℤ) ∣ W.Δ) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    redFp W hΔ (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) =
      redFp W hΔ P := by
  obtain ⟨τ, hτ⟩ : ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, IsArithFrobeniusLift ℚ_[p] τ :=
    exists_isArithFrobeniusLift ℚ_[p]
  have hτ' : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖τ x - x ^ p‖ < 1 :=
    fun x hx ↦ norm_frob_sub_pow_lt_one hτ hx
  have hτσ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 →
      ‖((τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp
        (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)) x - x ^ p‖ < 1 := by
    intro x hx
    have hσx : ‖σ x‖ ≤ 1 := by rwa [AlgEquiv.norm_apply]
    have e : ((τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp
        (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)) x - x ^ p =
        (τ (σ x) - (σ x) ^ p) + ((σ x) ^ p - x ^ p) := by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hτ' _ hσx) (norm_pow_sub_pow_lt_one hσx hx (norm_inertia_sub_lt_one hσ hx) p))
  have h1 := redFp_map_frob W hΔ (τ := (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)) hτ'
    (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P)
  have h2 := redFp_map_frob W hΔ hτσ P
  rw [Affine.Point.map_map] at h1
  exact frobRed_injective W (h1.symm.trans h2)

/-- **The `p`-power map acts on `Ẽ[p](k̄)` by `a_p`**: `Fr² − a_p Fr + p = 0` (TauCeti's
`map_frobeniusAlgHom_map_frobeniusAlgHom`) with `p Q = 0` and `Fr` injective. -/
theorem frobRed_eq_trace_smul (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    {Q : ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point}
    (hQ : p • Q = 0) : frobRed W Q = (W⁄(ZMod p)).frobeniusTrace • Q := by
  have := isElliptic_baseChange_zmod W hΔ
  have h := Isogeny.map_frobeniusAlgHom_map_frobeniusAlgHom (W⁄(ZMod p))
    (K := ResidueField (vAlg p).valuationSubring) Q
  rw [Nat.card_zmod, hQ, sub_zero] at h
  apply frobRed_injective W
  rw [map_zsmul]
  exact h

end galois

/-! ## `#Ê[p] = p` and the étale quotient -/

section count

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- `E[p](K̄)` as an additive subgroup. -/
noncomputable abbrev torsAlg (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    AddSubgroup (W⁄(PadicAlgCl p)).toAffine.Point :=
  AddSubgroup.torsionBy _ (p : ℤ)

theorem mem_torsAlg {P : (W⁄(PadicAlgCl p)).toAffine.Point} : P ∈ torsAlg W p ↔ p • P = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

theorem nat_card_torsAlg (hΔ : ¬ (p : ℤ) ∣ W.Δ) : Nat.card (torsAlg W p) = p ^ 2 := by
  have hΔ0 : W.Δ ≠ 0 := fun h ↦ hΔ (h ▸ dvd_zero _)
  rw [← nat_card_torsion_algCl W hΔ0]
  rfl

/-- **Reduction on `E[p](K̄)`.** -/
noncomputable def redTors (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    torsAlg W p →+ ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point :=
  (redFp W hΔ).comp (torsAlg W p).subtype

/-- **The kernel of reduction on `E[p]` is `Ê[p]`.** -/
theorem mem_ker_redTors_iff (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) (P : torsAlg W p) :
    P ∈ (redTors W hΔ).ker ↔ (P : (W⁄(PadicAlgCl p)).toAffine.Point) ∈ ordConn W hp2 hΔ hord := by
  rw [AddMonoidHom.mem_ker, redTors, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    redFp_eq_zero_iff, mem_ordConn]
  exact ⟨fun h ↦ ⟨(mem_torsAlg W).1 P.2, h⟩, fun h ↦ h.2⟩

theorem ker_redTors (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p) :
    (redTors W hΔ).ker = (ordConn W hp2 hΔ hord).addSubgroupOf (torsAlg W p) := by
  ext P
  rw [AddSubgroup.mem_addSubgroupOf, mem_ker_redTors_iff W hp2 hΔ hord]

theorem range_redTors_le (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (redTors W hΔ).range ≤
      AddSubgroup.torsionBy ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point
        (p : ℤ) := by
  rintro _ ⟨P, rfl⟩
  rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul P, map_zero]

theorem nat_card_range_redTors_le (hΔ : ¬ (p : ℤ) ∣ W.Δ) : Nat.card (redTors W hΔ).range ≤ p := by
  have := isElliptic_baseChange_zmod W hΔ
  have := WeierstrassCurve.finite_torsionBy
    ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)) (n := (p : ℤ))
    (by exact_mod_cast hp.out.ne_zero)
  exact (AddSubgroup.card_le_of_le (range_redTors_le W hΔ)).trans (natCard_torsionBy_le p _)

theorem nat_card_ker_redTors (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) :
    Nat.card (redTors W hΔ).ker = Nat.card (ordConn W hp2 hΔ hord) :=
  Nat.card_congr
    { toFun := fun P ↦ ⟨P.1.1, (mem_ker_redTors_iff W hp2 hΔ hord P.1).1 P.2⟩
      invFun := fun P ↦ ⟨⟨P.1, (mem_torsAlg W).2 ((mem_ordConn W).1 P.2).1⟩,
        (mem_ker_redTors_iff W hp2 hΔ hord _).2 P.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **`#Ê[p] = p` and the image of reduction on `E[p]` has order `p`.** From `#E[p] = p²`,
`#Ê[p] ≤ p` (`exists_ord_comparison`) and `#Ẽ[p](k̄) ≤ p` (TauCeti's `natCard_torsionBy_le`). -/
theorem nat_card_ordConn_and_range (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) :
    Nat.card (ordConn W hp2 hΔ hord) = p ∧ Nat.card (redTors W hΔ).range = p := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨-, -, ha, -⟩ := exists_ord_comparison hπ W hp2 hΔ hord
  have hb := nat_card_range_redTors_le W hΔ
  have hab : Nat.card (ordConn W hp2 hΔ hord) * Nat.card (redTors W hΔ).range = p ^ 2 := by
    rw [← nat_card_ker_redTors W hp2 hΔ hord, ← AddSubgroup.index_ker,
      AddSubgroup.card_mul_index, nat_card_torsAlg W hΔ]
  set a := Nat.card (ordConn W hp2 hΔ hord)
  set b := Nat.card (redTors W hΔ).range
  have hpos := hp.out.pos
  have ha' : a = p := by
    by_contra h
    have : a < p := lt_of_le_of_ne ha h
    nlinarith
  refine ⟨ha', ?_⟩
  rw [ha', sq] at hab
  exact Nat.eq_of_mul_eq_mul_left hpos hab

/-- **`#Ê[p] = p`** (good ordinary reduction, `p ≠ 2`). -/
theorem nat_card_ordConn (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) : Nat.card (ordConn W hp2 hΔ hord) = p :=
  (nat_card_ordConn_and_range W hp2 hΔ hord).1

/-- **The comparison `Ê[p] ≅ T*(M_1(−ā⁻¹))` is a bijection**: injective between sets of `p`
elements. -/
theorem exists_ord_comparison_bijective {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) :
    ∃ Ψ : ordConn W hp2 hΔ hord →+ (ordModule W p ⟶ wildPeriod hπ),
      Function.Bijective Ψ ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (P : ordConn W hp2 hΔ hord),
        ∃ hσP : Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
            (P : (W⁄(PadicAlgCl p)).toAffine.Point) ∈ ordConn W hp2 hΔ hord,
          Ψ ⟨_, hσP⟩ = Ψ P ≫ wildPeriodGal σ hπ := by
  obtain ⟨Ψ, hinj, -, hgal⟩ := exists_ord_comparison hπ W hp2 hΔ hord
  have hu' : -ordUnit W p ≠ 0 := neg_ne_zero.2 (ordUnit_ne_zero W hΔ hord)
  have hj : (1 : ℕ) ≤ p - 2 := by have := hp.out.two_le; omega
  have hcard := nat_card_hom_rankOne_wild hπ hu' hj
  have : Finite (ordModule W p ⟶ wildPeriod hπ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  refine ⟨Ψ, hinj.bijective_of_nat_card_le ?_, hgal⟩
  rw [hcard, nat_card_ordConn W hp2 hΔ hord]

/-- **The étale quotient `E[p]/Ê[p]` has order `p`.** -/
theorem nat_card_etale (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p) :
    Nat.card (torsAlg W p ⧸ (ordConn W hp2 hΔ hord).addSubgroupOf (torsAlg W p)) = p := by
  rw [← ker_redTors W hp2 hΔ hord,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (redTors W hΔ)).toEquiv]
  exact (nat_card_ordConn_and_range W hp2 hΔ hord).2

/-- **Reduction maps `E[p]` onto `Ẽ[p](k̄)`**, a group of order `p`. -/
theorem range_redTors (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p) :
    (redTors W hΔ).range =
      AddSubgroup.torsionBy ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)).toAffine.Point
        (p : ℤ) := by
  have := isElliptic_baseChange_zmod W hΔ
  have := WeierstrassCurve.finite_torsionBy
    ((W⁄(ZMod p))⁄(ResidueField (vAlg p).valuationSubring)) (n := (p : ℤ))
    (by exact_mod_cast hp.out.ne_zero)
  refine AddSubgroup.eq_of_le_of_card_ge (range_redTors_le W hΔ) ?_
  rw [(nat_card_ordConn_and_range W hp2 hΔ hord).2]
  exact natCard_torsionBy_le p _

/-- **Inertia acts trivially on `E[p]/Ê[p]`**: `σ P − P ∈ Ê[p]` for `σ ∈ I_{ℚ_p}`. -/
theorem inertia_sub_mem_ordConn (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ torsAlg W p) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P - P ∈ ordConn W hp2 hΔ hord := by
  have hpP := (mem_torsAlg W).1 hP
  refine (mem_ordConn W).2 ⟨by rw [nsmul_sub, ← map_nsmul, hpP, map_zero, sub_zero], ?_⟩
  rw [← redFp_eq_zero_iff W hΔ, map_sub, redFp_map_inertia W hΔ hσ, sub_self]

/-- **Arithmetic Frobenius acts on `E[p]/Ê[p]` by the unit root `ā_p`**: `σ P − a_p P ∈ Ê[p]`. -/
theorem arithFrob_sub_mem_ordConn (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W⁄(ZMod p)).IsOrdinary p) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ torsAlg W p) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P -
        (W⁄(ZMod p)).frobeniusTrace • P ∈ ordConn W hp2 hΔ hord := by
  have hpP := (mem_torsAlg W).1 hP
  refine (mem_ordConn W).2 ⟨by rw [nsmul_sub, ← map_nsmul, hpP, map_zero, smul_comm, hpP,
    zsmul_zero, sub_zero], ?_⟩
  have h1 := redFp_map_frob W hΔ (τ := (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p))
    (fun x hx ↦ norm_frob_sub_pow_lt_one hσ hx) P
  have hQ : p • redFp W hΔ P = 0 := by rw [← map_nsmul, hpP, map_zero]
  have h2 := frobRed_eq_trace_smul W hΔ hQ
  rw [← redFp_eq_zero_iff W hΔ, map_sub, map_zsmul, h1, h2, sub_self]

end count

/-! ## The determinant -/

section determinant

variable (W : WeierstrassCurve ℤ)

/-- The unit root `ā_p ∈ 𝔽_p^×` (good ordinary reduction). -/
theorem frobeniusTrace_zmod_ne_zero (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p) :
    ((W⁄(ZMod p)).frobeniusTrace : ZMod p) ≠ 0 := by
  have := isElliptic_baseChange_zmod W hΔ
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hord

/-- **The determinant is `ω`**: a Frobenius lift `σ` acts on `Ê[p]` by `ζ̄(σ) · ā⁻¹`
(`ordConn_arithFrob`) and on `E[p]/Ê[p]` by `ā_p` (`arithFrob_sub_mem_ordConn`); with `ā = ā_p`
(`ordUnit_eq`) the product is `ζ̄(σ) = ω(σ)` (`kummerRed_eq_omega`). On inertia the two
characters are `ω` and `1`. -/
theorem det_arithFrob (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    kummerRed σ π * ordUnit W p * ((W⁄(ZMod p)).frobeniusTrace : ZMod p) =
      ((modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
          (ZMod p)ˣ) : ZMod p) := by
  intro _ _
  rw [ordUnit_eq W hΔ, mul_assoc, inv_mul_cancel₀ (frobeniusTrace_zmod_ne_zero W hΔ hord), mul_one]
  exact kummerRed_eq_omega σ hπ

end determinant

end TauTrack.FontaineLaffaille
