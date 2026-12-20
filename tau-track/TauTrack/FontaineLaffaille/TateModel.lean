module

public import TauTrack.FontaineLaffaille.TateComparison
public import TauTrack.FontaineLaffaille.RankTwoWitness
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.Topology.Algebra.UniformRing
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# The Tate model: `E_q(K̄) = K̄^×/q^ℤ`, and the comparison on the curve's own `p`-torsion

TauCeti uniformizes the Tate curve `E_q` over every *complete* extension of `ℚ_p`
(`tateUnitHom`, `tateUniformizationBaseChangeEquiv`). `K̄ = PadicAlgCl p` is not complete, but
every element of `K̄` lies in a finite, hence complete, subextension, and `E_q(K̄) → E_q(ℂ_p)` is
injective. So the uniformization descends to `K̄`, and `TateComparison`'s model `tateTors q`
of `E_q[p]` becomes the curve's own `p`-torsion.

* `tateAlgClPoint q hq x`: the point of `E_q(K̄)` with parameter `x`, computed in `ℚ_p(x)`.
  **`map_tateAlgClPoint`**: it lies over the point of `E_q(ℂ_p)` with parameter `x`.
* **`tateAlgClHom`** `: K̄^× →+ E_q(K̄)`, with **`tateAlgClHom_units_map_val`**: on every complete
  `L ⊆ K̄` it restricts to TauCeti's uniformization over `L`.
* **`tateAlgClHom_eq_zero_iff`** (kernel `q^ℤ`), **`tateAlgClHom_surjective`** (the coordinates of a
  point generate a finite subfield, where TauCeti's uniformization is onto), and
  **`tateAlgClEquiv`** `: K̄^×/q^ℤ ≃* E_q(K̄)`: Tate's uniformization over the algebraic closure.
* **`tateAlgClHom_galUnits`**, `tateAlgClEquiv_tateGal`: Galois equivariance. `σ ∈ G_{ℚ_p}` is an
  isometry of `K̄` (`continuous_algEquiv`, through the spectral norm), extends to `ℂ_p`, and
  TauCeti's `map_tateUnitHom` descends.
* **`tateTorsEquiv`** `: tateTors q ≃ E_q(K̄)[p]`, multiplicative to additive.
* **`exists_tate_comparison_curve`**: `exists_tate_comparison` with `E_q[p]` the curve's own
  `p`-torsion over `K̄`, `σ` acting by `Point.map σ`: `T*(M(1, 1, 1, −k)) ≅ E_q(K̄)[p]`.

The finite level, for a complete `L ⊆ K̄` containing a primitive `p`-th root `ζ` and a `p`-th root
`β` of `q`:

* `tateTorsEquivOfComplete`: `(M^×/q^ℤ)[n] ≅ E_q(M)[n]` for every complete `M`.
* **`curveCoord`**: `(i, j) ↦ i [ζ] + j D_β` from TauCeti's `tateRootsOfUnityHom` and
  `tateDivisionPoint`. **`map_val_curveCoord`**: through `L ⊆ K̄` it is `kummerCoord` (the Kummer
  coordinates `ζ^i β^j` of `TateComparison`). **`curveCoord_bijective`**: `(ℤ/p)² ≃ E_q(L)[p]`.
* **`bijective_map_val_torsionBy`**, `torsionValEquiv`: `E_q(L)[p] ≃ E_q(K̄)[p]`.
* `map_val_map_restrictNormal`: for normal `L`, `σ|_L` on `E_q(L)` is `σ` on `E_q(K̄)`.
* **`exists_tate_comparison_finite`**: `T*(M) ≅ E_q(L)[p]`, `σ` acting by its restriction.
* `tateField q = ℚ_p(μ_p, q^{1/p})`, the splitting field of `X^p − q` in `K̄` (normal, finite,
  complete), with **`exists_tateField_roots`** and **`exists_tate_comparison_tateField`**:
  `T*(M(1, 1, 1, −k)) ≅ E_q(ℚ_p(μ_p, q^{1/p}))[p]` as `G_{ℚ_p}`-modules.

The split direction:

* **`resSplit_of_tateComparison`**: if the reduction of `σ` is `E_q[p]` with `q = (1 + pk) γ^p`
  and `p ∣ k`, it splits (`extFst` onto `M_0(1)` and `resSplit_of_flComparison`; the core is
  `resSplit_of_tateTors_of_c_eq_zero`). With `not_resSplit_of_tateComparison`:
  **`resSplit_iff_of_tateComparison`**, the reduction splits iff `p ∣ k`, i.e. iff the Kummer class
  of `q` vanishes.

Classical: Tate (1959, the uniformization `E_q(K̄) = K̄^×/q^ℤ`); Silverman, *Advanced Topics*,
V.3–V.6; Serre (1987, §2.4); Fontaine–Laffaille (1982).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule WeierstrassCurve
  WeierstrassCurve.Affine
open scoped Valued IntermediateField

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Finite subfields of `K̄` and the embedding `K̄ → ℂ_p` -/

section embedding

/-- `K̄ → ℂ_p`, the completion map. -/
noncomputable abbrev algClToCp : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] :=
  IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]

theorem algClToCp_apply (x : PadicAlgCl p) : algClToCp x = (x : ℂ_[p]) := rfl

/-- `L → K̄ → ℂ_p` is continuous for every intermediate field `L` with the induced norm. -/
theorem continuous_algClToCp_comp_val (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Continuous ((algClToCp (p := p)).comp L.val) :=
  (UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp continuous_subtypeVal

/-- A finite subextension of `K̄/ℚ_p` is complete. -/
theorem completeSpace_of_finiteDimensional (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] L] : CompleteSpace L :=
  FiniteDimensional.completeSpace ℚ_[p] L

theorem isIntegral_algCl (x : PadicAlgCl p) : IsIntegral ℚ_[p] x :=
  (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

/-- `G_{ℚ_p}` acts by isometries of `K̄` (the norm is the spectral norm), hence continuously. -/
theorem continuous_algEquiv (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous σ :=
  (AddMonoidHomClass.isometry_of_norm σ fun x ↦ by
    rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
    exact AlgHom.spectralNorm_map σ.toAlgHom x).continuous

/-- `x ∈ K̄^×` as a unit of `ℚ_p(x)`. -/
noncomputable def adjoinUnit (x : (PadicAlgCl p)ˣ) : (ℚ_[p]⟮(x : PadicAlgCl p)⟯)ˣ :=
  Units.mk0 (IntermediateField.AdjoinSimple.gen ℚ_[p] (x : PadicAlgCl p)) (fun h ↦
    x.ne_zero (by simpa using congrArg Subtype.val h))

theorem units_map_val_adjoinUnit (x : (PadicAlgCl p)ˣ) :
    Units.map ((IntermediateField.val _ : ℚ_[p]⟮(x : PadicAlgCl p)⟯ →ₐ[ℚ_[p]] PadicAlgCl p) :
      ℚ_[p]⟮(x : PadicAlgCl p)⟯ →* PadicAlgCl p) (adjoinUnit x) = x :=
  Units.ext rfl

end embedding

/-! ## Tate's uniformization over `K̄` -/

section uniformization

variable [DecidableEq (PadicAlgCl p)] (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1)

/-- **Finite subfields to `ℂ_p`**: for a complete `L ⊆ K̄`, the point of `E_q(L)` with parameter
`u` goes to the point of `E_q(ℂ_p)` with parameter `u` (TauCeti's `map_tateUnitHom`). -/
theorem map_algClToCp_map_val_tateUnitHom [DecidableEq ℂ_[p]]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [CompleteSpace L] [DecidableEq L] (u : Lˣ) :
    Point.map algClToCp (Point.map L.val (tateUnitHom L q hq (.ofMul u))) =
      tateUnitHom ℂ_[p] q hq (.ofMul (Units.map (algClToCp (p := p) : PadicAlgCl p →* ℂ_[p])
        (Units.map (L.val : L →* PadicAlgCl p) u))) := by
  rw [Point.map_map, map_tateUnitHom q hq _ (continuous_algClToCp_comp_val L)]
  rfl

/-- The point of `E_q(K̄)` with parameter `x ∈ K̄^×`, computed in the complete field `ℚ_p(x)`. -/
noncomputable def tateAlgClPoint (x : (PadicAlgCl p)ˣ) :
    ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point :=
  letI : DecidableEq ℚ_[p]⟮(x : PadicAlgCl p)⟯ := Classical.decEq _
  letI : FiniteDimensional ℚ_[p] ℚ_[p]⟮(x : PadicAlgCl p)⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_algCl _)
  letI := completeSpace_of_finiteDimensional ℚ_[p]⟮(x : PadicAlgCl p)⟯
  Point.map (IntermediateField.val _) (tateUnitHom _ q hq (.ofMul (adjoinUnit x)))

/-- **The characterisation in `ℂ_p`**: `tateAlgClPoint x` is the point of `E_q(K̄)` lying over the
point of `E_q(ℂ_p)` with parameter `x`. -/
theorem map_tateAlgClPoint [DecidableEq ℂ_[p]] (x : (PadicAlgCl p)ˣ) :
    Point.map algClToCp (tateAlgClPoint q hq x) =
      tateUnitHom ℂ_[p] q hq
        (.ofMul (Units.map (algClToCp (p := p) : PadicAlgCl p →* ℂ_[p]) x)) := by
  let : DecidableEq ℚ_[p]⟮(x : PadicAlgCl p)⟯ := Classical.decEq _
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮(x : PadicAlgCl p)⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_algCl _)
  have := completeSpace_of_finiteDimensional ℚ_[p]⟮(x : PadicAlgCl p)⟯
  have h := map_algClToCp_map_val_tateUnitHom q hq ℚ_[p]⟮(x : PadicAlgCl p)⟯ (adjoinUnit x)
  rw [units_map_val_adjoinUnit] at h
  exact h

theorem map_injective_algClToCp [DecidableEq ℂ_[p]] :
    Function.Injective (Point.map (W' := (tateCurveAt q hq).toAffine)
      (algClToCp (p := p))) :=
  Point.map_injective _

/-- **Tate's uniformization over `K̄`**: `K̄^× → E_q(K̄)`, `x ↦ tateAlgClPoint x`. -/
noncomputable def tateAlgClHom :
    Additive (PadicAlgCl p)ˣ →+ ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point where
  toFun x := tateAlgClPoint q hq x.toMul
  map_zero' := by
    classical
    show tateAlgClPoint q hq 1 = 0
    refine map_injective_algClToCp q hq ?_
    rw [map_tateAlgClPoint, map_zero, map_one, ofMul_one, map_zero]
  map_add' x y := by
    classical
    show tateAlgClPoint q hq (x.toMul * y.toMul) =
      tateAlgClPoint q hq x.toMul + tateAlgClPoint q hq y.toMul
    refine map_injective_algClToCp q hq ?_
    rw [map_add, map_tateAlgClPoint, map_tateAlgClPoint, map_tateAlgClPoint, map_mul, ofMul_mul,
      map_add]

theorem tateAlgClHom_apply (x : (PadicAlgCl p)ˣ) :
    tateAlgClHom q hq (.ofMul x) = tateAlgClPoint q hq x := rfl

theorem map_tateAlgClHom [DecidableEq ℂ_[p]] (x : (PadicAlgCl p)ˣ) :
    Point.map algClToCp (tateAlgClHom q hq (.ofMul x)) =
      tateUnitHom ℂ_[p] q hq (.ofMul (Units.map (algClToCp (p := p) : PadicAlgCl p →* ℂ_[p]) x)) :=
  map_tateAlgClPoint q hq x

/-- **Compatibility with every complete subfield**: for `L ⊆ K̄` complete (for instance finite
over `ℚ_p`) and `u ∈ L^×`, the uniformization over `K̄` restricts to TauCeti's over `L`. -/
theorem tateAlgClHom_units_map_val (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [CompleteSpace L]
    [DecidableEq L] (u : Lˣ) :
    tateAlgClHom q hq (.ofMul (Units.map (L.val : L →* PadicAlgCl p) u)) =
      Point.map L.val (tateUnitHom L q hq (.ofMul u)) := by
  classical
  refine map_injective_algClToCp q hq ?_
  rw [map_algClToCp_map_val_tateUnitHom, map_tateAlgClHom]

/-- **The kernel is `q^ℤ`.** -/
theorem tateAlgClHom_eq_zero_iff (x : (PadicAlgCl p)ˣ) :
    tateAlgClHom q hq (.ofMul x) = 0 ↔ x ∈ Subgroup.zpowers (toAlgClUnits q) := by
  classical
  have key : tateAlgClHom q hq (.ofMul x) = 0 ↔
      Point.map algClToCp (tateAlgClHom q hq (.ofMul x)) = 0 :=
    ⟨fun h ↦ by rw [h, map_zero], fun h ↦ map_injective_algClToCp q hq (by rw [h, map_zero])⟩
  rw [key, map_tateAlgClHom, tateUnitHom_eq_zero_iff, toMul_ofMul]
  have e : Units.map (algebraMap ℚ_[p] ℂ_[p] : ℚ_[p] →* ℂ_[p]) q =
      Units.map (algClToCp (p := p) : PadicAlgCl p →* ℂ_[p]) (toAlgClUnits q) :=
    Units.ext (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] (q : ℚ_[p]))
  have hinj : Function.Injective (Units.map (algClToCp (p := p) : PadicAlgCl p →* ℂ_[p])) :=
    fun a b h ↦ Units.ext (algClToCp.injective (congrArg Units.val h))
  rw [e, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  simp_rw [← map_zpow, hinj.eq_iff]

/-- **Every point of `E_q(K̄)` has a parameter**: its coordinates generate a finite, hence
complete, subfield `L`, and TauCeti's uniformization over `L` is onto. -/
theorem tateAlgClHom_surjective : Function.Surjective (tateAlgClHom q hq) := by
  classical
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_zero _⟩
  · let L := IntermediateField.adjoin ℚ_[p] ({x, y} : Set (PadicAlgCl p))
    have : FiniteDimensional ℚ_[p] L :=
      IntermediateField.finiteDimensional_adjoin (fun z _ ↦ isIntegral_algCl z)
    have := completeSpace_of_finiteDimensional L
    have hx : x ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    have hy : y ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    have h' : ((tateCurveAt q hq)⁄L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      ((tateCurveAt q hq).toAffine.baseChange_nonsingular (f := L.val) L.val.injective _ _).1 h
    obtain ⟨u, hu⟩ := tateUnitHom_surjective L q hq (Point.some _ _ h')
    obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
    refine ⟨.ofMul (Units.map (L.val : L →* PadicAlgCl p) u), ?_⟩
    rw [tateAlgClHom_units_map_val, hu]
    rfl

/-- **Galois equivariance**: `σ` extends to a continuous automorphism `τ` of `ℂ_p`, and TauCeti's
`map_tateUnitHom` for `τ` descends to `K̄`. -/
theorem tateAlgClHom_galUnits (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : (PadicAlgCl p)ˣ) :
    tateAlgClHom q hq (.ofMul (galUnits σ x)) =
      Point.map σ.toAlgHom (tateAlgClHom q hq (.ofMul x)) := by
  classical
  have hσ := continuous_algEquiv σ
  let τ := UniformSpace.Completion.mapAlgHom σ.toAlgHom hσ
  have hτ : Continuous τ := UniformSpace.Completion.continuous_mapAlgHom _ hσ
  have hcomm : τ.comp algClToCp = algClToCp.comp σ.toAlgHom :=
    AlgHom.ext fun z ↦ UniformSpace.Completion.mapAlgHom_coe σ.toAlgHom hσ z
  refine map_injective_algClToCp q hq ?_
  rw [Point.map_map, ← hcomm, ← Point.map_map, map_tateAlgClHom, map_tateAlgClHom,
    map_tateUnitHom q hq τ hτ]
  congr 2
  exact Units.ext (UniformSpace.Completion.mapAlgHom_coe σ.toAlgHom hσ (x : PadicAlgCl p)).symm

theorem zpowers_le_ker_tateAlgClHom :
    Subgroup.zpowers (toAlgClUnits q) ≤
      (AddMonoidHom.toMultiplicativeRight (tateAlgClHom q hq)).ker := fun x hx ↦
  MonoidHom.mem_ker.2 (toAdd_eq_zero.1 ((tateAlgClHom_eq_zero_iff q hq x).2 hx))

/-- `K̄^×/q^ℤ → E_q(K̄)`. -/
noncomputable def tateAlgClQuotHom :
    TateQuot q →* Multiplicative ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point :=
  QuotientGroup.lift _ _ (zpowers_le_ker_tateAlgClHom q hq)

theorem tateAlgClQuotHom_mk (x : (PadicAlgCl p)ˣ) :
    (tateAlgClQuotHom q hq (QuotientGroup.mk x)).toAdd = tateAlgClHom q hq (.ofMul x) := by
  rw [tateAlgClQuotHom, QuotientGroup.lift_mk]
  rfl

theorem tateAlgClQuotHom_bijective : Function.Bijective (tateAlgClQuotHom q hq) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun t ht ↦ ?_, fun P ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
    have h := tateAlgClQuotHom_mk q hq x
    rw [ht, toAdd_one] at h
    exact (QuotientGroup.eq_one_iff x).2 ((tateAlgClHom_eq_zero_iff q hq x).1 h.symm)
  · obtain ⟨x, hx⟩ := tateAlgClHom_surjective q hq P.toAdd
    refine ⟨QuotientGroup.mk x.toMul, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [tateAlgClQuotHom_mk, ofMul_toMul, hx]

/-- **`E_q(K̄) ≅ K̄^×/q^ℤ`**, Tate's uniformization over the algebraic closure. -/
noncomputable def tateAlgClEquiv :
    TateQuot q ≃* Multiplicative ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point :=
  MulEquiv.ofBijective _ (tateAlgClQuotHom_bijective q hq)

theorem tateAlgClEquiv_mk (x : (PadicAlgCl p)ˣ) :
    (tateAlgClEquiv q hq (QuotientGroup.mk x)).toAdd = tateAlgClHom q hq (.ofMul x) :=
  tateAlgClQuotHom_mk q hq x

theorem tateAlgClEquiv_tateGal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : TateQuot q) :
    (tateAlgClEquiv q hq (tateGal σ q t)).toAdd =
      Point.map σ.toAlgHom (tateAlgClEquiv q hq t).toAdd := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
  rw [tateGal_mk, tateAlgClEquiv_mk, tateAlgClEquiv_mk, tateAlgClHom_galUnits]

/-- **`E_q(K̄)[p] = (K̄^×/q^ℤ)[p]`**: the `p`-torsion of the curve is `tateTors q`. -/
noncomputable def tateTorsEquiv :
    tateTors q ≃ Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ) :=
  ((tateAlgClEquiv q hq).toEquiv.trans Multiplicative.toAdd).subtypeEquiv fun t ↦ by
    show t ^ p = 1 ↔ (p : ℤ) • (tateAlgClEquiv q hq t).toAdd = 0
    rw [natCast_zsmul, ← toAdd_pow, ← map_pow, toAdd_eq_zero, MulEquiv.map_eq_one_iff]

theorem coe_tateTorsEquiv (t : tateTors q) :
    (tateTorsEquiv q hq t : ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point) =
      (tateAlgClEquiv q hq t).toAdd := rfl

theorem tateTorsEquiv_mul (t t' : tateTors q) :
    tateTorsEquiv q hq (t * t') = tateTorsEquiv q hq t + tateTorsEquiv q hq t' := by
  refine Subtype.ext ?_
  simp only [coe_tateTorsEquiv, Submodule.coe_add, Subgroup.coe_mul, map_mul, toAdd_mul]

end uniformization

/-! ## The comparison on the curve's own `p`-torsion -/

section comparison

variable [DecidableEq (PadicAlgCl p)] {ϖ : 𝒪[PadicAlgCl p]}
  (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

omit [DecidableEq (PadicAlgCl p)] in
theorem norm_tateParam_lt_one {q : ℤ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ‖((tateParam hq0 : ℚ_[p]ˣ) : ℚ_[p])‖ < 1 := hq1

include hϖ in
/-- **`T*(M(1, 1, 1, −k)) ≅ E_q[p]` with `E_q[p]` the curve's own `p`-torsion over `K̄`**
(`p` odd, `0 < |q| < 1`, `p ∣ v(q)`): `exists_tate_comparison` composed with `tateTorsEquiv`.
`σ ∈ G_{ℚ_p}` acts on the right through `Point.map σ`. -/
theorem exists_tate_comparison_curve (hp2 : p ≠ 2) {q : ℤ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hv : p ∣ q.valuation) :
    ∃ k : ℤ, ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃
        Submodule.torsionBy ℤ ((tateCurveAt (tateParam hq0)
          (norm_tateParam_lt_one hq0 hq1))⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
      (∀ t t', Φ (t + t') = Φ t + Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : ((tateCurveAt (tateParam hq0)
          (norm_tateParam_lt_one hq0 hq1))⁄(PadicAlgCl p)).toAffine.Point) =
          Point.map σ.toAlgHom (Φ t : ((tateCurveAt (tateParam hq0)
            (norm_tateParam_lt_one hq0 hq1))⁄(PadicAlgCl p)).toAffine.Point) := by
  obtain ⟨k, Φ, hΦ, hΦσ⟩ := exists_tate_comparison hϖ hp2 hq0 hq1 hv
  refine ⟨k, Φ.trans (tateTorsEquiv _ (norm_tateParam_lt_one hq0 hq1)), fun t t' ↦ ?_,
    fun σ t ↦ ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hΦ, tateTorsEquiv_mul]
  · rw [Equiv.trans_apply, Equiv.trans_apply, coe_tateTorsEquiv, coe_tateTorsEquiv, hΦσ,
      tateAlgClEquiv_tateGal]

end comparison

/-! ## The finite level: `E_q(L)[p]` for complete `L ⊆ K̄` containing `μ_p` and `q^{1/p}` -/

section finite

/-- `M^×/q^ℤ` for an extension `M` of `ℚ_p`. -/
abbrev UnitsModPeriod (q : ℚ_[p]ˣ) (M : Type*) [Field M] [Algebra ℚ_[p] M] : Type _ :=
  Mˣ ⧸ Subgroup.zpowers (Units.map (algebraMap ℚ_[p] M : ℚ_[p] →* M) q)

noncomputable instance (q : ℚ_[p]ˣ) (M : Type*) [Field M] [Algebra ℚ_[p] M] :
    CommGroup (UnitsModPeriod q M) :=
  QuotientGroup.Quotient.commGroup _

/-- **`E_q(M)[n] ≅ (M^×/q^ℤ)[n]`** for every complete extension `M` of `ℚ_p`: TauCeti's
uniformization `tateUniformizationBaseChangeEquiv` restricted to `n`-torsion. -/
noncomputable def tateTorsEquivOfComplete (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1) (M : Type*)
    [NormedField M] [NormedAlgebra ℚ_[p] M] [CompleteSpace M] [IsUltrametricDist M]
    [DecidableEq M] (n : ℕ) :
    Submodule.torsionBy ℤ (Additive (UnitsModPeriod q M)) (n : ℤ) ≃+
      Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄M).toAffine.Point (n : ℤ) where
  toFun t := ⟨tateUniformizationBaseChangeEquiv M q hq t, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 t.2,
      map_zero]⟩
  invFun P := ⟨(tateUniformizationBaseChangeEquiv M q hq).symm P, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 P.2,
      map_zero]⟩
  left_inv t := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  right_inv P := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  map_add' t t' := Subtype.ext (map_add _ _ _)

variable [DecidableEq (PadicAlgCl p)] (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1)
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [CompleteSpace L] [DecidableEq L]

omit [DecidableEq (PadicAlgCl p)] in
include hq in
theorem toAlgClUnits_zpow_eq_one (n : ℤ) (hn : toAlgClUnits q ^ n = 1) : n = 0 := by
  have hK := congrArg (fun u : (PadicAlgCl p)ˣ ↦ ‖(u : PadicAlgCl p)‖) hn
  simp only [Units.val_zpow_eq_zpow_val, val_toAlgClUnits, norm_zpow, Units.val_one,
    norm_one, PadicAlgCl.norm_extends] at hK
  exact (zpow_eq_one_iff_right₀ (norm_nonneg _) hq.ne).1 hK

/-- `μ_p ⊆ L`: a primitive `p`-th root `ζ ∈ L^×` as a root of unity. -/
noncomputable def rootOfUnityOf {ζ : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p) : rootsOfUnity p L :=
  ⟨ζ, (mem_rootsOfUnity p ζ).2 (Units.ext (by simpa using hζ.pow_eq_one))⟩

omit [DecidableEq (PadicAlgCl p)] [CompleteSpace L] [DecidableEq L] in
theorem isPrimitiveRoot_units_map_val {ζ : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p) :
    IsPrimitiveRoot ((Units.map (L.val : L →* PadicAlgCl p) ζ : (PadicAlgCl p)ˣ) :
      PadicAlgCl p) p :=
  hζ.map_of_injective L.val.injective

omit [DecidableEq (PadicAlgCl p)] [CompleteSpace L] [DecidableEq L] in
theorem units_map_val_pow_eq {β : Lˣ}
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) :
    Units.map (L.val : L →* PadicAlgCl p) β ^ p = toAlgClUnits q := by
  rw [← map_pow, hβ]
  exact Units.ext rfl

/-- **Coordinates on `E_q(L)[p]` from TauCeti's torsion API**: `(i, j) ↦ i [ζ] + j D_β`, with
`[ζ]` the root-of-unity point (`tateRootsOfUnityHom`) and `D_β` the division point of the chosen
root `β = q^{1/p}` (`tateDivisionPoint`). -/
noncomputable def curveCoord {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) (v : ZMod p × ZMod p) :
    Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point (p : ℤ) :=
  ⟨v.1.val • (tateRootsOfUnityHom L q hq p (.ofMul (rootOfUnityOf L hζ)) :
      ((tateCurveAt q hq)⁄L).toAffine.Point) +
    v.2.val • (tateDivisionPoint q hq p β hβ : ((tateCurveAt q hq)⁄L).toAffine.Point),
    (Submodule.torsionBy ℤ _ (p : ℤ)).add_mem
      (nsmul_mem (tateRootsOfUnityHom L q hq p (.ofMul (rootOfUnityOf L hζ))).2 _)
      (nsmul_mem (tateDivisionPoint q hq p β hβ).2 _)⟩

/-- **The coordinates match through `L ⊆ K̄`**: `L.val` sends `i [ζ] + j D_β` to the point of
`E_q(K̄)[p]` with Kummer coordinates `(i, j)`, i.e. to `ζ^i β^j mod q^ℤ` (`kummerCoord`). -/
theorem map_val_curveCoord {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) (v : ZMod p × ZMod p) :
    Point.map L.val (curveCoord q hq L hζ hβ v : ((tateCurveAt q hq)⁄L).toAffine.Point) =
      (tateTorsEquiv q hq ⟨kummerCoord (Units.map (L.val : L →* PadicAlgCl p) ζ)
        (Units.map (L.val : L →* PadicAlgCl p) β) q v,
        kummerCoord_mem (isPrimitiveRoot_units_map_val L hζ)
          (units_map_val_pow_eq q L hβ) v⟩ :
        ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point) := by
  rw [coe_tateTorsEquiv]
  show Point.map L.val (v.1.val • (tateRootsOfUnityHom L q hq p (.ofMul (rootOfUnityOf L hζ)) :
      ((tateCurveAt q hq)⁄L).toAffine.Point) +
    v.2.val • (tateDivisionPoint q hq p β hβ : ((tateCurveAt q hq)⁄L).toAffine.Point)) =
      (tateAlgClEquiv q hq ((QuotientGroup.mk (Units.map (L.val : L →* PadicAlgCl p) ζ) :
        TateQuot q) ^ v.1.val *
        (QuotientGroup.mk (Units.map (L.val : L →* PadicAlgCl p) β) : TateQuot q) ^ v.2.val)).toAdd
  rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, tateAlgClEquiv_mk,
    tateAlgClEquiv_mk, tateAlgClHom_units_map_val, tateAlgClHom_units_map_val, map_add,
    map_nsmul, map_nsmul, coe_tateRootsOfUnityHom, coe_tateDivisionPoint]
  rfl

omit [CompleteSpace L] in
/-- `L.val` maps `E_q(L)[p]` into `E_q(K̄)[p]`. -/
theorem map_val_mem_torsionBy (P : Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point
    (p : ℤ)) :
    Point.map L.val (P : ((tateCurveAt q hq)⁄L).toAffine.Point) ∈
      Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ) := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 P.2,
    map_zero]

/-- **`E_q(L)[p] ≅ E_q(K̄)[p]`** when `L` contains `μ_p` and a `p`-th root of `q`: the inclusion
`L ⊆ K̄` is a bijection on `p`-torsion (injective since `L → K̄` is; onto by the coordinates). -/
theorem bijective_map_val_torsionBy {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) :
    Function.Bijective (fun P : Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point
      (p : ℤ) ↦ (⟨Point.map L.val (P : ((tateCurveAt q hq)⁄L).toAffine.Point),
        map_val_mem_torsionBy q hq L P⟩ : Submodule.torsionBy ℤ
          ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ))) := by
  refine ⟨fun P P' h ↦ Subtype.ext (Point.map_injective L.val (congrArg Subtype.val h)),
    fun Q ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_kummerCoord_eq (isPrimitiveRoot_units_map_val L hζ)
    (units_map_val_pow_eq q L hβ) ((tateTorsEquiv q hq).symm Q).2
  refine ⟨curveCoord q hq L hζ hβ v, Subtype.ext ?_⟩
  show Point.map L.val (curveCoord q hq L hζ hβ v : ((tateCurveAt q hq)⁄L).toAffine.Point) = Q
  rw [map_val_curveCoord]
  have e : (⟨kummerCoord (Units.map (L.val : L →* PadicAlgCl p) ζ)
      (Units.map (L.val : L →* PadicAlgCl p) β) q v,
      kummerCoord_mem (isPrimitiveRoot_units_map_val L hζ)
        (units_map_val_pow_eq q L hβ) v⟩ : tateTors q) = (tateTorsEquiv q hq).symm Q :=
    Subtype.ext hv
  rw [e, Equiv.apply_symm_apply]

/-- **`E_q(L)[p] ≅ E_q(K̄)[p]`**, as an equivalence. -/
noncomputable def torsionValEquiv {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) :
    Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point (p : ℤ) ≃
      Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ) :=
  Equiv.ofBijective _ (bijective_map_val_torsionBy q hq L hζ hβ)

theorem coe_torsionValEquiv {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q)
    (P : Submodule.torsionBy ℤ ((tateCurveAt q hq)⁄L).toAffine.Point (p : ℤ)) :
    (torsionValEquiv q hq L hζ hβ P : ((tateCurveAt q hq)⁄(PadicAlgCl p)).toAffine.Point) =
      Point.map L.val (P : ((tateCurveAt q hq)⁄L).toAffine.Point) := rfl

/-- **The curve coordinates are bijective**: `(i, j) ↦ i [ζ] + j D_β` is a bijection
`(ℤ/p)² ≃ E_q(L)[p]` (through `L ⊆ K̄` it is `kummerCoord`, which is bijective). -/
theorem curveCoord_bijective {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) q) :
    Function.Bijective (curveCoord q hq L hζ hβ) := by
  refine ⟨fun v w h ↦ ?_, fun P ↦ ?_⟩
  · have h' : Point.map L.val (curveCoord q hq L hζ hβ v : ((tateCurveAt q hq)⁄L).toAffine.Point)
        = Point.map L.val (curveCoord q hq L hζ hβ w : ((tateCurveAt q hq)⁄L).toAffine.Point) := by
      rw [h]
    rw [map_val_curveCoord, map_val_curveCoord] at h'
    exact kummerCoord_injective (isPrimitiveRoot_units_map_val L hζ)
      (units_map_val_pow_eq q L hβ) (toAlgClUnits_zpow_eq_one q hq)
      (congrArg Subtype.val ((tateTorsEquiv q hq).injective (Subtype.ext h')))
  · obtain ⟨v, hv⟩ := exists_kummerCoord_eq (isPrimitiveRoot_units_map_val L hζ)
      (units_map_val_pow_eq q L hβ) ((tateTorsEquiv q hq).symm
        (torsionValEquiv q hq L hζ hβ P)).2
    refine ⟨v, (torsionValEquiv q hq L hζ hβ).injective (Subtype.ext ?_)⟩
    rw [coe_torsionValEquiv, map_val_curveCoord]
    have e : (⟨kummerCoord (Units.map (L.val : L →* PadicAlgCl p) ζ)
        (Units.map (L.val : L →* PadicAlgCl p) β) q v,
        kummerCoord_mem (isPrimitiveRoot_units_map_val L hζ)
          (units_map_val_pow_eq q L hβ) v⟩ : tateTors q) =
        (tateTorsEquiv q hq).symm (torsionValEquiv q hq L hζ hβ P) :=
      Subtype.ext hv
    rw [e, Equiv.apply_symm_apply]

omit [CompleteSpace L] in
/-- **Restriction to a normal `L`**: `σ|_L` on `E_q(L)` is `σ` on `E_q(K̄)` through `L ⊆ K̄`. -/
theorem map_val_map_restrictNormal [Normal ℚ_[p] L] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (P : ((tateCurveAt q hq)⁄L).toAffine.Point) :
    Point.map L.val (Point.map (AlgEquiv.restrictNormal σ L).toAlgHom P) =
      Point.map σ.toAlgHom (Point.map L.val P) := by
  have h : L.val.comp (AlgEquiv.restrictNormal σ L).toAlgHom = σ.toAlgHom.comp L.val := by
    ext x
    exact AlgEquiv.restrictNormal_apply L σ x
  rw [Point.map_map, Point.map_map, h]

end finite

/-! ## The comparison at a finite level -/

section comparisonFinite

variable [DecidableEq (PadicAlgCl p)] {ϖ : 𝒪[PadicAlgCl p]}
  (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

include hϖ in
/-- **`T*(M(1, 1, 1, −k)) ≅ E_q(L)[p]` for every complete normal `L ⊆ K̄` containing `μ_p` and
`q^{1/p}`**, with `σ ∈ G_{ℚ_p}` acting on `E_q(L)` through its restriction `σ|_L`. -/
theorem exists_tate_comparison_finite (hp2 : p ≠ 2) {q : ℤ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hv : p ∣ q.valuation) (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [CompleteSpace L]
    [DecidableEq L] [Normal ℚ_[p] L] {ζ β : Lˣ} (hζ : IsPrimitiveRoot (ζ : L) p)
    (hβ : β ^ p = Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) (tateParam hq0)) :
    ∃ k : ℤ, ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃
        Submodule.torsionBy ℤ
          ((tateCurveAt (tateParam hq0) (norm_tateParam_lt_one hq0 hq1))⁄L).toAffine.Point
          (p : ℤ),
      (∀ t t', Φ (t + t') = Φ t + Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : ((tateCurveAt (tateParam hq0)
          (norm_tateParam_lt_one hq0 hq1))⁄L).toAffine.Point) =
          Point.map (AlgEquiv.restrictNormal σ L).toAlgHom (Φ t : ((tateCurveAt (tateParam hq0)
            (norm_tateParam_lt_one hq0 hq1))⁄L).toAffine.Point) := by
  obtain ⟨k, Φ, hΦ, hΦσ⟩ := exists_tate_comparison_curve hϖ hp2 hq0 hq1 hv
  set e := torsionValEquiv _ (norm_tateParam_lt_one hq0 hq1) L hζ hβ
  have he (P) : (e P : ((tateCurveAt (tateParam hq0)
      (norm_tateParam_lt_one hq0 hq1))⁄(PadicAlgCl p)).toAffine.Point) =
      Point.map L.val (P : ((tateCurveAt (tateParam hq0)
        (norm_tateParam_lt_one hq0 hq1))⁄L).toAffine.Point) := rfl
  have he' (X) : Point.map L.val (e.symm X : ((tateCurveAt (tateParam hq0)
      (norm_tateParam_lt_one hq0 hq1))⁄L).toAffine.Point) = X := by
    rw [← he, Equiv.apply_symm_apply]
  refine ⟨k, Φ.trans e.symm, fun t t' ↦ ?_, fun σ t ↦ ?_⟩
  · refine e.injective (Subtype.ext ?_)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hΦ, Submodule.coe_add, he, map_add,
      he']
  · refine Point.map_injective L.val ?_
    rw [map_val_map_restrictNormal]
    simp only [Equiv.trans_apply, he', hΦσ]

end comparisonFinite

/-! ## The splitting field `ℚ_p(μ_p, q^{1/p})` -/

section tateField

open Polynomial

/-- **`ℚ_p(μ_p, q^{1/p})`**, the splitting field of `X^p − q` in `K̄`. -/
noncomputable def tateField (q : ℚ_[p]ˣ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] ((X ^ p - C (q : ℚ_[p])).rootSet (PadicAlgCl p))

instance (q : ℚ_[p]ˣ) : IsSplittingField ℚ_[p] (tateField q) (X ^ p - C (q : ℚ_[p])) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance (q : ℚ_[p]ˣ) : Normal ℚ_[p] (tateField q) :=
  Normal.of_isSplittingField (X ^ p - C (q : ℚ_[p]))

instance (q : ℚ_[p]ˣ) : FiniteDimensional ℚ_[p] (tateField q) :=
  IsSplittingField.finiteDimensional _ (X ^ p - C (q : ℚ_[p]))

instance (q : ℚ_[p]ˣ) : CompleteSpace (tateField q) :=
  completeSpace_of_finiteDimensional _

theorem mem_tateField_of_pow_eq (q : ℚ_[p]ˣ) {x : PadicAlgCl p}
    (hx : x ^ p = algebraMap ℚ_[p] (PadicAlgCl p) q) : x ∈ tateField q := by
  refine IntermediateField.subset_adjoin _ _ ((mem_rootSet).2 ⟨X_pow_sub_C_ne_zero hp.out.pos _,
    ?_⟩)
  simp [hx]

/-- **`ℚ_p(μ_p, q^{1/p})` contains `μ_p` and `q^{1/p}`**: the witnesses for
`exists_tate_comparison_finite`. -/
theorem exists_tateField_roots (q : ℚ_[p]ˣ) :
    ∃ ζ β : (tateField q)ˣ, IsPrimitiveRoot (ζ : tateField q) p ∧
      β ^ p = Units.map (algebraMap ℚ_[p] (tateField q) : ℚ_[p] →* tateField q) q := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (PadicAlgCl p) q)
    hp.out.pos
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) p
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hb
    exact q.ne_zero hb
  have hbL : b ∈ tateField q := mem_tateField_of_pow_eq q hb
  have hzbL : z * b ∈ tateField q := mem_tateField_of_pow_eq q (by rw [mul_pow, hz.pow_eq_one,
    one_mul, hb])
  have hzL : z ∈ tateField q := by
    have := (tateField q).div_mem hzbL hbL
    rwa [mul_div_cancel_right₀ _ hb0] at this
  have hz0 : z ≠ 0 := hz.ne_zero hp.out.ne_zero
  refine ⟨Units.mk0 ⟨z, hzL⟩ (fun h ↦ hz0 (congrArg Subtype.val h)),
    Units.mk0 ⟨b, hbL⟩ (fun h ↦ hb0 (congrArg Subtype.val h)), ?_, ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := (tateField q).val)
      (tateField q).val.injective).1 hz
  · exact Units.ext (Subtype.ext (by simpa using hb))

variable [DecidableEq (PadicAlgCl p)] {ϖ : 𝒪[PadicAlgCl p]}
  (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

include hϖ in
/-- **`E_q[p]` over `ℚ_p(μ_p, q^{1/p})`**: `T*(M(1, 1, 1, −k)) ≅ E_q(ℚ_p(μ_p, q^{1/p}))[p]`,
`G_{ℚ_p}` acting through `Gal(ℚ_p(μ_p, q^{1/p})/ℚ_p)` by restriction. -/
theorem exists_tate_comparison_tateField (hp2 : p ≠ 2) {q : ℤ_[p]} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hv : p ∣ q.valuation) [DecidableEq (tateField (tateParam hq0))] :
    ∃ k : ℤ, ∃ Φ : (extModule 1 le_rfl (1 : ZMod p) 1 (-(k : ZMod p)) ⟶ crisPeriod hϖ) ≃
        Submodule.torsionBy ℤ ((tateCurveAt (tateParam hq0)
          (norm_tateParam_lt_one hq0 hq1))⁄(tateField (tateParam hq0))).toAffine.Point (p : ℤ),
      (∀ t t', Φ (t + t') = Φ t + Φ t') ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
        (Φ (t ≫ crisPeriodGal σ hϖ) : ((tateCurveAt (tateParam hq0)
          (norm_tateParam_lt_one hq0 hq1))⁄(tateField (tateParam hq0))).toAffine.Point) =
          Point.map (AlgEquiv.restrictNormal σ (tateField (tateParam hq0))).toAlgHom
            (Φ t : ((tateCurveAt (tateParam hq0)
              (norm_tateParam_lt_one hq0 hq1))⁄(tateField (tateParam hq0))).toAffine.Point) := by
  obtain ⟨ζ, β, hζ, hβ⟩ := exists_tateField_roots (tateParam hq0)
  exact exists_tate_comparison_finite hϖ hp2 hq0 hq1 hv _ hζ hβ

end tateField

/-! ## The split direction: `p ∣ k` -/

section splitDirection

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖO : O}

open TauTrack.S73.RibetWalk IsLocalRing
open scoped Matrix

include hϖ in
/-- **The bridge for a split class**: if the reduction of `σ` is `tateTors q` through `Ψ`, and
`tateTors q ≅ T*(M(1, 1, 1, c))` with `c = 0`, the reduction splits: `extFst` onto `M_0(1)`
satisfies `FLSplit`'s hypotheses, and `resSplit_of_flComparison` applies. -/
theorem resSplit_of_tateTors_of_c_eq_zero (hϖO : Irreducible ϖO) {H : Type*} [Monoid H]
    (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc' : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    {q : ℚ_[p]ˣ} {c : ZMod p} (hc : c = 0)
    (Φ : (extModule 1 le_rfl (1 : ZMod p) 1 c ⟶ crisPeriod hϖ) ≃ tateTors q)
    (hΦ : ∀ t t', Φ (t + t') = Φ t * Φ t')
    (hΦσ : ∀ (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) t,
      (Φ (t ≫ crisPeriodGal τ hϖ) : TateQuot q) = tateGal τ q (Φ t : TateQuot q))
    (Ψ : (Fin 2 → ResidueField O) ≃ tateTors q) (hΨ : ∀ v w, Ψ (v + w) = Ψ v * Ψ w)
    (hΨσ : ∀ h v, (Ψ ((σ h).map (residue O) *ᵥ v) : TateQuot q) =
      tateGal (κ h) q (Ψ v : TateQuot q)) :
    ResSplit σ := by
  subst hc
  have h2 := hp.out.two_le
  refine resSplit_of_flComparison hϖ hϖO σ hc' hk κ (u := (1 : ZMod p)) one_ne_zero (j := 0)
    (by omega) (extFst (j := 1) le_rfl (1 : ZMod p) 1) (extFst_surj le_rfl 1 1)
    (extFst_ker le_rfl 1 1) (Ψ.trans Φ.symm) (fun v w ↦ ?_) (fun h v ↦ ?_)
  · show Φ.symm (Ψ (v + w)) = Φ.symm (Ψ v) + Φ.symm (Ψ w)
    apply Φ.injective
    rw [hΦ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hΨ]
  · show Φ.symm (Ψ ((σ h).map (residue O) *ᵥ v)) = Φ.symm (Ψ v) ≫ crisPeriodGal (κ h) hϖ
    apply Φ.injective
    refine Subtype.ext ?_
    rw [Equiv.apply_symm_apply, hΦσ, Equiv.apply_symm_apply, hΨσ]

include hϖ in
/-- **The split direction** (`p ∣ k`): if the reduction of `σ` is `E_q[p]` for
`q = (1 + pk) γ^p` with `p ∣ k`, it splits. The Fontaine–Laffaille class `−k` vanishes, so `Φ` of
`exists_tate_comparison_of_eq` lands on the split extension. -/
theorem resSplit_of_tateComparison (hp2 : p ≠ 2) (hϖO : Irreducible ϖO) {H : Type*}
    [Monoid H] (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc' : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    {k : ℤ} {q γ : ℚ_[p]ˣ} (hq : q = onePK k * γ ^ p)
    (hq1 : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0) (hkp : (k : ZMod p) = 0)
    (Ψ : (Fin 2 → ResidueField O) ≃ tateTors q) (hΨ : ∀ v w, Ψ (v + w) = Ψ v * Ψ w)
    (hΨσ : ∀ h v, (Ψ ((σ h).map (residue O) *ᵥ v) : TateQuot q) =
      tateGal (κ h) q (Ψ v : TateQuot q)) :
    ResSplit σ := by
  obtain ⟨Φ, hΦ, hΦσ⟩ := exists_tate_comparison_of_eq hϖ hp2 hq hq1
  exact resSplit_of_tateTors_of_c_eq_zero hϖ hϖO σ hc' hk κ (by rw [hkp, neg_zero]) Φ hΦ hΦσ Ψ
    hΨ hΨσ

include hϖ in
/-- **Split iff `p ∣ k`**: for a residually upper-triangular `σ` whose reduction is `E_q[p]`
(`q = (1 + pk) γ^p`) along `κ` reaching all of inertia, the reduction splits exactly when the
Kummer class `−k mod p` of `q` vanishes. -/
theorem resSplit_iff_of_tateComparison (hp2 : p ≠ 2) (hϖO : Irreducible ϖO) {H : Type*}
    [Monoid H] (σ : H →* Matrix (Fin 2) (Fin 2) O) (hc' : ∀ h, ϖO ∣ σ h 1 0)
    (hk : Nat.card (ResidueField O) = p) (κ : H →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hκ : ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, τ ∈ inertiaSubgroup ℚ_[p] → ∃ h, κ h = τ)
    {k : ℤ} {q γ : ℚ_[p]ˣ} (hq : q = onePK k * γ ^ p)
    (hq1 : ∀ n : ℤ, toAlgClUnits q ^ n = 1 → n = 0)
    (Ψ : (Fin 2 → ResidueField O) ≃ tateTors q) (hΨ : ∀ v w, Ψ (v + w) = Ψ v * Ψ w)
    (hΨσ : ∀ h v, (Ψ ((σ h).map (residue O) *ᵥ v) : TateQuot q) =
      tateGal (κ h) q (Ψ v : TateQuot q)) :
    ResSplit σ ↔ (k : ZMod p) = 0 :=
  ⟨fun hs ↦ by_contra fun hkp ↦
      not_resSplit_of_tateComparison hϖ hp2 hϖO σ hc' hk κ hκ hq hq1 hkp Ψ hΨ hΨσ hs,
    fun hkp ↦ resSplit_of_tateComparison hϖ hp2 hϖO σ hc' hk κ hq hq1 hkp Ψ hΨ hΨσ⟩

end splitDirection

end TauTrack.FontaineLaffaille
