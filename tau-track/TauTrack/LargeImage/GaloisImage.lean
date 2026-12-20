module

public import TauTrack.LargeImage.Semistable
public import TauTrack.LargeImage.TateTransvection
public import TauTrack.LargeImage.Transvection
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Large image for semistable `E/ℚ`

Let `W/ℤ` be semistable (`Δ ≠ 0`, `gcd(c₄, Δ) = 1`) and `p` an odd prime. The Galois action on
`E[p] = E(ℚ̄)[p]` is the representation `galRep : G_ℚ → GL(E[p])` (TauCeti's
`torsionGaloisAction`, made `𝔽_p`-linear). It is **onto** `GL(E[p])` (`galRep_surjective`), and so
every additive automorphism of `E[p]` is the action of some `σ ∈ G_ℚ`
(`exists_gal_eq_addEquiv`), as soon as

* some prime `ℓ ∤ pΔ` has `a_ℓ ≢ 1 + ℓ (mod p)`: then `E[p]` has no stable line, by the
  semistable criterion `trace_congr` (`galRep_irreducible`);
* some prime `r ∣ Δ` has `p ∤ v_r(Δ)`: then inertia at `r` contains a transvection, by the Tate
  curve (`exists_galRep_transvection`, from `exists_inertia_transvection`). Here `r = p` is
  allowed: the transvection is then wild.

The determinant of `galRep` is the cyclotomic character `ω` (`det_galRep`), by the Galois
equivariance of the Weil pairing: `e(σP, σQ) = ω(σ) • e(P, Q)`, and for a left-separating
alternating form on a rank-two module the multiplier is the determinant (TauCeti's
`LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft`). And `ω` is
onto `𝔽_p^×` (`omegaG_surjective`), since `Φ_p` is irreducible over `ℚ`. Transvection.lean's
`eq_top_of_transvection` then gives `GL(E[p])`.

The torsion type is TauCeti's `AddSubgroup.torsionBy ((E⁄ℚ̄).toAffine.Point) p` with its
`ZMod p`-module `TauCeti.Isogeny.pointTorsionModule`, the domain of the Weil pairing
`TauCeti.Isogeny.weilPairing`; TauCeti's `WeierstrassCurve.TorsionCoeff p` is the same group over
the separable closure `ℚˢ`.

Classical: Serre, Invent. Math. 15 (1972), §5.4, Prop. 21.
-/

@[expose] public section

open TauCeti WeierstrassCurve ValuativeRel
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius TauTrack.FontaineLaffaille

local notation "Qbar" => AlgebraicClosure ℚ

/-! ### The representation on `E[p]` -/

/-- `E[p](ℚ̄)`, a `ZMod p`-module through `TauCeti.Isogeny.pointTorsionModule`. -/
noncomputable abbrev torsQ (E : WeierstrassCurve ℚ) (p : ℕ) :=
  AddSubgroup.torsionBy ((E⁄Qbar).toAffine.Point) (p : ℤ)

/-- **The mod-`p` representation** `ρ̄_{E,p} : G_ℚ → GL(E[p])`. -/
noncomputable def galRep (E : WeierstrassCurve ℚ) (p : ℕ) :
    Gal(Qbar/ℚ) →* (torsQ E p ≃ₗ[ZMod p] torsQ E p) where
  toFun σ := (Multiplicative.toAdd (E.torsionGaloisAction (p : ℤ) σ)).toLinearEquiv
    fun c x ↦ ZMod.map_smul _ c x
  map_one' := LinearEquiv.ext fun x ↦ by simp
  map_mul' σ τ := LinearEquiv.ext fun x ↦ by simp [AddAut.add_apply]

theorem galRep_apply_coe (E : WeierstrassCurve ℚ) (p : ℕ) (σ : Gal(Qbar/ℚ)) (x : torsQ E p) :
    ((galRep E p σ x : torsQ E p) : (E⁄Qbar).toAffine.Point) =
      Affine.Point.map σ.toAlgHom (x : (E⁄Qbar).toAffine.Point) := by
  simp [galRep, torsionGaloisAction_apply_coe, pointGaloisAction_apply]

theorem natCard_torsionBy {K : Type*} [Field K] [IsSepClosed K] (W' : WeierstrassCurve K)
    [W'.IsElliptic] {p : ℕ} (hN : (p : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W'.toAffine.Point (p : ℤ)) = p ^ 2 := by
  obtain ⟨e⟩ := torsion_addEquiv_prod W' p hN
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The determinant is `ω` -/

theorem omegaG_surjective : Function.Surjective (omegaG p) := by
  intro u
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := Qbar) (n := p)
  set n := (u : ZMod p).val
  have hζn : IsPrimitiveRoot (ζ ^ n) p := hζ.pow_of_coprime n (ZMod.val_coe_unit_coprime u)
  have hmin : minpoly ℚ (ζ ^ n) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζn hp.out.pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ hp.out.pos]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) Qbar).1 hmin
  replace hσ : σ ζ = ζ ^ n := hσ
  refine ⟨σ, Units.ext (ZMod.val_injective p ?_)⟩
  refine hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← omegaG_spec σ hζ.pow_eq_one, hσ]

/-- `σ` on `μ_p`, written additively, is multiplication by `ω(σ)`. -/
theorem ofMul_restrictRootsOfUnity (σ : Gal(Qbar/ℚ)) (ζ : rootsOfUnity p Qbar) :
    Additive.ofMul (restrictRootsOfUnity σ p ζ) =
      ((omegaG p σ : (ZMod p)ˣ) : ZMod p) • Additive.ofMul ζ := by
  have hζ : ((ζ : Qbarˣ) : Qbar) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity p _).1 ζ.2, Units.val_one]
  have h1 : restrictRootsOfUnity σ p ζ = ζ ^ ((omegaG p σ : (ZMod p)ˣ) : ZMod p).val := by
    refine Subtype.ext (Units.ext ?_)
    rw [restrictRootsOfUnity_coe_apply]
    simpa using omegaG_spec σ hζ
  rw [h1, ofMul_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- **`det ρ̄_{E,p} = ω`**, by the Galois equivariance of the Weil pairing and TauCeti's rank-two
law `LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft`. -/
theorem det_galRep (E : WeierstrassCurve ℚ) [E.IsElliptic] (σ : Gal(Qbar/ℚ)) :
    LinearEquiv.det (galRep E p σ) = omegaG p σ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hN : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨b⟩ := nonempty_basis_torsionBy (E⁄Qbar) p hN
  refine Units.ext ?_
  rw [LinearEquiv.coe_det]
  refine LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft b
    (Isogeny.isAlt_weilPairingBilin _ p hN) (Isogeny.separatingLeft_weilPairingBilin _ p hN) ?_
  ext S T
  rw [LinearMap.compl₁₂_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Isogeny.weilPairingBilin_apply, Isogeny.weilPairingBilin_apply,
    ← ofMul_toMul (Isogeny.weilPairing (E⁄Qbar) p hN S T), ← ofMul_restrictRootsOfUnity,
    ← weilPairing_torsionGaloisAction E p hN σ]
  rfl

/-! ### Irreducibility and a transvection -/

variable (W : WeierstrassCurve ℤ)

theorem isElliptic_Q (hΔ0 : W.Δ ≠ 0) : (W⁄ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, eq_intCast]
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hΔ0)

/-- **No stable line** in `E[p]` when `a_ℓ ≢ 1 + ℓ (mod p)` for one prime `ℓ ∤ pΔ`. -/
theorem galRep_irreducible (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (hΔℓ : ¬ (ℓ : ℤ) ∣ W.Δ)
    (htr : ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + ℓ) (v : torsQ (W⁄ℚ) p) (hv : v ≠ 0) :
    ∃ k ∈ (galRep (W⁄ℚ) p).range, k v ∉ Submodule.span (ZMod p) {v} := by
  by_contra hcon
  push Not at hcon
  set P : ((W⁄ℚ)⁄Qbar).toAffine.Point := (v : ((W⁄ℚ)⁄Qbar).toAffine.Point)
  have hstab : ∀ σ : Gal(Qbar/ℚ), Affine.Point.map σ.toAlgHom P ∈ AddSubgroup.zmultiples P := by
    intro σ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hcon _ ⟨σ, rfl⟩)
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨(c.val : ℤ), ?_⟩
    have hcv : c • v = c.val • v := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [← galRep_apply_coe, ← hc, hcv, natCast_zsmul]
    rfl
  have hP : p • P = 0 := AddSubgroup.torsionBy.nsmul_iff.1 v.2
  have hP0 : P ≠ 0 := fun h ↦ hv (Subtype.ext h)
  exact htr (trace_congr hstab hP hP0 hp2 hΔ0 hcop hℓp hΔℓ)

theorem locPt_sub {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*} [CommRing R]
    [Algebra R (AlgebraicClosure ℚ_[ℓ])] {E : WeierstrassCurve ℚ} {V : WeierstrassCurve R}
    (h : E⁄(AlgebraicClosure ℚ_[ℓ]) = V⁄(AlgebraicClosure ℚ_[ℓ])) (P Q : (E⁄Qbar).toAffine.Point) :
    locPt h (P - Q) = locPt h P - locPt h Q := by
  rw [locPt, locPt, locPt, map_sub, map_sub]

/-- **A transvection in the image**, from inertia at a multiplicative prime `r` with
`p ∤ v_r(Δ)` (`r = p` allowed). -/
theorem exists_galRep_transvection (hΔ0 : W.Δ ≠ 0) {r : ℕ} [Fact r.Prime]
    (hΔr : (r : ℤ) ∣ W.Δ) (hc : ¬ (r : ℤ) ∣ W.c₄) (hv : ¬ p ∣ padicValInt r W.Δ) :
    ∃ σ : Gal(Qbar/ℚ), (∀ v, galRep (W⁄ℚ) p σ (galRep (W⁄ℚ) p σ v - v) =
      galRep (W⁄ℚ) p σ v - v) ∧ ∃ v, galRep (W⁄ℚ) p σ v ≠ v := by
  obtain ⟨τ, hτ, hun, Q, hQp, hQ⟩ := exists_inertia_transvection (p := p) W hΔ0 hΔr hc hv
  have h := bcQ_padic W r
  have hg (X : ((W⁄ℚ)⁄Qbar).toAffine.Point) :=
    locPt_map_glob h τ τ.toAlgHom (fun _ ↦ rfl) X
  refine ⟨glob τ, fun v ↦ Subtype.ext (locPt_injective h ?_), ?_⟩
  · simp only [galRep_apply_coe, AddSubgroup.coe_sub]
    rw [hg, locPt_sub, hg]
    exact hun _ (locPt_p h (AddSubgroup.torsionBy.nsmul_iff.1 v.2))
  -- `locPt` is a bijection `E(ℚ̄)[p] → E(ℚ̄_r)[p]`
  have := isElliptic_Q W hΔ0
  have := isElliptic_int (ℓ := r) W hΔ0
  let f : torsQ (W⁄ℚ) p → AddSubgroup.torsionBy
      ((W⁄ℚ_[r])⁄(PadicAlgCl r)).toAffine.Point (p : ℤ) := fun v ↦
    ⟨locPt h v, AddSubgroup.torsionBy.nsmul_iff.2
      (locPt_p h (AddSubgroup.torsionBy.nsmul_iff.1 v.2))⟩
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (locPt_injective h (congrArg Subtype.val hxy))
  have hcard1 := natCard_torsionBy (p := p) ((W⁄ℚ)⁄Qbar) (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hcard2 := natCard_torsionBy (p := p) ((W⁄ℚ_[r])⁄(PadicAlgCl r))
    (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have : Finite (AddSubgroup.torsionBy ((W⁄ℚ_[r])⁄(PadicAlgCl r)).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero 2 hp.out.ne_zero)
  obtain ⟨v, hfv⟩ := (hf.bijective_of_nat_card_le (by rw [hcard1, hcard2])).2
    ⟨Q, AddSubgroup.torsionBy.nsmul_iff.2 hQp⟩
  have hv : locPt h (v : ((W⁄ℚ)⁄Qbar).toAffine.Point) = Q := congrArg Subtype.val hfv
  refine ⟨v, fun hfix ↦ hQ ?_⟩
  rw [← hv, ← hg, ← galRep_apply_coe, hfix]

/-! ### Surjectivity -/

/-- **`ρ̄_{E,p}` is onto `GL(E[p])`** for semistable `E/ℚ` and odd `p`, given a prime `ℓ ∤ pΔ`
with `a_ℓ ≢ 1 + ℓ (mod p)` and a prime `r ∣ Δ` with `p ∤ v_r(Δ)`. -/
theorem galRep_surjective (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (hΔℓ : ¬ (ℓ : ℤ) ∣ W.Δ)
    (htr : ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + ℓ)
    {r : ℕ} [Fact r.Prime] (hΔr : (r : ℤ) ∣ W.Δ) (hv : ¬ p ∣ padicValInt r W.Δ) :
    Function.Surjective (galRep (W⁄ℚ) p) := by
  have := isElliptic_Q W hΔ0
  have hN : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨b⟩ := nonempty_basis_torsionBy ((W⁄ℚ)⁄Qbar) p hN
  have h2 : Module.finrank (ZMod p) (torsQ (W⁄ℚ) p) = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨σ, ht2, ht1⟩ := exists_galRep_transvection (p := p) W hΔ0 hΔr
    (not_dvd_c₄ W hcop hΔr) hv
  have hH := eq_top_of_transvection h2 (galRep (W⁄ℚ) p).range
    (galRep_irreducible W hp2 hΔ0 hcop hℓp hΔℓ htr) ⟨σ, rfl⟩ ht2 ht1 fun u ↦ by
      obtain ⟨τ, hτ⟩ := omegaG_surjective (p := p) u
      exact ⟨galRep (W⁄ℚ) p τ, ⟨τ, rfl⟩, by rw [det_galRep, hτ]⟩
  exact MonoidHom.range_eq_top.1 hH

/-- **Every additive automorphism of `E[p]` is the action of some `σ ∈ G_ℚ`**, under the
hypotheses of `galRep_surjective`. The torsion is TauCeti's `AddSubgroup.torsionBy` of
`(E⁄ℚ̄).toAffine.Point`; TauCeti's `WeierstrassCurve.TorsionCoeff p` is the same group over `ℚˢ`. -/
theorem exists_gal_eq_addEquiv (hp2 : p ≠ 2) (hΔ0 : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (hΔℓ : ¬ (ℓ : ℤ) ∣ W.Δ)
    (htr : ((W⁄(ZMod ℓ)).frobeniusTrace : ZMod p) ≠ 1 + ℓ)
    {r : ℕ} [Fact r.Prime] (hΔr : (r : ℤ) ∣ W.Δ) (hv : ¬ p ∣ padicValInt r W.Δ)
    (A : torsQ (W⁄ℚ) p ≃+ torsQ (W⁄ℚ) p) :
    ∃ σ : Gal(Qbar/ℚ), ∀ P : torsQ (W⁄ℚ) p,
      Affine.Point.map σ.toAlgHom (P : ((W⁄ℚ)⁄Qbar).toAffine.Point) = A P := by
  obtain ⟨σ, hσ⟩ := galRep_surjective W hp2 hΔ0 hcop hℓp hΔℓ htr hΔr hv
    (A.toLinearEquiv fun c x ↦ ZMod.map_smul A c x)
  refine ⟨σ, fun P ↦ ?_⟩
  rw [← galRep_apply_coe, hσ]
  rfl

end TauTrack.LargeImage
