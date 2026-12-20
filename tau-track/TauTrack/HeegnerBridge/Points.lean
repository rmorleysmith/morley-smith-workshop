module

public import TauTrack.HeegnerBridge.Bridge

/-!
# Heegner points on the curve and the norm relation

For a modular bridge `B : ModularBridge N W` to an elliptic curve `W/ℚ`:

* `B.point … c ∈ W(K[f])` is the Heegner point for the class `c ∈ Pic(O_f)`, with
  `σ_g • B.point c = B.point (g ⋆ c)` (`ModularBridge.artin_smul_point`): condition (S1) of a ring
  class Heegner system with the Galois action;
* `B.pointC τ ∈ W(ℂ)` is the complex point of the parametrisation; it depends only on the class
  at Heegner points (`ModularBridge.pointC_eq`);
* **the norm relation in `W(ℂ)`** (`ModularBridge.sum_pointC_fibre`): if the parametrisation
  intertwines the Hecke correspondence `T_q` with multiplication by `a`, then for `q ∤ fN` inert
  in `K`

    `∑_{c' ↦ c} P(τ_{c'}) = a • P(τ_c)`,

  the sum over the classes of `Pic(O_{fq})` above `c ∈ Pic(O_f)`, that is over a Galois orbit
  under `Gal(K[fq]/K[f])`. This is condition (S2) read in `W(ℂ)`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open scoped MatrixGroups Manifold Classical

noncomputable section

namespace TauTrack.HeegnerBridge

variable {N : ℕ} [Fact N.Prime] [NeZero N]
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

/-! ## Hecke sums of functions that depend on the class only -/

/-- **The Hecke orbit is the Galois orbit**, for values in any commutative monoid: if `Φ` takes
the same value at all Heegner points of each class of `Pic(O_{fq})`, then the sum of `Φ` over the
Hecke orbit of a Heegner point for `c ∈ Pic(O_f)` is the sum over the classes above `c`. -/
theorem sum_hecke_eq_sum_heegnerTau {q : ℕ} [Fact q.Prime]
    [Fintype (Pic (intAddMulOrder K (f * q)))] (hqf : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) {M : Type*} [AddCommMonoid M] (Φ : ℍ → M)
    (hΦ : ∀ (c' : Pic (intAddMulOrder K (f * q))) (τ τ' : ℍ),
      IsHeegnerPoint hK ψ H (f * q) hNfq c' τ → IsHeegnerPoint hK ψ H (f * q) hNfq c' τ' →
        Φ τ = Φ τ') :
    ∑ A ∈ primitiveReps (q : ℤ),
        Φ (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
      ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        Φ (heegnerTau hK ψ H (f * q) hNfq c') := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hker := natCard_ker_mapPic_of_inert hK f hqf hinert hunit
  have hex : ∀ A : FixedDetMatrix (Fin 2) ℤ (q : ℤ), A ∈ primitiveReps (q : ℤ) →
      ∃ c' : Pic (intAddMulOrder K (f * q)), (conductorOrderHom hK f q).mapPic c' = c ∧
        IsHeegnerPoint hK ψ H (f * q) hNfq c' (toGLReal hq0 A • τ) := fun A hA ↦
    hecke_orbit_isHeegnerPoint hK ψ H f hqf hinert hNf hNfq hunit hnd c hτ A
      (mem_primitiveReps.mp hA).1.1
  set g : FixedDetMatrix (Fin 2) ℤ (q : ℤ) → Pic (intAddMulOrder K (f * q)) := fun A ↦
    if hA : A ∈ primitiveReps (q : ℤ) then (hex A hA).choose else 1 with hg
  have hgspec : ∀ A (hA : A ∈ primitiveReps (q : ℤ)),
      (conductorOrderHom hK f q).mapPic (g A) = c ∧
        IsHeegnerPoint hK ψ H (f * q) hNfq (g A) (toGLReal hq0 A • τ) := fun A hA ↦ by
    simp only [hg, hA, ↓reduceDIte]
    exact (hex A hA).choose_spec
  have hnodup : ((primitiveReps (q : ℤ)).val.map fun A ↦ j (toGLReal hq0 A • τ)).Nodup := by
    have h := (nodup_roots_modularPolyAt_jPic hK ψ f (p := q) c ∅ (by simp)
      (by rw [hker]; simp)).1
    rw [← hτ.1, modularPolyAt_j hq, roots_cyclicIsogenyPolynomial] at h
    exact h
  have hinj : Set.InjOn g (primitiveReps (q : ℤ)) := by
    intro A hA B hB hAB
    refine Multiset.inj_on_of_nodup_map hnodup A hA B hB ?_
    rw [(hgspec A hA).2.1, (hgspec B hB).2.1, hAB]
  have himg : (primitiveReps (q : ℤ)).image g =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hc'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgspec A hA).1⟩
    · rw [card_fibre_mapPic, hker, Finset.card_image_of_injOn hinj, card_primitiveReps hq]
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  exact hΦ (g A) _ _ (hgspec A hA).2 (heegnerTau_spec hK ψ H (f * q) hNfq (g A))

/-! ## Points -/

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (B : ModularBridge N W)

instance isElliptic_baseChange (A : Type*) [CommRing A] [Algebra ℚ A] : (W⁄A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap ℚ A)).IsElliptic

instance isElliptic_baseChange₂ (A L : Type*) [CommRing A] [Algebra ℚ A] [CommRing L]
    [Algebra A L] : ((W⁄A)⁄L).IsElliptic :=
  inferInstanceAs ((W⁄A).map (algebraMap A L)).IsElliptic

/-- The complex point `(x(τ), y(τ))` of the parametrisation. -/
def ModularBridge.pointC (τ : ℍ) : (W⁄ℂ).toAffine.Point :=
  .some (B.x τ) (B.y τ) (Affine.equation_iff_nonsingular.mp (B.equation τ))

/-- The Heegner point of the class `c` on `W` over the ring class field `K[f]`. -/
def ModularBridge.point (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  .some (B.X hK ψ H f hNf c) (B.Y hK ψ H f hNf c)
    (Affine.equation_iff_nonsingular.mp (B.equation_heegner hK ψ H f hNf hunit hnd c))

/-- **(S1) with the Galois action**: the Artin automorphism of `g ∈ Pic(O_f)` sends the Heegner
point of `c` to the Heegner point of `g ⋆ c` (`g c` or `g⁻¹ c` according to `cmSign`). -/
theorem ModularBridge.artin_smul_point (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (g c : Pic (intAddMulOrder K f)) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        B.point hK ψ H f hNf hunit hnd c =
      B.point hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) := by
  rw [AbelianGal.smul_def, ModularBridge.point, Affine.Point.map_some, ModularBridge.point,
    Affine.Point.some.injEq]
  exact ⟨B.artin_X hK ψ H f hNf g c, B.artin_Y hK ψ H f hNf g c⟩

/-- The complex point at a Heegner point depends on the class only. -/
theorem ModularBridge.pointC_eq (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ τ' : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (hτ' : IsHeegnerPoint hK ψ H f hNf c τ') :
    B.pointC τ = B.pointC τ' := by
  rw [ModularBridge.pointC, ModularBridge.pointC, Affine.Point.some.injEq]
  exact ⟨eq_of_isHeegnerPoint hK ψ H f (B.hx.ratExpr Fact.out) hNf hunit hnd c hτ hτ',
    eq_of_isHeegnerPoint hK ψ H f (B.hy.ratExpr Fact.out) hNf hunit hnd c hτ hτ'⟩

/-- **The norm relation (S2) in `W(ℂ)`.** Let `q ∤ fN` be inert in `K`, and suppose the
parametrisation intertwines the Hecke correspondence `T_q` with multiplication by `a`:
`∑_A P(Aτ) = a • P(τ)` over the `q + 1` primitive representatives of determinant `q`. Then the sum
of the Heegner points of conductor `fq` above a class `c` of conductor `f` is `a` times the
Heegner point of `c`. -/
theorem ModularBridge.sum_pointC_fibre {q : ℕ} [Fact q.Prime]
    [Fintype (Pic (intAddMulOrder K (f * q)))] (hqf : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • B.pointC τ)
    (c : Pic (intAddMulOrder K f)) :
    ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        B.pointC (heegnerTau hK ψ H (f * q) hNfq c') =
      a • B.pointC (heegnerTau hK ψ H f hNf c) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hfq1 : f * q ≠ 1 := fun h ↦ hq.ne_one (Nat.eq_one_of_mul_eq_one_left h)
  rw [← hHecke, sum_hecke_eq_sum_heegnerTau hK ψ H f hqf hinert hNf hNfq hunit hnd c
    (heegnerTau_spec hK ψ H f hNf c) B.pointC]
  intro c' τ τ' hτ hτ'
  exact B.pointC_eq hK ψ H (f * q) hNfq (Or.inl hfq1)
    (cls_ne_cls'_mul hK H f hNf hNfq hnd) c' hτ hτ'

end TauTrack.HeegnerBridge
