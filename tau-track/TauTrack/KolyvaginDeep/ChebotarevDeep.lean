module

public import TauTrack.KolyvaginDeep.KolyvaginPlacePow
public import TauTrack.KolyvaginDeep.ModuleOrder
public import TauTrack.Kolyvagin.ChebotarevStep
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.Algebra.Module.ZMod
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.ZMod.Basic
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Cohomology.Parabolic
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.JointImage
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.LocalInvolution
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.KolyvaginDeep.ModuleOrder
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.Siegel.Hodge
import all TauTrack.Szpiro.ShaThree11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Data.Matrix.ZMod
import TauCeti.Data.Nat.Pow
import TauCeti.Data.ZMod.OrderOf
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.TensorProduct.Free

/-!
# Depth-`N` Chebotarev choice of auxiliary Kolyvagin places

For an elliptic curve `E/k` over a number field `k`, a quadratic extension `K/k` embedded in `kˢ`
by `σ₀`, an odd prime `p` with `ρ̄_p` surjective over `k`, and `τ ∈ G_k \ G_K` acting as a
nontrivial involution on `E[p^N]` (neither `1` nor `−1` on `E[p]`, e.g. complex conjugation when
`k = ℚ` and `K` is imaginary quadratic):

Given **any** two `τ`-eigenclasses `c₁, c₂ ∈ H¹(K, E[p^N])` (with eigenvalues `δ₁, δ₂ ∈ ZMod (p^N)`
satisfying `δᵢ² = 1`) and any finite set `B` of finite places of `k`, there exists a level-`p^N`
Kolyvagin place `ℓ : KolyvaginPlacePow K W p N` with `ℓ.v ∉ B` preserving the exact `p`-adic order
of both classes:

`ordExp p (locAtPow W p N ℓ c₁) = ordExp p c₁ ∧ ordExp p (locAtPow W p N ℓ c₂) = ordExp p c₂`.

## Proof outline (all odd primes `p ≥ 3`, including `p = 3`, from `RhoBarSurjective W p` alone)

1. **Lifting `-1` to `E[p^N]` (`exists_smul_eq_neg_pow`).** From `ρ̄_p` surjective, some `g ∈ G_K`
   acts as `-1` on `E[p]`. Writing `T = -g = 1 + X` on `E[p^N]`, `X(E[p^N]) ⊆ p • E[p^N]` and
   binomial induction gives `(T^{p^j} - 1)(E[p^N]) ⊆ p^{j+1} • E[p^N]`. Since `p^{N-1}` is odd,
   `h = g^{p^{N-1}} ∈ G_K` acts as `-1` on `E[p^N]`.
2. **Sah's lemma at modulus `p^N` (`eq_zero_of_res_torsionKernel_pow`).** Since `h = -1` is central
   in `Aut(E[p^N])` and `2` is invertible in `ZMod (p^N)`, restriction
   `H¹(K, E[p^N]) → H¹(K(E[p^N]), E[p^N])` is injective.
3. **Top-layer surjectivity (`exists_mem_torsionKernel_pow_mul_ne_zero`).** If `ordExp p [z] = r ≥ 1`,
   then `p^{r-1} • z(G_{K(E[p^N])})` is a nonzero `G_K`-stable subspace of `E[p]`, hence equals
   `E[p]` by irreducibility (`Surjective.eq_bot_or_eq_top_of_smul_mem`). Thus some
   `u ∈ G_{K(E[p^N])}` has `p^{r-1} • (z(u) + δ T(z(u))) ≠ 0`.
4. **Two-coset avoidance (`exists_mem_torsionKernel_ordExp_eq_pair`).** For `u ∈ G_{K(E[p^N])}`,
   `zᵢ((τu)²) = φᵢ(u) + zᵢ(τ²)` where `φᵢ(u) = zᵢ(u) + δᵢ T(zᵢ(u))` is a homomorphism and
   `p^{rᵢ} • zᵢ((τu)²) = 0`. In the finite `p`-group `I = im(ψ₁, ψ₂)`, each bad fiber
   `{ψᵢ = -p^{rᵢ-1} • zᵢ(τ²)}` has size at most `|I| / p`. Since `p ≥ 3`, `2 |I| / p < |I|`, so
   some `u` avoids both bad fibers and preserves both `ordExp`s simultaneously.
5. **Chebotarev transfer (`exists_kolyvaginPlacePow_ordExp_eq_pair`).** Choosing a finite Galois
   `M/k` cutting out `E[p^N]` and `z₁, z₂`, Chebotarev gives infinitely many unramified `v ∉ B`
   with Frobenius conjugate to `σ = τu` on `M`. Evaluation at `Φ²` is injective on unramified
   classes (`UnramifiedEvaluation.eq_zero_of_mem_unramified_of_evalH1_eq_zero`), transferring
   `ordExp p (zᵢ(σ²)) = ordExp p cᵢ` directly to `ordExp p (loc_ℓ cᵢ) = ordExp p cᵢ`.

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §9;
McCallum (1991).
-/

@[expose] public section

namespace TauTrack.KolyvaginDeep

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel
  IsDedekindDomain NumberField TauTrack.Kolyvagin
open scoped AdicCompletionExtension

section SahPow

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  {p : ℕ} [hp : Fact p.Prime]

/-- Binomial `p`-power step in `AddMonoid.End M`: if `p ≥ 3`, `k ≥ 1`, and `(f - 1)(M) ⊆ p^k • M`,
then `(f^p - 1)(M) ⊆ p^{k+1} • M`. -/
private theorem end_pow_sub_one_mem_nsmul {M : Type*} [AddCommGroup M]
    (f : AddMonoid.End M) {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ x : M, ∃ y : M, p ^ k • y = (f - 1) x) :
    ∀ x : M, ∃ y : M, p ^ (k + 1) • y = (f ^ p - 1) x := by
  set y : AddMonoid.End M := f - 1
  have hfeq : f = y + 1 := by simp [y]
  have hcomm : Commute y (1 : AddMonoid.End M) := Commute.one_right y
  have hpow : f ^ p = ∑ i ∈ Finset.range (p + 1), (p.choose i) • y ^ i := by
    rw [hfeq, hcomm.add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, nsmul_eq_mul']
  have hsub : f ^ p - 1 = ∑ i ∈ Finset.Ico 1 (p + 1), (p.choose i) • y ^ i := by
    rw [hpow]
    have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right, pow_zero, one_nsmul,
      add_sub_cancel_left]
  -- Subgroup of `p^(k+1)`-multiples in `M`.
  let S : AddSubgroup M := (nsmulAddMonoidHom (α := M) (p ^ (k + 1))).range
  have hmem : ∀ i ∈ Finset.Ico 1 (p + 1), ∀ x : M, ((p.choose i) • (y ^ i)) x ∈ S := by
    intro i hi x
    rw [Finset.mem_Ico] at hi
    change ∃ z : M, p ^ (k + 1) • z = (p.choose i) • (y ^ i) x
    by_cases hip : i < p
    · have hdvd : p ∣ p.choose i := hp.out.dvd_choose_self (by omega) hip
      obtain ⟨c, hc⟩ := hdvd
      have hi1 : i = (i - 1) + 1 := by omega
      obtain ⟨z, hz⟩ := hf ((y ^ (i - 1)) x)
      refine ⟨c • z, ?_⟩
      rw [pow_succ, mul_nsmul, smul_comm (p ^ k) c, hz, hc, mul_comm p c, mul_nsmul]
      congr 2
      conv_rhs => rw [hi1, pow_succ']
      rfl
    · have hieq : i = p := by omega
      rw [hieq]
      have hp2ge : 2 ≤ p := hp.out.two_le
      have hdecomp : y ^ p = y * (y * y ^ (p - 2)) := by
        rw [← mul_assoc, ← sq, ← pow_add, show 2 + (p - 2) = p by omega]
      obtain ⟨z₁, hz₁⟩ := hf ((y ^ (p - 2)) x)
      obtain ⟨z₂, hz₂⟩ := hf z₁
      have h2k : k + 1 ≤ k + k := by omega
      refine ⟨p ^ (k + k - (k + 1)) • z₂, ?_⟩
      rw [← mul_nsmul, ← pow_add, show (k + k - (k + 1)) + (k + 1) = k + k by omega,
        pow_add, mul_nsmul, hz₂, ← map_nsmul y, hz₁]
      rw [Nat.choose_self, one_nsmul, hdecomp]
      rfl
  intro x
  have hsum_apply : ∀ (s : Finset ℕ) (g : ℕ → AddMonoid.End M),
      (∑ i ∈ s, g i) x = ∑ i ∈ s, (g i) x := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a) x + (∑ i ∈ t, g i) x = _
      rw [ih]
  have hsum : (f ^ p - 1) x = ∑ i ∈ Finset.Ico 1 (p + 1), ((p.choose i) • (y ^ i)) x := by
    rw [hsub, hsum_apply]
  have hS : (f ^ p - 1) x ∈ S := by
    rw [hsum]
    exact S.sum_mem fun i hi ↦ hmem i hi x
  exact hS

/-- **Lifting `-1` to `E[p^N]`**: for any odd prime `p` with `RhoBarSurjective W p`, quadratic
`K/k`, and `N ≥ 1`, there exists `h ∈ G_K` acting as `-1` on `(W⁄K).TorsionCoeff (p ^ N)`. -/
theorem exists_smul_eq_neg_pow (hK : Module.finrank k K = 2) (hp2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hpK : IsUnit (p : K)) {N : ℕ} (hN : 1 ≤ N) :
    ∃ h : AbsoluteGaloisGroup K, ∀ P : (W⁄K).TorsionCoeff (p ^ N), h • P = -P := by
  have hsq := fun A ↦ exists_smul_eq_sq_of_rhoBarSurjective p hK hρ A
  obtain ⟨g, hg⟩ := exists_smul_eq_neg hsq (torsionCoeffBasis (W⁄K) p hpK)
  refine ⟨g ^ (p ^ (N - 1)), fun P ↦ ?_⟩
  let M := (W⁄K).TorsionCoeff (p ^ N)
  let T : AddMonoid.End M := -DistribSMul.toAddMonoidHom M g
  have hT_pow : ∀ m : ℕ, ∀ x : M, (T ^ m) x = (-1 : ℤ) ^ m • (g ^ m • x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ']
      change T ((T ^ m) x) = _
      rw [ih, pow_succ', pow_succ', mul_zsmul, mul_smul]
      change -(g • ((-1 : ℤ) ^ m • (g ^ m • x))) = (-1 : ℤ) • ((-1 : ℤ) ^ m • (g • (g ^ m • x)))
      rw [smul_comm g ((-1 : ℤ) ^ m), neg_one_zsmul]
  -- Base step `j = 0`: `(T - 1) x ∈ p • M`.
  have hbase : ∀ x : M, ∃ y : M, p ^ 1 • y = (T - 1) x := by
    intro x
    have hpn1 : p ^ (N - 1) • ((T - 1) x).1 = 0 := by
      have hmem : p • (p ^ (N - 1) • x.1) = 0 := by
        rw [← mul_nsmul, ← pow_succ, show N - 1 + 1 = N by omega]
        exact AddSubgroup.torsionBy.nsmul_iff.mp x.2
      let x₀ : (W⁄K).TorsionCoeff p := ⟨p ^ (N - 1) • x.1, AddSubgroup.torsionBy.nsmul_iff.mpr hmem⟩
      have hgx₀ : g • x₀.1 = -x₀.1 := congrArg Subtype.val (hg x₀)
      change p ^ (N - 1) • (-(g • x.1) - x.1) = 0
      rw [nsmul_sub, smul_neg, ← smul_comm, hgx₀]
      simp [x₀]
    obtain ⟨y₀, hy₀⟩ := exists_nsmul_eq_of_isUnit (W := W⁄K) hpK ((T - 1) x).1
    have hyN : p ^ N • y₀ = 0 := by
      rw [show N = 1 + (N - 1) by omega, pow_add, pow_one, mul_nsmul, hy₀, hpn1]
    exact ⟨⟨y₀, AddSubgroup.torsionBy.nsmul_iff.mpr hyN⟩, Subtype.ext (by
      change p ^ 1 • y₀ = ((T - 1) x).1
      simpa using hy₀)⟩
  -- Inductive step: `(T ^ (p ^ j) - 1) x ∈ p ^ (j + 1) • M` for all `j`.
  have hind : ∀ j : ℕ, ∀ x : M, ∃ y : M, p ^ (j + 1) • y = (T ^ (p ^ j) - 1) x := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      intro x
      have hstep := end_pow_sub_one_mem_nsmul (p := p) (T ^ (p ^ j)) (Nat.succ_pos j) ih x
      rwa [← pow_mul, ← pow_succ] at hstep
  obtain ⟨y, hy⟩ := hind (N - 1) P
  have hy0 : p ^ ((N - 1) + 1) • y = 0 := by
    rw [show (N - 1) + 1 = N by omega]
    exact AddSubgroup.torsionBy.nsmul y
  rw [hy0] at hy
  have hTeq : (T ^ (p ^ (N - 1))) P = P := sub_eq_zero.mp hy.symm
  have hodd : Odd (p ^ (N - 1)) := (hp.out.odd_of_ne_two hp2).pow
  rw [hT_pow, hodd.neg_one_pow, neg_one_zsmul] at hTeq
  exact neg_eq_iff_eq_neg.mp hTeq

/-- **Sah's lemma at modulus `p^N`**: if `z : Z1 G_K E[p^N]` vanishes on `torsionKernel (W⁄K) (p^N)`,
then `[z] = 0` in `H¹(K, E[p^N])`. Works for every odd prime `p ≥ 3` and `N ≥ 1`. -/
theorem eq_zero_of_res_torsionKernel_pow (hK : Module.finrank k K = 2) (hp2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hpK : IsUnit (p : K)) {N : ℕ} (hN : 1 ≤ N)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    (hz : ∀ u ∈ torsionKernel (W⁄K) (p ^ N),
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u = 0) :
    (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) = 0 := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  obtain ⟨h, hh⟩ := exists_smul_eq_neg_pow W hK hp2 hρ hpK hN
  obtain ⟨inv2, hinv2⟩ := (isUnit_two_zmod_pow hp2 N).exists_right_inv
  have h2mul : ∀ P : (W⁄K).TorsionCoeff (p ^ N), inv2 • (2 • P) = P := fun P ↦ by
    rw [show (2 : ℕ) • P = (2 : ZMod (p ^ N)) • P from
      (Nat.cast_smul_eq_nsmul (ZMod (p ^ N)) 2 P).symm,
      smul_smul, mul_comm inv2 2, hinv2, one_smul]
  have hsmul_comm : ∀ (g : AbsoluteGaloisGroup K) (a : ZMod (p ^ N))
      (P : (W⁄K).TorsionCoeff (p ^ N)), a • (g • P) = g • (a • P) := fun g a P ↦ by
    rw [zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul, smul_comm]
  set zf := (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
  have hcoc := (mem_Z1_iff.1 z.2).2
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨inv2 • (-zf h), ?_⟩
  ext x
  have hu : x * h * x⁻¹ * h⁻¹ ∈ torsionKernel (W⁄K) (p ^ N) := by
    refine (_root_.mem_fixingSubgroup_iff _).2 fun P _ ↦ ?_
    rw [mul_smul, mul_smul, mul_smul]
    have hhinv : ∀ Q : (W⁄K).TorsionCoeff (p ^ N), h⁻¹ • Q = -Q := fun Q ↦ by
      rw [inv_smul_eq_iff, hh, neg_neg]
    rw [hhinv, smul_neg, hh, neg_neg, smul_inv_smul]
  have hxh : x * h = (x * h * x⁻¹ * h⁻¹) * (h * x) := by group
  have h1 : zf (x * h) = zf (h * x) := by
    dsimp only [zf]
    rw [hxh, apply_mul_of_smul_eq_self z (smul_eq_self_of_mem_torsionKernel hu),
      show (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) _ = 0 from hz _ hu, zero_add]
  dsimp only [zf] at h1
  rw [hcoc x h, hcoc h x, hh] at h1
  have h2x : 2 • zf x = x • (-zf h) - (-zf h) := by
    rw [two_nsmul, smul_neg, sub_neg_eq_add]
    have h1' : zf x + zf x = zf h - x • zf h := by
      have := congrArg (· + zf x - x • zf h) h1
      simpa [zf, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    rw [h1']
    abel
  change (x • (inv2 • (-zf h)) - inv2 • (-zf h)).1 = (zf x).1
  rw [← hsmul_comm, ← smul_sub, ← h2x, h2mul]

end SahPow

section EigenOrder

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  {p : ℕ} [hp : Fact p.Prime]

omit [W.IsElliptic] in
/-- **The eigen relation on trivially acting elements at modulus `p^N`**. -/
theorem conjCoeff_apply_conjAut_of_galoisConj_pow_eq {N : ℕ} (τ : AbsoluteGaloisGroup k)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) {δ : ZMod (p ^ N)}
    (hz : galoisConj k K σ₀ W (p ^ N) τ
        (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) =
      δ • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))))
    {h : AbsoluteGaloisGroup K} (hh : ∀ m : (W⁄K).TorsionCoeff (p ^ N), h • m = m) :
    conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ
        ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          (conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k K σ₀) τ
            h)) =
      δ • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) h := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  rw [zmod_smul_eq_val_nsmul] at hz ⊢
  exact conjCoeff_apply_conjAut_of_conj1_eq _ _ _ (torsionEquiv_smul k K σ₀ W (p ^ N)) τ z δ.val
    hz hh

omit [W.IsElliptic] in
/-- **The value at `σ² = (τ u)²` at modulus `p^N`**:
`z((τu)²) = (z(u) + δ • T(z(u))) + z(τ²)` for `u ∈ G_{K(E[p^N])}`. -/
theorem apply_mul_self_eq_pow {N : ℕ} {τ : AbsoluteGaloisGroup k}
    (hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff (p ^ N), τ • τ • P = P)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) {δ : ZMod (p ^ N)}
    (hδ : δ * δ = 1)
    (hz : galoisConj k K σ₀ W (p ^ N) τ
        (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) =
      δ • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))))
    {u : AbsoluteGaloisGroup K} (hu : u ∈ torsionKernel (W⁄K) (p ^ N))
    (h : τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u *
      (τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u) ∈ σ₀.fieldRange.fixingSubgroup) :
    (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩) =
      ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u +
        δ • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ
          ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u)) +
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨τ * τ, hτN⟩) := by
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  set T := conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ
  set zf := (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
  set t := e.symm ⟨τ * τ, hτN⟩
  set a := conjAut σ₀.fieldRange.fixingSubgroup e τ⁻¹ u
  have hut : ∀ m : (W⁄K).TorsionCoeff (p ^ N), u • m = m := smul_eq_self_of_mem_torsionKernel hu
  have het : (e t : AbsoluteGaloisGroup k) = τ * τ := by simp [t]
  have hea : (e a : AbsoluteGaloisGroup k) = τ * e u * τ⁻¹ := by simp [a]
  have htt : ∀ m : (W⁄K).TorsionCoeff (p ^ N), t • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun P ↦ by
      change (e t : AbsoluteGaloisGroup k) • P = P
      rw [het, mul_smul, hτ2]
  have hat : ∀ m : (W⁄K).TorsionCoeff (p ^ N), a • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun P ↦ by
      change (e a : AbsoluteGaloisGroup k) • P = P
      rw [hea, mul_smul, mul_smul, coe_smul_eq_self_of_smul_eq_self σ₀ W (p ^ N) hut, smul_inv_smul]
  have hdec : e.symm ⟨_, h⟩ = a * t * u := by
    apply e.injective
    apply Subtype.ext
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      hea, het]
    group
  have hconj_a : conjAut σ₀.fieldRange.fixingSubgroup e τ a = u := by
    rw [conjAut_mul]
    apply e.injective
    apply Subtype.ext
    rw [coe_conjAut]
    group
  have hza : T (zf u) = δ • zf a := by
    have := conjCoeff_apply_conjAut_of_galoisConj_pow_eq σ₀ W τ z hz hat
    rwa [hconj_a] at this
  have hza' : zf a = δ • T (zf u) := by
    rw [hza, smul_smul, hδ, one_smul]
  have hsum : zf (a * t * u) = zf a + zf t + zf u := by
    simp only [zf]
    rw [apply_mul_of_smul_eq_self z (fun m ↦ by rw [mul_smul, htt, hat]),
      apply_mul_of_smul_eq_self z hat]
  rw [hdec, hsum, hza']
  abel

/-- **Top-layer nonvanishing**: if `ordExp p [z] = r ≥ 1`, then some `u ∈ G_{K(E[p^N])}` has
`p ^ (r - 1) • (z u + δ • T (z u)) ≠ 0`. -/
theorem exists_mem_torsionKernel_pow_mul_ne_zero (hK : Module.finrank k K = 2) (hp2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hpK : IsUnit (p : K)) {N : ℕ} (hN : 1 ≤ N)
    {τ : AbsoluteGaloisGroup k}
    (hτne : ∀ δ' : ZMod p, δ' * δ' = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ' • P)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    {δ : ZMod (p ^ N)} (hδ : δ * δ = 1)
    (hr : 1 ≤ ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))) :
    ∃ u ∈ torsionKernel (W⁄K) (p ^ N),
      p ^ (ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) - 1) •
        ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u +
          δ • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ
            ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u)) ≠ 0 := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)) :=
    (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
  set r := ordExp p c
  set zf := (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
  -- `p ^ r • c = 0`, so `p ^ r • zf u = 0` for all `u ∈ torsionKernel (W⁄K) (p ^ N)`.
  have hpr : p ^ r • c = 0 :=
    pow_ordExp_nsmul_eq_zero (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) c)
  have hz_pr : ∀ u ∈ torsionKernel (W⁄K) (p ^ N), p ^ r • zf u = 0 := by
    have hpr_mk : ((p ^ r • z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) :
        H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) = 0 := by
      rwa [QuotientAddGroup.mk_nsmul]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hpr_mk
    obtain ⟨m, hm⟩ := hpr_mk
    intro u hu
    have hmu := congrFun hm u
    rw [d0_apply, smul_eq_self_of_mem_torsionKernel hu, sub_self] at hmu
    exact hmu.symm
  -- `p ^ (r - 1) • c ≠ 0`, so by Sah's lemma some `u₀ ∈ torsionKernel` has `p ^ (r - 1) • zf u₀ ≠ 0`.
  have hpr1_ne : p ^ (r - 1) • c ≠ 0 := by
    intro h0
    have hle := (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) c) (r - 1)).mp h0
    omega
  have hex_u0 : ∃ u ∈ torsionKernel (W⁄K) (p ^ N), p ^ (r - 1) • zf u ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := eq_zero_of_res_torsionKernel_pow W hK hp2 hρ hpK hN (p ^ (r - 1) • z) hall
    rw [QuotientAddGroup.mk_nsmul] at h0
    exact hpr1_ne h0
  -- The `G_K`-stable subspace `S ⊆ E[p]` of values `p ^ (r - 1) • zf u` (`u ∈ torsionKernel`).
  have hmem_p : ∀ u ∈ torsionKernel (W⁄K) (p ^ N), p • (p ^ (r - 1) • zf u).1 = 0 := fun u hu ↦ by
    have h1 : p ^ r • (zf u).1 = 0 := congrArg Subtype.val (hz_pr u hu)
    change p • (p ^ (r - 1) • (zf u).1) = 0
    rw [← mul_nsmul, ← pow_succ, show r - 1 + 1 = r by omega]
    exact h1
  let S : AddSubgroup ((W⁄K).TorsionCoeff p) :=
    { carrier := {x | ∃ u ∈ torsionKernel (W⁄K) (p ^ N), x.1 = (p ^ (r - 1) • zf u).1}
      zero_mem' := ⟨1, one_mem _, by
        simp [zf, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z.2).2]⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩
        refine ⟨u₁ * u₂, mul_mem hu₁ hu₂, ?_⟩
        rw [AddSubgroup.coe_add, h₁, h₂]
        change (p ^ (r - 1) • zf u₁ + p ^ (r - 1) • zf u₂).1 = _
        rw [← smul_add]
        dsimp only [zf]
        rw [apply_mul_of_smul_eq_self z (smul_eq_self_of_mem_torsionKernel hu₁)]
      neg_mem' := by
        rintro _ ⟨u, hu, h⟩
        refine ⟨u⁻¹, inv_mem hu, ?_⟩
        rw [AddSubgroup.coe_neg, h]
        have hinv := groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 z.2).2 u
        rw [smul_eq_self_of_mem_torsionKernel hu] at hinv
        change (-(p ^ (r - 1) • zf u)).1 = (p ^ (r - 1) • zf u⁻¹).1
        rw [← smul_neg]
        dsimp only [zf]
        rw [hinv] }
  have hS_ne_bot : AddSubgroup.toZModSubmodule p S ≠ ⊥ := by
    obtain ⟨u₀, hu₀, hne₀⟩ := hex_u0
    intro hbot
    let x₀ : (W⁄K).TorsionCoeff p := ⟨(p ^ (r - 1) • zf u₀).1,
      AddSubgroup.torsionBy.nsmul_iff.mpr (hmem_p u₀ hu₀)⟩
    have hx₀ : x₀ ∈ AddSubgroup.toZModSubmodule p S := ⟨u₀, hu₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx₀
    have hx₀' : (p ^ (r - 1) • zf u₀).1 = 0 := congrArg Subtype.val hx₀
    exact hne₀ (Subtype.ext hx₀')
  have hS_stable : ∀ g : AbsoluteGaloisGroup K, ∀ x ∈ AddSubgroup.toZModSubmodule p S,
      g • x ∈ AddSubgroup.toZModSubmodule p S := by
    rintro g x ⟨u, hu, hx⟩
    refine ⟨g * u * g⁻¹, conj_mem_torsionKernel hu g, ?_⟩
    change g • x.1 = (p ^ (r - 1) • zf (g * u * g⁻¹)).1
    rw [hx]
    dsimp only [zf]
    rw [apply_conj_of_smul_eq_self z (smul_eq_self_of_mem_torsionKernel hu) g]
    change g • (p ^ (r - 1) • ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u).1) =
      p ^ (r - 1) • (g • ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u).1)
    rw [smul_comm]
  have hsq := fun A ↦ exists_smul_eq_sq_of_rhoBarSurjective p hK hρ A
  have hS_top : AddSubgroup.toZModSubmodule p S = ⊤ :=
    (eq_bot_or_eq_top_of_smul_mem hsq hp2 (torsionCoeffBasis (W⁄K) p hpK) _ hS_stable).resolve_left
      hS_ne_bot
  -- Project `δ : ZMod (p ^ N)` to `δp : ZMod p` and pick `y ∈ E[p]` with `y + δp • T_p y ≠ 0`.
  have hdvd1 : p ∣ p ^ N := by simpa using Nat.pow_dvd_pow p hN
  let δp : ZMod p := ZMod.castHom hdvd1 (ZMod p) δ
  have hδp : δp * δp = 1 := by
    rw [← map_mul, hδ, map_one]
  obtain ⟨y, hy⟩ := exists_add_smul_conjCoeff_ne_zero σ₀ W p hτne hδp
  have hyS : y ∈ AddSubgroup.toZModSubmodule p S := hS_top ▸ Submodule.mem_top
  obtain ⟨u, hu, hyu⟩ := hyS
  refine ⟨u, hu, fun h0 ↦ hy (Subtype.ext ?_)⟩
  have h0' : (p ^ (r - 1) • (zf u + δ • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u))).1 = 0 :=
    congrArg Subtype.val h0
  -- Compare `(y + δp • T_p y).1` with `(p ^ (r - 1) • (zf u + δ • T_N (zf u))).1`.
  have hT_eq : (conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 =
      (p ^ (r - 1) • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u)).1 := by
    have hTN_nsmul : p ^ (r - 1) • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u) =
        conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (p ^ (r - 1) • zf u) :=
      (map_nsmul _ _ _).symm
    rw [hTN_nsmul]
    obtain ⟨P, hP⟩ := (torsionEquiv k K σ₀ W p).surjective y
    have hPN : (torsionEquiv k K σ₀ W (p ^ N)) (torsionCoeffCastIncl W hdvd1 P) =
        p ^ (r - 1) • zf u := by
      apply Subtype.ext
      rw [← hyu, ← hP]
      rfl
    rw [← hP, ← hPN, conjCoeff_apply, conjCoeff_apply,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rfl
  have hδ_mod : δ.val ≡ δp.val [MOD p] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
    have hcast : (ZMod.castHom hdvd1 (ZMod p) (δ.val : ZMod (p ^ N))) = δp := by
      rw [ZMod.natCast_zmod_val]
    rw [← hcast, map_natCast]
  have hδ_smul : (δp • conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 =
      (δ • (p ^ (r - 1) • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u))).1 := by
    rw [zmod_smul_eq_val_nsmul δp, zmod_smul_eq_val_nsmul δ]
    change δp.val • (conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 =
      δ.val • (p ^ (r - 1) • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u)).1
    rw [← hT_eq]
    have hpT : p • (conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (conjCoeff (torsionEquiv k K σ₀ W p) τ y).2
    have hdvd_diff : (p : ℤ) ∣ (δp.val : ℤ) - (δ.val : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hδ_mod)
    obtain ⟨k₀, hk₀⟩ := hdvd_diff
    rw [← natCast_zsmul, ← natCast_zsmul]
    have hsub : ((δp.val : ℤ) - (δ.val : ℤ)) • (conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 = 0 := by
      rw [hk₀, mul_comm, mul_zsmul, natCast_zsmul, hpT, zsmul_zero]
    exact sub_eq_zero.mp (by rwa [sub_zsmul] at hsub)
  have hsum_eq : (y + δp • conjCoeff (torsionEquiv k K σ₀ W p) τ y).1 =
      (p ^ (r - 1) • (zf u + δ • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u))).1 := by
    rw [smul_add]
    have hcomm : p ^ (r - 1) • (δ • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u)) =
        δ • (p ^ (r - 1) • conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (zf u)) := by
      rw [zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul, smul_comm]
    rw [hcomm, AddSubgroup.coe_add, AddSubgroup.coe_add, hyu, hδ_smul]
  rw [hsum_eq, h0']
  rfl

/-- **Two-coset avoidance in a finite `p`-group** (`p ≥ 3`): in an additive subgroup
`I ⊆ A × B` killed by `p^N`, if each active coordinate projection is nontrivial, then some
`x ∈ I` avoids a prescribed forbidden value on both active coordinates simultaneously. -/
private theorem exists_mem_subgroup_avoid_pair.{u} {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {N : ℕ} (hp2 : p ≠ 2)
    (hAp : ∀ a : A, p ^ N • a = 0) (hBp : ∀ b : B, p ^ N • b = 0)
    (I : AddSubgroup (A × B)) (P₁ P₂ : Prop) (b₁ : A) (b₂ : B)
    (h₁ : P₁ → ∃ x ∈ I, x.1 ≠ 0) (h₂ : P₂ → ∃ x ∈ I, x.2 ≠ 0) :
    ∃ x ∈ I, (P₁ → x.1 ≠ b₁) ∧ (P₂ → x.2 ≠ b₂) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  -- Helper: a bad fiber on a nontrivial `p`-group projection has at most `|I| / p` elements.
  have hfiber : ∀ {C : Type u} [AddCommGroup C] [Finite C] (hCp : ∀ c : C, p ^ N • c = 0)
      (π : I →+ C) (P : Prop) (b : C) (hP : P → ∃ x : I, π x ≠ 0),
      p * (Finset.univ.filter (fun x : I ↦ P ∧ π x = b)).card ≤ Fintype.card I := by
    intro C _ _ hCp π P b hP
    set S := Finset.univ.filter (fun x : I ↦ P ∧ π x = b)
    by_cases hS : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hS
      have hx₀' := (Finset.mem_filter.mp hx₀).2
      obtain ⟨y, hy⟩ := hP hx₀'.1
      -- `S` injects into `π.ker` via `x ↦ x - x₀`.
      have hScard : S.card ≤ Nat.card π.ker := by
        have hinj : Function.Injective (fun x : S ↦ (⟨x.1 - x₀, by
            rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp x.2).2.2, hx₀'.2,
              sub_self]⟩ : π.ker)) := fun x y hxy ↦
          Subtype.ext (sub_left_injective (congrArg Subtype.val hxy))
        have := Nat.card_le_card_of_injective _ hinj
        rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
      -- `p ≤ Nat.card π.range`, since `π y ≠ 0` has order dividing `p ^ N`.
      have hrange : p ≤ Nat.card π.range := by
        let z : π.range := ⟨π y, ⟨y, rfl⟩⟩
        have hzne : z ≠ 0 := fun h ↦ hy (congrArg Subtype.val h)
        have hzpow : p ^ N • z = 0 := Subtype.ext (hCp (π y))
        have hdvd_pow : addOrderOf z ∣ p ^ N := addOrderOf_dvd_of_nsmul_eq_zero hzpow
        have hne1 : addOrderOf z ≠ 1 := AddMonoid.addOrderOf_eq_one_iff.not.mpr hzne
        obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd_pow
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, pow_zero] at hord
          exact hne1 hord
        have hp_dvd : p ∣ Nat.card π.range :=
          ((show p ∣ p ^ k by simpa using Nat.pow_dvd_pow p hkpos).trans
            (hord ▸ addOrderOf_dvd_natCard z))
        exact Nat.le_of_dvd Nat.card_pos hp_dvd
      -- `Nat.card π.ker * Nat.card π.range = Fintype.card I`.
      have hmul : Nat.card π.ker * Nat.card π.range = Fintype.card I := by
        have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange π).toEquiv
        rw [← heq, mul_comm, ← Nat.card_eq_fintype_card]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup
          (s := AddSubgroup.toSubgroup π.ker)).symm
      calc p * S.card
          ≤ Nat.card π.range * Nat.card π.ker := Nat.mul_le_mul hrange hScard
        _ = Nat.card π.ker * Nat.card π.range := mul_comm _ _
        _ = Fintype.card I := hmul
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  set S₁ := Finset.univ.filter (fun x : I ↦ P₁ ∧ x.1.1 = b₁)
  set S₂ := Finset.univ.filter (fun x : I ↦ P₂ ∧ x.1.2 = b₂)
  have hS₁ : p * S₁.card ≤ Fintype.card I :=
    hfiber (C := A) hAp ((AddMonoidHom.fst A B).comp I.subtype) P₁ b₁
      (fun h ↦ by obtain ⟨x, hx, hne⟩ := h₁ h; exact ⟨⟨x, hx⟩, hne⟩)
  have hS₂ : p * S₂.card ≤ Fintype.card I :=
    hfiber (C := B) hBp ((AddMonoidHom.snd A B).comp I.subtype) P₂ b₂
      (fun h ↦ by obtain ⟨x, hx, hne⟩ := h₂ h; exact ⟨⟨x, hx⟩, hne⟩)
  have hlt : (S₁ ∪ S₂).card < Fintype.card I := by
    have hpos : 0 < Fintype.card I := Fintype.card_pos
    have h1 : p * (S₁ ∪ S₂).card ≤ p * S₁.card + p * S₂.card := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left p (Finset.card_union_le S₁ S₂)
    have h2 : p * S₁.card + p * S₂.card ≤ 2 * Fintype.card I := by omega
    have h3 : 2 * Fintype.card I < p * Fintype.card I := by nlinarith
    have h4 : p * (S₁ ∪ S₂).card < p * Fintype.card I := lt_of_le_of_lt (h1.trans h2) h3
    exact Nat.lt_of_mul_lt_mul_left h4
  have hne : (Finset.univ \ (S₁ ∪ S₂)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset I) ⊆ S₁ ∪ S₂ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨⟨x, hxI⟩, hx⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, S₁, S₂,
    Finset.mem_filter, not_and] at hx
  exact ⟨x, hxI, hx.1, hx.2⟩

/-- **Simultaneous order-preserving choice of `u ∈ G_{K(E[p^N])}`**: for any two `τ`-eigenclasses
`[z₁], [z₂] ∈ H¹(K, E[p^N])`, some `u ∈ torsionKernel (W⁄K) (p^N)` has
`ordExp p (zᵢ((τu)²)) = ordExp p [zᵢ]` for `i = 1, 2`. -/
theorem exists_mem_torsionKernel_ordExp_eq_pair (hK : Module.finrank k K = 2) (hp2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hpK : IsUnit (p : K)) {N : ℕ} (hN : 1 ≤ N)
    {τ : AbsoluteGaloisGroup k} (hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff (p ^ N), τ • τ • P = P)
    (hτne : ∀ δ' : ZMod p, δ' * δ' = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ' • P)
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    {δ₁ δ₂ : ZMod (p ^ N)} (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1)
    (hz₁ : galoisConj k K σ₀ W (p ^ N) τ
        (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) =
      δ₁ • (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))))
    (hz₂ : galoisConj k K σ₀ W (p ^ N) τ
        (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) =
      δ₂ • (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))) :
    ∃ u ∈ torsionKernel (W⁄K) (p ^ N),
      ∃ h : τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u *
          (τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u) ∈ σ₀.fieldRange.fixingSubgroup,
        ordExp p ((z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩)) =
          ordExp p (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) ∧
        ordExp p ((z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩)) =
          ordExp p (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  set T := conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ
  set c₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)) :=
    (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
  set c₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)) :=
    (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
  set r₁ := ordExp p c₁
  set r₂ := ordExp p c₂
  set t := e.symm ⟨τ * τ, hτN⟩
  let φ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)) → ZMod (p ^ N) →
      AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N) :=
    fun z δ u ↦ (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u +
      δ • T ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) u)
  let ψ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)) → ZMod (p ^ N) → ℕ →
      AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N) :=
    fun z δ r u ↦ if r = 0 then 0 else p ^ (r - 1) • φ z δ u
  -- `φ z δ` is additive on `torsionKernel`.
  have hφ_add : ∀ z δ u₁ u₂, u₁ ∈ torsionKernel (W⁄K) (p ^ N) →
      φ z δ (u₁ * u₂) = φ z δ u₁ + φ z δ u₂ := fun z δ u₁ u₂ hu₁ ↦ by
    simp only [φ, apply_mul_of_smul_eq_self z (smul_eq_self_of_mem_torsionKernel hu₁),
      map_add, smul_add]
    abel
  have hφ_one : ∀ z δ, φ z δ 1 = 0 := fun z δ ↦ by
    simp [φ, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z.2).2]
  have hφ_inv : ∀ z δ u, u ∈ torsionKernel (W⁄K) (p ^ N) →
      φ z δ u⁻¹ = -φ z δ u := fun z δ u hu ↦ by
    have hinv := groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 z.2).2 u
    rw [smul_eq_self_of_mem_torsionKernel hu] at hinv
    simp only [φ, hinv, map_neg, smul_neg]
    abel
  have hψ_add : ∀ z δ r u₁ u₂, u₁ ∈ torsionKernel (W⁄K) (p ^ N) →
      ψ z δ r (u₁ * u₂) = ψ z δ r u₁ + ψ z δ r u₂ := fun z δ r u₁ u₂ hu₁ ↦ by
    by_cases hr : r = 0 <;> simp [ψ, hr, hφ_add z δ u₁ u₂ hu₁, smul_add]
  have hψ_one : ∀ z δ r, ψ z δ r 1 = 0 := fun z δ r ↦ by
    by_cases hr : r = 0 <;> simp [ψ, hr, hφ_one z δ]
  have hψ_inv : ∀ z δ r u, u ∈ torsionKernel (W⁄K) (p ^ N) →
      ψ z δ r u⁻¹ = -ψ z δ r u := fun z δ r u hu ↦ by
    by_cases hr : r = 0 <;> simp [ψ, hr, hφ_inv z δ u hu, smul_neg]
  let I : AddSubgroup ((W⁄K).TorsionCoeff (p ^ N) × (W⁄K).TorsionCoeff (p ^ N)) :=
    { carrier := {w | ∃ u ∈ torsionKernel (W⁄K) (p ^ N), (ψ z₁ δ₁ r₁ u, ψ z₂ δ₂ r₂ u) = w}
      zero_mem' := ⟨1, one_mem _, by rw [hψ_one, hψ_one]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ * u₂, mul_mem hu₁ hu₂, by
          rw [hψ_add z₁ δ₁ r₁ u₁ u₂ hu₁, hψ_add z₂ δ₂ r₂ u₁ u₂ hu₁]; rfl⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u⁻¹, inv_mem hu, by
          rw [hψ_inv z₁ δ₁ r₁ u hu, hψ_inv z₂ δ₂ r₂ u hu]; rfl⟩ }
  have h₁ : r₁ ≠ 0 → ∃ x ∈ I, x.1 ≠ 0 := fun hr1 ↦ by
    obtain ⟨u, hu, hne⟩ := exists_mem_torsionKernel_pow_mul_ne_zero σ₀ W hK hp2 hρ hpK hN hτne
      z₁ hδ₁ (Nat.pos_of_ne_zero hr1)
    exact ⟨(ψ z₁ δ₁ r₁ u, ψ z₂ δ₂ r₂ u), ⟨u, hu, rfl⟩, by simpa [ψ, hr1, φ, r₁, c₁, T] using hne⟩
  have h₂ : r₂ ≠ 0 → ∃ x ∈ I, x.2 ≠ 0 := fun hr2 ↦ by
    obtain ⟨u, hu, hne⟩ := exists_mem_torsionKernel_pow_mul_ne_zero σ₀ W hK hp2 hρ hpK hN hτne
      z₂ hδ₂ (Nat.pos_of_ne_zero hr2)
    exact ⟨(ψ z₁ δ₁ r₁ u, ψ z₂ δ₂ r₂ u), ⟨u, hu, rfl⟩, by simpa [ψ, hr2, φ, r₂, c₂, T] using hne⟩
  have hAp : ∀ a : (W⁄K).TorsionCoeff (p ^ N), p ^ N • a = 0 := AddSubgroup.torsionBy.nsmul
  have : Finite ((W⁄K).TorsionCoeff (p ^ N)) :=
    Nat.finite_of_card_ne_zero (by
      rw [(W⁄K).natCard_torsionCoeff (by simpa using hpK.pow N)]
      exact pow_ne_zero 2 (pow_ne_zero N hp.out.ne_zero))
  set b₁ := -(p ^ (r₁ - 1) • (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) t)
  set b₂ := -(p ^ (r₂ - 1) • (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) t)
  obtain ⟨x, ⟨u, hu, rfl⟩, hx₁, hx₂⟩ :=
    exists_mem_subgroup_avoid_pair hp2 hAp hAp I (r₁ ≠ 0) (r₂ ≠ 0) b₁ b₂ h₁ h₂
  have hNmem : τ * e u * (τ * e u) ∈ σ₀.fieldRange.fixingSubgroup := by
    have h3 : τ * e u * (τ * e u) = τ * e u * τ⁻¹ * (τ * τ) * e u := by group
    rw [h3]
    exact mul_mem (mul_mem ((inferInstance : σ₀.fieldRange.fixingSubgroup.Normal).conj_mem _
      (e u).2 τ) hτN) (e u).2
  have hσ2_fix : ∀ P : (W⁄K).TorsionCoeff (p ^ N), e.symm ⟨_, hNmem⟩ • P = P :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun P ↦ by
      change (e (e.symm ⟨_, hNmem⟩) : AbsoluteGaloisGroup k) • P = P
      rw [ContinuousMulEquiv.apply_symm_apply]
      have huP : ∀ Q : W.TorsionCoeff (p ^ N), (e u : AbsoluteGaloisGroup k) • Q = Q :=
        coe_smul_eq_self_of_smul_eq_self σ₀ W (p ^ N) (smul_eq_self_of_mem_torsionKernel hu)
      rw [mul_smul, mul_smul, mul_smul, huP P, huP (τ • P), hτ2 P]
  have hord : ∀ (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
      (δ : ZMod (p ^ N)) (hδ : δ * δ = 1)
      (hz : galoisConj k K σ₀ W (p ^ N) τ
          (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) =
        δ • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))))
      (hav : ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) ≠ 0 →
        ψ z δ (ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))) u ≠
          -(p ^ (ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) - 1) •
            (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) t)),
      ordExp p ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨_, hNmem⟩)) =
        ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) := by
    intro z δ hδ hz hav
    set r := ordExp p (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    have hpr : p ^ r • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) = 0 :=
      pow_ordExp_nsmul_eq_zero (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) _)
    have hpr_mk : ((p ^ r • z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) :
        H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) = 0 := by
      rwa [QuotientAddGroup.mk_nsmul]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hpr_mk
    obtain ⟨m, hm⟩ := hpr_mk
    have hle : p ^ r • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        (e.symm ⟨_, hNmem⟩) = 0 := by
      have h1 := congrFun hm (e.symm ⟨_, hNmem⟩)
      rw [d0_apply, hσ2_fix, sub_self] at h1
      exact h1.symm
    have hord_le : ordExp p ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        (e.symm ⟨_, hNmem⟩)) ≤ r :=
      (pow_nsmul_eq_zero_iff_ordExp_le (hAp _) r).mp hle
    by_cases hr0 : r = 0
    · omega
    · have hne : p ^ (r - 1) • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          (e.symm ⟨_, hNmem⟩) ≠ 0 := by
        rw [apply_mul_self_eq_pow σ₀ W hτN hτ2 z hδ hz hu hNmem, smul_add]
        intro h0
        have hbad : ψ z δ r u =
            -(p ^ (r - 1) • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) t) := by
          simp only [ψ, hr0, ↓reduceIte, φ]
          exact eq_neg_of_add_eq_zero_left h0
        exact hav hr0 hbad
      have hnot_le : ¬ ordExp p ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          (e.symm ⟨_, hNmem⟩)) ≤ r - 1 := by
        rw [← pow_nsmul_eq_zero_iff_ordExp_le (hAp _)]
        exact hne
      omega
  exact ⟨u, hu, hNmem, hord z₁ δ₁ hδ₁ hz₁ hx₁, hord z₂ δ₂ hδ₂ hz₂ hx₂⟩

end EigenOrder

section ChebotarevFieldPow

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  {p : ℕ} [hp : Fact p.Prime]

/-- **A finite Galois extension through which `E[p^N]` and two cocycles factor.** -/
theorem exists_isGalois_forall_mem_fixingSubgroup_pow {N : ℕ}
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))) :
    ∃ M : IntermediateField k (SeparableClosure k), FiniteDimensional k M ∧ IsGalois k M ∧
      ∀ g ∈ M.fixingSubgroup, ∃ hg : g ∈ σ₀.fieldRange.fixingSubgroup,
        (absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩ ∈
          torsionKernel (W⁄K) (p ^ N) ∧
        (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩) = 0 ∧
        (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩) = 0 := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  let V : Set (AbsoluteGaloisGroup K) := (torsionKernel (W⁄K) (p ^ N) : Set (AbsoluteGaloisGroup K)) ∩
    ((z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) ⁻¹' {0} ∩
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) ⁻¹' {0})
  have hV : IsOpen V := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · have h : (torsionKernel (W⁄K) (p ^ N) : Set (AbsoluteGaloisGroup K)) =
          ⋂ P : (W⁄K).TorsionCoeff (p ^ N), {h | h • P = P} := by
        ext h
        simp [mem_fixingSubgroup_iff]
      rw [h]
      exact isOpen_iInter_of_finite fun P ↦
        (isOpen_discrete {P}).preimage (continuous_id.smul continuous_const)
    · exact (isOpen_discrete _).preimage (mem_Z1_iff.1 z₁.2).1
    · exact (isOpen_discrete _).preimage (mem_Z1_iff.1 z₂.2).1
  have hNopen : IsOpen (σ₀.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup k)) := by
    have : FiniteDimensional k σ₀.fieldRange :=
      (AlgEquiv.ofInjectiveField σ₀).toLinearEquiv.finiteDimensional
    exact IntermediateField.fixingSubgroup_isOpen _
  let S : Set (AbsoluteGaloisGroup k) := Subtype.val '' (e.symm ⁻¹' V)
  have hS : S ∈ nhds 1 := by
    refine IsOpen.mem_nhds (hNopen.isOpenMap_subtypeVal _ (hV.preimage e.symm.continuous))
      ⟨1, ?_, rfl⟩
    simp only [Set.mem_preimage, map_one]
    exact ⟨one_mem _, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₁.2).2,
      groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₂.2).2⟩
  obtain ⟨L, hL, hLS⟩ := (krullTopology_mem_nhds_one_iff k (SeparableClosure k) S).1 hS
  have := hL
  refine ⟨IntermediateField.normalClosure k L (SeparableClosure k), inferInstance, inferInstance,
    fun g hg ↦ ?_⟩
  have hgL : g ∈ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure L) hg
  obtain ⟨x, hx, rfl⟩ := hLS hgL
  exact ⟨x.2, hx.1, hx.2.1, hx.2.2⟩

end ChebotarevFieldPow

section ChebotarevStepPow

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
  (p : ℕ) [hp : Fact p.Prime]

/-- **Depth-`N` Chebotarev step for two eigenclasses**: for any two `τ`-eigenclasses
`c₁, c₂ ∈ H¹(K, E[p^N])` and any finite set `B` of places of `k`, there exists a level-`p^N`
Kolyvagin place `ℓ` with `ℓ.v ∉ B` preserving the `p`-adic order of both classes:
`ordExp p (loc_ℓ c₁) = ordExp p c₁` and `ordExp p (loc_ℓ c₂) = ordExp p c₂`. -/
theorem exists_kolyvaginPlacePow_ordExp_eq_pair {N : ℕ} (hN : 1 ≤ N)
    (hK : Module.finrank k K = 2) (hp2 : p ≠ 2) (hρ : RhoBarSurjective W p)
    {τ : AbsoluteGaloisGroup k} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff (p ^ N), τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    (c₁ c₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    {δ₁ δ₂ : ZMod (p ^ N)} (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1)
    (hc₁ : galoisConj k K σ₀ W (p ^ N) τ c₁ = δ₁ • c₁)
    (hc₂ : galoisConj k K σ₀ W (p ^ N) τ c₂ = δ₂ • c₂)
    (B : Set (HeightOneSpectrum (𝓞 k))) (hB : B.Finite) :
    ∃ ℓ : KolyvaginPlacePow K W p N, ℓ.v ∉ B ∧
      ordExp p (locAtPow W p N ℓ c₁) = ordExp p c₁ ∧
      ordExp p (locAtPow W p N ℓ c₂) = ordExp p c₂ := by
  classical
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
  obtain ⟨z₂, rfl⟩ := QuotientAddGroup.mk_surjective c₂
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  have hNnormal : (σ₀.fieldRange.fixingSubgroup).Normal := inferInstance
  have hp0 : (p : ℕ) ≠ 0 := hp.out.ne_zero
  have hpN0 : (p ^ N : ℕ) ≠ 0 := pow_ne_zero N hp0
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.2 hp0).isUnit
  have hpNK : IsUnit ((p ^ N : ℕ) : K) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ₀ hK)).2 Iff.rfl
  -- Step 1: the element `σ = τ u` preserving both `ordExp`s.
  obtain ⟨u, hu, hσσ, hv₁, hv₂⟩ := exists_mem_torsionKernel_ordExp_eq_pair σ₀ W hK hp2 hρ hpK hN
    hτN hτ2 hτne z₁ z₂ hδ₁ hδ₂ hc₁ hc₂
  set σ := τ * (e u : AbsoluteGaloisGroup k) with hσ_def
  have hσN : σ ∉ σ₀.fieldRange.fixingSubgroup := fun h ↦
    hτ (by simpa [σ] using mul_mem h (inv_mem (e u).2))
  have hut : ∀ P : W.TorsionCoeff (p ^ N), (e u : AbsoluteGaloisGroup k) • P = P :=
    coe_smul_eq_self_of_smul_eq_self σ₀ W (p ^ N) (smul_eq_self_of_mem_torsionKernel hu)
  have hσP : ∀ P : W.TorsionCoeff (p ^ N), σ • P = τ • P := fun P ↦ by
    rw [hσ_def, mul_smul, hut]
  -- Step 2: the finite Galois field `M`.
  obtain ⟨M, hMfin, hMgal, hM⟩ := exists_isGalois_forall_mem_fixingSubgroup_pow σ₀ W z₁ z₂
  have : NumberField M := NumberField.of_module_finite k M
  have hMP : ∀ g ∈ M.fixingSubgroup, ∀ P : W.TorsionCoeff (p ^ N), g • P = P := fun g hg P ↦ by
    obtain ⟨hgN, htk, -, -⟩ := hM g hg
    have := coe_smul_eq_self_of_smul_eq_self σ₀ W (p ^ N) (smul_eq_self_of_mem_torsionKernel htk) P
    simpa [e] using this
  -- Step 3: Chebotarev, outside `B`, places above `p`, and places ramified in `K` or `M`.
  set q₀ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
  set Bad : Set (HeightOneSpectrum (𝓞 k)) := B ∪ HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 k) {q₀} ∪
    (ramifiedSupport k K : Set _) ∪ (ramifiedSupport k M : Set _)
  have hBad : Bad.Finite := ((hB.union (HeightOneSpectrum.primesAbove_finite _ _
    (Set.finite_singleton q₀))).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  obtain ⟨v, hvC, hvBad⟩ := ((Chebotarev.infinite_frobeniusPrimeSet k M
    (ConjClasses.mk (M.val.restrictNormalHom σ))).sdiff hBad).nonempty
  obtain ⟨hur, hart⟩ := Chebotarev.mem_frobeniusPrimeSet_iff.1 hvC
  simp only [Bad, Set.mem_union, not_or] at hvBad
  obtain ⟨⟨⟨hvB, hvp⟩, hvK⟩, hvM⟩ := hvBad
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (B := 𝓞 K) v
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.1 hw
  set Φ := frobLift (v.adicCompletion k)
  set ι := sepLocalization σ₀ v w
  set X := absoluteGaloisGroupMap ι Φ
  have hconjM : IsConj (M.val.restrictNormalHom σ) (M.val.restrictNormalHom X) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hart]
    exact artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap M.val v hur ι
      (mk_frobLift _)
  obtain ⟨c, hc⟩ := isConj_iff.1 hconjM
  obtain ⟨g₀, hg₀⟩ := M.val.restrictNormalHom_surjective c
  obtain ⟨g, hgN, hgX⟩ : ∃ g ∈ σ₀.fieldRange.fixingSubgroup,
      M.val.restrictNormalHom (g * σ * g⁻¹) = M.val.restrictNormalHom X := by
    by_cases h0 : g₀ ∈ σ₀.fieldRange.fixingSubgroup
    · exact ⟨g₀, h0, by rw [map_mul, map_mul, map_inv, hg₀, hc]⟩
    · refine ⟨g₀ * σ, (Subgroup.mul_mem_iff_of_index_two
        (index_fixingSubgroup_fieldRange σ₀ hK)).2 (iff_of_false h0 hσN), ?_⟩
      rw [show g₀ * σ * σ * (g₀ * σ)⁻¹ = g₀ * σ * g₀⁻¹ by group, map_mul, map_mul, map_inv, hg₀,
        hc]
  set Y := g * σ * g⁻¹ with hY_def
  have hXY : X⁻¹ * Y ∈ M.fixingSubgroup := mem_fixingSubgroup_of_restrictNormalHom_eq M hgX.symm
  have hXXYY : (Y * Y)⁻¹ * (X * X) ∈ M.fixingSubgroup :=
    mem_fixingSubgroup_of_restrictNormalHom_eq M
      (by rw [map_mul _ Y Y, map_mul _ X X, hgX])
  -- Actions on `E[p^N]` (and hence on `E[p]`).
  have hYP : ∀ P : W.TorsionCoeff (p ^ N), Y • P = g • τ • g⁻¹ • P := fun P ↦ by
    rw [hY_def, mul_smul, mul_smul, hσP]
  have hXP : ∀ P : W.TorsionCoeff (p ^ N), X • P = Y • P := fun P ↦ by
    have h := hMP _ hXY P
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h.symm
  have hσσP : ∀ P : W.TorsionCoeff (p ^ N), (σ * σ) • P = P := fun P ↦ by
    rw [mul_smul, hσP, hσP, hτ2]
  have hXXP : ∀ P : W.TorsionCoeff (p ^ N), (X * X) • P = P := fun P ↦ by
    rw [mul_smul, hXP, hXP, hYP, hYP, inv_smul_smul, hτ2, smul_inv_smul]
  have hdvd1 : p ∣ p ^ N := by simpa using Nat.pow_dvd_pow p hN
  have hXP_p : ∀ P : W.TorsionCoeff p, X • P = g • τ • g⁻¹ • P := fun P ↦ by
    apply torsionCoeffCastIncl_injective W hdvd1
    rw [torsionCoeffCastIncl_smul, hXP, hYP,
      ← torsionCoeffCastIncl_smul, ← torsionCoeffCastIncl_smul, ← torsionCoeffCastIncl_smul]
  -- Local degrees.
  have hurK : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    NumberField.isUnramifiedAway_ramifiedSupport (K := k) (L := K) v hvK w.asIdeal
  have : IsUnramified (v.adicCompletion k) (w.adicCompletion K) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have he : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1 :=
    IsUnramified.ramificationIndex_eq_one
  have hXN : X ∉ σ₀.fieldRange.fixingSubgroup := fun h ↦ by
    have hY : Y ∉ σ₀.fieldRange.fixingSubgroup := fun hY ↦
      hσN (by simpa [hY_def, mul_assoc] using hNnormal.conj_mem _ hY g⁻¹)
    obtain ⟨hn, -⟩ := hM _ hXY
    exact hY (by simpa using mul_mem h hn)
  have hf := inertiaDegree_eq_two σ₀ v w hK he hXN
  have hΦ := mk_frobLift (v.adicCompletion k)
  have hΦN := mul_self_mem_fixingSubgroup (localEmb v w) he hf hΦ
  -- Torsion along embeddings.
  have hpNk : IsUnit ((p ^ N : ℕ) : k) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hpNkv : IsUnit ((p ^ N : ℕ) : v.adicCompletion k) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hpNKw : IsUnit ((p ^ N : ℕ) : w.adicCompletion K) := (Nat.cast_ne_zero.2 hpN0).isUnit
  have hbijι := torsionCoeffBaseChange_bijective_of_isUnit W ι hpNk hpNkv
  have hbijτ := torsionCoeffBaseChange_bijective_of_isUnit (W⁄K) (localization w) hpNK hpNKw
  have hfrob_sq : ∀ P : (W⁄(v.adicCompletion k)).TorsionCoeff (p ^ N), Φ • Φ • P = P := by
    intro P
    obtain ⟨Q, rfl⟩ := hbijι.2 P
    rw [← torsionCoeffBaseChange_smul, ← torsionCoeffBaseChange_smul, ← mul_smul, hXXP]
  have hfrob_ne : ∀ δ : ZMod p, δ * δ = 1 →
      ∃ P : (W⁄(v.adicCompletion k)).TorsionCoeff p, Φ • P ≠ δ • P := by
    intro δ hδ
    obtain ⟨Q₀, hQ₀⟩ := hτne δ hδ
    refine ⟨W.torsionCoeffBaseChange ι p (g • Q₀), fun h ↦ hQ₀ ?_⟩
    have hlin : W.torsionCoeffBaseChange ι p (δ • (g • Q₀)) =
        δ • W.torsionCoeffBaseChange ι p (g • Q₀) :=
      ((W.torsionCoeffBaseChange ι p).toZModLinearMap p).map_smul δ _
    rw [← torsionCoeffBaseChange_smul, ← hlin] at h
    have h2 := torsionCoeffBaseChange_injective W ι p h
    rw [hXP_p, inv_smul_smul] at h2
    have hcomm : g • (δ • Q₀) = δ • (g • Q₀) :=
      ((DistribSMul.toAddMonoidHom (W.TorsionCoeff p) g).toZModLinearMap p).map_smul δ Q₀
    rw [← hcomm] at h2
    exact smul_left_cancel g h2
  have hnot_dvd :
      ¬ ((Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w) : ℕ) ∣ p) := by
    intro hdvd
    have hunder : HeightOneSpectrum.under (𝓞 ℚ) w = HeightOneSpectrum.under (𝓞 ℚ) v := by
      rw [← HeightOneSpectrum.under_under (𝓞 k) w, hw]
    have hℓ := (Nat.prime_dvd_prime_iff_eq
      (Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) w)).prop hp.out).1 hdvd
    apply hvp
    rw [HeightOneSpectrum.mem_primesAbove_iff, Set.mem_singleton_iff, ← hunder]
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (hℓ.trans (congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.out⟩)).symm)
  -- Local inertia lands in `G_M`.
  have hinert : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) i ∈ torsionKernel (W⁄K) (p ^ N) ∧
      (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        (absoluteGaloisGroupMap (localization w) i) = 0 ∧
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        (absoluteGaloisGroupMap (localization w) i) = 0 := by
    intro i hi
    have hi' : (absoluteGaloisGroupEquivFixingSubgroup _ _ (localEmb v w) i :
        AbsoluteGaloisGroup (v.adicCompletion k)) ∈
          separableClosureInertiaSubgroup (v.adicCompletion k) := by
      rw [← absoluteGaloisGroupMap_sepEquiv]
      exact AlgHom.map_absoluteGaloisGroupMap_separableClosureInertiaSubgroup_le _ ⟨i, hi, rfl⟩
    have hM' :=
      IntermediateField.absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport
        M v hvM ι hi'
    rw [absoluteGaloisGroupMap_ι_eq σ₀ (localEmb v w) (localization w) ι
      (sepLocalization_spec σ₀ v w) i] at hM'
    obtain ⟨hgN', htk, h1, h2⟩ := hM _ hM'
    simp only [Subtype.coe_eta, ContinuousMulEquiv.symm_apply_apply] at htk h1 h2
    exact ⟨htk, h1, h2⟩
  have hI : ∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
      ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff (p ^ N), i • P = P := fun i hi ↦
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ
      (smul_eq_self_of_mem_torsionKernel (hinert i hi).1)
  let ℓ : KolyvaginPlacePow K W p N :=
    { v := v, w := w, isKolyvagin := ⟨he, hf, hnot_dvd, hI, hfrob_sq, hfrob_ne⟩ }
  -- Frobenius of `K_w` and its image `X²`.
  set fs := frobSq (localEmb v w) Φ hΦN
  have hfsX : (e (absoluteGaloisGroupMap (localization w) fs) : AbsoluteGaloisGroup k) = X * X := by
    rw [← absoluteGaloisGroupMap_ι_eq σ₀ (localEmb v w) (localization w) ι
      (sepLocalization_spec σ₀ v w) fs, coe_frobSq, map_mul]
  have hXXN : X * X ∈ σ₀.fieldRange.fixingSubgroup := hfsX ▸ (e _).2
  have hfs_eq : absoluteGaloisGroupMap (localization w) fs = e.symm ⟨X * X, hXXN⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hfsX
  have hgP : ∀ P : ((W⁄K)⁄(w.adicCompletion K)).TorsionCoeff (p ^ N), fs • P = P :=
    smul_eq_self_of_absoluteGaloisGroupMap (W⁄K) (localization w) hbijτ
      (smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun Q ↦ by rw [hfsX, hXXP])
  have hFrob := frobSq_eq_unramifiedQuotientFrobenius (localEmb v w) he hf hΦ hΦN
  -- `z(X²) = a • z(σ²)`.
  set a := e.symm ⟨g, hgN⟩
  have hσσt : ∀ m : (W⁄K).TorsionCoeff (p ^ N), e.symm ⟨σ * σ, hσσ⟩ • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W (p ^ N) fun P ↦ by
      simp only [e, ContinuousMulEquiv.apply_symm_apply]
      exact hσσP P
  have hval : ∀ z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)),
      (∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨g', hg'N⟩) = 0) →
      (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨X * X, hXXN⟩) =
        a • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨σ * σ, hσσ⟩) := by
    intro z hzM
    obtain ⟨hmN, -⟩ := hM _ hXXYY
    have hYYN : Y * Y ∈ σ₀.fieldRange.fixingSubgroup := by
      have : Y * Y = g * (σ * σ) * g⁻¹ := by rw [hY_def]; group
      rw [this]
      exact hNnormal.conj_mem _ hσσ g
    have hdec : e.symm ⟨X * X, hXXN⟩ = e.symm ⟨Y * Y, hYYN⟩ * e.symm ⟨_, hmN⟩ := by
      apply e.injective
      apply Subtype.ext
      simp only [map_mul, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul]
      group
    have hconj : e.symm ⟨Y * Y, hYYN⟩ = a * e.symm ⟨σ * σ, hσσ⟩ * a⁻¹ := by
      apply e.injective
      apply Subtype.ext
      simp only [a, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, hY_def]
      group
    rw [hdec, (mem_Z1_iff.1 z.2).2, hzM _ hXXYY hmN, smul_zero, zero_add, hconj,
      apply_conj_of_smul_eq_self z hσσt]
  -- Transfer `ordExp p (loc_ℓ [z]) = ordExp p (z(σ²))` via injectivity of `evalH1` on `U`.
  have key : ∀ (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N))),
      (∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨g', hg'N⟩) = 0) →
      (∀ i ∈ separableClosureInertiaSubgroup (w.adicCompletion K),
        (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          (absoluteGaloisGroupMap (localization w) i) = 0) →
      ordExp p (locAtPow W p N ℓ (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))) =
        ordExp p ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
          (e.symm ⟨σ * σ, hσσ⟩)) := by
    intro z hzM hzI
    set lc := (W⁄K).torsionRes (localization w) (p ^ N)
      (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)))
    have hlc_eq : locAtPow W p N ℓ (z : H1 _ _) = lc := rfl
    rw [hlc_eq]
    have hu_loc : lc ∈ unramified ((W⁄K)⁄(w.adicCompletion K)) (p ^ N) := by
      dsimp only [lc]
      rw [mem_unramified, mem_unramifiedTorsionCohomology_iff, torsionRes_eq_explicitMap1,
        explicitMap1_mk]
      exact explicitRes1_eq_zero_of_apply_eq_zero _ _ fun i hi ↦ by
        rw [cocyclesMap1_apply, hzI i hi, map_zero]
    have hev : evalH1 fs hgP lc =
        (W⁄K).torsionCoeffBaseChange (localization w) (p ^ N)
          (a • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨σ * σ, hσσ⟩)) := by
      rw [evalH1_torsionRes, hfs_eq, hval z hzM]
    -- Show `p ^ j • lc = 0 ↔ p ^ j • z(σ²) = 0` for every `j`.
    have hiff : ∀ j : ℕ, p ^ j • lc = 0 ↔
        p ^ j • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨σ * σ, hσσ⟩) = 0 := by
      intro j
      constructor
      · intro h0
        have h1 : evalH1 fs hgP (p ^ j • lc) = 0 := by rw [h0, map_zero]
        rw [map_nsmul, hev, ← map_nsmul, smul_comm] at h1
        have h2 := torsionCoeffBaseChange_injective (W⁄K) (localization w) (p ^ N)
          (h1.trans (map_zero _).symm)
        exact (smul_eq_zero_iff_eq a).1 h2
      · intro h0
        have huj : p ^ j • lc ∈ unramified ((W⁄K)⁄(w.adicCompletion K)) (p ^ N) :=
          (unramified ((W⁄K)⁄(w.adicCompletion K)) (p ^ N)).nsmul_mem hu_loc (p ^ j)
        refine eq_zero_of_mem_unramified_of_evalH1_eq_zero _ (p ^ N) hFrob hgP hI huj ?_
        rw [map_nsmul, hev, ← map_nsmul, smul_comm, h0, smul_zero, map_zero]
    have hlc_pow : p ^ N • lc = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) lc
    have hzv_pow : p ^ N • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N))
        (e.symm ⟨σ * σ, hσσ⟩) = 0 := AddSubgroup.torsionBy.nsmul _
    apply le_antisymm
    · rw [← pow_nsmul_eq_zero_iff_ordExp_le hlc_pow]
      exact (hiff _).mpr (pow_ordExp_nsmul_eq_zero hzv_pow)
    · rw [← pow_nsmul_eq_zero_iff_ordExp_le hzv_pow]
      exact (hiff _).mp (pow_ordExp_nsmul_eq_zero hlc_pow)
  have hzM₁ : ∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
      (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨g', hg'N⟩) = 0 :=
    fun g' hg' _ ↦ (hM g' hg').2.2.1
  have hzM₂ : ∀ g' (hg' : g' ∈ M.fixingSubgroup) (hg'N : g' ∈ σ₀.fieldRange.fixingSubgroup),
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ N)) (e.symm ⟨g', hg'N⟩) = 0 :=
    fun g' hg' _ ↦ (hM g' hg').2.2.2
  exact ⟨ℓ, hvB,
    (key z₁ hzM₁ fun i hi ↦ (hinert i hi).2.1).trans hv₁,
    (key z₂ hzM₂ fun i hi ↦ (hinert i hi).2.2).trans hv₂⟩

/-- **Complex conjugation at modulus `p ^ N`** for a totally complex extension `K/ℚ`: there exists
`τ ∈ G_ℚ \ G_K` with `τ² = 1` (hence acting as an involution on `E[p^N]` for every `N`) and acting
as neither `+1` nor `-1` on `E[p]`. -/
theorem exists_complexConj_pow_of_isTotallyComplex {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ) :
    ∃ τ : AbsoluteGaloisGroup ℚ, τ * τ = 1 ∧ τ ∉ σ₀.fieldRange.fixingSubgroup ∧
      (∀ P : W.TorsionCoeff (p ^ N), τ • τ • P = P) ∧
      (∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P) := by
  obtain ⟨τ, hτsq, hτnot, -, hτne⟩ := exists_complexConj_of_isTotallyComplex σ₀ W p hp2
  exact ⟨τ, hτsq, hτnot, fun P ↦ by rw [← mul_smul, hτsq, one_smul], hτne⟩

end ChebotarevStepPow

end TauTrack.KolyvaginDeep
