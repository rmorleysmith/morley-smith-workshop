module

public import TauTrack.HeegnerBridge.Transport
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# The Heegner system of a modular bridge over the ring class tower

For a modular bridge `B : ModularBridge N W`, a Heegner prime `H` of an imaginary quadratic field
`K` whose class in the class group of `K` is not of order `≤ 2`, and the Kolyvagin conductors
`f_s = ∏_{ℓ ∈ s} q_ℓ`:

* `systemPoint … s ∈ W(K[f_s])` is the Heegner point of the trivial class of conductor `f_s`
  (condition (S1) of `TauTrack.Kolyvagin.RingClassHeegnerPoints`);
* `trace_systemPoint` is condition (S2), in the form of the field `trace`, from the Hecke relation
  of the parametrisation with `a_q` the trace of Frobenius of `W` at `q`;
* `exists_basePointCoeff_eq_incl_sum` and `heegnerYK` give condition (S5): the trace of
  `y_∅` from `K[1]` to `K` is a point `y_K ∈ W(K)`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open IsDedekindDomain
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## The level is not a Kolyvagin prime -/

section NotInert

variable {K : Type} [Field K] [NumberField K] {N : ℕ} [Fact N.Prime]

/-- Under the Heegner hypothesis `N` is not inert in `K`. -/
theorem HeegnerPrime.not_isPrime_span (H : HeegnerPrime K N) (hK : Module.finrank ℚ K = 2) :
    ¬ (Ideal.span {(N : 𝓞 K)}).IsPrime := by
  intro hP
  have hN : N.Prime := Fact.out
  have hne : Ideal.span {(N : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne_zero
  have hmax : (Ideal.span {(N : 𝓞 K)}).IsMaximal := hP.isMaximal hne
  have hle : Ideal.span {(N : 𝓞 K)} ≤ H.𝔫 := by
    rw [Ideal.span_singleton_le_iff_mem]
    have := Ideal.absNorm_mem H.𝔫
    rwa [H.absNorm_𝔫] at this
  have htop : H.𝔫 ≠ ⊤ := fun h => by
    have := H.absNorm_𝔫
    rw [h, Ideal.absNorm_top] at this
    exact hN.ne_one this.symm
  have heq := hmax.eq_of_le htop hle
  have hnorm : Ideal.absNorm (Ideal.span {(N : 𝓞 K)}) = N ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hcast : (N : 𝓞 K) = algebraMap ℤ (𝓞 K) (N : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis K),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
    simp [Int.natAbs_pow]
  rw [heq, H.absNorm_𝔫] at hnorm
  nlinarith [hN.two_le]

end NotInert

/-! ## Non-degeneracy at every conductor from conductor one -/

section NonDegenerate

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) {N : ℕ} [Fact N.Prime] (H : HeegnerPrime K N)

omit [IsTotallyComplex K] in
theorem cls_ne_cls'_of_eq {f f' : ℕ} [NeZero f] [NeZero f'] (h : f' = f) (hNf : ¬ N ∣ f)
    (hNf' : ¬ N ∣ f') (hnd : H.cls hK f' hNf' ≠ H.cls' hK f' hNf') :
    H.cls hK f hNf ≠ H.cls' hK f hNf := by
  subst h
  exact hnd

/-- If the classes of `𝔫` and `𝔫'` differ in the class group of `K`, they differ in `Pic(O_f)`
for every conductor `f` prime to `N`. -/
theorem cls_ne_cls'_of_one (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (f : ℕ)
    [NeZero f] (hNf : ¬ N ∣ f) : H.cls hK f hNf ≠ H.cls' hK f hNf :=
  cls_ne_cls'_of_eq hK H (one_mul f) hNf (by rwa [one_mul])
    (cls_ne_cls'_mul hK H 1 (q := f) hN1 (by rwa [one_mul]) hnd1)

end NonDegenerate

/-! ## Descent of a trace -/

section Descent

variable {K : Type} [Field K] [DecidableEq K]

open scoped Classical in
/-- **(S5), abstractly**: the trace of a point of `E(L)` over a finite abelian extension `L/K`
is the image of a point of `E(K)`. -/
theorem exists_basePointCoeff_eq_incl_sum (WK : WeierstrassCurve K)
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    [Fintype (AbelianGal K L)] (P : (WK⁄L).toAffine.Point) :
    ∃ yK : WK.toAffine.Point, WK.basePointCoeff yK =
      (abelianGaloisLevel WK L).incl (∑ γ : AbelianGal K L, γ • P) :=
  WK.mem_H0_pointCoeff_iff.1 fun g =>
    (abelianGaloisLevel WK L).smul_incl_eq (fun γ => by
      rw [Finset.smul_sum]
      simp_rw [smul_smul]
      exact Fintype.sum_bijective (γ * ·) (Group.mulLeft_bijective γ) _ _ (fun _ => rfl)) g

end Descent

/-! ## The system over the Kolyvagin conductors -/

section System

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)
  (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
  {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  {N : ℕ} [Fact N.Prime] [NeZero N] (B : ModularBridge N W)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

include hK in
omit [IsTotallyComplex K] [DecidableEq K] [W.IsElliptic] [NeZero N] in
/-- The level does not divide a Kolyvagin conductor: Kolyvagin primes are inert, `N` is not. -/
theorem not_dvd_kolyvaginConductor (H : HeegnerPrime K N)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) : ¬ N ∣ kolyvaginConductor s := by
  have hN : N.Prime := Fact.out
  intro hdvd
  obtain ⟨q, -, hq⟩ := Prime.exists_mem_finset_dvd (Nat.prime_iff.mp hN) hdvd
  have hNq : N = kolyvaginPrime K W p B₁ q :=
    (Nat.prime_dvd_prime_iff_eq hN (kolyvaginPrime_prime q)).mp hq
  refine H.not_isPrime_span hK ?_
  rw [hNq, ← kolyvaginPlace_asIdeal_eq hK q]
  exact q.1.w.isPrime

/-- **(S1)** The Heegner point `y_s ∈ W(K[f_s])` of the trivial class of the Kolyvagin
conductor `f_s`. -/
def systemPoint (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  B.point hK ψ H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK H s) (Or.inr hdiscr)
    (cls_ne_cls'_of_one hK H hN1 hnd1 _ (not_dvd_kolyvaginConductor hK H s)) 1

omit [DecidableEq K] in
open scoped Classical in
/-- **(S2)** The norm relation `Tr_{K[s]/K[s∖q]} y_s = a_q • y_{s∖q}` in the form of the field
`trace` of `RingClassHeegnerPoints`, from the Hecke relation of the parametrisation with the
traces of Frobenius of `W`. -/
theorem trace_systemPoint (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) :
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s q)
          (kolyvaginPrime K W p B₁ q + 1))
        (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      frobeniusTraceAt W q.1.v (hgood q.1.v q.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase q)))).incl
          (systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q)) := by
  have hℓ : (kolyvaginPrime K W p B₁ q).Prime := kolyvaginPrime_prime q
  have : Fact (kolyvaginPrime K W p B₁ q).Prime := ⟨hℓ⟩
  have hndvd : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hinert : (Ideal.span {((kolyvaginPrime K W p B₁ q : ℕ) : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hf_eq : kolyvaginConductor s =
      kolyvaginConductor (s.erase q) * kolyvaginPrime K W p B₁ q := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
    exact hmul.symm.trans (mul_comm _ _)
  let σ := ringClassGen hK hdiscr kolyvaginPrime_prime (kolyvaginPrime_injective hK)
    (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s q
  have hmem := ringClassGen_mem_ker_erase hK hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  have hord := orderOf_ringClassGen hK hdiscr kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun r => r.1.w) (kolyvaginPlace_asIdeal_eq hK) s hq
  apply mapPointCoeffToC_injective W K ψ
  rw [mapPointCoeffToC_incl, map_zsmul, mapPointCoeffToC_incl]
  have hrhs : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
      (ψ.comp (ringClassFieldOf K (kolyvaginConductor (s.erase q))).val.toRingHom)
      (systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q)) =
      B.pointC (heegnerTau hK ψ H (kolyvaginConductor (s.erase q))
        (not_dvd_kolyvaginConductor hK H (s.erase q)) 1) :=
    mapPointToC_point B hK ψ H (kolyvaginConductor (s.erase q)) _ _ _ 1
      (heegnerTau_spec hK ψ H (kolyvaginConductor (s.erase q)) _ 1)
  rw [hrhs, liftedNorm, map_sum, LinearMap.sum_apply, map_sum]
  have hstep : ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
      mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
        (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
        (groupRingAct _ _ (MonoidAlgebra.of ℤ _ (σ ^ (i + 1)))
          (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      ∑ i ∈ Finset.range (kolyvaginPrime K W p B₁ q + 1),
        mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
          (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
          ((σ ^ (i + 1)) • systemPoint hK hdiscr B ψ H hN1 hnd1 s) :=
    Finset.sum_congr rfl fun i _ => by rw [groupRingAct_of]
  rw [hstep]
  exact sum_pow_smul_point B hK ψ H (kolyvaginConductor (s.erase q)) (kolyvaginPrime K W p B₁ q)
    (kolyvaginConductor s) hf_eq hndvd hinert
    (not_dvd_kolyvaginConductor hK H (s.erase q)) (not_dvd_kolyvaginConductor hK H s)
    (Or.inr hdiscr) (Or.inr hdiscr)
    (cls_ne_cls'_of_one hK H hN1 hnd1 _ (not_dvd_kolyvaginConductor hK H (s.erase q)))
    (cls_ne_cls'_of_one hK H hN1 hnd1 _ (not_dvd_kolyvaginConductor hK H s))
    (frobeniusTraceAt W q.1.v (hgood q.1.v q.2)) (hHecke q) σ hmem hord

open scoped Classical in
/-- **(S5)** There is a point `y_K ∈ W(K)` with `y_K = Tr_{K[1]/K}(y_∅)`. -/
theorem exists_yK (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
    ∃ yK : (W⁄K).toAffine.Point, (W⁄K).basePointCoeff yK =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • systemPoint hK hdiscr B ψ H hN1 hnd1 (∅ : Finset (KolyvaginPlaceAway K W p B₁))) := by
  let _ : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
  exact exists_basePointCoeff_eq_incl_sum (W⁄K) _ _

open scoped Classical in
/-- **The Heegner point `y_K ∈ W(K)`** of the bridge: the trace of `y_∅` from `K[1]` to `K`. -/
def heegnerYK (p : ℕ) [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ))) (hN1 : ¬ N ∣ 1)
    (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) : (W⁄K).toAffine.Point :=
  (exists_yK (p := p) (B₁ := B₁) hK hdiscr B ψ H hN1 hnd1).choose

open scoped Classical in
/-- **A ring class Heegner system from a modular bridge, given (S3) and (S4).** The points
`y_s`, the base point `y_K`, and the conditions (S1), (S2), (S5) are those of this folder; the
Frobenius congruence (S3) and the conjugation relation (S4) for these points are arguments. -/
def ringClassHeegnerPointsOf (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (ε : ℤ)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (hfrob : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)) (_ : s.card ≤ 2)
      (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
      ∀ (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))),
      ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
          (γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
        ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
          (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
          (abelianGalProj
            (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
              systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q)))
    (τ₀ : AbsoluteGaloisGroup ℚ) (hτ₀ : τ₀ ∉ σ₀.fieldRange.fixingSubgroup)
    (σ' : ∀ s : Finset (KolyvaginPlaceAway K W p B₁),
      AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (t : ∀ s : Finset (KolyvaginPlaceAway K W p B₁),
      ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point)
    (ht : ∀ s, IsOfFinAddOrder (t s))
    (hconj : ∀ s : Finset (KolyvaginPlaceAway K W p B₁),
      conjPoint ℚ K σ₀ W τ₀
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • σ' s • systemPoint hK hdiscr B ψ H hN1 hnd1 s + t s)) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε
      (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1) where
  y s _ := systemPoint hK hdiscr B ψ H hN1 hnd1 s
  trace_y_empty := (exists_yK (p := p) (B₁ := B₁) hK hdiscr B ψ H hN1 hnd1).choose_spec
  trace s _ q hq := trace_systemPoint hK hdiscr B ψ H hN1 hnd1 hgood hHecke s q hq
  frob_cong s hs q hq γ := hfrob s hs q hq γ
  τ₀ := τ₀
  τ₀_not_mem := hτ₀
  σ' s _ := σ' s
  t s _ := t s
  isOfFinAddOrder_t s _ := ht s
  conj_y s _ := hconj s

end System

end TauTrack.HeegnerBridge
