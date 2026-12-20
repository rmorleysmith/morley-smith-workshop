/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefinitePlaces
import TauTrack.Kolyvagin.Main
import TauTrack.KolyvaginDeep.ChebotarevDeep
import TauTrack.S56.EulerCoeffCurve

/-!
# From inert Kolyvagin places to signed admissibility

At a good rational prime below a level-p^k Kolyvagin place both the
Frobenius trace and ℓ + 1 vanish modulo p^k. Thus *both* signs work.
-/

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel IsLocalRing
open IsDedekindDomain NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical AdicCompletionExtension

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

set_option maxHeartbeats 600000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p k N q : ℕ} [hp : Fact p.Prime] {ε : ℕ → ℤ}

abbrev below {E : WeierstrassCurve ℚ} (i : KolyvaginPlacePow K E p k) : ℕ :=
  Rat.HeightOneSpectrum.primesEquiv i.v

theorem below_inert {E : WeierstrassCurve ℚ} (i : KolyvaginPlacePow K E p k)
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ))
    (hk : 1 ≤ k) (h2 : below i ≠ 2) : jacobiSym (-(q:ℤ)) (below i) = -1 := by
  let : Fact (below i).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv i.v).2⟩
  rw [← hd, ← Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym
    (Multiquadratic.isFundamentalDiscr_discr hK) ((Fact.out : (below i).Prime).odd_of_ne_two h2),
    Int.cast_natCast,Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK]
  rw [← KolyvaginPlace.w_asIdeal_eq_span_prime hK (i.toKolyvaginPlace hk)]
  exact i.w.isPrime

theorem below_divides {C : WeierstrassCurve ℤ} (i : KolyvaginPlacePow K (C⁄ℚ) p k)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hΔ : ¬ (below i : ℤ) ∣ C.Δ) :
    p ^ k ∣ below i + 1 ∧ (p : ℤ)^k ∣ (C⁄ℚ).LFunction (below i) := by
  let : Fact (below i).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv i.v).2⟩
  let O := 𝒪[i.v.adicCompletion ℚ]
  let W : WeierstrassCurve O := C.map (Int.castRingHom O)
  have hbase : W.baseChange (i.v.adicCompletion ℚ) = (C⁄ℚ)⁄(i.v.adicCompletion ℚ) := by
    simp only [W, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg C.map (RingHom.ext_int _ _)
  have hg := hasGoodReductionAt_of_not_dvd C i.v hΔ
  unfold HasGoodReductionAt at hg
  rw [ratAdicBaseChange_eq] at hg
  obtain ⟨hint,hell⟩ := hg
  obtain ⟨hn,ht⟩ := pow_dvd_prime_add_one_and_trace_of_kolyvaginPlacePow hp2 hk i
  refine ⟨hn,?_⟩
  let := Fintype.ofFinite (ResidueField O)
  let e := ZMod.ringEquivOfPrime (ResidueField O) (Fact.out : (below i).Prime)
    (by rw [← Nat.card_eq_fintype_card]; exact natCard_residueField_rat_eq_primesEquiv i.v)
  rw [LFunction_baseChange_prime C _ hΔ,← frobeniusTrace_map_ringEquiv _ e, ← Nat.cast_pow]
  rw [integralModel_eq_of_baseChange_eq hbase, show W = C.map (Int.castRingHom O) from rfl,
    WeierstrassCurve.map_map] at ht
  rw [WeierstrassCurve.map_map,RingHom.ext_int ((e : ZMod (below i) →+* ResidueField O).comp (Int.castRingHom (ZMod (below i)))) ((residue O).comp (Int.castRingHom O))]
  exact ht


omit [IsGalois ℚ K] in
theorem below_cast {E : WeierstrassCurve ℚ} (i : KolyvaginPlacePow K E p k)
    (hn : p^k ∣ below i + 1) : (below i : ZMod (p^k)) = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  rw [Nat.cast_add,Nat.cast_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Both signed edges are arithmetically eligible at this prime. -/
theorem eligible_of_place {C : WeierstrassCurve ℤ} (i : KolyvaginPlacePow K (C⁄ℚ) p k)
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ)) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hbad : ¬ below i ∣ 2*p*N*q) (hΔ : ¬ (below i : ℤ) ∣ C.Δ)
    (hs : (ε (below i))^2 = 1) : Eligible (C⁄ℚ) N q p k ε (below i) := by
  obtain ⟨hn,ht⟩ := below_divides i hp2 hk hΔ
  have h2 : below i ≠ 2 := by
    intro he
    apply hbad
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv i.v).2,hbad,below_inert i hK hd hk h2,?_,hs,?_⟩
  · intro he
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p (by omega : k ≠ 0)).trans hn)
    rw [Nat.cast_add,Nat.cast_one,he,one_add_one_eq_two] at hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
  · exact dvd_sub ht (dvd_mul_of_dvd_right (by exact_mod_cast hn) _)


/-- Integral eigensplitting. The residual dimension bound and its lift
adapt the internal proof of KolyvaginDeep.lagrangianInvolutionDeep_galoisConjOf.
We retain the basis on torsion before passing to local cohomology. -/
private theorem basis_aux {F : Type} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (p M : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hM : 1 ≤ M)
    (hpM_k : IsUnit ((p ^ M : ℕ) : F)) (hp_k : IsUnit (p : F))
    (Φ : AbsoluteGaloisGroup F)
    (hΦ2 : ∀ P : W.TorsionCoeff (p ^ M), Φ • Φ • P = P)
    (hΦne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P)
    (δ : ZMod (p ^ M)) (hδ : δ * δ = 1) :
    ∃ e : (ZMod (p^M) × ZMod (p^M)) ≃+ W.TorsionCoeff (p^M),
      ∀ a b, Φ • e (a,b) = e (δ*a,-δ*b) := by
  have hpM0 : p ^ M ≠ 0 := pow_ne_zero M hp.out.ne_zero
  let φLin : W.TorsionCoeff (p ^ M) →ₗ[ZMod (p ^ M)] W.TorsionCoeff (p ^ M) :=
    (DistribSMul.toAddMonoidHom (W.TorsionCoeff (p ^ M)) Φ).toZModLinearMap (p ^ M)
  have hφ_inv : ∀ P, φLin (φLin P) = P := hΦ2
  have hcardE : Nat.card (W.TorsionCoeff (p ^ M)) = p ^ (2 * M) := by
    have : NeZero (p ^ M) := ⟨hpM0⟩
    rw [W.natCard_torsionCoeff hpM_k, ← pow_mul, mul_comm M 2]
  have hsplit := eigenEquivProd (p := p) (N := M) hp2 hφ_inv (δ := 1) (mul_one 1)
  have hcard_prod : Nat.card (eigenSubmodule φLin 1) * Nat.card (eigenSubmodule φLin (-1)) =
      p ^ (2 * M) := by
    rw [← Nat.card_prod, ← Nat.card_congr hsplit.toEquiv, hcardE]
  have htors_bound : ∀ σ : ZMod (p ^ M), σ = 1 ∨ σ = -1 →
      Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin σ) p).ker ≤ p := by
    intro σ hσ
    let Ep := W.TorsionCoeff p
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have hcardEp : Nat.card Ep = p ^ 2 := W.natCard_torsionCoeff hp_k
    let σp : ZMod p := if σ = 1 then 1 else -1
    have hσp : σp * σp = 1 := by by_cases h1 : σ = 1 <;> simp [σp, h1]
    let Ep_σ : Submodule (ZMod p) Ep :=
      { carrier := { P : Ep | Φ • P = σp • P }
        add_mem' := fun ha hb ↦ by change Φ • _ = _; rw [smul_add, ha, hb, smul_add]
        zero_mem' := by change Φ • (0 : Ep) = _; rw [smul_zero, smul_zero]
        smul_mem' := fun r a ha ↦ by
          change Φ • (r • a) = σp • (r • a)
          have hlin := ((DistribSMul.toAddMonoidHom Ep Φ).toZModLinearMap p).map_smul r a
          change Φ • (r • a) = r • (Φ • a) at hlin
          rw [hlin, ha, smul_comm] }
    have hEp_ne : Ep_σ ≠ ⊤ := by
      intro htop
      obtain ⟨P, hP⟩ := hΦne σp hσp
      exact hP (by have : P ∈ Ep_σ := htop ▸ Submodule.mem_top; exact this)
    have hdimEp : Module.finrank (ZMod p) Ep = 2 := by
      have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Ep)
      rw [Nat.card_zmod, hcardEp] at h
      exact Nat.pow_right_injective hp.out.two_le h.symm
    have hdim_lt : Module.finrank (ZMod p) Ep_σ < 2 := by
      rw [← hdimEp]
      exact Submodule.finrank_lt hEp_ne
    have hcard_Epσ : Nat.card Ep_σ ≤ p := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Ep_σ), Nat.card_zmod]
      exact (Nat.pow_le_pow_right hp.out.pos (by omega : Module.finrank (ZMod p) Ep_σ ≤ 1)).trans_eq
        (pow_one p)
    let incl : (nsmulAddMonoidHom (α := eigenSubmodule φLin σ) p).ker → Ep_σ :=
      fun x ↦ ⟨⟨x.1.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (congrArg (fun z : eigenSubmodule φLin σ ↦ z.1.1) x.2)⟩, by
        have hx : Φ • x.1.1 = σ • x.1.1 := mem_eigenSubmodule.mp x.1.2
        apply Subtype.ext
        rw [coe_smul_torsionCoeff]
        have hx1 := congrArg Subtype.val hx
        rcases hσ with rfl | rfl
        · simpa [σp] using hx1
        · have hneg1 : (-1 : ZMod (p ^ M)) ≠ (1 : ZMod (p ^ M)) := by
            intro heq
            have h2 : (2 : ZMod (p ^ M)) = 0 := by linear_combination -heq
            have hd : p ^ M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ M)).mp (by exact_mod_cast h2)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
              ((dvd_pow_self p (by omega)).trans hd))
          have hneg : ((-1 : ZMod (p ^ M)) • x.1.1 : W.TorsionCoeff (p ^ M)).1 = -x.1.1.1 := by
            rw [neg_one_smul]; rfl
          rw [coe_smul_torsionCoeff, hneg] at hx1
          simp only [σp, hneg1, ite_false, neg_one_smul]
          exact hx1⟩
    have hincl_inj : Function.Injective incl :=
      fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : Ep_σ ↦ z.1.1) h)))
    exact (Nat.card_le_card_of_injective incl hincl_inj).trans hcard_Epσ
  have h1_one : Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) 1).ker ≤ 1 := by
    have : Subsingleton (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) 1).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
        have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
        rw [ha, hb])⟩
    rw [Nat.card_unique]
  have h1_neg : Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) 1).ker ≤ 1 := by
    have : Subsingleton (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) 1).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
        have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
        rw [ha, hb])⟩
    rw [Nat.card_unique]
  have hle_pos : Nat.card (eigenSubmodule φLin 1) ≤ p ^ M := by
    have h := natCard_ker_nsmul_pow_mul_le (htors_bound 1 (Or.inl rfl)) h1_one M
    have heq : Nat.card (eigenSubmodule φLin 1) =
        Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin 1) (p ^ M * 1)).ker :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x, by
            change (p ^ M * 1) • x = 0
            rw [mul_one]
            exact pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]; exact h.trans_eq (mul_one _)
  have hle_neg : Nat.card (eigenSubmodule φLin (-1)) ≤ p ^ M := by
    have h := natCard_ker_nsmul_pow_mul_le (htors_bound (-1) (Or.inr rfl)) h1_neg M
    have heq : Nat.card (eigenSubmodule φLin (-1)) =
        Nat.card (nsmulAddMonoidHom (α := eigenSubmodule φLin (-1)) (p ^ M * 1)).ker :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x, by
            change (p ^ M * 1) • x = 0
            rw [mul_one]
            exact pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]; exact h.trans_eq (mul_one _)
  have hcard_pos : Nat.card (eigenSubmodule φLin 1) = p ^ M := by
    have hpos : 0 < Nat.card (eigenSubmodule φLin 1) := Nat.card_pos
    have hpos' : 0 < Nat.card (eigenSubmodule φLin (-1)) := Nat.card_pos
    have hpow : p ^ (2 * M) = p ^ M * p ^ M := by rw [two_mul, pow_add]
    nlinarith
  have hcard_neg : Nat.card (eigenSubmodule φLin (-1)) = p ^ M := by
    have hpos : 0 < Nat.card (eigenSubmodule φLin 1) := Nat.card_pos
    have hpos' : 0 < Nat.card (eigenSubmodule φLin (-1)) := Nat.card_pos
    have hpow : p ^ (2 * M) = p ^ M * p ^ M := by rw [two_mul, pow_add]
    nlinarith
  have cyclic (s : ZMod (p^M)) (hs : s*s = 1) :
      Nonempty (ZMod (p^M) ≃+ eigenSubmodule φLin s) := by
    have cases := eq_one_or_eq_neg_one_of_mul_self_eq_one hp2 hs
    have hc : Nat.card (eigenSubmodule φLin s) = p ^ M := by
      rcases cases with rfl|rfl
      · exact hcard_pos
      · exact hcard_neg
    obtain ⟨x,_,hx⟩ := exists_cyclic_gen_of_card_eq_pow hM hc (htors_bound s cases)
    let f : ZMod (p^M) →+ eigenSubmodule φLin s :=
      ⟨⟨fun c => c • x,zero_smul _ _⟩,fun a b => add_smul a b x⟩
    have hf : Function.Surjective f := fun y => by
      obtain ⟨c,he⟩ := hx y
      exact ⟨c,he.symm⟩
    exact ⟨AddEquiv.ofBijective f (hf.bijective_of_nat_card_le (by rw [Nat.card_zmod,hc]))⟩
  obtain ⟨e⟩ := cyclic δ hδ
  obtain ⟨d⟩ := cyclic (-δ) (by rw [neg_mul_neg,hδ])
  refine ⟨(e.prodCongr d).trans (eigenEquivProd hp2 hφ_inv hδ).symm,fun a b => ?_⟩
  change φLin ((e a).val + (d b).val) = (e (δ*a)).val + (d (-δ*b)).val
  rw [map_add,mem_eigenSubmodule.mp (e a).property,mem_eigenSubmodule.mp (d b).property]
  have he : e (δ*a) = δ • e a := (e.toAddMonoidHom.toZModLinearMap _).map_smul δ a
  have hd : d (-δ*b) = -δ • d b := (d.toAddMonoidHom.toZModLinearMap _).map_smul (-δ) b
  rw [he,hd]; rfl


variable {E : WeierstrassCurve ℚ}
local notation "R" => ZMod (p^k)

abbrev abovePlace (i : KolyvaginPlacePow K E p k) : Above K (below i) :=
  ⟨i.v,i.w,rfl,i.isKolyvagin.ramificationIndex_eq,i.isKolyvagin.inertiaDegree_eq⟩

abbrev FrBasis (i : KolyvaginPlacePow K E p k) :=
  (R × R) ≃+ (E⁄(i.v.adicCompletion ℚ)).TorsionCoeff (p^k)

abbrev signedLines (i : KolyvaginPlacePow K E p k) (h : Eligible E N q p k ε (below i))
    (e : FrBasis i) (he : ∀ a b, frobLift (i.v.adicCompletion ℚ) • e (a,b) =
      e ((ε (below i) : R)*a,(below i : R)*ε (below i)*b)) :
    Lines K (⟨below i,h⟩ : Site E N q p k ε) := by
  let f : (R × R) ≃+ Coeff E i.w (p^k) := e.trans (compareTorsion (abovePlace i) E (p^k))
  let π : Coeff E i.w (p^k) →+[AbsoluteGaloisGroup (i.w.adicCompletion K)] Coeff E i.w (p^k) :=
    { toFun := fun x => f ((f.symm x).1,0)
      map_add' := fun x y => by
        rw [map_add f.symm, ← map_add f]
        apply congrArg f
        ext <;> simp
      map_zero' := by simp
      map_smul' := fun g x => by
        rw [i.smul_torsionCoeff_base_eq_self]
        exact (i.smul_torsionCoeff_base_eq_self _ g).symm }
  refine ⟨abovePlace i,π,e,he,fun a b => ?_⟩
  change f ((f.symm (f (a,b))).1,0) = f (a,0)
  rw [AddEquiv.symm_apply_apply]

theorem lines_of_place [E.IsElliptic] (i : KolyvaginPlacePow K E p k)
    (h : Eligible E N q p k ε (below i)) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hn : p^k ∣ below i + 1) :
    ∃ D : Lines K (⟨below i,h⟩ : Site E N q p k ε), D.w = i.w ∧ D.v = i.v := by
  have hs : (ε (below i) : R) * ε (below i) = 1 := by
    rw [← sq,← Int.cast_pow,h.2.2.2.2.1,Int.cast_one]
  have hex := basis_aux (ratAdicBaseChange E i.v) p k hp2 hk
    (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)).isUnit
    (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit _ i.isKolyvagin.frob_sq i.isKolyvagin.frob_ne _ hs
  rw [ratAdicBaseChange_eq] at hex
  obtain ⟨e,he⟩ := hex
  refine ⟨signedLines i h e (fun a b => ?_),rfl,rfl⟩
  rw [he,below_cast i hn,neg_one_mul]

def projection {l : Site E N q p k ε} (D : Lines K l) :=
  (explicitCoeff1 _ _ D.π continuous_of_discreteTopology).comp
    ((E⁄K).torsionRes (localization D.w) (p^k))


/-- Detection before the signed projection, for arbitrary classes.
Apply the two-class theorem to the sum and difference with conjugation.
The two parts cannot both lose order since 2 is a unit. -/
theorem detect_raw [E.IsElliptic] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hρ : RhoBarSurjective E p)
    (x : Global K E (p^k)) {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite) :
    ∃ i : KolyvaginPlacePow K E p k, i.v ∉ B ∧ ordExp p (locAtPow E p k i x) = ordExp p x := by
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  obtain ⟨τ,hsq,hτ,hτ2,hτne⟩ := exists_complexConj_pow_of_isTotallyComplex σ E p hp2 k
  let u := galoisConj ℚ K σ E (p^k) τ
  have huu : u (u x) = x := galoisConj_galoisConj ℚ K σ E (p^k)
    (show τ*τ ∈ σ.fieldRange.fixingSubgroup by rw [hsq]; exact Subgroup.one_mem _) x
  obtain ⟨i,hi,ha,hb⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ E p hk hK hp2 hρ
    hτ hτ2 hτne (x+u x) (x-u x) (δ₁ := 1) (δ₂ := -1) (by simp) (by simp)
    (by change u _ = _; rw [map_add,huu,one_smul,add_comm])
    (by change u _ = _; rw [map_sub,huu,neg_one_smul,neg_sub]) B hB
  let f := locAtPow E p k i
  refine ⟨i,hi,le_antisymm (ordExp_map_le f.toAddMonoidHom
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x)) ?_⟩
  let d := ordExp p (f x)
  have hx : p^d • f x = 0 := (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) (f x)) d).mpr le_rfl
  have hu : f (u x) = localConjAtPow E p k i (f x) :=
    torsionRes_galoisConj_frobLift σ i.v i.w E (p^k) hK hτ
      (by rw [i.isKolyvagin.inertiaDegree_eq]; decide) x
  have hux : p^d • f (u x) = 0 := by rw [hu, ← map_nsmul,hx,map_zero]
  have hpw (y : Global K E (p^k)) (he : ordExp p (f y) = ordExp p y) (hy : p^d • f y = 0) :
      p^d • y = 0 :=
    (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) y) d).mpr
        (he ▸ ordExp_le_of_pow_nsmul hy)
  have ha' := hpw _ ha (by rw [map_add,nsmul_add,hx,hux,add_zero])
  have hb' := hpw _ hb (by rw [map_sub,nsmul_sub,hx,hux,sub_zero])
  have h2 : (2 : R) • (p^d • x) = 0 := by
    rw [two_smul]
    rw [nsmul_add] at ha'
    rw [nsmul_sub] at hb'
    rw [sub_eq_zero.mp hb'] at ha' ⊢
    exact ha'
  exact ordExp_le_of_pow_nsmul ((isUnit_two_zmod_pow hp2 k).smul_eq_zero.mp h2)


omit [IsGalois ℚ K] in
private theorem projected_order (i : KolyvaginPlacePow K E p k)
    (u v : Coeff E i.w (p^k) →+[AbsoluteGaloisGroup (i.w.adicCompletion K)] Coeff E i.w (p^k))
    (h : ∀ z, u z + v z = z)
    (x : LocalH1Pow E p k i) :
    ordExp p (explicitCoeff1 _ _ u continuous_of_discreteTopology x) = ordExp p x ∨
    ordExp p (explicitCoeff1 _ _ v continuous_of_discreteTopology x) = ordExp p x := by
  let a := explicitCoeff1 _ _ u continuous_of_discreteTopology
  let b := explicitCoeff1 _ _ v continuous_of_discreteTopology
  have he : a x + b x = x := by
    induction x using QuotientAddGroup.induction_on with
    | _ z =>
      unfold a b
      rw [explicitCoeff1_mk,explicitCoeff1_mk, ← QuotientAddGroup.mk_add]
      congr 1
      ext g
      exact congrArg Subtype.val (h _)
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x
  have ha := ordExp_map_le a hx
  have hb := ordExp_map_le b hx
  let d := max (ordExp p (a x)) (ordExp p (b x))
  have hd : p^d • x = 0 := by
    rw [← he,nsmul_add]
    rw [(pow_nsmul_eq_zero_iff_ordExp_le (show p^k • a x = 0 by rw [← map_nsmul,hx,map_zero]) d).mpr
        (le_max_left _ _),
      (pow_nsmul_eq_zero_iff_ordExp_le (show p^k • b x = 0 by rw [← map_nsmul,hx,map_zero]) d).mpr
        (le_max_right _ _),zero_add]
  have hm := ordExp_le_of_pow_nsmul hd
  change ordExp p (a x) = ordExp p x ∨ ordExp p (b x) = ordExp p x
  unfold d at hm
  omega


/-- If the sign is still free at a new site then at least one of its
two choices retains the full local order. No eigenclass assumption. -/
theorem signed_order [E.IsElliptic] (i : KolyvaginPlacePow K E p k)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hn : p^k ∣ below i + 1)
    {ε' : ℕ → ℤ} (h : Eligible E N q p k ε (below i))
    (h' : Eligible E N q p k ε' (below i)) (hsign : ε' (below i) = - ε (below i))
    (x : Global K E (p^k)) :
    (∃ D : Lines K (⟨below i,h⟩ : Site E N q p k ε), D.w = i.w ∧
      ordExp p (projection D x) = ordExp p (locAtPow E p k i x)) ∨
    (∃ D : Lines K (⟨below i,h'⟩ : Site E N q p k ε'), D.w = i.w ∧
      ordExp p (projection D x) = ordExp p (locAtPow E p k i x)) := by
  have hs : (ε (below i) : R) * ε (below i) = 1 := by
    rw [← sq,← Int.cast_pow,h.2.2.2.2.1,Int.cast_one]
  have hex := basis_aux (ratAdicBaseChange E i.v) p k hp2 hk
    (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)).isUnit
    (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit _ i.isKolyvagin.frob_sq i.isKolyvagin.frob_ne _ hs
  rw [ratAdicBaseChange_eq] at hex
  obtain ⟨e,he⟩ := hex
  let D := signedLines i h e (fun a b => by rw [he,below_cast i hn,neg_one_mul])
  let D' := signedLines i h' (AddEquiv.prodComm.trans e) (fun a b => by
    change frobLift _ • e (b,a) = e ((below i : R)*ε' (below i)*b,(ε' (below i) : R)*a)
    rw [he,below_cast i hn,hsign,Int.cast_neg,neg_one_mul,neg_neg])
  have hc : ∀ z : Coeff E i.w (p^k), D.π z + D'.π z = z := by
    let f := compareTorsion (abovePlace i) E (p^k)
    intro z
    obtain ⟨y,rfl⟩ := f.surjective z
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective y
    have h₁ : D.π (f (e (a,b))) = f (e (a,0)) := D.projects a b
    have h₂ : D'.π (f (e (a,b))) = f (e (0,b)) := D'.projects b a
    rw [h₁,h₂,← map_add f,← map_add e]
    simp
  rcases projected_order i D.π D'.π hc (locAtPow E p k i x) with h₁|h₂
  · exact Or.inl ⟨D,rfl,h₁⟩
  · exact Or.inr ⟨D',rfl,h₂⟩


/-- For any prescribed bound and any global class (so in particular any
element of any modified Selmer group), a fresh signed prime sees its full
order. The sign assignment changes only at this new prime. -/
theorem detect_fresh [IsTotallyComplex K] {C : WeierstrassCurve ℤ} [(C⁄ℚ).IsElliptic]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ))
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hρ : RhoBarSurjective (C⁄ℚ) p)
    (hN : N ≠ 0) (hq : q ≠ 0) (hΔ : C.Δ ≠ 0)
    (x : Global K (C⁄ℚ) (p^k)) (ε₀ : ℕ → ℤ) (bound : ℕ) :
    ∃ (ε : ℕ → ℤ) (l : Site (C⁄ℚ) N q p k ε) (D : Lines K l),
      bound < l.val ∧ (∀ m ≠ l.val, ε m = ε₀ m) ∧
      ordExp p (projection D x) = ordExp p x := by
  let P := 2*p*N*q
  let b := max bound (max P C.Δ.natAbs)
  let f := fun v : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  obtain ⟨i,hi,ho⟩ := detect_raw hK hp2 hk hρ x ((Set.finite_Iic b).preimage hf.injOn)
  have hlt : b < below i := Nat.lt_of_not_ge hi
  have hlo : bound < below i := lt_of_le_of_lt (le_max_left _ _) hlt
  have hbad : ¬ below i ∣ 2*p*N*q := fun hen =>
    (not_le.mpr (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt))
      (Nat.le_of_dvd (by have := hp.out.pos; positivity) hen)
  have hgood : ¬ (below i : ℤ) ∣ C.Δ := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact fun hen =>
      (not_le.mpr (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt))
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hen)
  let sign := fun t : ℤ => Function.update ε₀ (below i) t
  have h := eligible_of_place (ε := sign 1) i hK hd hp2 hk hbad hgood (by simp [sign])
  have h' := eligible_of_place (ε := sign (-1)) i hK hd hp2 hk hbad hgood (by simp [sign])
  rcases signed_order i hp2 hk (below_divides i hp2 hk hgood).1 h h' (by simp [sign]) x with
    ⟨D,_,he⟩ | ⟨D,_,he⟩
  · exact ⟨_,_,D,hlo,fun _ hm => Function.update_of_ne hm _ _,he.trans ho⟩
  · exact ⟨_,_,D,hlo,fun _ hm => Function.update_of_ne hm _ _,he.trans ho⟩

end TauTrack.Corners.InertTwists.Definite
