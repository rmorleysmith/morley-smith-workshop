module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.ZSMul
public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Basic
public import TauCeti.RingTheory.FormalGroup.FunctionalEquation
public import TauCeti.RingTheory.PowerSeries.SubstInv
public import Mathlib.NumberTheory.Padics.RingHoms
import all Mathlib.RingTheory.PowerSeries.Basic
import all Mathlib.RingTheory.PowerSeries.Substitution
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.RingTheory.FormalGroup.BaseChange

/-!
# Eichler–Shimura from a formal logarithm

**Theorem** (`frobeniusTrace_eq_of_subst_log`). Let `W` be a Weierstrass curve over `ℤ_p` with
good reduction at `p`, and `z = q + ⋯ ∈ ℤ_p⟦q⟧` a power series whose formal logarithm is
`log_W(z) = ∑ bₙ qⁿ/n`, where `b` satisfies the Hecke relations of an integer `a` at `p`:
`b(pm) = a b(m)` for `p ∤ m` and `b(p²m) = a b(pm) − p b(m)`. Then `a = a_p(W)`.

No bound on `a` is needed (no Ramanujan–Petersson, no Hasse). The argument is Honda's: the two
formal groups `Ŵ` and the one with logarithm `L = ∑ bₙqⁿ/n` are tied by `z`, and the Hecke
relations are a functional equation for `L`.

* `formalSeries_frobeniusIsogeny`, `frobenius_applyPoint_val`: over `𝔽_q` the Frobenius
  endomorphism acts on formal points by `x ↦ x^q`.
* `frobenius_frobenius_applyPoint`: **`π² = a_q π − q`** on formal points, from TauCeti's
  characteristic polynomial of Frobenius.
* `zsmul_ne_zero`, `frobeniusTrace_eq_of_applyPoint`: a formal group over a field has no
  torsion points, so `π² = a π − q` at a single point `x ≠ 0` forces `a = a_q`.
* `frPoint`, `logPoint`, `logPoint_frPoint`, `frPoint_eq_applyPoint`: the substitution
  `q ↦ q^m` and the logarithm on power-series points; in characteristic `p`, `x(q^p) = x(q)^p`.
* `coeff_hecke_lser`, `satisfiesFunctionalEquation_lser`: **the Hecke relations are Hazewinkel's
  functional equation** for `L` with `s₁ = a/p`, `s₂ = −1/p`.
* `frobeniusTrace_eq_of_subst_log`: `u = z(q^{p²}) − (a·z(q^p) − p·z)` in the formal group has
  logarithm `p ∑_{p ∤ n} bₙqⁿ/n`, so `u ≡ 0 (mod p)` by the functional equation lemma (TauCeti
  `exists_coeff_eq_pow_mul_of_subst`); modulo `p` this reads `π² z = a π z − p z`.

## Classical links

* T. Honda, *Formal groups obtained from L-series*, Comment. Math. Univ. St. Pauli 19 (1970)
  `[memory]`: the formal group of an elliptic curve is determined over `ℤ_p` by the Hecke
  polynomial of its `L`-series. The theorem above is the converse direction, the one Eichler–
  Shimura needs.
* M. Hazewinkel, *Formal Groups and Applications* (1978), the functional equation lemma
  `[memory]`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, V.2.3.1 (`π² − a_q π + q = 0`)
  `[memory]`.

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny

noncomputable section

namespace TauTrack.BSDLadder.FormalES

section Frobenius

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)

/-- The formal series of the `q`-Frobenius endomorphism is `X^q`. -/
theorem formalSeries_frobeniusIsogeny :
    (frobeniusIsogeny W.toAffine).formalSeries = PowerSeries.X ^ Nat.card F := by
  apply (formalSeries_eq_iff _ _).mpr
  rw [fieldPullback_frobeniusIsogeny_apply, map_pow, map_pow,
    W.functionFieldLaurentExpansion_neg_genericX_div_genericY]

theorem subst_X_pow {R : Type*} [CommRing R] {a : PowerSeries R} (ha : PowerSeries.HasSubst a)
    (n : ℕ) : PowerSeries.subst a (PowerSeries.X ^ n : PowerSeries R) = a ^ n := by
  rw [← PowerSeries.coe_substAlgHom ha, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X ha]

variable [W.IsElliptic]

/-- Frobenius on power-series points of the formal group: `x ↦ x^q`. -/
theorem frobenius_applyPoint_val (x : (formalGroup W).Point Unit) :
    ((Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x).val =
      x.val ^ Nat.card F := by
  rw [FormalGroupHom.applyPoint_val, Hom.formalGroupHom_toPowerSeries, Hom.formalSeries_ofIsogeny,
    formalSeries_frobeniusIsogeny]
  exact subst_X_pow x.prop _

/-- **`π² = a_q π − q` on formal points.** -/
theorem frobenius_frobenius_applyPoint (x : (formalGroup W).Point Unit) :
    (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint
        ((Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x) =
      W.frobeniusTrace •
          (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x -
        Nat.card F • x := by
  have h := congrArg (fun f ↦ Hom.formalGroupHom f |>.applyPoint x)
    (ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine)
  simp only [Hom.formalGroupHom_comp, FormalGroupHom.comp_applyPoint,
    Hom.formalGroupHom_sub_applyPoint, Hom.formalGroupHom_zsmul, Hom.formalGroupHom_nsmul,
    Hom.formalGroupHom_id] at h
  rw [FormalGroupHom.id_applyPoint, ← FormalGroup.zsmulHom_natCast,
    FormalGroup.zsmulHom_applyPoint, FormalGroup.zsmulHom_applyPoint, natCast_zsmul] at h
  exact h

omit [Finite F] in
/-- **A formal group over a field has no torsion points:** `n • x ≠ 0` for `n ≠ 0`, `x ≠ 0`. -/
theorem zsmul_ne_zero {n : ℤ} (hn : n ≠ 0) {x : (formalGroup W).Point Unit} (hx : x.val ≠ 0) :
    n • x ≠ 0 := by
  intro h
  have hψ := psiFunctionField_ne_zero_of_Δ_ne_zero W.toAffine W.isUnit_Δ.ne_zero hn
  have hne := (mulByIntIsogeny W.toAffine hψ).formalSeries_ne_zero
  rw [formalSeries_mulByIntIsogeny] at hne
  have hv := congrArg Subtype.val h
  rw [← FormalGroup.subst_zsmulSeries, FormalGroup.zero_apply] at hv
  have h0 : PowerSeries.constantCoeff x.val = 0 := x.prop.eq_zero
  have ho := PowerSeries.order_subst h0 ((formalGroup W).zsmulSeries n)
  rw [hv, PowerSeries.order_zero] at ho
  have h1 : PowerSeries.order (x.val : PowerSeries F) ≠ ⊤ :=
    fun h ↦ hx (PowerSeries.order_eq_top.mp h)
  have h2 : ((formalGroup W).zsmulSeries n).order ≠ ⊤ :=
    fun h ↦ hne (PowerSeries.order_eq_top.mp h)
  exact (WithTop.mul_ne_top h1 h2) ho.symm

/-- **The trace is read off the formal group.** If a point `x ≠ 0` satisfies
`π(π x) = a π x − q x`, then `a = a_q(W)`. -/
theorem frobeniusTrace_eq_of_applyPoint {x : (formalGroup W).Point Unit} (hx : x.val ≠ 0)
    {a : ℤ} (h : (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint
        ((Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x) =
      a • (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x -
        Nat.card F • x) :
    W.frobeniusTrace = a := by
  set y := (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x
  have hy : y.val ≠ 0 := by
    rw [frobenius_applyPoint_val]
    exact pow_ne_zero _ hx
  have h2 := frobenius_frobenius_applyPoint W x
  rw [h] at h2
  have h3 : (W.frobeniusTrace - a) • y = 0 := by
    rw [sub_zsmul, (sub_left_inj.mp h2)]
    exact add_neg_cancel _
  by_contra hne
  exact zsmul_ne_zero W (sub_ne_zero.mpr hne) hy h3

end Frobenius

/-! ## Two operations on power-series points -/

section Points

variable {R : Type*} [CommRing R]

/-- The point `x(qᵐ)`: the substitution `q ↦ qᵐ` on power-series points. -/
noncomputable def frPoint (F : FormalGroup R) (m : ℕ) (hm : m ≠ 0) :
    F.Point Unit →+ F.Point Unit :=
  F.substPointHom (a := fun _ : Unit ↦ (PowerSeries.X ^ m : PowerSeries R))
    (PowerSeries.HasSubst.X_pow hm).const

theorem val_frPoint (F : FormalGroup R) (m : ℕ) (hm : m ≠ 0) (x : F.Point Unit) :
    (frPoint F m hm x).val = PowerSeries.expand m hm x.val := by
  rw [frPoint, FormalGroup.val_substPointHom, PowerSeries.expand_apply]
  rfl

theorem mapPointHom_frPoint {S : Type*} [CommRing S] (F : FormalGroup R) (f : R →+* S) (m : ℕ)
    (hm : m ≠ 0) (x : F.Point Unit) :
    F.mapPointHom f Unit (frPoint F m hm x) = frPoint (F.map f) m hm (F.mapPointHom f Unit x) :=
  Subtype.ext <| by
    rw [FormalGroup.val_mapPointHom, val_frPoint, val_frPoint, FormalGroup.val_mapPointHom]
    exact PowerSeries.map_expand m hm f x.val

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The logarithm on power-series points, `x ↦ log_F(x)`, an additive map. -/
noncomputable def logPoint (F : FormalGroup K) : F.Point Unit →+ PowerSeries K where
  toFun x := PowerSeries.subst x.val F.log
  map_zero' := by
    rw [FormalGroup.zero_apply]
    exact PowerSeries.subst_zero_of_constantCoeff_zero F.constantCoeff_log
  map_add' x y := by
    rw [FormalGroup.add_apply]
    exact F.subst_subst_toPowerSeries_log x.prop y.prop

theorem logPoint_apply (F : FormalGroup K) (x : F.Point Unit) :
    logPoint F x = PowerSeries.subst x.val F.log := rfl

theorem logPoint_frPoint (F : FormalGroup K) (m : ℕ) (hm : m ≠ 0) (x : F.Point Unit) :
    logPoint F (frPoint F m hm x) = PowerSeries.expand m hm (logPoint F x) := by
  rw [logPoint_apply, logPoint_apply, val_frPoint]
  exact (PowerSeries.expand_subst m hm x.prop F.log).symm

end Points

section CharP

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- In characteristic `p`, `x(q^p) = x(q)^p`: the substitution is the Frobenius isogeny. -/
theorem frPoint_eq_applyPoint (x : (formalGroup W).Point Unit) :
    frPoint (formalGroup W) p (Fact.out : p.Prime).ne_zero x =
      (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).formalGroupHom.applyPoint x :=
  Subtype.ext <| by
    rw [val_frPoint, frobenius_applyPoint_val, Nat.card_zmod]
    have h := FiniteField.PowerSeries.expand_card (K := ZMod p) x.val
    simp only [ZMod.card] at h
    exact h

end CharP

/-! ## The functional equation of `∑ bₙ qⁿ / n` over `ℤ_p` -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℤ_p` as a subring of `ℚ_p`. -/
abbrev zp (p : ℕ) [Fact p.Prime] : Subring ℚ_[p] := (PadicInt.Coe.ringHom (p := p)).range

theorem isUnit_natCast_padicInt {n : ℕ} (h : ¬ p ∣ n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ h ?_)
  have h' : ‖((n : ℤ) : ℤ_[p])‖ < 1 := by rwa [Int.cast_natCast]
  exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p := p) n).mp h'

theorem div_natCast_mem_zp (x : ℤ_[p]) {n : ℕ} (h : ¬ p ∣ n) : (x : ℚ_[p]) / n ∈ zp p := by
  obtain ⟨u, hu⟩ := isUnit_natCast_padicInt h
  refine ⟨x * ↑u⁻¹, ?_⟩
  have h1 : ((u : ℤ_[p]) : ℚ_[p]) * ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  have hn : (n : ℚ_[p]) ≠ 0 := by
    rw [← PadicInt.coe_natCast, ← hu]
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  show ((x * ↑u⁻¹ : ℤ_[p]) : ℚ_[p]) = _
  rw [PadicInt.coe_mul]
  field_simp
  rw [← PadicInt.coe_natCast, ← hu, mul_assoc, mul_comm _ ((u : ℤ_[p]) : ℚ_[p]), h1, mul_one]

/-- Fermat in `ℤ_p`: `x ≡ x^p (mod p)`. -/
theorem exists_sub_pow_eq_mul (x : ℤ_[p]) : ∃ y : ℤ_[p], x - x ^ p = p * y := by
  have hx : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx

/-- `L(q) = ∑ bₙ qⁿ / n` over `ℚ_p`. -/
noncomputable def lser (b : ℕ → ℤ_[p]) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun n ↦ (b n : ℚ_[p]) / n

theorem coeff_lser (b : ℕ → ℤ_[p]) (n : ℕ) : PowerSeries.coeff n (lser b) = (b n : ℚ_[p]) / n :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_lser (b : ℕ → ℤ_[p]) : PowerSeries.constantCoeff (lser b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lser, Nat.cast_zero, div_zero]

/-- The Hecke data `s₁ = a/p`, `s₂ = −1/p` of the functional equation. -/
noncomputable def heckeS (a : ℤ) (i : ℕ) : ℚ_[p] :=
  if i = 1 then (a : ℚ_[p]) / p else if i = 2 then -1 / p else 0

theorem coeff_functionalEquationSum_heckeS (a : ℤ) {f : PowerSeries ℚ_[p]}
    (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n (functionalEquationSum p (RingHom.id ℚ_[p]) (heckeS a) f) =
      (a : ℚ_[p]) / p * PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero f) -
        1 / p * PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.expand p hp.out.ne_zero f)) := by
  have hp1 := hp.out.one_lt
  have h0 : ∀ i : ℕ, n < i → (if p ^ i ∣ n then (RingHom.id ℚ_[p] ^ i)
      (PowerSeries.coeff (n / p ^ i) f) else 0) = 0 := fun i hi ↦ by
    split_ifs with hd
    · have hlt : n < p ^ i := hi.trans (Nat.lt_pow_self hp1)
      rw [Nat.eq_zero_of_dvd_of_lt hd hlt, Nat.zero_div,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_zero]
    · rfl
  rw [powerSeries_coeff_functionalEquationSum, Finset.sum_eq_add (a := 1) (b := 2) (by norm_num)
    (fun c _ hc ↦ by simp [heckeS, hc.1, hc.2])
    (fun h ↦ by rw [h0 1 (by simpa using h), mul_zero])
    (fun h ↦ by rw [h0 2 (by simp at h; omega), mul_zero])]
  simp only [heckeS, ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false, PowerSeries.coeff_expand,
    pow_one, RingHom.coe_pow, RingHom.coe_id, Function.iterate_id, id_eq]
  have hpp : p ^ 2 ∣ n ↔ p ∣ n ∧ p ∣ n / p := by
    constructor
    · intro h
      have h1 : p ∣ n := (dvd_pow_self p two_ne_zero).trans h
      exact ⟨h1, (Nat.dvd_div_iff_mul_dvd h1).mpr (by rwa [← pow_two])⟩
    · rintro ⟨h1, h2⟩
      rw [pow_two]
      exact (Nat.dvd_div_iff_mul_dvd h1).mp h2
  rw [Nat.div_div_eq_div_mul, ← pow_two]
  by_cases h1 : p ∣ n <;> by_cases h2 : p ^ 2 ∣ n <;> simp_all
  ring

variable {a : ℤ} {b : ℕ → ℤ_[p]}

/-- **The Hecke relations as a coefficient identity**: with `a(n)` multiplicative at `p`,
`p L(q) − a L(q^p) + L(q^{p²})` has `n`-th coefficient `0` for `p ∣ n` and `p bₙ/n` otherwise. -/
theorem coeff_hecke_lser (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) (n : ℕ) :
    (p : ℚ_[p]) * PowerSeries.coeff n (lser b) -
        a * PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero (lser b)) +
        PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.expand p hp.out.ne_zero (lser b))) =
      if p ∣ n then 0 else p * ((b n : ℚ_[p]) / n) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpos := hp.out.pos
  simp only [PowerSeries.coeff_expand, coeff_lser]
  by_cases h1 : p ∣ n
  · obtain ⟨m, rfl⟩ := h1
    simp only [Nat.mul_div_cancel_left _ hpos, dvd_mul_right, ite_true]
    by_cases h2 : p ∣ m
    · obtain ⟨k, rfl⟩ := h2
      simp only [Nat.mul_div_cancel_left _ hpos, dvd_mul_right, ite_true]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      have hk' : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have h := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) (hecke1 k)
      push_cast at h ⊢
      rw [h]
      field_simp
      ring
    · simp only [h2, ite_false, add_zero]
      have hm : m ≠ 0 := fun h ↦ h2 (h ▸ dvd_zero p)
      have hm' : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have h := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) (hecke2 m h2)
      push_cast at h ⊢
      rw [h]
      field_simp
      ring
  · simp only [h1, ite_false]
    ring

/-- **`L = ∑ bₙ qⁿ / n` satisfies Hazewinkel's functional equation** for `s₁ = a/p`,
`s₂ = −1/p` over `ℤ_p`: `L(q) − (a/p) L(q^p) + (1/p) L(q^{p²})` is integral. -/
theorem satisfiesFunctionalEquation_lser
    (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) :
    SatisfiesFunctionalEquation p (RingHom.id ℚ_[p]) (heckeS a) (zp p) (lser b) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine powerSeries_satisfiesFunctionalEquation_iff.mpr fun n ↦ ?_
  have h := coeff_hecke_lser hecke1 hecke2 n
  rw [map_sub, coeff_functionalEquationSum_heckeS a (constantCoeff_lser b)]
  have e : PowerSeries.coeff n (lser b) - ((a : ℚ_[p]) / p *
      PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero (lser b)) -
      1 / p * PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.expand p hp.out.ne_zero (lser b)))) =
      if p ∣ n then 0 else (b n : ℚ_[p]) / n := by
    have e2 : (if p ∣ n then (0 : ℚ_[p]) else p * ((b n : ℚ_[p]) / n)) =
        p * (if p ∣ n then 0 else (b n : ℚ_[p]) / n) := by
      split_ifs <;> ring
    rw [e2] at h
    apply mul_left_cancel₀ hp0
    rw [← h]
    field_simp
    ring
  rw [e]
  split_ifs with hn
  · exact zero_mem _
  · exact div_natCast_mem_zp (b n) hn

theorem mapsTo_id_zp : Set.MapsTo (RingHom.id ℚ_[p]) (zp p) (zp p) := fun _ hx ↦ hx

theorem frobenius_id_zp : ∀ x ∈ zp p, ∃ y ∈ zp p, RingHom.id ℚ_[p] x - x ^ p = p * y := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := exists_sub_pow_eq_mul x
  refine ⟨_, ⟨y, rfl⟩, ?_⟩
  have h := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hy
  push_cast at h
  exact h

theorem natCast_mul_heckeS_mem (a : ℤ) (i : ℕ) : (p : ℚ_[p]) * heckeS a i ∈ zp p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold heckeS
  split_ifs
  · rw [mul_div_cancel₀ _ hp0]
    exact intCast_mem _ a
  · rw [mul_div_cancel₀ _ hp0]
    exact neg_mem (one_mem _)
  · rw [mul_zero]
    exact zero_mem _

end Padic

/-! ## Eichler–Shimura from a formal logarithm -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Eichler–Shimura from a formal logarithm.** Let `W` be a Weierstrass curve over `ℤ_p` with
good reduction, and `z = q + ⋯ ∈ ℤ_p⟦q⟧` a power series whose formal logarithm is
`log_W(z) = ∑ bₙ qⁿ / n`, where `b` satisfies the Hecke relations of an eigenvalue `a ∈ ℤ`
at `p`. Then `a = a_p(W)`.

The proof: `u = z(q^{p²}) − (a z(q^p) − p z)`, taken in the formal group, has logarithm
`p ∑_{p ∤ n} bₙ qⁿ / n` (the Hecke relations), so `u ≡ 0 (mod p)` by Hazewinkel's functional
equation lemma. Modulo `p`, `z(q^p) = z(q)^p` is the Frobenius endomorphism `π`, so
`π² = a π − p` on the formal point `z`, against `π² = a_p π − p`; and `(a − a_p) π z = 0` forces
`a = a_p`, the formal group having no torsion. -/
theorem frobeniusTrace_eq_of_subst_log (W : WeierstrassCurve ℤ_[p])
    [(W.map (PadicInt.toZMod (p := p))).IsElliptic] {z : PowerSeries ℤ_[p]}
    (hz0 : PowerSeries.constantCoeff z = 0) (hz1 : PowerSeries.coeff 1 z = 1) {a : ℤ}
    {b : ℕ → ℤ_[p]} (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m)
    (hlog : PowerSeries.subst (PowerSeries.map (PadicInt.Coe.ringHom (p := p)) z)
      ((formalGroup W).map (PadicInt.Coe.ringHom (p := p))).log = lser b) :
    (W.map (PadicInt.toZMod (p := p))).frobeniusTrace = a := by
  set ι := PadicInt.Coe.ringHom (p := p)
  set π := PadicInt.toZMod (p := p)
  have hp0 : p ≠ 0 := hp.out.ne_zero
  set FA := formalGroup W
  let P : FA.Point Unit := ⟨z, by rw [PowerSeries.HasSubst]; exact hz0 ▸ IsNilpotent.zero⟩
  set Fr := frPoint FA p hp0
  set u := Fr (Fr P) - (a • Fr P - p • P) with hu
  -- the logarithm of `u` over `ℚ_p`
  have hlogu : logPoint (FA.map ι) (FA.mapPointHom ι Unit u) =
      PowerSeries.expand p hp0 (PowerSeries.expand p hp0 (lser b)) -
        (a • PowerSeries.expand p hp0 (lser b) - p • lser b) := by
    simp only [hu, map_sub, map_zsmul, map_nsmul, Fr, mapPointHom_frPoint, logPoint_frPoint]
    rw [show logPoint (FA.map ι) (FA.mapPointHom ι Unit P) = lser b from hlog]
  have hcoef (n : ℕ) : PowerSeries.coeff n (logPoint (FA.map ι) (FA.mapPointHom ι Unit u)) =
      p * (if p ∣ n then 0 else (b n : ℚ_[p]) / n) := by
    rw [hlogu, map_sub, map_sub, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul]
    have h := coeff_hecke_lser hecke1 hecke2 n
    split_ifs at h ⊢ <;> linear_combination h
  -- the logarithm satisfies the functional equation
  have hu1 : IsUnit (PowerSeries.coeff 1 z) := hz1 ▸ isUnit_one
  have hK0 : PowerSeries.constantCoeff (PowerSeries.map ι z) = 0 := by
    rw [PowerSeries.constantCoeff_map, hz0, map_zero]
  have hK1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.map ι z)) := by
    rw [PowerSeries.coeff_map]
    exact hu1.map ι
  have hlog' : (FA.map ι).log = (lser b).subst ((z.substInvOfIsUnit hu1).map ι) := by
    rw [PowerSeries.map_substInvOfIsUnit]
    exact (PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit hK0 hK1).mp hlog
  have hFE : SatisfiesFunctionalEquation p (RingHom.id ℚ_[p]) (heckeS a) (zp p) (FA.map ι).log := by
    rw [hlog']
    refine (satisfiesFunctionalEquation_lser hecke1 hecke2).subst mapsTo_id_zp frobenius_id_zp
      (natCast_mul_heckeS_mem a) (constantCoeff_lser b) ?_ fun d ↦ ?_
    · change PowerSeries.constantCoeff _ = 0
      rw [PowerSeries.constantCoeff_map, PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]
    · change MvPowerSeries.coeff d (MvPowerSeries.map ι _) ∈ _
      rw [MvPowerSeries.coeff_map]
      exact ⟨_, rfl⟩
  -- hence `u ≡ 0 (mod p)`
  have hu0 : PowerSeries.constantCoeff (FA.mapPointHom ι Unit u).val = 0 :=
    (FA.mapPointHom ι Unit u).prop.eq_zero
  have hdiv := hFE.exists_coeff_eq_pow_mul_of_subst mapsTo_id_zp (natCast_mul_heckeS_mem a)
    (FA.map ι).constantCoeff_log ⟨1, one_mem _, by rw [(FA.map ι).coeff_one_log, one_mul]⟩ hu0
    one_ne_zero
    (fun d ↦ by
      rw [← PowerSeries.coeff_def (s := d) (n := d ()) rfl, pow_one]
      have h := hcoef (d ())
      rw [logPoint_apply] at h
      rw [h]
      split_ifs with hd
      · exact ⟨0, zero_mem _, by rw [mul_zero]⟩
      · exact ⟨_, div_natCast_mem_zp (b (d ())) hd, rfl⟩)
  have hred : FA.mapPointHom π Unit u = 0 := by
    apply Subtype.ext
    rw [FormalGroup.val_mapPointHom, FormalGroup.zero_apply]
    refine MvPowerSeries.ext fun d ↦ ?_
    obtain ⟨c, ⟨c', rfl⟩, hc⟩ := hdiv d
    rw [FormalGroup.val_mapPointHom, MvPowerSeries.coeff_map, pow_one] at hc
    have hc' : MvPowerSeries.coeff d u.val = p * c' := by
      apply Subtype.val_injective
      rw [PadicInt.coe_mul, PadicInt.coe_natCast]
      exact hc
    rw [MvPowerSeries.coeff_map, hc', map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      map_zero]
  -- modulo `p`
  have hrel : frPoint (FA.map π) p hp0 (frPoint (FA.map π) p hp0 (FA.mapPointHom π Unit P)) =
      a • frPoint (FA.map π) p hp0 (FA.mapPointHom π Unit P) - p • FA.mapPointHom π Unit P := by
    rw [← sub_eq_zero, ← hred, hu]
    simp only [map_sub, map_zsmul, map_nsmul, Fr, mapPointHom_frPoint]
  have hP : (FA.mapPointHom π Unit P).val ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [FormalGroup.val_mapPointHom] at h1
    change PowerSeries.coeff 1 (PowerSeries.map π z) = PowerSeries.coeff 1 0 at h1
    rw [PowerSeries.coeff_map, hz1, map_one, map_zero] at h1
    exact one_ne_zero h1
  have key : ∀ (G : FormalGroup (ZMod p)), formalGroup (W.map π) = G → ∀ x : G.Point Unit,
      x.val ≠ 0 → frPoint G p hp0 (frPoint G p hp0 x) = a • frPoint G p hp0 x - p • x →
        (W.map π).frobeniusTrace = a := by
    rintro G rfl x hx h
    rw [frPoint_eq_applyPoint, frPoint_eq_applyPoint] at h
    exact frobeniusTrace_eq_of_applyPoint _ hx (by rwa [Nat.card_zmod])
  exact key _ (W.map_formalGroup π) _ hP hrel

end Main

end TauTrack.BSDLadder.FormalES
