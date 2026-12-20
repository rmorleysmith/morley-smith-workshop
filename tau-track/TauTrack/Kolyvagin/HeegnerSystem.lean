module

public import TauTrack.Kolyvagin.DerivativeInvariance
public import TauTrack.Kolyvagin.DescentClass

/-!
# Heegner systems and Kolyvagin's derivative classes

A *Galois level* (`GaloisLevel`) is the data of a finite Galois extension `K[n]/K` inside `Kˢ`
that the descent uses: the open normal subgroup `N = G_{K[n]}` of `G_K`, the abelian group
`Γ = Gal(K[n]/K)` with the restriction `G_K → Γ`, and the group `A = E(K[n])` of points with its
`Γ`-action, embedded in `E(Kˢ)` as the points fixed by `N`.

A *Heegner system* (`HeegnerSystem`) for an elliptic curve `W/K` and a prime `p` is indexed by
the finite sets `s` of a type `ι` of Kolyvagin primes. Its data are the sheet's (S1) and (S2):

* a Galois level `K[s]` for each `s`, with `G_{K[s]} ≤ G_{K[t]}` for `t ⊆ s`;
* for `q ∈ s`, an element `σ_q ∈ Gal(K[s]/K)` of order dividing `m_q`; the `σ_q` generate
  `Gal(K[s]/K[∅])`, and `R_s` is a transversal of `Gal(K[s]/K)/Gal(K[s]/K[∅])`;
* **(S1)** points `y_s ∈ E(K[s])`;
* **(S2)** the trace relation `N_q y_s = a_q y_{s∖q}`, with `N_q = Σ_{i<m_q} σ_q^{i+1}` Tau Ceti's
  `liftedNorm`, read in `E(Kˢ)`;
* `p ∣ m_q` and `p ∣ a_q` for every Kolyvagin prime `q`.

The Heegner points are the system's data. For `K = ℚ(√−7)` and a Kolyvagin prime `ℓ`,
`m_ℓ = ℓ + 1`, `a_ℓ` is the Hecke eigenvalue, and `K[s]` is the ring class field of conductor
`∏_{ℓ ∈ s} ℓ`.

**Theorem** (`HeegnerSystem.smul_derivativePoint_sub_mem`). The derivative point
`P_s = Σ_{r ∈ R_s} r D_s y_s`, with `D_s = ∏_{q ∈ s} D(σ_q, m_q)` the product of Tau Ceti's
Kolyvagin derivatives, is `Gal(K[s]/K)`-invariant modulo `p E(K[s])` (B2).

**Construction** (`HeegnerSystem.kappa`). If `E(K[s])[p] = 0` (B3, a hypothesis here), the
descent class of `P_s` is the Kolyvagin class `κ_s ∈ H¹(K, E[p])` (B4).

**Theorem** (`HeegnerSystem.kappa_empty_eq_kummerMap`, `HeegnerSystem.kappa_empty_ne_zero_iff`).
`P_∅ = Σ_{r ∈ R_∅} r y_∅ = Tr_{K[∅]/K} y_∅` comes from a point `y_K ∈ E(K)` (S5,
`HeegnerSystem.exists_basePointCoeff_eq`), `κ_∅` is the Kummer class of `y_K`, and `κ_∅ ≠ 0`
exactly when `y_K ∉ p E(K)` (B8).

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §§3–4;
Rubin, *Euler Systems* (2000), Chapter IV.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open MonoidAlgebra TauCeti TauCeti.ContCohomology

section Level

variable (G : Type*) [Group G] [TopologicalSpace G] (M : Type*) [AddCommGroup M]
  [DistribMulAction G M] (Γ : Type*) [CommGroup Γ] (A : Type*) [AddCommGroup A]
  [DistribMulAction Γ A]

/-- **A Galois level** `K[n]/K`: the open normal subgroup `N = G_{K[n]}` of `G`, a restriction
`G → Γ = Gal(K[n]/K)` killing `N`, and the `Γ`-module `A = E(K[n])` embedded in `M = E(Kˢ)` as
the points fixed by `N`, compatibly with the actions. -/
structure GaloisLevel where
  /-- The subgroup `G_{K[n]}`. -/
  N : Subgroup G
  normal : N.Normal
  isOpen : IsOpen (N : Set G)
  /-- The restriction `G_K → Gal(K[n]/K)`. -/
  res : G →* Γ
  res_surjective : Function.Surjective res
  res_eq_one : ∀ n ∈ N, res n = 1
  /-- The inclusion `E(K[n]) → E(Kˢ)`. -/
  incl : A →+ M
  incl_injective : Function.Injective incl
  incl_smul : ∀ (g : G) (a : A), incl (res g • a) = g • incl a
  exists_incl_eq : ∀ x : M, (∀ n ∈ N, n • x = x) → ∃ a, incl a = x

namespace GaloisLevel

variable {G M Γ A} (L : GaloisLevel G M Γ A)

/-- The points of `E(K[n])` are fixed by `G_{K[n]}`. -/
theorem smul_incl_of_mem (a : A) {n : G} (hn : n ∈ L.N) : n • L.incl a = L.incl a := by
  rw [← L.incl_smul, L.res_eq_one n hn, one_smul]

/-- **Invariance modulo `p` passes from `A` to `M`.** -/
theorem exists_nsmul_eq_of_mem_nsmulRange {p : ℕ} {x : A}
    (hx : ∀ γ : Γ, γ • x - x ∈ nsmulRange (A := A) p) (g : G) :
    ∃ Q : M, (∀ n ∈ L.N, n • Q = Q) ∧ p • Q = g • L.incl x - L.incl x := by
  obtain ⟨b, hb⟩ := hx (L.res g)
  refine ⟨L.incl b, fun n hn => L.smul_incl_of_mem b hn, ?_⟩
  rw [← map_nsmul, ← L.incl_smul, ← map_sub]
  exact congrArg L.incl hb

/-- **`E(K[n])[p] = 0`, read in `E(Kˢ)`.** -/
theorem eq_zero_of_nsmul {p : ℕ} (hA : ∀ a : A, p • a = 0 → a = 0) (T : M)
    (hT : ∀ n ∈ L.N, n • T = T) (hp : p • T = 0) : T = 0 := by
  obtain ⟨a, rfl⟩ := L.exists_incl_eq T hT
  rw [← map_nsmul] at hp
  rw [hA a (L.incl_injective (hp.trans (map_zero _).symm)), map_zero]

/-- **Descent data for a point of `E(K[n])` invariant modulo `p`.** -/
noncomputable def descentDatum {p : ℕ} (hA : ∀ a : A, p • a = 0 → a = 0) {x : A}
    (hx : ∀ γ : Γ, γ • x - x ∈ nsmulRange (A := A) p) : DescentDatum L.N p (L.incl x) :=
  DescentDatum.ofForall L.normal L.isOpen (fun _ hn => L.smul_incl_of_mem x hn)
    (L.eq_zero_of_nsmul hA) (L.exists_nsmul_eq_of_mem_nsmulRange hx)

/-- **A `Γ`-invariant point of `E(K[n])` is `G`-invariant in `E(Kˢ)`.** -/
theorem smul_incl_eq {x : A} (hx : ∀ γ : Γ, γ • x = x) (g : G) : g • L.incl x = L.incl x := by
  rw [← L.incl_smul, hx]

end GaloisLevel

end Level

section System

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (p : ℕ) (ι : Type*) [DecidableEq ι]
  (Γ : Finset ι → Type*) [∀ s, CommGroup (Γ s)] (A : Finset ι → Type*)
  [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]

/-- **A Heegner system** for `W` and `p`, indexed by the finite sets `s` of Kolyvagin primes
`ι`: the levels `K[s]`, the generators `σ_q`, the transversals `R_s`, and the sheet's (S1) points
`y_s ∈ E(K[s])` and (S2) trace relations. -/
structure HeegnerSystem where
  /-- The level `K[s]`. -/
  level : ∀ s, GaloisLevel (AbsoluteGaloisGroup K) W.PointCoeff (Γ s) (A s)
  /-- `K[t] ⊆ K[s]` for `t ⊆ s`. -/
  N_le : ∀ {s t : Finset ι}, t ⊆ s → (level s).N ≤ (level t).N
  /-- The generator `σ_q` of `Gal(K[s]/K[s∖q])`, in `Gal(K[s]/K)`. -/
  σ : ∀ s, ι → Γ s
  /-- The order `m_q` of `Gal(K[s]/K[s∖q])` (`ℓ + 1` for `k = ℚ`). -/
  m : ι → ℕ
  pow_m : ∀ s, ∀ q ∈ s, σ s q ^ m q = 1
  /-- The trace eigenvalue `a_q`. -/
  a : ι → ℤ
  p_dvd_m : ∀ q, p ∣ m q
  p_dvd_a : ∀ q, (p : ℤ) ∣ a q
  /-- A transversal of `Gal(K[s]/K) / Gal(K[s]/K[∅])`. -/
  R : ∀ s, Finset (Γ s)
  isTransversal : ∀ s (g : Γ s), ∃! r, r ∈ R s ∧ r⁻¹ * g ∈ Subgroup.closure (σ s '' s)
  /-- (S1) The Heegner points `y_s ∈ E(K[s])`. -/
  y : ∀ s, A s
  /-- (S2) `Tr_{K[s]/K[s∖q]} y_s = a_q y_{s∖q}`. -/
  trace : ∀ s, ∀ q ∈ s, (level s).incl (groupRingAct (Γ s) (A s) (liftedNorm ℤ (σ s q) (m q)) (y s))
    = a q • (level (s.erase q)).incl (y (s.erase q))

namespace HeegnerSystem

variable {W p ι Γ A} (H : HeegnerSystem W p ι Γ A)

/-- **The Kolyvagin derivative point** `P_s = Σ_{r ∈ R_s} r D_s y_s`. -/
noncomputable def derivativePoint (s : Finset ι) : A s :=
  ∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q))
    (H.y s)

/-- **(S2) inside `E(K[s])`.** -/
theorem exists_liftedNorm_eq (s : Finset ι) {q : ι} (hq : q ∈ s) :
    ∃ y' : A s, groupRingAct (Γ s) (A s) (liftedNorm ℤ (H.σ s q) (H.m q)) (H.y s) = H.a q • y' := by
  obtain ⟨y', hy'⟩ := (H.level s).exists_incl_eq ((H.level (s.erase q)).incl (H.y (s.erase q)))
    fun n hn => (H.level _).smul_incl_of_mem _ (H.N_le (Finset.erase_subset q s) hn)
  exact ⟨y', (H.level s).incl_injective (by rw [H.trace s q hq, map_zsmul, hy'])⟩

/-- **`D_s y_s` is invariant modulo `p`** under `Gal(K[s]/K[∅])`. -/
theorem smul_derivative_sub_mem (s : Finset ι) :
    ∀ h ∈ Subgroup.closure (H.σ s '' s),
      h • groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q)) (H.y s) -
        groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q)) (H.y s) ∈
      nsmulRange (A := A s) p := by
  refine forall_mem_closure_smul_sub_mem ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨y', hy'⟩ := H.exists_liftedNorm_eq s hq
  exact sub_smul_groupRingAct_prod_mem (H.σ s) H.m hq (H.pow_m s q hq) hy' (H.p_dvd_m q)
    (H.p_dvd_a q)

/-- **B2: the derivative point is invariant modulo `p`** under `Gal(K[s]/K)`. -/
theorem smul_derivativePoint_sub_mem (s : Finset ι) (γ : Γ s) :
    γ • H.derivativePoint s - H.derivativePoint s ∈ nsmulRange (A := A s) p :=
  smul_sum_sub_sum_mem (H.isTransversal s) (H.smul_derivative_sub_mem s) γ

omit [DecidableEq ι] in
/-- At the empty level the generators generate the trivial group. -/
theorem closure_empty_eq (Γ₀ : Type*) [CommGroup Γ₀] (σ : ι → Γ₀) :
    Subgroup.closure (σ '' ((∅ : Finset ι) : Set ι)) = ⊥ := by
  rw [Finset.coe_empty, Set.image_empty, Subgroup.closure_empty]

/-- **`P_∅ = Tr_{K[∅]/K} y_∅` is fixed by `Gal(K[∅]/K)`.** -/
theorem smul_derivativePoint_empty (γ : Γ ∅) :
    γ • H.derivativePoint ∅ = H.derivativePoint ∅ := by
  have hR : ∀ g : Γ ∅, ∃! r, r ∈ H.R ∅ ∧ r⁻¹ * g ∈ (⊥ : Subgroup (Γ ∅)) := by
    simpa only [closure_empty_eq] using H.isTransversal ∅
  have h := smul_sum_sub_sum_mem (p := 0) (x := groupRingAct (Γ ∅) (A ∅)
    (∏ q ∈ (∅ : Finset ι), kolyvaginDerivative ℤ (H.σ ∅ q) (H.m q)) (H.y ∅)) hR
    (fun h hh => by rw [Subgroup.mem_bot.1 hh, one_smul, sub_self]; exact zero_mem _) γ
  obtain ⟨b, hb⟩ := h
  rw [nsmulAddMonoidHom_apply, zero_smul] at hb
  exact sub_eq_zero.1 hb.symm

variable (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0)

/-- The descent data of the derivative point, given `E(K[s])[p] = 0` (B3). -/
noncomputable def descentDatum (s : Finset ι) :
    DescentDatum (H.level s).N p ((H.level s).incl (H.derivativePoint s)) :=
  (H.level s).descentDatum (hA s) (H.smul_derivativePoint_sub_mem s)

variable [W.IsElliptic] (hm : IsUnit (p : K))

/-- **The Kolyvagin class** `κ_s ∈ H¹(K, E[p])`, the descent class of `P_s` (B4). -/
noncomputable def kappa (s : Finset ι) : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p) :=
  (H.descentDatum hA s).kappa hm

/-- **The image of `κ_s` in `H¹(K, E)`** is minus the class of the cocycle `g ↦ Q_g`, with
`p Q_g = (g - 1) P_s` in `E(K[s])`. -/
theorem explicitCoeff1_kappa (s : Finset ι) :
    explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology (H.kappa hA hm s) =
      -(H.descentDatum hA s).classQ :=
  (H.descentDatum hA s).explicitCoeff1_descentClass _

variable [DecidableEq K]

omit [W.IsElliptic] in
/-- **(S5): `P_∅` comes from a point `y_K ∈ E(K)`.** -/
theorem exists_basePointCoeff_eq :
    ∃ yK : W.toAffine.Point, W.basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅) :=
  W.mem_H0_pointCoeff_iff.1 fun g =>
    (H.level ∅).smul_incl_eq H.smul_derivativePoint_empty g

/-- **B8: `κ_∅` is the Kummer class of `y_K`.** -/
theorem kappa_empty_eq_kummerMap {yK : W.toAffine.Point}
    (hyK : W.basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅)) :
    H.kappa hA hm ∅ = W.kummerMap p hm yK := by
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hm ((H.level ∅).incl (H.derivativePoint ∅))
  rw [kappa, DescentDatum.kappa_eq_descentClass _ hm hR]
  exact DescentDatum.descentClass_eq_kummerMap _ hR hm hyK.symm (hR.trans hyK.symm)

/-- **B8: `κ_∅ ≠ 0` exactly when `y_K ∉ p E(K)`.** -/
theorem kappa_empty_ne_zero_iff {yK : W.toAffine.Point}
    (hyK : W.basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅)) :
    H.kappa hA hm ∅ ≠ 0 ↔ ∀ Q : W.toAffine.Point, p • Q ≠ yK := by
  rw [H.kappa_empty_eq_kummerMap hA hm hyK, Ne, WeierstrassCurve.kummerMap_eq_zero_iff hm,
    not_exists]

end HeegnerSystem

end System

end TauTrack.Kolyvagin
