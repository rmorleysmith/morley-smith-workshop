module

public import TauTrack.Kolyvagin.HeegnerSystem
public import TauTrack.Kolyvagin.DescentConj

/-!
# The eigenvalues of complex conjugation on Kolyvagin classes

Let `K/k` be a normal extension embedded in `kˢ` by `σ₀`, `W` an elliptic curve over `k`, and
`H` a Heegner system for `W⁄K` (`HeegnerSystem.lean`). An element `τ ∈ G_k` acts on `E(Kˢ)`
(`conjPoint`) and on `H¹(K, E[p])` (`galoisConj`).

*Conjugation data* (`HeegnerConj`) for `τ` and a sign `ε` are the sheet's (S4):

* `τ` normalises each `G_{K[s]}`, and acts on `Gal(K[s]/K)` by inversion
  (`K[s]/k` is generalized dihedral);
* **(S4)** `τ y_s = ε σ'_s y_s + t_s` for some `σ'_s ∈ Gal(K[s]/K)` and a torsion point `t_s` of
  order prime to `p`.

**Theorem** (`HeegnerConj.conjA_derivativePoint_sub_mem`). `τ P_s ≡ ε (-1)^{|s|} P_s` modulo
`p E(K[s])`. The steps:

* `τ` inverts the action, so `τ D(σ) = D(σ⁻¹) τ`;
* `D(σ⁻¹) ≡ -D(σ)` modulo `m`, by Tau Ceti's change of generator for Kolyvagin derivatives;
* the torsion `t_s` is divisible by `p`;
* `R_s⁻¹ σ'_s` is again a transversal, so it gives the same sum modulo `p`.

**Theorem** (`HeegnerConj.galoisConj_kappa`, B5). `τ κ_s = ε (-1)^{|s|} κ_s`, by
`τ κ(P) = κ(τ P)` (`DescentConj.lean`) and the linearity of descent classes.

Classical: Gross, *Kolyvagin's work on modular elliptic curves* (1991), Proposition 5.4;
Rubin, *Euler Systems* (2000), §4.4.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open MonoidAlgebra TauCeti TauCeti.ContCohomology WeierstrassCurve

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) [Normal k K] {W : WeierstrassCurve k} {p : ℕ}
  {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
  {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]

/-- Conjugation by `τ⁻¹` undoes conjugation by `τ` on `G_K`. -/
theorem conjGal_conjGal_inv (τ : AbsoluteGaloisGroup k) (h : AbsoluteGaloisGroup K) :
    conjGal k K σ₀ τ (conjGal k K σ₀ τ⁻¹ h) = h := by
  rw [conjAut_mul, inv_mul_cancel]
  apply (absoluteGaloisGroupEquivFixingSubgroup k K σ₀).injective
  apply Subtype.ext
  rw [coe_conjAut, inv_one, one_mul, mul_one]

/-- **Conjugation data** for a Heegner system: an element `τ ∈ G_k` normalising each
`G_{K[s]}` and inverting `Gal(K[s]/K)`, and the sheet's (S4): `τ y_s = ε σ'_s y_s + t_s` with
`t_s` torsion of order prime to `p`. -/
structure HeegnerConj (H : HeegnerSystem (W⁄K) p ι Γ A) (τ : AbsoluteGaloisGroup k) (ε : ℤ) where
  conjGal_mem : ∀ s, ∀ n ∈ (H.level s).N, conjGal k K σ₀ τ n ∈ (H.level s).N
  res_conjGal : ∀ s (h : AbsoluteGaloisGroup K),
    (H.level s).res (conjGal k K σ₀ τ h) = ((H.level s).res h)⁻¹
  /-- The element `σ'_s` of (S4). -/
  σ' : ∀ s, Γ s
  /-- The torsion point `t_s` of (S4). -/
  t : ∀ s, A s
  exists_coprime : ∀ s, ∃ n : ℕ, n.Coprime p ∧ n • t s = 0
  /-- (S4) `τ y_s = ε σ'_s y_s + t_s`. -/
  conj_y : ∀ s, conjPoint k K σ₀ W τ ((H.level s).incl (H.y s)) =
    (H.level s).incl (ε • σ' s • H.y s + t s)

namespace HeegnerConj

variable {σ₀} {H : HeegnerSystem (W⁄K) p ι Γ A} {τ : AbsoluteGaloisGroup k} {ε : ℤ}
  (C : HeegnerConj σ₀ H τ ε)

include C in
/-- `τ` maps `E(K[s])` to itself. -/
theorem exists_incl_eq_conjPoint (s : Finset ι) (a : A s) :
    ∃ b : A s, (H.level s).incl b = conjPoint k K σ₀ W τ ((H.level s).incl a) :=
  (H.level s).exists_incl_eq _ fun n hn => by
    rw [← conjPoint_smul, (H.level s).smul_incl_of_mem a (C.conjGal_mem s n hn)]

/-- **The action of `τ` on `E(K[s])`.** -/
noncomputable def conjA (s : Finset ι) : A s →+ A s where
  toFun a := (C.exists_incl_eq_conjPoint s a).choose
  map_zero' := (H.level s).incl_injective (by
    rw [(C.exists_incl_eq_conjPoint s 0).choose_spec, map_zero, map_zero])
  map_add' a b := (H.level s).incl_injective (by
    rw [(C.exists_incl_eq_conjPoint s (a + b)).choose_spec, map_add, map_add, map_add,
      (C.exists_incl_eq_conjPoint s a).choose_spec, (C.exists_incl_eq_conjPoint s b).choose_spec])

theorem incl_conjA (s : Finset ι) (a : A s) :
    (H.level s).incl (C.conjA s a) = conjPoint k K σ₀ W τ ((H.level s).incl a) :=
  (C.exists_incl_eq_conjPoint s a).choose_spec

/-- **`τ` inverts `Gal(K[s]/K)`**: `τ (γ a) = γ⁻¹ τ a`. -/
theorem conjA_smul (s : Finset ι) (γ : Γ s) (a : A s) : C.conjA s (γ • a) = γ⁻¹ • C.conjA s a := by
  obtain ⟨h₀, rfl⟩ := (H.level s).res_surjective γ
  set h' := conjGal k K σ₀ τ⁻¹ h₀
  have hh : conjGal k K σ₀ τ h' = h₀ := conjGal_conjGal_inv σ₀ τ h₀
  have hres : (H.level s).res h' = ((H.level s).res h₀)⁻¹ := by
    rw [← hh, C.res_conjGal, inv_inv]
  apply (H.level s).incl_injective
  rw [← hres, incl_conjA, (H.level s).incl_smul, (H.level s).incl_smul, ← hh, conjPoint_smul,
    ← C.incl_conjA]

/-- (S4) inside `E(K[s])`. -/
theorem conjA_y (s : Finset ι) : C.conjA s (H.y s) = ε • C.σ' s • H.y s + C.t s :=
  (H.level s).incl_injective (by rw [incl_conjA, C.conj_y])

include C in
/-- **The torsion of order prime to `p` is divisible by `p`.** -/
theorem t_mem_nsmulRange (s : Finset ι) : C.t s ∈ nsmulRange (A := A s) p := by
  obtain ⟨n, hcop, hn⟩ := C.exists_coprime s
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop.symm
  refine ⟨u • C.t s, ?_⟩
  have hv : (v * n) • C.t s = 0 := by rw [← smul_smul, natCast_zsmul, hn, smul_zero]
  calc (nsmulAddMonoidHom p) (u • C.t s) = ((p : ℤ) * u) • C.t s := by
        rw [nsmulAddMonoidHom_apply, ← smul_smul, natCast_zsmul]
    _ = (u * p + v * n) • C.t s := by rw [add_smul, hv, add_zero, mul_comm]
    _ = C.t s := by rw [huv, one_smul]

omit [DecidableEq ι] in
/-- The group ring preserves `p A`. -/
theorem _root_.TauTrack.Kolyvagin.groupRingAct_mem_nsmulRange {B V : Type*} [CommGroup B]
    [AddCommGroup V] [DistribMulAction B V] (x : MonoidAlgebra ℤ B) {a : V}
    (ha : a ∈ nsmulRange (A := V) p) : groupRingAct B V x a ∈ nsmulRange (A := V) p := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨groupRingAct B V x b, by rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply,
    map_nsmul]⟩

/-- **`τ D_s y_s ≡ ε (-1)^{|s|} σ'_s D_s y_s` modulo `p`.** -/
theorem conjA_derivative_sub_mem (s : Finset ι) :
    C.conjA s (groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q))
        (H.y s)) -
      (ε * (-1) ^ s.card) • C.σ' s •
        groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q)) (H.y s) ∈
      nsmulRange (A := A s) p := by
  set D := ∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q)
  set ρ := groupRingAct (Γ s) (A s)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (prod_kolyvaginDerivative_inv_sub_mem (H.σ s) H.m
    (H.pow_m s) (fun q _ => H.p_dvd_m q))
  have hinv : groupRingInv (Γ s) D = ((-1 : ℤ) ^ s.card) • D + w * (p : MonoidAlgebra ℤ (Γ s)) := by
    rw [map_prod, hw]
    simp only [groupRingInv_kolyvaginDerivative, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, add_sub_cancel, D]
  have hexp : C.conjA s (ρ D (H.y s)) = (ε * (-1) ^ s.card) • C.σ' s • ρ D (H.y s) +
      (((-1 : ℤ) ^ s.card) • ρ D (C.t s) + ρ w (p • (ε • C.σ' s • H.y s + C.t s))) := by
    rw [map_groupRingAct (C.conjA s) (C.conjA_smul s) D (H.y s), hinv, C.conjA_y]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, map_mul,
      mul_apply_eq_comp, map_natCast, natCast_apply_eq_smul, groupRingAct_smul, smul_add,
      smul_smul, smul_comm p ε, ρ]
    abel
  rw [hexp, add_sub_cancel_left]
  have h1 : ((-1 : ℤ) ^ s.card) • ρ D (C.t s) ∈ nsmulRange (A := A s) p :=
    zsmul_mem (groupRingAct_mem_nsmulRange D (C.t_mem_nsmulRange s)) _
  have h2 : ρ w (p • (ε • C.σ' s • H.y s + C.t s)) ∈ nsmulRange (A := A s) p :=
    groupRingAct_mem_nsmulRange w ⟨_, rfl⟩
  exact add_mem h1 h2

/-- **`τ P_s ≡ ε (-1)^{|s|} P_s` modulo `p E(K[s])`.** -/
theorem conjA_derivativePoint_sub_mem (s : Finset ι) :
    C.conjA s (H.derivativePoint s) - (ε * (-1) ^ s.card) • H.derivativePoint s ∈
      nsmulRange (A := A s) p := by
  set X := groupRingAct (Γ s) (A s) (∏ q ∈ s, kolyvaginDerivative ℤ (H.σ s q) (H.m q)) (H.y s)
  set z := ε * (-1) ^ s.card
  have hsum : C.conjA s (H.derivativePoint s) = ∑ r ∈ H.R s, r⁻¹ • C.conjA s X := by
    simp only [HeegnerSystem.derivativePoint, map_sum, C.conjA_smul, X]
  have hf : ∀ g : Γ s, ∃! r, r ∈ H.R s ∧ (r⁻¹ * C.σ' s)⁻¹ * g ∈ Subgroup.closure (H.σ s '' s) := by
    intro g
    obtain ⟨r, ⟨hr, hrg⟩, huniq⟩ := H.isTransversal s (C.σ' s * g⁻¹)
    have key : ∀ r', (r'⁻¹ * C.σ' s)⁻¹ * g = (r'⁻¹ * (C.σ' s * g⁻¹))⁻¹ := fun r' => by
      simp [mul_inv_rev, mul_left_comm, mul_comm]
    refine ⟨r, ⟨hr, ?_⟩, fun r' ⟨hr', h'⟩ => huniq r' ⟨hr', ?_⟩⟩
    · rw [key]
      exact Subgroup.inv_mem _ hrg
    · rw [key] at h'
      exact inv_mem_iff.1 h'
  have htrans := sum_smul_sub_sum_mem (H.isTransversal s) (fun r => r⁻¹ * C.σ' s) hf
    (H.smul_derivative_sub_mem s)
  have hdp : H.derivativePoint s = ∑ r ∈ H.R s, r • X := rfl
  have e : C.conjA s (H.derivativePoint s) - z • H.derivativePoint s =
      ∑ r ∈ H.R s, r⁻¹ • (C.conjA s X - z • C.σ' s • X) +
        z • (∑ r ∈ H.R s, (r⁻¹ * C.σ' s) • X - ∑ r ∈ H.R s, r • X) := by
    rw [hsum, hdp, smul_sub, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_sub, mul_smul, Finset.sum_sub_distrib, smul_comm _ z]
    abel
  rw [e]
  exact add_mem (sum_mem fun r _ => smul_mem_nsmulRange _ (C.conjA_derivative_sub_mem s))
    (zsmul_mem htrans z)

variable [W.IsElliptic] (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0) (hm : IsUnit (p : K))

include C in
/-- **B5: `τ κ_s = ε (-1)^{|s|} κ_s`.** -/
theorem galoisConj_kappa (s : Finset ι) :
    galoisConj k K σ₀ W p τ (H.kappa hA hm s) = (ε * (-1) ^ s.card) • H.kappa hA hm s := by
  set D := H.descentDatum hA s
  obtain ⟨T, hT⟩ := C.conjA_derivativePoint_sub_mem s
  rw [nsmulAddMonoidHom_apply, eq_sub_iff_add_eq] at hT
  have hP : conjPoint k K σ₀ W τ ((H.level s).incl (H.derivativePoint s)) =
      (ε * (-1) ^ s.card) • (H.level s).incl (H.derivativePoint s) +
        p • (H.level s).incl T := by
    rw [← incl_conjA, ← hT, map_add, map_zsmul, map_nsmul, add_comm]
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hm ((H.level s).incl (H.derivativePoint s))
  rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hm hR,
    D.galoisConj_descentClass (C.conjGal_mem s) hR]
  exact DescentDatum.descentClass_eq_zsmul D hR _ _ _
    (fun n hn => (H.level s).smul_incl_of_mem T hn) hP

end HeegnerConj

end TauTrack.Kolyvagin
