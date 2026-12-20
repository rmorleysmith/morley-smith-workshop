module

public import TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Group
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauTrack.S73.PrincipalPolarisation

/-!
# Kolyvagin derivatives are invariant modulo `p`

Let `Γ` be a commutative group acting on an abelian group `A`, and let the group ring `ℤ[Γ]` act on
`A` through `MonoidAlgebra.lift` (`groupRingAct`). For elements `σ_q ∈ Γ` with `σ_q ^ {m_q} = 1`,
let `D_s = ∏_{q ∈ s} D(σ_q, m_q)` be the product of Tau Ceti's Kolyvagin derivatives.

**Theorem** (`sub_smul_groupRingAct_prod_mem`). Let `q ∈ s`, and suppose the lifted norm `N_q`
sends `y` to `a_q • y'`. Then `(σ_q - 1) D_s y = m_q D_{s∖q} y - a_q D_{s∖q} y'`. If `p ∣ m_q` and
`p ∣ a_q`, this lies in `p A`.

**Theorem** (`smul_sum_sub_sum_mem`). If `x` is invariant modulo `p A` under a subgroup `Γ₁`
(it suffices to check generators, `forall_mem_closure_smul_sub_mem`), and `R` is a transversal of
`Γ/Γ₁`, then `Σ_{r ∈ R} r x` is invariant modulo `p A` under `Γ`.

For a Heegner system, `Γ = Gal(K[n]/K)`, `A = E(K[n])`, `y = y_n`, `y' = y_{n/ℓ}`, `m_ℓ = ℓ + 1`
and `a_ℓ` the trace eigenvalue (S2). The theorems give the invariance of the derivative point
`P_n = Σ_r r D_n y_n` modulo `p E(K[n])` (step B2 of the sheet `CS-KOLYVAGIN-K1`).

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991); Rubin,
*Euler Systems* (2000), Chapter IV.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open MonoidAlgebra TauCeti

variable {Γ A ι : Type*} [CommGroup Γ] [AddCommGroup A] [DistribMulAction Γ A]

variable (Γ A) in
/-- The action of the group ring `ℤ[Γ]` on `A`. -/
noncomputable def groupRingAct : MonoidAlgebra ℤ Γ →ₐ[ℤ] Module.End ℤ A :=
  MonoidAlgebra.lift ℤ (Module.End ℤ A) Γ (DistribMulAction.toModuleEnd ℤ A)

@[simp]
theorem groupRingAct_of (g : Γ) (a : A) : groupRingAct Γ A (of ℤ Γ g) a = g • a := by
  simp [groupRingAct]

/-- The multiples `p A`. -/
abbrev nsmulRange (p : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α := A) p).range

theorem smul_mem_nsmulRange {p : ℕ} (g : Γ) {a : A} (ha : a ∈ nsmulRange (A := A) p) :
    g • a ∈ nsmulRange (A := A) p := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨g • b, by rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, smul_comm]⟩

/-- **The derivative identity on `A`.** -/
theorem sub_smul_groupRingAct_prod [DecidableEq ι] {s : Finset ι} (σ : ι → Γ) (m : ι → ℕ)
    {q : ι} (hq : q ∈ s) (h : σ q ^ m q = 1) {y y' : A} {a : ℤ}
    (hN : groupRingAct Γ A (liftedNorm ℤ (σ q) (m q)) y = a • y') :
    σ q • groupRingAct Γ A (∏ q' ∈ s, kolyvaginDerivative ℤ (σ q') (m q')) y -
        groupRingAct Γ A (∏ q' ∈ s, kolyvaginDerivative ℤ (σ q') (m q')) y =
      m q • groupRingAct Γ A (∏ q' ∈ s.erase q, kolyvaginDerivative ℤ (σ q') (m q')) y -
        a • groupRingAct Γ A (∏ q' ∈ s.erase q, kolyvaginDerivative ℤ (σ q') (m q')) y' := by
  set D' := ∏ q' ∈ s.erase q, kolyvaginDerivative ℤ (σ q') (m q')
  set ρ := groupRingAct Γ A
  have key := congrArg (fun x => ρ x y)
    (sub_one_mul_prod_kolyvaginDerivative (k := ℤ) σ m hq h)
  have e1 : ∀ x : MonoidAlgebra ℤ Γ, ρ ((of ℤ Γ (σ q) - 1) * x) y = σ q • ρ x y - ρ x y := by
    intro x
    rw [map_mul, mul_apply_eq_comp, map_sub, map_one, LinearMap.sub_apply, groupRingAct_of,
      one_apply_eq_self]
  have e2 : ρ (((m q : ℕ) - liftedNorm ℤ (σ q) (m q)) * D') y =
      m q • ρ D' y - a • ρ D' y' := by
    rw [sub_mul, map_sub, LinearMap.sub_apply, map_mul, mul_apply_eq_comp, map_natCast,
      natCast_apply_eq_smul, mul_comm (liftedNorm ℤ _ _) D', map_mul, mul_apply_eq_comp, hN,
      map_zsmul]
  rw [e1, e2] at key
  exact key

/-- **The derivative is invariant modulo `p` under `σ_q`**, when `p` divides `m_q` and the trace
eigenvalue `a_q`. -/
theorem sub_smul_groupRingAct_prod_mem [DecidableEq ι] {s : Finset ι} (σ : ι → Γ) (m : ι → ℕ)
    {q : ι} (hq : q ∈ s) (h : σ q ^ m q = 1) {y y' : A} {a : ℤ}
    (hN : groupRingAct Γ A (liftedNorm ℤ (σ q) (m q)) y = a • y') {p : ℕ} (hpm : p ∣ m q)
    (hpa : (p : ℤ) ∣ a) :
    σ q • groupRingAct Γ A (∏ q' ∈ s, kolyvaginDerivative ℤ (σ q') (m q')) y -
        groupRingAct Γ A (∏ q' ∈ s, kolyvaginDerivative ℤ (σ q') (m q')) y ∈
      nsmulRange (A := A) p := by
  rw [sub_smul_groupRingAct_prod σ m hq h hN]
  obtain ⟨c, hc⟩ := hpm
  obtain ⟨b, rfl⟩ := hpa
  refine sub_mem ?_ ?_
  · refine ⟨c • groupRingAct Γ A (∏ q' ∈ s.erase q, kolyvaginDerivative ℤ (σ q') (m q')) y, ?_⟩
    rw [nsmulAddMonoidHom_apply, smul_smul, ← hc]
  · refine ⟨b • groupRingAct Γ A (∏ q' ∈ s.erase q, kolyvaginDerivative ℤ (σ q') (m q')) y', ?_⟩
    rw [nsmulAddMonoidHom_apply, mul_smul, natCast_zsmul]

/-- The elements of `Γ` under which `x` is invariant modulo `p A`. -/
def invModSubgroup (p : ℕ) (x : A) : Subgroup Γ where
  carrier := {g | g • x - x ∈ nsmulRange (A := A) p}
  one_mem' := by
    show (1 : Γ) • x - x ∈ nsmulRange (A := A) p
    rw [one_smul, sub_self]
    exact zero_mem _
  mul_mem' {g h} hg hh := by
    have : (g * h) • x - x = g • (h • x - x) + (g • x - x) := by
      rw [smul_sub, mul_smul]
      abel
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [this]
    exact add_mem (smul_mem_nsmulRange g hh) hg
  inv_mem' {g} hg := by
    have : g⁻¹ • x - x = -(g⁻¹ • (g • x - x)) := by
      rw [smul_sub, inv_smul_smul]
      abel
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [this]
    exact neg_mem (smul_mem_nsmulRange _ hg)

theorem mem_invModSubgroup {p : ℕ} {x : A} {g : Γ} :
    g ∈ invModSubgroup (Γ := Γ) p x ↔ g • x - x ∈ nsmulRange (A := A) p :=
  Iff.rfl

/-- Invariance modulo `p A` under generators gives invariance under the subgroup they
generate. -/
theorem forall_mem_closure_smul_sub_mem {p : ℕ} {x : A} {S : Set Γ}
    (hS : ∀ g ∈ S, g • x - x ∈ nsmulRange (A := A) p) :
    ∀ g ∈ Subgroup.closure S, g • x - x ∈ nsmulRange (A := A) p := fun _ hg =>
  (Subgroup.closure_le (invModSubgroup p x)).2 hS hg

/-- **The transversal sum is invariant modulo `p`.** If `x` is invariant modulo `p A` under a
subgroup `Γ₁` and `R` is a transversal of `Γ/Γ₁`, then `Σ_{r ∈ R} r x` is invariant modulo `p A`
under `Γ`. -/
theorem smul_sum_sub_sum_mem {p : ℕ} {Γ₁ : Subgroup Γ} {R : Finset Γ}
    (hR : ∀ g : Γ, ∃! r, r ∈ R ∧ r⁻¹ * g ∈ Γ₁) {x : A}
    (hx : ∀ h ∈ Γ₁, h • x - x ∈ nsmulRange (A := A) p) (g : Γ) :
    g • ∑ r ∈ R, r • x - ∑ r ∈ R, r • x ∈ nsmulRange (A := A) p := by
  classical
  choose π hπ huniq using hR
  have hπR : ∀ r, π r ∈ R := fun r => (hπ r).1
  -- `r ↦ π (g r)` permutes `R`.
  have hinj : Set.InjOn (fun r => π (g * r)) R := by
    intro r₁ hr₁ r₂ hr₂ h12
    simp only at h12
    have h₁ := (hπ (g * r₁)).2
    have h₂ := (hπ (g * r₂)).2
    rw [h12] at h₁
    have h21 : r₁⁻¹ * r₂ ∈ Γ₁ := by
      have e : r₁⁻¹ * r₂ =
          ((π (g * r₂))⁻¹ * (g * r₁))⁻¹ * ((π (g * r₂))⁻¹ * (g * r₂)) := by group
      rw [e]
      exact Γ₁.mul_mem (Γ₁.inv_mem h₁) h₂
    have e1 := huniq r₂ r₂ ⟨hr₂, by simp⟩
    have e2 := huniq r₂ r₁ ⟨hr₁, h21⟩
    exact e2.trans e1.symm
  have hsum : ∑ r ∈ R, π (g * r) • x = ∑ r ∈ R, r • x := by
    refine Finset.sum_nbij (fun r => π (g * r)) (fun r _ => hπR _) hinj ?_ fun _ _ => rfl
    intro r hr
    have h₁ := (hπ (g⁻¹ * r)).2
    have e : r⁻¹ * (g * π (g⁻¹ * r)) = ((π (g⁻¹ * r))⁻¹ * (g⁻¹ * r))⁻¹ := by group
    exact ⟨π (g⁻¹ * r), Finset.mem_coe.2 (hπR _),
      (huniq (g * π (g⁻¹ * r)) r ⟨hr, e ▸ Γ₁.inv_mem h₁⟩).symm⟩
  have hterm : ∀ r ∈ R, (g * r) • x - π (g * r) • x ∈ nsmulRange (A := A) p := by
    intro r _
    have h := hx _ (hπ (g * r)).2
    have := smul_mem_nsmulRange (π (g * r)) h
    rwa [smul_sub, smul_smul, mul_inv_cancel_left] at this
  rw [Finset.smul_sum, ← hsum, ← Finset.sum_sub_distrib]
  exact sum_mem fun r hr => by rw [← mul_smul]; exact hterm r hr

/-! ### Complex conjugation: `τ D(σ) ≡ -D(σ) τ` modulo `m` -/

variable (Γ) in
/-- Inversion `g ↦ g⁻¹` on the group ring `ℤ[Γ]`. -/
noncomputable def groupRingInv : MonoidAlgebra ℤ Γ →+* MonoidAlgebra ℤ Γ :=
  MonoidAlgebra.mapDomainRingHom ℤ (invMonoidHom : Γ →* Γ)

@[simp]
theorem groupRingInv_of (g : Γ) : groupRingInv Γ (of ℤ Γ g) = of ℤ Γ g⁻¹ := by
  simp [groupRingInv, of_apply, mapDomain_single]

theorem groupRingInv_kolyvaginDerivative (σ : Γ) (m : ℕ) :
    groupRingInv Γ (kolyvaginDerivative ℤ σ m) = kolyvaginDerivative ℤ σ⁻¹ m := by
  simp only [kolyvaginDerivative, map_sum, map_nsmul, groupRingInv_of, inv_pow]

/-- **An additive map inverting the action** intertwines `x` and its inversion. -/
theorem map_groupRingAct (τ : A →+ A) (hτ : ∀ (g : Γ) (a : A), τ (g • a) = g⁻¹ • τ a)
    (x : MonoidAlgebra ℤ Γ) (a : A) :
    τ (groupRingAct Γ A x a) = groupRingAct Γ A (groupRingInv Γ x) (τ a) := by
  induction x using MonoidAlgebra.induction_on generalizing a with
  | of g => rw [groupRingAct_of, groupRingInv_of, groupRingAct_of, hτ]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_zsmul, LinearMap.smul_apply, hx]

/-- The group ring acts by `Γ`-equivariant maps. -/
theorem groupRingAct_smul (x : MonoidAlgebra ℤ Γ) (g : Γ) (a : A) :
    groupRingAct Γ A x (g • a) = g • groupRingAct Γ A x a := by
  rw [← groupRingAct_of (A := A) g a, ← groupRingAct_of (A := A) g (groupRingAct Γ A x a),
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm x (of ℤ Γ g)]

/-- **`D(σ⁻¹) ≡ -D(σ)` modulo `m`** when `σ ^ m = 1`. -/
theorem kolyvaginDerivative_inv_add_mem {σ : Γ} {m : ℕ} (h : σ ^ m = 1) :
    kolyvaginDerivative ℤ σ⁻¹ m + kolyvaginDerivative ℤ σ m ∈
      Ideal.span {(m : MonoidAlgebra ℤ Γ)} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kolyvaginDerivative_zero]
  have hinv : σ⁻¹ = σ ^ (m - 1) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hm, h]
  have hmod : (m - 1) * (m - 1) ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [Nat.cast_sub hm]
    rw [ZMod.natCast_self]
    ring
  obtain ⟨c, hc⟩ := natCast_dvd_kolyvaginDerivative_pow_sub_nsmul (k := ℤ) h hmod
  rw [Ideal.mem_span_singleton']
  refine ⟨c + kolyvaginDerivative ℤ σ m, ?_⟩
  have hD : kolyvaginDerivative ℤ σ⁻¹ m =
      (m : MonoidAlgebra ℤ Γ) * c + (m - 1) • kolyvaginDerivative ℤ σ m := by
    rw [hinv, ← hc, sub_add_cancel]
  rw [hD, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hm, nsmul_eq_mul]
  ring

/-- **`∏_q D(σ_q⁻¹) ≡ (-1)^{|s|} ∏_q D(σ_q)` modulo `p`** when `p ∣ m_q`. -/
theorem prod_kolyvaginDerivative_inv_sub_mem {s : Finset ι} (σ : ι → Γ) (m : ι → ℕ) {p : ℕ}
    (h : ∀ q ∈ s, σ q ^ m q = 1) (hp : ∀ q ∈ s, p ∣ m q) :
    ∏ q ∈ s, kolyvaginDerivative ℤ (σ q)⁻¹ (m q) -
        (-1) ^ s.card * ∏ q ∈ s, kolyvaginDerivative ℤ (σ q) (m q) ∈
      Ideal.span {(p : MonoidAlgebra ℤ Γ)} := by
  set I := Ideal.span {(p : MonoidAlgebra ℤ Γ)}
  have hq : ∀ q ∈ s, Ideal.Quotient.mk I (kolyvaginDerivative ℤ (σ q)⁻¹ (m q)) =
      -Ideal.Quotient.mk I (kolyvaginDerivative ℤ (σ q) (m q)) := by
    intro q hq
    rw [eq_neg_iff_add_eq_zero, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.span_singleton_le_span_singleton.2 ?_ (kolyvaginDerivative_inv_add_mem (h q hq))
    exact_mod_cast Nat.cast_dvd_cast (hp q hq)
  rw [← Ideal.Quotient.eq, map_prod, Finset.prod_congr rfl hq]
  simp only [map_mul, map_prod, map_pow, map_neg, map_one]
  exact Finset.prod_neg (s := s) fun x => Ideal.Quotient.mk I (kolyvaginDerivative ℤ (σ x) (m x))

/-! ### Comparing transversal sums -/

/-- **Two transversal sums agree modulo `p`.** If `x` is invariant modulo `p A` under `Γ₁`, and
both `R` and `f(R)` are transversals of `Γ/Γ₁`, then `Σ_{r ∈ R} f(r) x ≡ Σ_{r ∈ R} r x`. -/
theorem sum_smul_sub_sum_mem {p : ℕ} {Γ₁ : Subgroup Γ} {R : Finset Γ}
    (hR : ∀ g : Γ, ∃! r, r ∈ R ∧ r⁻¹ * g ∈ Γ₁) (f : Γ → Γ)
    (hf : ∀ g : Γ, ∃! r, r ∈ R ∧ (f r)⁻¹ * g ∈ Γ₁) {x : A}
    (hx : ∀ h ∈ Γ₁, h • x - x ∈ nsmulRange (A := A) p) :
    ∑ r ∈ R, f r • x - ∑ r ∈ R, r • x ∈ nsmulRange (A := A) p := by
  classical
  choose π hπ huniq using hR
  choose ψ hψ hψuniq using hf
  have hπR : ∀ g, π g ∈ R := fun g => (hπ g).1
  have hinj : Set.InjOn (fun r => π (f r)) R := by
    intro r₁ hr₁ r₂ hr₂ h12
    have h₁ := (hπ (f r₁)).2
    have h₂ := (hπ (f r₂)).2
    simp only at h12
    rw [h12] at h₁
    have h21 : (f r₁)⁻¹ * f r₂ ∈ Γ₁ := by
      have e : (f r₁)⁻¹ * f r₂ =
          ((π (f r₂))⁻¹ * f r₁)⁻¹ * ((π (f r₂))⁻¹ * f r₂) := by group
      rw [e]
      exact Γ₁.mul_mem (Γ₁.inv_mem h₁) h₂
    exact (hψuniq (f r₂) r₁ ⟨hr₁, h21⟩).trans
      (hψuniq (f r₂) r₂ ⟨hr₂, by rw [inv_mul_cancel]; exact Γ₁.one_mem⟩).symm
  have hsum : ∑ r ∈ R, π (f r) • x = ∑ r ∈ R, r • x := by
    refine Finset.sum_nbij (fun r => π (f r)) (fun r _ => hπR _) hinj ?_ fun _ _ => rfl
    intro r hr
    have h₁ := (hψ r).2
    have e : r⁻¹ * f (ψ r) = ((f (ψ r))⁻¹ * r)⁻¹ := by group
    exact ⟨ψ r, Finset.mem_coe.2 (hψ r).1,
      (huniq (f (ψ r)) r ⟨hr, e ▸ Γ₁.inv_mem h₁⟩).symm⟩
  have hterm : ∀ r ∈ R, f r • x - π (f r) • x ∈ nsmulRange (A := A) p := by
    intro r _
    have := smul_mem_nsmulRange (π (f r)) (hx _ (hπ (f r)).2)
    rwa [smul_sub, smul_smul, mul_inv_cancel_left] at this
  rw [← hsum, ← Finset.sum_sub_distrib]
  exact sum_mem hterm

end TauTrack.Kolyvagin
