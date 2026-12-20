module

public import TauTrack.LargeImage.TateTwist
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Padic
import all Mathlib.RingTheory.Valuation.RamificationGroup
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

/-!
# A transvection in inertia at multiplicative reduction

Let `E/ℚ_ℓ` have multiplicative reduction with Tate parameter `q`, and let `p` be a prime with
`p ∤ v(q)`; `p = ℓ` is allowed. Some `σ ∈ I_ℓ` acts on `E[p]` as a transvection: `(σ − 1)² = 0`
and `σ ≠ 1` (`exists_inertia_transvection`). For a curve over `ℤ` with `ℓ ∣ Δ`, `ℓ ∤ c₄`, the
parameter has `v(q) = v_ℓ(Δ)`, so the condition reads `p ∤ v_ℓ(Δ)`.

* **Unipotence** (`tate_unipotent`). On `E_q(ℚ̄_ℓ) = ℚ̄_ℓ^×/q^ℤ` every `σ` moves a `p`-torsion
  point `[x]` by `[σx/x]`, a `p`-th root of unity; if `σ` fixes `μ_p`, then `(σ − 1)² = 0`.
* **Nontriviality** (`exists_inertia_move`). Some `σ ∈ I_ℓ` fixes `μ_p` and moves a root `x` of
  `X^p − q`. Otherwise the cocycle `τ ↦ τx/x` on `I_ℓ` is a coboundary `τ ↦ τε/ε` with `ε ∈ μ_p`
  (`exists_root_fixed`), so `y = x/ε` is a `p`-th root of `q` fixed by `I_ℓ`, hence in
  `ℚ_ℓ^{ur}`. With `s v(q) + t p = 1`, `y^s ℓ^t ∈ ℚ_ℓ^{ur}` is a `p`-th root of the uniformizer
  `q^s ℓ^{tp}`, against TauCeti's irreducibility of `X^p − π` over `ℚ_ℓ^{ur}`
  (`not_forall_inertia_fix`). Then `[x] ∈ E_q[p]` moves by `[σx/x] ≠ 0`, since `q^ℤ` meets `μ_p`
  only in `1`. For `p ≠ ℓ` the element is tame; for `p = ℓ` it is wild.
* **Transport** to `E` through the inertia-equivariant isomorphism `E(ℚ̄_ℓ) ≅ E_q(ℚ̄_ℓ)` of
  `exists_inertia_tateEquiv`, which also gives `|q| = |j|⁻¹ = |Δ|` when `ℓ ∤ c₄`.

Classical: Serre (1972), §5.4, from Tate's uniformization; Silverman, *Advanced Topics*, V.6.
-/

@[expose] public section

open TauCeti WeierstrassCurve ValuativeRel
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-! ### Inertia moves `q^{1/p}` and fixes `μ_p` -/

local notation "Kb" => AlgebraicClosure ℚ_[ℓ]

/-- **No `p`-th root of `q` is fixed by `I_ℓ`** when `p ∤ v(q)`. A fixed root `y` lies in
`ℚ_ℓ^{ur}`. With `s v(q) + t p = 1`, `z = y^s ℓ^t ∈ ℚ_ℓ^{ur}` is a `p`-th root of
`π = q^s ℓ^{tp}`, which has `v(π) = 1`; but `X^p − π` is irreducible over `ℚ_ℓ^{ur}`. -/
theorem not_forall_inertia_fix (q : ℚ_[ℓ]ˣ) (hv : ¬ (p : ℤ) ∣ (q : ℚ_[ℓ]).valuation)
    {y : Kb} (hy : y ^ p = algebraMap ℚ_[ℓ] Kb (q : ℚ_[ℓ])) :
    ¬ ∀ σ : Gal(Kb/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → σ y = y := by
  intro hfix
  obtain ⟨t, s, hts⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hv
  have hyE : y ∈ maximalUnramifiedExtension ℚ_[ℓ] Kb := by
    rw [maximalUnramifiedExtension_eq_fixedField_inf_separableClosure]
    exact ⟨(IntermediateField.mem_fixedField_iff _ _).2 hfix,
      mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable _ _)⟩
  set E := maximalUnramifiedExtension ℚ_[ℓ] Kb
  set π : ℚ_[ℓ]ˣ := q ^ s * padicPrimeUnit ℓ ^ (t * p)
  have hπ : IsUniformizer ℚ_[ℓ] π := by
    rw [isUniformizer_def]
    apply Multiplicative.toAdd.injective
    rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow,
      Padic.toAdd_normalizedValuation_eq_valuation, normalizedValuation_padicPrimeUnit, toAdd_ofAdd]
    simp only [smul_eq_mul]
    linear_combination hts
  set z : Kb := y ^ s * (ℓ : Kb) ^ t
  have hzE : z ∈ E := mul_mem (zpow_mem hyE s) (zpow_mem (natCast_mem E ℓ) t)
  have hz : z ^ p = algebraMap ℚ_[ℓ] Kb π := by
    simp only [z, π, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
      coe_padicPrimeUnit, map_natCast]
    rw [mul_pow, ← zpow_natCast (y ^ s), ← zpow_natCast ((ℓ : Kb) ^ t), ← zpow_mul, ← zpow_mul,
      mul_comm s, zpow_mul, zpow_natCast, hy]
  have hirr := X_pow_sub_C_irreducible_maximalUnramifiedExtension (Ω := Kb) hπ hp.out.ne_zero
  have hroot : (Polynomial.X ^ p - Polynomial.C (algebraMap ℚ_[ℓ] E π)).IsRoot ⟨z, hzE⟩ := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero]
    exact Subtype.ext (by simpa using hz)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
  rw [Polynomial.degree_X_pow_sub_C hp.out.pos] at h1
  exact hp.out.one_lt.ne' (by exact_mod_cast h1)

/-- Every `σ` sends a `p`-th root of unity `ζ` to a power of `ζ`. -/
theorem exists_apply_eq_pow (σ : Gal(Kb/ℚ_[ℓ])) {ζ : Kb} (hζ : ζ ^ p = 1) :
    ∃ i : ℕ, σ ζ = ζ ^ i := by
  by_cases h1 : ζ = 1
  · exact ⟨0, by rw [h1, map_one, pow_zero]⟩
  have hprim : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hζ h1)
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ, map_one])
  exact ⟨i, hi.symm⟩

/-- Galois automorphisms commute on `μ_p`. -/
theorem apply_comm_of_pow_eq_one (σ τ : Gal(Kb/ℚ_[ℓ])) {ζ : Kb} (hζ : ζ ^ p = 1) :
    σ (τ ζ) = τ (σ ζ) := by
  obtain ⟨i, hi⟩ := exists_apply_eq_pow τ hζ
  obtain ⟨j, hj⟩ := exists_apply_eq_pow σ hζ
  rw [hi, map_pow, hj, map_pow, hi, ← pow_mul, ← pow_mul, mul_comm]

/-- If `σ` moves one `p`-th root of unity, it fixes no other one but `1`. -/
theorem eq_one_of_apply_eq {σ : Gal(Kb/ℚ_[ℓ])} {ζ₁ : Kb} (hζ₁ : ζ₁ ^ p = 1) (hσ₁ : σ ζ₁ ≠ ζ₁)
    {η : Kb} (hη : η ^ p = 1) (hσ : σ η = η) : η = 1 := by
  by_contra h1
  have hprim : IsPrimitiveRoot η p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hη h1)
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hζ₁
  exact hσ₁ (by rw [← hi, map_pow, hσ])

theorem apply_comm_of_inv_mul {σ τ : Gal(Kb/ℚ_[ℓ])} {x : Kb}
    (h : ((τ * σ)⁻¹ * (σ * τ)) x = x) : σ (τ x) = τ (σ x) := by
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h
  exact h

/-- **A root fixed by inertia.** If every `σ ∈ I_ℓ` fixing `μ_p` fixes `x`, then `x^p` has a
`p`-th root `y` fixed by all of `I_ℓ`. Otherwise some `σ₀ ∈ I_ℓ` moves `μ_p`; the cocycle
`τ ↦ τx/x` is then a coboundary `τ ↦ τε/ε` (`ε ↦ σ₀ε/ε` is onto `μ_p`), and `y = x/ε`. -/
theorem exists_root_fixed {x : Kb} (hx0 : x ≠ 0) {a : ℚ_[ℓ]} (hx : x ^ p = algebraMap ℚ_[ℓ] Kb a)
    (hcon : ∀ σ : Gal(Kb/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] →
      (∀ ζ : Kb, ζ ^ p = 1 → σ ζ = ζ) → σ x = x) :
    ∃ y : Kb, y ^ p = x ^ p ∧ ∀ σ : Gal(Kb/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → σ y = y := by
  rcases Classical.em (∀ σ : Gal(Kb/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] → ∀ ζ : Kb, ζ ^ p = 1 → σ ζ = ζ) with hA | hA
  · exact ⟨x, rfl, fun σ hσ ↦ hcon σ hσ (hA σ hσ)⟩
  push Not at hA
  obtain ⟨σ₀, hσ₀, ζ₁, hζ₁, hσζ₁⟩ := hA
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hc (τ : Gal(Kb/ℚ_[ℓ])) : (τ x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hx, AlgEquiv.commutes, div_self (by rw [← hx]; exact pow_ne_zero _ hx0)]
  have hroot (u : rootsOfUnity p Kb) : ((u : Kbˣ) : Kb) ^ p = 1 := by
    have := (mem_rootsOfUnity p (u : Kbˣ)).1 u.2
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  -- `ε ↦ σ₀ε/ε` is injective on `μ_p`, hence onto
  let F : rootsOfUnity p Kb →* rootsOfUnity p Kb := restrictRootsOfUnity σ₀ p / MonoidHom.id _
  have hF : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 fun ε hε ↦ ?_
    have h2 : restrictRootsOfUnity σ₀ p ε / ε = 1 := hε
    have h1 : σ₀ ((ε : Kbˣ) : Kb) = ((ε : Kbˣ) : Kb) := by
      have := congrArg (fun u : rootsOfUnity p Kb ↦ ((u : Kbˣ) : Kb)) (div_eq_one.1 h2)
      simpa [restrictRootsOfUnity_coe_apply] using this
    exact Subtype.ext (Units.ext (eq_one_of_apply_eq hζ₁ hσζ₁ (hroot ε) h1))
  obtain ⟨ε₀, hε₀⟩ := (Finite.injective_iff_surjective.1 hF)
    (rootsOfUnity.mkOfPowEq (σ₀ x / x) (hc σ₀))
  set e : Kb := ((ε₀ : Kbˣ) : Kb)
  have he : e ^ p = 1 := hroot ε₀
  have he0 : e ≠ 0 := Units.ne_zero _
  have hσe : σ₀ e / e = σ₀ x / x := by
    have := congrArg (fun u : rootsOfUnity p Kb ↦ ((u : Kbˣ) : Kb)) hε₀
    simpa [F, restrictRootsOfUnity_coe_apply, rootsOfUnity.coe_mkOfPowEq] using this
  refine ⟨x / e, by rw [div_pow, he, div_one], fun τ hτ ↦ ?_⟩
  have hcomm : σ₀ (τ x) = τ (σ₀ x) := by
    refine apply_comm_of_inv_mul (hcon _ (mul_mem (inv_mem (mul_mem hτ hσ₀)) (mul_mem hσ₀ hτ))
      fun ζ hζ ↦ ?_)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    simp only [AlgEquiv.mul_apply]
    exact apply_comm_of_pow_eq_one σ₀ τ hζ
  set c := τ x / x with hcdef
  have hcp : c ^ p = 1 := hc τ
  have hc0 : c ≠ 0 := by
    rintro h
    rw [h, zero_pow hp.out.ne_zero] at hcp
    exact zero_ne_one hcp
  have hτx : τ x = c * x := by rw [hcdef, div_mul_cancel₀ _ hx0]
  clear_value c
  have hσx : σ₀ x = σ₀ e / e * x := by rw [hσe, div_mul_cancel₀ _ hx0]
  have hτe0 : τ e ≠ 0 := by simpa using he0
  have hτσe0 : τ (σ₀ e) ≠ 0 := by simpa using he0
  have hστe : σ₀ (τ e) = τ (σ₀ e) := apply_comm_of_pow_eq_one σ₀ τ he
  set d := c * e / τ e with hddef
  have hd : d ^ p = 1 := by
    rw [hddef, div_pow, mul_pow, hcp, he, ← map_pow, he, map_one, one_mul, div_one]
  have hσd : σ₀ d = d := by
    have hL : σ₀ (τ x) = σ₀ c * (σ₀ e / e * x) := by rw [hτx, map_mul, hσx]
    have hR : τ (σ₀ x) = τ (σ₀ e) / τ e * (c * x) := by rw [hσx, map_mul, map_div₀, hτx]
    have h := hL.symm.trans (hcomm.trans hR)
    rw [hddef, map_div₀, map_mul, hστe, div_eq_div_iff hτσe0 hτe0]
    field_simp at h
    linear_combination h
  have hce : τ e = c * e := by
    have := eq_one_of_apply_eq hζ₁ hσζ₁ hd hσd
    rw [hddef, div_eq_one_iff_eq hτe0] at this
    exact this.symm
  rw [map_div₀, hτx, hce, mul_div_mul_left _ _ hc0]

/-- **Inertia moves a `p`-th root of `q` while fixing `μ_p`** when `p ∤ v(q)`. No condition
relates `p` and `ℓ`: for `p = ℓ` the moving element is wild. -/
theorem exists_inertia_move (q : ℚ_[ℓ]ˣ) (hv : ¬ (p : ℤ) ∣ (q : ℚ_[ℓ]).valuation)
    {x : Kb} (hx : x ^ p = algebraMap ℚ_[ℓ] Kb (q : ℚ_[ℓ])) :
    ∃ σ : Gal(Kb/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] ∧ (∀ ζ : Kb, ζ ^ p = 1 → σ ζ = ζ) ∧
      σ x ≠ x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hx
    exact q.ne_zero hx
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hfix⟩ := exists_root_fixed hx0 hx hcon
  exact not_forall_inertia_fix q hv (hy.trans hx) hfix

/-! ### The Tate curve -/

omit hp in
/-- **The displacement** `σ[x] − [x] = [σx/x]`, a `p`-th root of unity when `x^p ∈ q^ℤ`. -/
theorem tate_disp (q : ℚ_[ℓ]ˣ) (hq : ‖(q : ℚ_[ℓ])‖ < 1) (σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]))
    {x : (PadicAlgCl ℓ)ˣ} (hx : x ^ p ∈ Subgroup.zpowers (toAlgClUnits q)) :
    Affine.Point.map σ.toAlgHom (tateAlgClHom q hq (.ofMul x)) =
      tateAlgClHom q hq (.ofMul x) + tateAlgClHom q hq (.ofMul (galUnits σ x * x⁻¹)) ∧
    (galUnits σ x * x⁻¹) ^ p = 1 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
  refine ⟨?_, ?_⟩
  · rw [← tateAlgClHom_galUnits, ← map_add, ← ofMul_mul, mul_comm x, inv_mul_cancel_right]
  · rw [mul_pow, inv_pow, ← map_pow, ← hk, map_zpow, galUnits_toAlgClUnits, mul_inv_cancel]

omit hp in
/-- **`σ` is unipotent on `E_q[p]`** when it fixes `μ_p`: `σ(σQ − Q) = σQ − Q`. -/
theorem tate_unipotent (q : ℚ_[ℓ]ˣ) (hq : ‖(q : ℚ_[ℓ])‖ < 1) {σ : Gal(Kb/ℚ_[ℓ])}
    (hfix : ∀ ζ : Kb, ζ ^ p = 1 → σ ζ = ζ)
    {Q : ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).toAffine.Point} (hQ : p • Q = 0) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom Q - Q) =
      Affine.Point.map σ.toAlgHom Q - Q := by
  obtain ⟨x, hx⟩ := tateAlgClHom_surjective q hq Q
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  have hxp : x ^ p ∈ Subgroup.zpowers (toAlgClUnits q) := by
    rw [← tateAlgClHom_eq_zero_iff q hq, ofMul_pow, map_nsmul, hx, hQ]
  obtain ⟨hd, ht⟩ := tate_disp q hq σ hxp
  have hg : galUnits σ (galUnits σ x * x⁻¹) = galUnits σ x * x⁻¹ :=
    Units.ext (by
      rw [val_galUnits]
      exact hfix _ (by rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]))
  rw [← hx, hd, add_sub_cancel_left, ← tateAlgClHom_galUnits, hg]

/-- **A transvection in `I_ℓ` on `E_q[p]`** when `p ∤ v(q)`; `p = ℓ` is allowed. -/
theorem tate_transvection (q : ℚ_[ℓ]ˣ) (hq : ‖(q : ℚ_[ℓ])‖ < 1)
    (hv : ¬ (p : ℤ) ∣ (q : ℚ_[ℓ]).valuation) :
    ∃ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] ∧
      (∀ Q : ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).toAffine.Point, p • Q = 0 →
        Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom Q - Q) =
          Affine.Point.map σ.toAlgHom Q - Q) ∧
      ∃ Q : ((tateCurveAt q hq)⁄(PadicAlgCl ℓ)).toAffine.Point, p • Q = 0 ∧
        Affine.Point.map σ.toAlgHom Q ≠ Q := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (q : ℚ_[ℓ])) hp.out.pos
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hx
    exact q.ne_zero hx
  obtain ⟨σ, hσ, hfix, hσx⟩ := exists_inertia_move q hv hx
  refine ⟨σ, hσ, fun Q hQ ↦ tate_unipotent q hq hfix hQ, ?_⟩
  set X := Units.mk0 x hx0
  have hXp : X ^ p ∈ Subgroup.zpowers (toAlgClUnits q) := by
    have e : X ^ p = toAlgClUnits q := Units.ext (by simp [X, hx])
    rw [e]
    exact Subgroup.mem_zpowers _
  refine ⟨tateAlgClHom q hq (.ofMul X), ?_, fun h ↦ hσx ?_⟩
  · rw [← map_nsmul, ← ofMul_pow]
    exact (tateAlgClHom_eq_zero_iff q hq _).2 hXp
  obtain ⟨hd, ht⟩ := tate_disp q hq σ hXp
  rw [hd, add_eq_left, tateAlgClHom_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  have hk0 : k * p = 0 := toAlgClUnits_zpow_eq_one q hq _ (by rw [zpow_mul, hk]; exact_mod_cast ht)
  have hk0' : k = 0 := by
    rcases mul_eq_zero.1 hk0 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hp.out.ne_zero)
  rw [hk0', zpow_zero, eq_comm, mul_inv_eq_one] at hk
  simpa [X] using congrArg Units.val hk

/-! ### Curves over `ℤ` -/

/-- `|q| = |Δ|`, hence `v(q) = v_ℓ(Δ)`, for `W/ℤ` with `ℓ ∤ c₄`. -/
theorem valuation_tateParam (W : WeierstrassCurve ℤ) [(W⁄ℚ_[ℓ]).IsElliptic]
    (hc : ¬ (ℓ : ℤ) ∣ W.c₄) {q : ℚ_[ℓ]ˣ} (hnq : ‖(q : ℚ_[ℓ])‖ = ‖(W⁄ℚ_[ℓ]).j‖⁻¹) :
    (q : ℚ_[ℓ]).valuation = padicValInt ℓ W.Δ := by
  have hc1 : ‖((W.c₄ : ℤ) : ℚ_[ℓ])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun h ↦ hc (Padic.norm_intCast_lt_one_iff.1 h))
  have hΔ0 : ((W.Δ : ℤ) : ℚ_[ℓ]) ≠ 0 := by
    have := (W⁄ℚ_[ℓ]).isUnit_Δ
    rw [WeierstrassCurve.baseChange, map_Δ, eq_intCast] at this
    exact this.ne_zero
  have hj : ‖(W⁄ℚ_[ℓ]).j‖ = ‖((W.Δ : ℤ) : ℚ_[ℓ])‖⁻¹ := by
    rw [WeierstrassCurve.j, norm_mul, norm_pow, Units.val_inv_eq_inv_val, coe_Δ', norm_inv]
    simp only [WeierstrassCurve.baseChange, map_Δ, map_c₄, eq_intCast, hc1, one_pow, mul_one]
  rw [hj, inv_inv] at hnq
  rw [← Padic.valuation_intCast]
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation q.ne_zero, Padic.norm_eq_zpow_neg_valuation hΔ0] at hnq
  exact neg_injective (zpow_right_injective₀ (by positivity) hl.ne' hnq)

/-- **A transvection in `I_ℓ`.** For `W/ℤ` with `ℓ ∣ Δ`, `ℓ ∤ c₄` (multiplicative reduction), a
prime `p` (possibly `ℓ`) and `p ∤ v_ℓ(Δ)`, some `σ ∈ I_ℓ` acts on `E[p]` with `(σ − 1)² = 0`
and `σ ≠ 1`. -/
theorem exists_inertia_transvection (W : WeierstrassCurve ℤ) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (ℓ : ℤ) ∣ W.Δ) (hc : ¬ (ℓ : ℤ) ∣ W.c₄) (hv : ¬ p ∣ padicValInt ℓ W.Δ) :
    ∃ σ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ]), σ ∈ inertiaSubgroup ℚ_[ℓ] ∧
      (∀ Q : ((W⁄ℚ_[ℓ])⁄(PadicAlgCl ℓ)).toAffine.Point, p • Q = 0 →
        Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom Q - Q) =
          Affine.Point.map σ.toAlgHom Q - Q) ∧
      ∃ Q : ((W⁄ℚ_[ℓ])⁄(PadicAlgCl ℓ)).toAffine.Point, p • Q = 0 ∧
        Affine.Point.map σ.toAlgHom Q ≠ Q := by
  have := isElliptic_int (ℓ := ℓ) W hΔ0
  have := hasMult_int (ℓ := ℓ) W hΔ hc
  obtain ⟨q, hq, Ψ, hnq, hΨ⟩ := exists_inertia_tateEquiv (W⁄ℚ_[ℓ])
  have hvq : ¬ (p : ℤ) ∣ (q : ℚ_[ℓ]).valuation := by
    rw [valuation_tateParam W hc hnq]
    exact_mod_cast hv
  obtain ⟨σ, hσ, hun, Q', hQ'p, hQ'⟩ := tate_transvection q hq hvq
  refine ⟨σ, hσ, fun Q hQ ↦ Ψ.injective ?_, Ψ.symm Q', ?_, fun h ↦ hQ' ?_⟩
  · rw [hΨ σ hσ, map_sub, hΨ σ hσ]
    exact hun (Ψ Q) (by rw [← map_nsmul, hQ, map_zero])
  · rw [← map_nsmul, hQ'p, map_zero]
  · have := hΨ σ hσ (Ψ.symm Q')
    rw [h, AddEquiv.apply_symm_apply] at this
    exact this.symm

end TauTrack.LargeImage
