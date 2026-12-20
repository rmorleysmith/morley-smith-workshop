module

public import TauTrack.FontaineLaffaille.RankTwoInertia
public import Mathlib.NumberTheory.Basic

/-!
# The supersingular rank-two object: Serre's fundamental character of level two

The Fontaine–Laffaille module `M(u)` over `(W, id, 0)` with Hodge–Tate weights `{0, 1}`:
`W² = W e₀ ⊕ W e₁`, `Fil^1 = W e₁`, `φ_0 e₀ = e₁`, `φ_0 e₁ = 0` and `φ_1 e₁ = u e₀`. Over `𝔽_p`
it is the module of `E[p]` for an elliptic curve over `ℤ_p` with supersingular reduction, and
`T*(M(u))` is Serre's representation of tame inertia through `ω₂`.

* `ssModule u`, **`homSsEquiv`**: morphisms `M(u) ⟶ E` are the pairs `(x₀, x₁)` with
  `x₀ ∈ Fil^0`, `x₁ ∈ Fil^1`, `φ_0 x₀ = x₁` and `φ_1 x₁ = u x₀`.
* **`ss_hom_rankOne_eq_zero`**: over a field, `M(u)` has no rank-one sub-object: every morphism
  `M_j(u') ⟶ M(u)` with `u' ≠ 0` is zero.
* On the crystalline period (`ϖ^p = p`) a solution is `x₀ ∈ O/p` with `x₀^p = ϖ z` and
  `−z^p = u x₀`, so a lift `a` of `x₀` satisfies `a^{p²} ≡ −c p a mod p²` (`c` a Teichmüller lift
  of `u`; Mathlib's `dvd_sub_pow_of_dvd_sub`). **`ss_sol_of_root`**: every root of
  `X^{p²} + c p X` in `O` gives a solution. **`exists_root_of_ss_sol`**: every solution is the
  class of such a root. The valuation of `a` is forced to be `1/(p² − 1)`
  (`exists_root_near_ss`), and Hensel's lemma for `X^{p²−1} − 1`
  (`exists_pow_eq_near_of_not_dvd`) moves `a` to a root `α ξ` within `‖p‖`.
* `norm_pow_sub_pow_eq_of_not_dvd`, `eq_of_pow_eq_one_of_norm_sub_lt_one`: roots of unity of order
  prime to `p` are distinct mod `𝔪`, so the `p²` roots `0, α ζ^k` (`ssPoint`) stay distinct mod `p`
  (`ssPoint_injective`).
* **`nat_card_hom_ss_cris`**: `T*(M(u))` has exactly `p²` elements, for every `u ∈ 𝔽_p^×`.
* `omegaTwo σ hσ`: TauCeti's Kummer character of `−p` at level `p² − 1` on inertia,
  `σ ↦ σ(π₂)/π₂` with `π₂^{p²−1} = −p`: the Teichmüller lift of Serre's `ω₂`.
  **`ss_cris_inertia`**: inertia acts on `T*(M(u))` by `f(e₀) ↦ ω₂(σ) f(e₀)`, and on
  `f(e₁) = f(e₀)^p` by `ω₂(σ)^p` (`ss_cris_inertia_snd`): the two embeddings `𝔽_{p²} → 𝔽̄_p`.
* **`omegaTwo_pow_succ`**: `ω₂^{p+1}` is the level-one Kummer character of `−p`, whose reduction
  is the mod-`p` cyclotomic character (`redRoot_omegaTwo_pow_succ`): `ω₂^{p+1} = ω`.
* **`exists_inertia_ss_primitive`**: some `σ ∈ I_{ℚ_p}` acts on `T*(M(u))` as multiplication by a
  primitive `(p² − 1)`-st root of unity of `O/p` (TauCeti's `inertiaKummerCharacter_surjective`).
  So `T*(M(u))` is an `𝔽_{p²}`-line on which inertia acts through `ω₂`, of exact order `p² − 1`.

Classical: Serre (1972), §1 (fundamental characters of level `n`; the supersingular case of
`E[p]`); Fontaine–Laffaille (1982).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing Polynomial
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe v

/-! ## The module `M(u)` -/

section module

variable {W : Type v} [CommRing W]

/-- The divided Frobenius maps of `M(u)` on all of `W²`: `φ_0 (x, z) = (0, x)`,
`φ_1 (x, z) = (u z, 0)`, zero otherwise. -/
noncomputable def ssPhi (u : W) (i : ℤ) : (W × W) →ₗ[W] (W × W) :=
  if i = 0 then LinearMap.inr W W W ∘ₗ LinearMap.fst W W W
  else if i = 1 then (u • LinearMap.inl W W W) ∘ₗ LinearMap.snd W W W
  else 0

variable {u : W}

theorem ssPhi_zero_apply (x : W × W) : ssPhi u 0 x = (0, x.1) := by
  ext <;> simp [ssPhi]

theorem ssPhi_one_apply (x : W × W) : ssPhi u 1 x = (u * x.2, 0) := by
  ext <;> simp [ssPhi]

theorem ssPhi_of_ne {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) (x : W × W) : ssPhi u i x = 0 := by
  simp [ssPhi, h0, h1]

theorem mem_extFil_one_one_iff {x : W × W} : x ∈ extFil (W := W) 1 1 ↔ x.1 = 0 :=
  mem_extFil_iff_of_pos (i := 1) (j := 1) (by norm_num) (by norm_num)

theorem ssPhi_eq_zero_of_mem {i : ℤ} {x : W × W} (hx : x ∈ extFil (W := W) 1 (i + 1)) :
    ssPhi u i x = 0 := by
  by_cases h0 : i = 0
  · subst h0
    rw [zero_add, mem_extFil_one_one_iff] at hx
    rw [ssPhi_zero_apply, hx]
    rfl
  by_cases h1 : i = 1
  · subst h1
    rw [(mem_extFil_iff_of_lt (j := 1) (by norm_num)).1 hx, map_zero]
  · exact ssPhi_of_ne h0 h1 x

variable (u) in
/-- **The supersingular Fontaine–Laffaille module `M(u)`**: `W²` with `Fil^i = W²` (`i ≤ 0`),
`W e₁` (`i = 1`), `0` (`i ≥ 2`), `φ_0 e₀ = e₁`, `φ_0 e₁ = 0` and `φ_1 e₁ = u e₀`. -/
noncomputable def ssModule : FilteredFrobeniusModule.{v} (RingHom.id W) (0 : W) where
  toModuleCat := ModuleCat.of W (W × W)
  fil := extFil 1
  fil_antitone a b hab := by
    simp only [extFil]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 (by simp [extFil]))
  iInf_fil := le_bot_iff.1 (iInf_le_of_le 2 (by simp [extFil]))
  phi i := (ssPhi u i).comp (extFil 1 i).subtype
  phi_succ i x hx := by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, zero_smul]
    exact ssPhi_eq_zero_of_mem hx

theorem ssLift_hom_phi (E : FilteredFrobeniusModule.{v} (RingHom.id W) (0 : W)) {x₀ x₁ : E}
    (h0 : x₀ ∈ E.fil 0) (h1 : x₁ ∈ E.fil 1) (hφ0 : E.phi 0 ⟨x₀, h0⟩ = x₁)
    (hφ1 : E.phi 1 ⟨x₁, h1⟩ = u • x₀) {i : ℤ} (m : W × W) (hm : m ∈ extFil (W := W) 1 i) :
    extLift x₀ x₁ (ssPhi u i m) =
      E.phi i ⟨extLift x₀ x₁ m, extLift_mem_fil (j := 1) E h0 h1 hm⟩ := by
  by_cases hi0 : i = 0
  · subst hi0
    have h10 : x₁ ∈ E.fil 0 := E.fil_antitone (by norm_num) h1
    have h11 : x₁ ∈ E.fil (0 + 1) := by rwa [zero_add]
    have e : (⟨extLift x₀ x₁ m, extLift_mem_fil (j := 1) E h0 h1 hm⟩ : E.fil 0) =
        m.1 • ⟨x₀, h0⟩ + m.2 • ⟨x₁, h10⟩ :=
      Subtype.ext (extLift_apply _ _ m)
    rw [e, map_add, map_smulₛₗ, map_smulₛₗ, RingHom.id_apply, RingHom.id_apply, hφ0,
      phi_eq_zero_of_mem_succ E h10 h11, smul_zero, add_zero, ssPhi_zero_apply, extLift_apply]
    simp
  by_cases hi1 : i = 1
  · subst hi1
    have hm1 : m.1 = 0 := mem_extFil_one_one_iff.1 hm
    have e : (⟨extLift x₀ x₁ m, extLift_mem_fil (j := 1) E h0 h1 hm⟩ : E.fil 1) =
        m.2 • ⟨x₁, h1⟩ :=
      Subtype.ext (by
        show extLift x₀ x₁ m = m.2 • x₁
        rw [extLift_apply, hm1, zero_smul, zero_add])
    rw [e, map_smulₛₗ, RingHom.id_apply, hφ1, ssPhi_one_apply, extLift_apply, smul_smul]
    simp only [zero_smul, add_zero, mul_comm]
  · rw [ssPhi_of_ne hi0 hi1, map_zero]
    exact (phi_eq_zero_of_mem_succ E _ (extLift_mem_fil (j := 1) E h0 h1
      (mem_extFil_succ_of_ne (j := 1) hi0 (by exact_mod_cast hi1) hm))).symm

/-- A morphism out of `M(u)` is determined by the images of `e₀` and `e₁`. -/
theorem ssHom_apply {E : FilteredFrobeniusModule.{v} (RingHom.id W) (0 : W)}
    (f : ssModule u ⟶ E) (m : W × W) :
    f.hom m = m.1 • f.hom ((1 : W), (0 : W)) + m.2 • f.hom ((0 : W), (1 : W)) := by
  have hm : m = m.1 • ((1 : W), (0 : W)) + m.2 • ((0 : W), (1 : W)) := by ext <;> simp
  refine (congrArg f.hom hm).trans ?_
  exact (map_add f.hom (m.1 • ((1 : W), (0 : W))) (m.2 • ((0 : W), (1 : W)))).trans
    (congrArg₂ (· + ·) (map_smul f.hom m.1 _) (map_smul f.hom m.2 _))

/-- **Morphisms out of `M(u)`** into any `E` over `(W, id, 0)`: the pairs `(x₀, x₁)` with
`x₀ ∈ Fil^0`, `x₁ ∈ Fil^1`, `φ_0 x₀ = x₁` and `φ_1 x₁ = u x₀`. -/
noncomputable def homSsEquiv (E : FilteredFrobeniusModule.{v} (RingHom.id W) (0 : W)) :
    (ssModule u ⟶ E) ≃
      {x : E × E // ∃ h0 : x.1 ∈ E.fil 0, ∃ h1 : x.2 ∈ E.fil 1,
        E.phi 0 ⟨x.1, h0⟩ = x.2 ∧ E.phi 1 ⟨x.2, h1⟩ = u • x.1} where
  toFun f := by
    have m0 : ((1 : W), (0 : W)) ∈ extFil (W := W) 1 0 := mem_extFil_of_nonpos le_rfl _
    have m1 : ((0 : W), (1 : W)) ∈ extFil (W := W) 1 1 := mem_extFil_one_one_iff.2 rfl
    refine ⟨(f.hom (1, 0), f.hom (0, 1)), f.map_fil 0 m0, f.map_fil 1 m1, ?_, ?_⟩
    · rw [← f.hom_phi 0 _ m0]
      show f.hom (ssPhi u 0 (1, 0)) = f.hom (0, 1)
      rw [ssPhi_zero_apply]
    · rw [← f.hom_phi 1 _ m1]
      show f.hom (ssPhi u 1 (0, 1)) = u • f.hom (1, 0)
      rw [ssPhi_one_apply, show (u * ((0 : W), (1 : W)).2, (0 : W)) = u • ((1 : W), (0 : W))
        by ext <;> simp]
      exact map_smul f.hom u ((1 : W), (0 : W))
  invFun x :=
    { hom := extLift x.1.1 x.1.2
      map_fil := fun i m hm ↦ by
        obtain ⟨h0, h1, -, -⟩ := x.2
        exact extLift_mem_fil (j := 1) E h0 h1 hm
      hom_phi := fun i m hm ↦ by
        obtain ⟨h0, h1, hφ0, hφ1⟩ := x.2
        exact ssLift_hom_phi E h0 h1 hφ0 hφ1 (m : W × W) hm }
  left_inv f := by
    refine hom_ext (LinearMap.ext fun (m : W × W) ↦ ?_)
    show extLift (f.hom (1, 0)) (f.hom (0, 1)) m = f.hom m
    rw [extLift_apply, ssHom_apply f m]
  right_inv x := Subtype.ext (Prod.ext
    (show extLift x.1.1 x.1.2 ((1 : W), (0 : W)) = x.1.1 by rw [extLift_apply]; simp)
    (show extLift x.1.1 x.1.2 ((0 : W), (1 : W)) = x.1.2 by rw [extLift_apply]; simp))

end module

/-! ## No rank-one sub-object -/

section irreducible

variable {K : Type v} [Field K] {u : K}

/-- **`M(u)` has no rank-one sub-object**: for `u' ≠ 0` every morphism `M_j(u') ⟶ M(u)` is zero.
An eigenvector of `φ_0` would satisfy `(0, x₁) = u' (x₁, x₂)`, one of `φ_1` in `Fil^1` would
satisfy `(u x₂, 0) = u' (0, x₂)`, and the other `φ_j` vanish. -/
theorem ss_hom_rankOne_eq_zero {u' : K} (hu' : u' ≠ 0) (j : ℤ)
    (f : concentrated (0 : K) (u' • LinearMap.id : K →ₗ[K] K) j ⟶ ssModule u) : f = 0 := by
  have key : f.hom 1 = 0 := by
    obtain ⟨hx, hφ⟩ := (homRankOneEquiv _ u' j f).2
    change f.hom 1 ∈ extFil (W := K) 1 j at hx
    change ssPhi u j (f.hom 1) = u' • f.hom 1 at hφ
    obtain ⟨x, hxd⟩ : ∃ x : K × K, f.hom 1 = x := ⟨_, rfl⟩
    rw [hxd] at hx hφ ⊢
    by_cases h0 : j = 0
    · subst h0
      rw [ssPhi_zero_apply] at hφ
      have e1 : (0 : K) = u' * x.1 := congrArg Prod.fst hφ
      have e2 : x.1 = u' * x.2 := congrArg Prod.snd hφ
      have hx1 : x.1 = 0 := (mul_eq_zero.1 e1.symm).resolve_left hu'
      have hx2 : x.2 = 0 := (mul_eq_zero.1 (e2.symm.trans hx1)).resolve_left hu'
      exact Prod.ext hx1 hx2
    by_cases h1 : j = 1
    · subst h1
      have hx1 : x.1 = 0 := mem_extFil_one_one_iff.1 hx
      rw [ssPhi_one_apply] at hφ
      have e2 : (0 : K) = u' * x.2 := congrArg Prod.snd hφ
      exact Prod.ext hx1 ((mul_eq_zero.1 e2.symm).resolve_left hu')
    · rw [ssPhi_of_ne h0 h1] at hφ
      exact ((smul_eq_zero.1 hφ.symm).resolve_left hu')
  refine hom_ext (LinearMap.ext fun y ↦ ?_)
  rw [hom_zero, LinearMap.zero_apply]
  calc f.hom y = f.hom (y • (1 : K)) := by rw [smul_eq_mul, mul_one]
    _ = y • f.hom 1 := map_smul f.hom y 1
    _ = 0 := by rw [key, smul_zero]

end irreducible

/-! ## Valuations, roots of unity and Hensel's lemma at level `p² − 1` -/

section hensel

variable {p : ℕ} [hp : Fact p.Prime]

theorem not_dvd_sq_sub_one : ¬ p ∣ p ^ 2 - 1 := by
  intro h
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have h2 : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self p two_ne_zero) h
  rw [Nat.sub_sub_self h1] at h2
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)

theorem one_lt_sq_sub_one : 1 < p ^ 2 - 1 := by
  have h2 := hp.out.two_le
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  omega

theorem norm_natCast_eq_one_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hn

/-- Two elements of `O` congruent mod `𝔪`, one a unit: for `p ∤ n` their `n`-th powers are exactly
as close as they are (`Σ yⁱ β^{n−1−i} ≡ n β^{n−1}` is a unit). -/
theorem norm_pow_sub_pow_eq_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) {y β : 𝒪[PadicAlgCl p]}
    (hβ : ‖(β : PadicAlgCl p)‖ = 1) (hyβ : ‖(y : PadicAlgCl p) - β‖ < 1) :
    ‖(y : PadicAlgCl p) ^ n - (β : PadicAlgCl p) ^ n‖ = ‖(y : PadicAlgCl p) - β‖ := by
  set G := ∑ i ∈ Finset.range n, y ^ i * β ^ (n - 1 - i) with hGdef
  have hG : G * (y - β) = y ^ n - β ^ n := geom_sum₂_mul y β n
  have hres : residue 𝒪[PadicAlgCl p] y = residue 𝒪[PadicAlgCl p] β :=
    Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.2 hyβ
  have hGres : residue 𝒪[PadicAlgCl p] G =
      (n : 𝓀[PadicAlgCl p]) * residue 𝒪[PadicAlgCl p] β ^ (n - 1) := by
    simp only [hGdef, map_sum, map_mul, map_pow, hres]
    exact geom_sum₂_self _ _
  have hGne : residue 𝒪[PadicAlgCl p] G ≠ 0 := by
    rw [hGres]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · rw [Ne, CharP.cast_eq_zero_iff 𝓀[PadicAlgCl p] p]
      exact hn
    · rw [Ne, Valued.integer.residue_eq_zero_iff_norm_lt_one, hβ]
      exact lt_irrefl 1
  have hGn : ‖(G : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm (Valued.integer.norm_le_one G) ?_
    by_contra h
    push Not at h
    exact hGne (Valued.integer.residue_eq_zero_iff_norm_lt_one.2 h)
  have := congrArg (fun z : 𝒪[PadicAlgCl p] ↦ ‖(z : PadicAlgCl p)‖) hG
  simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, norm_mul,
    hGn, one_mul] at this
  exact this.symm

/-- **Roots of `X^n − c` near an approximate root** (`p ∤ n`, `c` a unit): if `‖y^n − c‖ < 1`
there is a root `β ∈ O` with `‖y − β‖ = ‖y^n − c‖`. `exists_pow_eq_near` is the case
`n = p − 1`. -/
theorem exists_pow_eq_near_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) {c y : 𝒪[PadicAlgCl p]}
    (hc : ‖(c : PadicAlgCl p)‖ = 1) (hy : ‖(y : PadicAlgCl p) ^ n - c‖ < 1) :
    ∃ β : 𝒪[PadicAlgCl p], β ^ n = c ∧
      ‖(y : PadicAlgCl p) - β‖ = ‖(y : PadicAlgCl p) ^ n - c‖ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  have hyn : ‖(y : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq hn0 ?_
    have hne : ‖(y : PadicAlgCl p) ^ n - c‖ ≠ ‖(c : PadicAlgCl p)‖ := by
      rw [hc]; exact hy.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel, hc, max_eq_right hy.le] at this
    exact this
  obtain ⟨β, hroot, hm⟩ := HenselianLocalRing.is_henselian (X ^ n - C c)
    (monic_X_pow_sub_C c hn0) y (by
      rw [Valued.integer.mem_maximalIdeal_iff]
      simpa using hy) (by
      rw [Valued.integer.isUnit_iff_norm_eq_one, derivative_sub, derivative_C, sub_zero,
        derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      simp [norm_natCast_eq_one_of_not_dvd hn, hyn])
  have hβ : β ^ n = c := by
    have := hroot.eq_zero
    simpa [sub_eq_zero] using this
  have hβn : ‖(β : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq hn0 ?_
    rw [← SubmonoidClass.coe_pow, hβ, hc]
  have hyβ : ‖(y : PadicAlgCl p) - β‖ < 1 := by
    rw [norm_sub_rev]
    simpa using Valued.integer.mem_maximalIdeal_iff.1 hm
  refine ⟨β, hβ, ?_⟩
  rw [← norm_pow_sub_pow_eq_of_not_dvd hn hβn hyβ, ← SubmonoidClass.coe_pow β, hβ]

/-- **Roots of unity of order prime to `p` are distinct mod `𝔪`.** -/
theorem eq_of_pow_eq_one_of_norm_sub_lt_one {n : ℕ} (hn : ¬ p ∣ n) {ζ ξ : 𝒪[PadicAlgCl p]}
    (hζ : ζ ^ n = 1) (hξ : ξ ^ n = 1) (h : ‖(ζ : PadicAlgCl p) - ξ‖ < 1) : ζ = ξ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  have hξn : ‖(ξ : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq hn0 (by rw [← SubmonoidClass.coe_pow, hξ]; simp)
  have := norm_pow_sub_pow_eq_of_not_dvd hn hξn h
  rw [← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, hζ, hξ, sub_self, norm_zero] at this
  exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

theorem norm_le_of_norm_add_le {x y : PadicAlgCl p} {r : ℝ} (h : ‖x + y‖ ≤ r)
    (hy : ‖y‖ < ‖x‖) : ‖x‖ ≤ r := by
  rwa [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne', max_eq_left hy.le] at h

/-- **Approximate roots of `X^{p²} + c p X`**: if `‖a^{p²} + c p a‖ ≤ ‖p‖²` (`c` a unit,
`α^{p²−1} = −c p`), then `a ≡ 0` or `a ≡ α ξ` mod `p` with `ξ^{p²−1} = 1`. If `‖a‖ > ‖p‖`, the
two terms must balance, so `‖a‖^{p²−1} = ‖p‖ = ‖α‖^{p²−1}`; then `y = a/α` has
`‖y^{p²−1} − 1‖ ≤ ‖p‖/‖a‖ < 1`, and Hensel's lemma gives `ξ` with `‖y − ξ‖ = ‖y^{p²−1} − 1‖`. -/
theorem exists_root_near_ss {c α : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) {a : 𝒪[PadicAlgCl p]}
    (ha : ‖(a : PadicAlgCl p) ^ (p ^ 2) + c * p * a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2) :
    ‖(a : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ∨ ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      ‖(a : PadicAlgCl p) - α * ξ‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have hpn : p ^ 2 = (p ^ 2 - 1) + 1 := by omega
  have hnd : ¬ p ∣ p ^ 2 - 1 := not_dvd_sq_sub_one
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  by_cases hNP : ‖(a : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖
  · exact Or.inl hNP
  right
  push Not at hNP
  generalize p ^ 2 - 1 = n at hn1 hpn hnd hαK ⊢
  obtain ⟨P, hP⟩ : ∃ P, ‖(p : PadicAlgCl p)‖ = P := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, ‖(a : PadicAlgCl p)‖ = N := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, ‖(α : PadicAlgCl p)‖ = R := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ norm_natCast_p_pos
  have hP1 : P < 1 := hP ▸ norm_natCast_p_lt_one
  rw [hN, hP] at hNP
  rw [hP] at ha
  have hRn : R ^ n = P := by
    rw [← hR, ← hP, ← norm_pow, hαK, norm_neg, norm_mul, hcn, one_mul]
  have hN0 : 0 < N := hP0.trans hNP
  have hcpa : ‖(c : PadicAlgCl p) * p * a‖ = P * N := by
    rw [norm_mul, norm_mul, hcn, one_mul, hP, hN]
  have hapow : ‖(a : PadicAlgCl p) ^ (p ^ 2)‖ = N ^ n * N := by
    rw [norm_pow, hpn, pow_succ, hN]
  have key : N ^ n = P := by
    rcases lt_trichotomy (N ^ n) P with hlt | heq | hgt
    · exfalso
      have h1 : ‖(a : PadicAlgCl p) ^ (p ^ 2)‖ < ‖(c : PadicAlgCl p) * p * a‖ := by
        rw [hapow, hcpa]
        exact mul_lt_mul_of_pos_right hlt hN0
      have h2 : P * N ≤ P ^ 2 := by
        rw [← hcpa]
        exact norm_le_of_norm_add_le (by rwa [add_comm]) h1
      nlinarith
    · exact heq
    · exfalso
      have h1 : ‖(c : PadicAlgCl p) * p * a‖ < ‖(a : PadicAlgCl p) ^ (p ^ 2)‖ := by
        rw [hapow, hcpa]
        exact mul_lt_mul_of_pos_right hgt hN0
      have h2 : N ^ n * N ≤ P ^ 2 := by
        rw [← hapow]
        exact norm_le_of_norm_add_le ha h1
      have h3 : (N ^ n) ^ (n + 1) ≤ P ^ (n + 1) :=
        calc (N ^ n) ^ (n + 1) = (N ^ n * N) ^ n := by ring
          _ ≤ (P ^ 2) ^ n :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg hN0.le _) hN0.le) h2 n
          _ = P ^ (2 * n) := by rw [← pow_mul]
          _ ≤ P ^ (n + 1) := pow_le_pow_of_le_one hP0.le hP1.le (by omega)
      have h4 : P ^ (n + 1) < (N ^ n) ^ (n + 1) := pow_lt_pow_left₀ hgt hP0.le (by omega)
      linarith
  have hRN : R = N :=
    (pow_left_inj₀ (by rw [← hR]; exact norm_nonneg _) hN0.le (by omega)).1
      (hRn.trans key.symm)
  obtain ⟨y, hy⟩ : α ∣ a :=
    Valued.integer.dvd_iff_norm_le.2 (le_of_eq (by rw [hN, hR, hRN]))
  have hyK : (a : PadicAlgCl p) = α * y := by rw [hy, Subring.coe_mul]
  have hid : (a : PadicAlgCl p) ^ (p ^ 2) + c * p * a =
      (a : PadicAlgCl p) * (α : PadicAlgCl p) ^ n * ((y : PadicAlgCl p) ^ n - 1) := by
    rw [hyK, hpn]
    linear_combination ((α : PadicAlgCl p) * y) * hαK
  have hy1 : ‖(y : PadicAlgCl p) ^ n - 1‖ * N ≤ P := by
    have h := ha
    rw [hid, norm_mul, norm_mul, norm_pow, hN, hR, hRn] at h
    nlinarith [norm_nonneg ((y : PadicAlgCl p) ^ n - 1)]
  have hlt1 : ‖(y : PadicAlgCl p) ^ n - 1‖ < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  obtain ⟨ξ, hξ, hdist⟩ := exists_pow_eq_near_of_not_dvd hnd (c := 1) (y := y) (by simp)
    (by simpa using hlt1)
  refine ⟨ξ, hξ, ?_⟩
  have e : (a : PadicAlgCl p) - α * ξ = α * (y - ξ) := by rw [hyK]; ring
  rw [e, norm_mul, hR, hRN, hdist, hP]
  simpa [mul_comm] using hy1

end hensel

/-! ## `T*(M(u))` on the crystalline period -/

section count

variable {p : ℕ} [hp : Fact p.Prime]

/-- The roots `α ζ^m` of `X^{p²} + c p X`. -/
theorem root_alpha_mul_pow {c α ζ : 𝒪[PadicAlgCl p]} (hα : α ^ (p ^ 2 - 1) = -(c * p))
    (hζ : ζ ^ (p ^ 2 - 1) = 1) (m : ℕ) :
    (α * ζ ^ m) ^ (p ^ 2) = -(c * p) * (α * ζ ^ m) := by
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  obtain ⟨n, hn⟩ : ∃ n, p ^ 2 - 1 = n := ⟨_, rfl⟩
  rw [hn] at hα hζ
  have hpn : p ^ 2 = n + 1 := by omega
  have hζm : (ζ ^ n) ^ m = 1 := by rw [hζ, one_pow]
  rw [hpn]
  linear_combination (α * ζ ^ m * (ζ ^ n) ^ m) * hα + (α * ζ ^ m * (-(c * p))) * hζm

/-- The data: a Teichmüller lift `c` of `u`, a root `α` of `X^{p²−1} + c p`, and a primitive
`(p² − 1)`-st root of unity `ζ`, all in `O`. -/
theorem exists_ss_data {u : ZMod p} (hu : u ≠ 0) :
    ∃ c α ζ : 𝒪[PadicAlgCl p], c ^ (p - 1) = 1 ∧
      Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u ∧
      α ^ (p ^ 2 - 1) = -(c * p) ∧ IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ 2 - 1) := by
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-((c : PadicAlgCl p) * p))
    (by omega : 0 < p ^ 2 - 1)
  have hz1 : ‖z‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg z) (by omega : p ^ 2 - 1 ≠ 0)).1 ?_
    rw [← norm_pow, hz, norm_neg, norm_mul, hcn, one_mul]
    exact norm_natCast_p_lt_one.le
  have : NeZero ((p ^ 2 - 1 : ℕ) : ℚ_[p]) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  have hζ1 : ‖ζ‖ ≤ 1 :=
    (norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by omega) (by rw [hζ.pow_eq_one, norm_one])).le
  exact ⟨c, ⟨z, Valued.integer.mem_iff.2 hz1⟩, ⟨ζ, Valued.integer.mem_iff.2 hζ1⟩, hc1, hc,
    Subtype.ext (by simpa using hz), hζ⟩

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

theorem crisPeriod_mem_fil_zero (x : WildPeriod p) : x ∈ (crisPeriod hϖ).fil 0 :=
  (crisPeriod_mem_fil hϖ).2 ⟨x, by simp⟩

theorem crisPeriod_phi_zero {x : WildPeriod p} (hx : x ∈ (crisPeriod hϖ).fil 0) :
    (crisPeriod hϖ).phi 0 ⟨x, hx⟩ = x ^ p := by
  rw [crisPeriod_phi_eq hϖ le_rfl (by exact_mod_cast hp.out.pos) (z := x) (by simp) hx]
  show ((-1) ^ (0 : ℤ).toNat * x ^ p : WildPeriod p) = x ^ p
  simp

/-- **Roots give solutions**: if `a^{p²} = −c p a` in `O` (`c` lifting `u`), then `x₀ = [a]`
solves `x₀^p ∈ Fil^1`, `φ_1(x₀^p) = u x₀`: `a^p = ϖ b` with `b^p = −c a`, since
`(a^p/ϖ)^p = a^{p²}/p`. -/
theorem ss_sol_of_root {u : ZMod p} {c : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) {a : 𝒪[PadicAlgCl p]}
    (ha : a ^ (p ^ 2) = -(c * p) * a) :
    ∃ h : Ideal.Quotient.mk (pIdeal p) a ^ p ∈ (crisPeriod hϖ).fil 1,
      (crisPeriod hϖ).phi 1 ⟨_, h⟩ = u • Ideal.Quotient.mk (pIdeal p) a := by
  have hϖK : (ϖ : PadicAlgCl p) ≠ 0 := fun h ↦ varpi_ne_zero hϖ (Subtype.ext h)
  have hpK : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have haK : (a : PadicAlgCl p) ^ (p ^ 2) = -((c : PadicAlgCl p) * p) * a := by
    simpa using congrArg Subtype.val ha
  have hϖp : (ϖ : PadicAlgCl p) ^ p = p := by
    simpa using congrArg Subtype.val hϖ
  set b : PadicAlgCl p := (a : PadicAlgCl p) ^ p / ϖ with hbdef
  have hbp : b ^ p = -((c : PadicAlgCl p) * a) := by
    rw [hbdef, div_pow, ← pow_mul, show p * p = p ^ 2 by ring, haK, hϖp, div_eq_iff hpK]
    ring
  have hb1 : ‖b‖ ≤ 1 := by
    have h : ‖b‖ ^ p ≤ 1 := by
      rw [← norm_pow, hbp, norm_neg, norm_mul, hcn, one_mul]
      exact Valued.integer.norm_le_one a
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h
  obtain ⟨B, hB⟩ : ∃ B : 𝒪[PadicAlgCl p], (B : PadicAlgCl p) = b :=
    ⟨⟨b, Valued.integer.mem_iff.2 hb1⟩, rfl⟩
  have hab : a ^ p = ϖ * B := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, Subring.coe_mul, hB, hbdef]
    field_simp
  have hBp : B ^ p = -(c * a) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hB, hbp]
    simp
  have hxz : Ideal.Quotient.mk (pIdeal p) a ^ p =
      Ideal.Quotient.mk (pIdeal p) ϖ ^ (1 : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) B := by
    rw [← map_pow, hab, map_mul, Int.toNat_one, pow_one]
  have hmem : Ideal.Quotient.mk (pIdeal p) a ^ p ∈ (crisPeriod hϖ).fil 1 :=
    (crisPeriod_mem_fil hϖ).2 ⟨_, hxz.symm⟩
  refine ⟨hmem, ?_⟩
  rw [crisPeriod_phi_eq hϖ zero_le_one (by exact_mod_cast hp.out.one_lt) hxz hmem]
  show ((-1) ^ (1 : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) B ^ p : WildPeriod p) =
    u • Ideal.Quotient.mk (pIdeal p) a
  rw [Algebra.smul_def, ← hc, ← map_pow, hBp, Int.toNat_one, pow_one]
  simp

/-- **Solutions come from roots**: if `x₀^p = ϖ [b]` and `−[b]^p = u x₀`, a lift `a` of `x₀`
satisfies `a^{p²} + c p a ≡ 0 mod p²` (`(a^p)^p ≡ (ϖ b)^p mod p²`), so by
`exists_root_near_ss` either `x₀ = 0` or `x₀ = [α ξ]` with `ξ^{p²−1} = 1`. -/
theorem exists_root_of_ss_sol {u : ZMod p} {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p)) {x : WildPeriod p}
    (hx : x ^ p ∈ (crisPeriod hϖ).fil 1) (hφ : (crisPeriod hϖ).phi 1 ⟨x ^ p, hx⟩ = u • x) :
    x = 0 ∨ ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      x = Ideal.Quotient.mk (pIdeal p) (α * ξ) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z', hz'⟩ := (crisPeriod_mem_fil hϖ).1 hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z'
  have hxz : Ideal.Quotient.mk (pIdeal p) a ^ p =
      Ideal.Quotient.mk (pIdeal p) ϖ ^ (1 : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) b :=
    hz'.symm
  rw [crisPeriod_phi_eq hϖ zero_le_one (by exact_mod_cast hp.out.one_lt) hxz] at hφ
  have hφ' : ((-1) ^ (1 : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) b ^ p : WildPeriod p) =
      algebraMap (ZMod p) (WildPeriod p) u * Ideal.Quotient.mk (pIdeal p) a := by
    rw [← Algebra.smul_def]
    exact hφ
  have h1 : (p : 𝒪[PadicAlgCl p]) ∣ a ^ p - ϖ * b := by
    refine Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq_zero_iff_mem (I := pIdeal p)).1 ?_)
    rw [map_sub, map_pow, map_mul, hxz, Int.toNat_one, pow_one, sub_self]
  have h2 : (p : 𝒪[PadicAlgCl p]) ∣ b ^ p + c * a := by
    refine Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq_zero_iff_mem (I := pIdeal p)).1 ?_)
    rw [map_add, map_pow, map_mul, hc, ← hφ', Int.toNat_one, pow_one]
    ring
  have h3 : (p : 𝒪[PadicAlgCl p]) ^ 2 ∣ a ^ (p ^ 2) + c * p * a := by
    have hd : (p : 𝒪[PadicAlgCl p]) ^ 2 ∣ (a ^ p) ^ p - p * b ^ p := by
      have := dvd_sub_pow_of_dvd_sub h1 1
      rwa [pow_one, mul_pow, hϖ] at this
    obtain ⟨e, he⟩ := h2
    have e2 : a ^ (p ^ 2) + c * p * a = ((a ^ p) ^ p - p * b ^ p) + p * (b ^ p + c * a) := by
      ring
    rw [e2, he]
    exact dvd_add hd ⟨e, by ring⟩
  have h4 : ‖(a : PadicAlgCl p) ^ (p ^ 2) + c * p * a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2 := by
    have := Valued.integer.dvd_iff_norm_le.1 h3
    simpa using this
  rcases exists_root_near_ss hcn hα h4 with h | ⟨ξ, hξ, hd⟩
  · exact Or.inl (mk_eq_zero_iff.2 h)
  · refine Or.inr ⟨ξ, hξ, mk_eq_mk_iff.2 ?_⟩
    simpa using hd

/-- The `p²` candidate solutions: `0` and `[α ζ^k]` for `k < p² − 1`. -/
noncomputable def ssPoint (α ζ : 𝒪[PadicAlgCl p]) : Option (Fin (p ^ 2 - 1)) → WildPeriod p
  | none => 0
  | some k => Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (k : ℕ))

theorem ssPoint_sol {u : ZMod p} {c α ζ : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p))
    (hζ : ζ ^ (p ^ 2 - 1) = 1) (o : Option (Fin (p ^ 2 - 1))) :
    ∃ h : ssPoint α ζ o ^ p ∈ (crisPeriod hϖ).fil 1,
      (crisPeriod hϖ).phi 1 ⟨_, h⟩ = u • ssPoint α ζ o := by
  cases o with
  | none =>
    have h := ss_sol_of_root hϖ hc hcn (a := 0)
      (by rw [zero_pow (pow_ne_zero 2 hp.out.ne_zero), mul_zero])
    rw [map_zero] at h
    exact h
  | some k => exact ss_sol_of_root hϖ hc hcn (root_alpha_mul_pow hα hζ k)

theorem ssPoint_none (α ζ : 𝒪[PadicAlgCl p]) : ssPoint α ζ none = 0 := rfl

/-- **The candidate solutions are distinct mod `p`**: `‖α‖ > ‖p‖` (its `(p² − 1)`-st power is
`‖p‖`), and distinct `ζ^k` stay distinct mod `𝔪`. -/
theorem ssPoint_injective {c α ζ : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ 2 - 1)) :
    Function.Injective (ssPoint α ζ) := by
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  have hαn : ‖(α : PadicAlgCl p)‖ ^ (p ^ 2 - 1) = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, hαK, norm_neg, norm_mul, hcn, one_mul]
  have hαp : ‖(p : PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖ := by
    by_contra h
    push Not at h
    have h1 : ‖(α : PadicAlgCl p)‖ ^ (p ^ 2 - 1) ≤ ‖(p : PadicAlgCl p)‖ ^ (p ^ 2 - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) h _
    have h2 : ‖(p : PadicAlgCl p)‖ ^ (p ^ 2 - 1) < ‖(p : PadicAlgCl p)‖ :=
      pow_lt_self_of_lt_one₀ norm_natCast_p_pos norm_natCast_p_lt_one hn1
    linarith
  have hζnorm : ‖(ζ : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by omega) (by rw [hζ.pow_eq_one, norm_one])
  have hζn : ∀ m : ℕ, ‖((ζ ^ m : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ = 1 := fun m ↦ by
    rw [SubmonoidClass.coe_pow, norm_pow, hζnorm, one_pow]
  have hζO : ζ ^ (p ^ 2 - 1) = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  have hζ1 : ∀ m : ℕ, (ζ ^ m) ^ (p ^ 2 - 1) = 1 := fun m ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζO, one_pow]
  have hne : ∀ k : Fin (p ^ 2 - 1), ssPoint α ζ (some k) ≠ 0 := by
    intro k h
    change Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (k : ℕ)) = 0 at h
    have h' := mk_eq_zero_iff.1 h
    rw [Subring.coe_mul, norm_mul, hζn, mul_one] at h'
    linarith
  rintro (_ | k) (_ | l) h
  · rfl
  · exact absurd h.symm (hne l)
  · exact absurd h (hne k)
  · change Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (k : ℕ)) =
      Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (l : ℕ)) at h
    have h' := mk_eq_mk_iff.1 h
    have e : ((α * ζ ^ (k : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p) -
        ((α * ζ ^ (l : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
        α * (((ζ ^ (k : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p) -
          ((ζ ^ (l : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) := by
      push_cast
      ring
    rw [e, norm_mul] at h'
    have hlt : ‖((ζ ^ (k : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p) -
        ((ζ ^ (l : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < 1 := by
      by_contra hge
      push Not at hge
      nlinarith [norm_nonneg (α : PadicAlgCl p)]
    have heq := eq_of_pow_eq_one_of_norm_sub_lt_one not_dvd_sq_sub_one (hζ1 k) (hζ1 l) hlt
    have hK : (ζ : PadicAlgCl p) ^ (k : ℕ) = (ζ : PadicAlgCl p) ^ (l : ℕ) := by
      simpa using congrArg Subtype.val heq
    exact congrArg some (Fin.ext (hζ.pow_inj k.2 l.2 hK))

/-- **Every solution is a candidate.** -/
theorem exists_ssPoint_eq {u : ZMod p} {c α ζ : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p))
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ 2 - 1)) {x : WildPeriod p}
    (hx : x ^ p ∈ (crisPeriod hϖ).fil 1) (hφ : (crisPeriod hϖ).phi 1 ⟨x ^ p, hx⟩ = u • x) :
    ∃ o, ssPoint α ζ o = x := by
  have : NeZero (p ^ 2 - 1) := ⟨by have := one_lt_sq_sub_one (p := p); omega⟩
  rcases exists_root_of_ss_sol hϖ hc hcn hα hx hφ with h | ⟨ξ, hξ, rfl⟩
  · exact ⟨none, h.symm⟩
  · obtain ⟨i, hi, hiξ⟩ := hζ.eq_pow_of_pow_eq_one (ξ := (ξ : PadicAlgCl p))
      (by simpa using congrArg Subtype.val hξ)
    refine ⟨some ⟨i, hi⟩, ?_⟩
    show Ideal.Quotient.mk (pIdeal p) (α * ζ ^ i) = Ideal.Quotient.mk (pIdeal p) (α * ξ)
    congr 2
    exact Subtype.ext (by simpa using hiξ)

variable {u : ZMod p}

/-- `f ↦ f(e₀) ∈ O/p` on `T*(M(u))`. -/
def ssEval (f : ssModule u ⟶ crisPeriod hϖ) : WildPeriod p := f.hom ((1 : ZMod p), (0 : ZMod p))

/-- `f ↦ f(e₁) ∈ O/p` on `T*(M(u))`. -/
def ssEvalOne (f : ssModule u ⟶ crisPeriod hϖ) : WildPeriod p :=
  f.hom ((0 : ZMod p), (1 : ZMod p))

/-- `f(e₁) = f(e₀)^p`, since `φ_0 e₀ = e₁` and `φ_0 = (·)^p` on the period. -/
theorem ssEvalOne_eq (f : ssModule u ⟶ crisPeriod hϖ) : ssEvalOne hϖ f = ssEval hϖ f ^ p := by
  have m0 : ((1 : ZMod p), (0 : ZMod p)) ∈ extFil (W := ZMod p) 1 0 :=
    mem_extFil_of_nonpos le_rfl _
  have h := f.hom_phi 0 _ m0
  have e : (ssModule u).phi 0 ⟨((1 : ZMod p), (0 : ZMod p)), m0⟩ =
      ((0 : ZMod p), (1 : ZMod p)) := ssPhi_zero_apply (u := u) ((1 : ZMod p), (0 : ZMod p))
  rw [e] at h
  exact h.trans (crisPeriod_phi_zero hϖ _)

/-- `f(e₀)` solves `f(e₀)^p ∈ Fil^1`, `φ_1(f(e₀)^p) = u f(e₀)`. -/
theorem ss_cris_sol (f : ssModule u ⟶ crisPeriod hϖ) :
    ∃ h : ssEval hϖ f ^ p ∈ (crisPeriod hϖ).fil 1,
      (crisPeriod hϖ).phi 1 ⟨_, h⟩ = u • ssEval hϖ f := by
  have m1 : ((0 : ZMod p), (1 : ZMod p)) ∈ extFil (W := ZMod p) 1 1 :=
    mem_extFil_one_one_iff.2 rfl
  have h1 : ssEvalOne hϖ f ∈ (crisPeriod hϖ).fil 1 := f.map_fil 1 m1
  have e := ssEvalOne_eq hϖ f
  have h1' : ssEval hϖ f ^ p ∈ (crisPeriod hϖ).fil 1 := e ▸ h1
  refine ⟨h1', ?_⟩
  have hφ := f.hom_phi 1 _ m1
  have e2 : (⟨_, h1'⟩ : (crisPeriod hϖ).fil 1) = ⟨ssEvalOne hϖ f, h1⟩ := Subtype.ext e.symm
  rw [e2]
  refine (hφ.symm.trans ?_).trans rfl
  show f.hom (ssPhi u 1 (0, 1)) = u • f.hom (1, 0)
  rw [ssPhi_one_apply, show (u * ((0 : ZMod p), (1 : ZMod p)).2, (0 : ZMod p)) =
    u • ((1 : ZMod p), (0 : ZMod p)) by ext <;> simp]
  exact map_smul f.hom u ((1 : ZMod p), (0 : ZMod p))

/-- Every solution `x` is `f(e₀)` for a morphism `f`. -/
theorem exists_ssEval_eq {x : WildPeriod p} (hx : x ^ p ∈ (crisPeriod hϖ).fil 1)
    (hφ : (crisPeriod hϖ).phi 1 ⟨x ^ p, hx⟩ = u • x) :
    ∃ f : ssModule u ⟶ crisPeriod hϖ, ssEval hϖ f = x := by
  have hy : ∃ h0 : x ∈ (crisPeriod hϖ).fil 0, ∃ h1 : x ^ p ∈ (crisPeriod hϖ).fil 1,
      (crisPeriod hϖ).phi 0 ⟨x, h0⟩ = x ^ p ∧ (crisPeriod hϖ).phi 1 ⟨x ^ p, h1⟩ = u • x :=
    ⟨crisPeriod_mem_fil_zero hϖ x, hx, crisPeriod_phi_zero hϖ _, hφ⟩
  refine ⟨(homSsEquiv (crisPeriod hϖ)).symm ⟨(x, x ^ p), hy⟩, ?_⟩
  exact congrArg (fun z ↦ z.1.1)
    ((homSsEquiv (u := u) (crisPeriod hϖ)).apply_symm_apply ⟨(x, x ^ p), hy⟩)

theorem ssEval_injective : Function.Injective (ssEval hϖ (u := u)) := by
  intro f g hfg
  refine hom_ext (LinearMap.ext fun m ↦ ?_)
  have ef := ssEvalOne_eq hϖ f
  have eg := ssEvalOne_eq hϖ g
  unfold ssEvalOne ssEval at ef eg
  unfold ssEval at hfg
  rw [ssHom_apply f m, ssHom_apply g m, ef, eg, hfg]

/-- **The Fontaine–Laffaille functor on the supersingular module**: for `u ∈ 𝔽_p^×`,
`T*(M(u)) = Hom(M(u), crisPeriod)` has exactly `p²` elements. -/
theorem nat_card_hom_ss_cris (hu : u ≠ 0) :
    Nat.card (ssModule u ⟶ crisPeriod hϖ) = p ^ 2 := by
  obtain ⟨c, α, ζ, -, hc, hα, hζ⟩ := exists_ss_data hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  have hζO : ζ ^ (p ^ 2 - 1) = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  have hrange : Set.range (ssEval hϖ (u := u)) = Set.range (ssPoint α ζ) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨h, hφ⟩ := ss_cris_sol hϖ f
      exact exists_ssPoint_eq hϖ hc hcn hα hζ h hφ
    · rintro ⟨o, rfl⟩
      obtain ⟨h, hφ⟩ := ssPoint_sol hϖ hc hcn hα hζO o
      exact exists_ssEval_eq hϖ h hφ
  rw [← Nat.card_range_of_injective (ssEval_injective hϖ), hrange,
    Nat.card_range_of_injective (ssPoint_injective hcn hα hζ), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]
  have := one_lt_sq_sub_one (p := p)
  omega

end count

/-! ## Inertia acts through `ω₂` -/

section inertia

variable {p : ℕ} [hp : Fact p.Prime] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- **The Teichmüller lift of Serre's `ω₂`**: TauCeti's Kummer character of `−p` at level
`p² − 1` on inertia, `σ ↦ σ(π₂)/π₂` for any `π₂` with `π₂^{p²−1} = −p` (`omegaTwo_eq`). -/
noncomputable def omegaTwo (hσ : σ ∈ inertiaSubgroup ℚ_[p]) : PadicAlgCl p :=
  ((inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) (coprime_ringChar_padic not_dvd_sq_sub_one)
    (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
      (PadicAlgCl p)ˣ) : PadicAlgCl p)

theorem exists_pow_eq_neg_p_sq : ∃ β : PadicAlgCl p, β ^ (p ^ 2 - 1) = -(p : PadicAlgCl p) :=
  IsAlgClosed.exists_pow_nat_eq _ (by have := one_lt_sq_sub_one (p := p); omega)

theorem omegaTwo_eq {β : PadicAlgCl p} (hβ : β ^ (p ^ 2 - 1) = -(p : PadicAlgCl p))
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) : omegaTwo σ hσ = σ β / β :=
  coe_inertiaKummerCharacter_apply hσ (by rw [hβ, Units.val_mk0, map_neg, map_natCast])

theorem omegaTwo_pow (hσ : σ ∈ inertiaSubgroup ℚ_[p]) : omegaTwo σ hσ ^ (p ^ 2 - 1) = 1 := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_neg_p_sq (p := p)
  have hpK : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [omegaTwo_eq σ hβ hσ, div_pow, ← map_pow, hβ, map_neg, map_natCast,
    div_self (neg_ne_zero.2 hpK)]

theorem norm_omegaTwo (hσ : σ ∈ inertiaSubgroup ℚ_[p]) : ‖omegaTwo σ hσ‖ = 1 :=
  norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by have := one_lt_sq_sub_one (p := p); omega)
    (by rw [omegaTwo_pow σ hσ, norm_one])

/-- `ω₂(σ)` as an element of `O`. -/
noncomputable def omegaTwoInt (hσ : σ ∈ inertiaSubgroup ℚ_[p]) : 𝒪[PadicAlgCl p] :=
  ⟨omegaTwo σ hσ, Valued.integer.mem_iff.2 (norm_omegaTwo σ hσ).le⟩

theorem coe_omegaTwoInt (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    (omegaTwoInt σ hσ : PadicAlgCl p) = omegaTwo σ hσ := rfl

theorem omegaTwoInt_pow (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    omegaTwoInt σ hσ ^ (p ^ 2 - 1) = 1 :=
  Subtype.ext (by simpa [coe_omegaTwoInt] using omegaTwo_pow σ hσ)

/-- **Inertia moves `α` by `ω₂`**: if `α^{p²−1} = −c p` with `c^{p−1} = 1`, then
`σ α = ω₂(σ) α` for `σ ∈ I_{ℚ_p}`: `α/π₂` is a root of unity of order prime to `p`. -/
theorem gal_alpha (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {c α : 𝒪[PadicAlgCl p]}
    (hc1 : c ^ (p - 1) = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p)) :
    σ α = omegaTwo σ hσ * α := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_neg_p_sq (p := p)
  have hn0 : p ^ 2 - 1 ≠ 0 := by have := one_lt_sq_sub_one (p := p); omega
  have hpK : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hβ
    exact hpK (neg_eq_zero.1 hβ.symm)
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  have hcK : (c : PadicAlgCl p) ^ (p - 1) = 1 := by simpa using congrArg Subtype.val hc1
  set γ : PadicAlgCl p := (α : PadicAlgCl p) / β with hγ
  have hγn : γ ^ (p ^ 2 - 1) = c := by
    rw [hγ, div_pow, hαK, hβ, neg_div_neg_eq, mul_div_assoc, div_self hpK, mul_one]
  have hγ1 : γ ^ ((p ^ 2 - 1) * (p - 1)) = 1 := by rw [pow_mul, hγn, hcK]
  have hσγ : σ γ = γ := inertia_apply_eq_self hσ
    (fun h ↦ (hp.out.dvd_mul.1 h).elim not_dvd_sq_sub_one not_dvd_sub_one) hγ1
  have hαγ : (α : PadicAlgCl p) = γ * β := by rw [hγ, div_mul_cancel₀ _ hβ0]
  rw [hαγ, map_mul, hσγ, omegaTwo_eq σ hβ hσ]
  field_simp

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) {u : ZMod p}

/-- **Inertia acts on `T*(M(u))` through `ω₂`**: `(σ f)(e₀) = ω₂(σ) f(e₀)` in `O/p`. The
solutions are `0` and `[α ζ^k]`; inertia fixes `ζ` and moves `α` by `ω₂(σ)` (`gal_alpha`). -/
theorem ss_cris_inertia (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (hu : u ≠ 0)
    (f : ssModule u ⟶ crisPeriod hϖ) :
    ssEval hϖ (f ≫ crisPeriodGal σ hϖ) =
      Ideal.Quotient.mk (pIdeal p) (omegaTwoInt σ hσ) * ssEval hϖ f := by
  obtain ⟨c, α, ζ, hc1, hc, hα, hζ⟩ := exists_ss_data hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  obtain ⟨h, hφ⟩ := ss_cris_sol hϖ f
  obtain ⟨o, ho⟩ := exists_ssPoint_eq hϖ hc hcn hα hζ h hφ
  show galWild σ (ssEval hϖ f) = _
  rw [← ho]
  cases o with
  | none => simp [ssPoint_none]
  | some k =>
    show galWild σ (Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (k : ℕ))) =
      Ideal.Quotient.mk (pIdeal p) (omegaTwoInt σ hσ) *
        Ideal.Quotient.mk (pIdeal p) (α * ζ ^ (k : ℕ))
    rw [galWild_mk, ← map_mul]
    congr 1
    apply Subtype.ext
    have hσζ : σ (ζ : PadicAlgCl p) = ζ :=
      inertia_apply_eq_self hσ not_dvd_sq_sub_one hζ.pow_eq_one
    rw [coe_galInteger_apply]
    push_cast
    rw [map_mul, map_pow, hσζ, gal_alpha σ hσ hc1 hα, coe_omegaTwoInt]
    ring

/-- On `f(e₁) = f(e₀)^p` inertia acts by `ω₂(σ)^p`: the other embedding of `𝔽_{p²}`. -/
theorem ss_cris_inertia_snd (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (hu : u ≠ 0)
    (f : ssModule u ⟶ crisPeriod hϖ) :
    ssEvalOne hϖ (f ≫ crisPeriodGal σ hϖ) =
      Ideal.Quotient.mk (pIdeal p) (omegaTwoInt σ hσ) ^ p * ssEvalOne hϖ f := by
  rw [ssEvalOne_eq hϖ, ssEvalOne_eq hϖ f, ss_cris_inertia σ hϖ hσ hu f, mul_pow]

/-- **`ω₂^{p+1} = ω`, lifted**: `ω₂(σ)^{p+1}` is the Kummer character of `−p` at level `p − 1`,
since `(π₂^{p+1})^{p−1} = −p`. -/
theorem omegaTwo_pow_succ (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    omegaTwo σ hσ ^ (p + 1) =
      ((inertiaKummerCharacter ℚ_[p] (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
        (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
          (PadicAlgCl p)ˣ) : PadicAlgCl p) := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_neg_p_sq (p := p)
  have e : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have h1 := hp.out.one_le
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
    zify [h1, h2]
    ring
  have h2 := coe_inertiaKummerCharacter_apply (K := ℚ_[p]) (m := p - 1)
    (hm := coprime_ringChar_padic not_dvd_sub_one)
    (a := Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) hσ
    (α := β ^ (p + 1)) (by rw [← pow_mul, e, hβ, Units.val_mk0, map_neg, map_natCast])
  rw [h2, omegaTwo_eq σ hβ hσ, div_pow, map_pow]

/-- **The reduction of `ω₂^{p+1}` is `ω`**, Mathlib's mod-`p` cyclotomic character. -/
theorem redRoot_omegaTwo_pow_succ (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    redRoot (omegaTwo σ hσ ^ (p + 1)) = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p) := by
  intro _ _
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  rw [omegaTwo_pow_succ σ hσ]
  exact redRoot_inertiaKummerCharacter_eq_omega σ hπ hσ

/-- **`ω₂` has exact order `p² − 1` on inertia** (TauCeti's `inertiaKummerCharacter_surjective`
for the uniformizer `−p`). -/
theorem exists_inertia_omegaTwo_primitive :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ hσ : σ ∈ inertiaSubgroup ℚ_[p],
      IsPrimitiveRoot (omegaTwo σ hσ) (p ^ 2 - 1) := by
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
  have : NeZero ((p ^ 2 - 1 : ℕ) : ℚ_[p]) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  obtain ⟨⟨σ, hσ⟩, hσζ⟩ := inertiaKummerCharacter_surjective (isUniformizer_neg_p (p := p))
    (p ^ 2 - 1) (coprime_ringChar_padic not_dvd_sq_sub_one) hζ.toRootsOfUnity
  refine ⟨σ, hσ, ?_⟩
  have e : omegaTwo σ hσ = ζ := by
    show ((inertiaKummerCharacter ℚ_[p] (p ^ 2 - 1) (coprime_ringChar_padic not_dvd_sq_sub_one)
      (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
        (PadicAlgCl p)ˣ) : PadicAlgCl p) = ζ
    rw [hσζ, IsPrimitiveRoot.val_toRootsOfUnity_coe]
  rw [e]
  exact hζ

/-- **An element of inertia of order `p² − 1` on the solution line**: some `σ ∈ I_{ℚ_p}` acts on
`T*(M(u))` as multiplication by a primitive `(p² − 1)`-st root of unity `ε ∈ O/p`. -/
theorem exists_inertia_ss_primitive (hu : u ≠ 0) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] ∧
      ∃ ε : WildPeriod p, IsPrimitiveRoot ε (p ^ 2 - 1) ∧
        ∀ f : ssModule u ⟶ crisPeriod hϖ,
          ssEval hϖ (f ≫ crisPeriodGal σ hϖ) = ε * ssEval hϖ f := by
  obtain ⟨σ, hσ, hprim⟩ := exists_inertia_omegaTwo_primitive (p := p)
  refine ⟨σ, hσ, Ideal.Quotient.mk (pIdeal p) (omegaTwoInt σ hσ), ⟨?_, fun l hl ↦ ?_⟩,
    fun f ↦ ss_cris_inertia σ hϖ hσ hu f⟩
  · rw [← map_pow, omegaTwoInt_pow, map_one]
  · have h1 : Ideal.Quotient.mk (pIdeal p) (omegaTwoInt σ hσ ^ l) =
        Ideal.Quotient.mk (pIdeal p) 1 := by
      rw [map_pow, hl, map_one]
    have hlt : ‖((omegaTwoInt σ hσ ^ l : 𝒪[PadicAlgCl p]) : PadicAlgCl p) -
        ((1 : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < 1 :=
      (mk_eq_mk_iff.1 h1).trans_lt norm_natCast_p_lt_one
    have hpow : (omegaTwoInt σ hσ ^ l) ^ (p ^ 2 - 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omegaTwoInt_pow, one_pow]
    have heq := eq_of_pow_eq_one_of_norm_sub_lt_one not_dvd_sq_sub_one hpow (one_pow _) hlt
    have h2 : omegaTwo σ hσ ^ l = 1 := by
      simpa [coe_omegaTwoInt] using congrArg Subtype.val heq
    exact hprim.dvd_of_pow_eq_one l h2

end inertia

end TauTrack.FontaineLaffaille
