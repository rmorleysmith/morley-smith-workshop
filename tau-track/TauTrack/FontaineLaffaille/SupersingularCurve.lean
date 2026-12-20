module

public import TauTrack.FontaineLaffaille.SupersingularFormal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

/-!
# The supersingular comparison: `E[p] ≅ T*(M(ū))` as `G_{ℚ_p}`-modules

For `E/ℤ` with good supersingular reduction at `p ≠ 2`, the `p`-torsion `E[p](K̄)`
(`K̄ = PadicAlgCl p`) is the Fontaine–Laffaille realisation of the supersingular module `M(ū)` of
`OmegaTwo`, with `ū = ā⁻¹` for `a` the coefficient of `T^{p²}` in `[p]`.

* `norm_tParam_of_torsion_algCl`, `norm_tParam_add_sub_le_algCl`: `SupersingularFormal`'s
  estimates moved from `ℂ_p` to `K̄` along the isometry `K̄ → ℂ_p`.
* **`exists_xi_near`**: Hensel's lemma at the supersingular radius. If `c ≡ a⁻¹` (`c^{p−1} = 1`)
  and `α^{p²−1} = −cp`, the parameter of a nonzero `P ∈ E[p]` lies within `‖α‖` of a root `α ξ_P`
  of `X^{p²} + cpX` (`ξ_P^{p²−1} = 1`), unique by `ssClass_eq`. `ssClass α t = [α ξ]` in `O/p`.
* `exists_gal_alpha`, `ssClass_gal`: `σ(α) = α η` with `η^{p²−1} = 1` for every `σ ∈ G_{ℚ_p}`,
  so `σ` moves the nearest root to the nearest root: `[α ξ_{σP}] = σ[α ξ_P]`.
* **`exists_ss_comparison`**: an additive bijection `Φ : T*(M(ū)) ≃ E[p](K̄)` with
  `Φ(f ≫ σ) = σ Φ(f)` for all `σ ∈ G_{ℚ_p}`. `P ↦ [α ξ_P]` is additive since `t(P + Q) ≡
  t(P) + t(Q)` up to `‖α‖² < ‖α‖` and the solutions `{0} ∪ {[α ξ]}` form the group `T*(M(ū))`;
  injective since `‖α ξ‖ = ‖α‖ > ‖p‖`; bijective since both sides have `p²` elements (TauCeti's
  `torsion_addEquiv_prod`, `nat_card_hom_ss_cris`).
* **`exists_inertia_torsion_order`**: some `σ ∈ I_{ℚ_p}` acts on `E[p]` with `σ^k = 1` exactly when
  `p² − 1 ∣ k`: inertia acts through Serre's `ω₂`, of exact order `p² − 1`
  (`exists_inertia_ss_primitive`, `eq_one_of_mul_mk_eq`).
* **`isSupersingular_curveX3SubX_zmod`**, **`exists_ss_comparison_curveX3SubX`**,
  **`exists_inertia_torsion_order_curveX3SubX`**: `E_i : y² = x³ − x` at every `p ≡ 3 mod 4`;
  `a_p = −Σ χ(4x³ − 4x) = 0` because `x ↦ −x` changes each term by `χ(−1) = −1`
  (`frobeniusTrace_curveX3SubX_zmod`), and `p ∤ Δ = 64`.

Classical: Serre (1972), Prop. 12 (supersingular reduction: `I_p` acts on `E[p]` through `ω₂`,
of exact order `p² − 1`); Fontaine–Laffaille (1982); Deuring (1941) for `y² = x³ − x`
supersingular at `p ≡ 3 mod 4`.
-/

@[expose] public section

open WeierstrassCurve PowerSeries CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## From `ℂ_p` to `K̄` -/

section transfer

open scoped Classical

variable (W : WeierstrassCurve ℤ)

theorem norm_algClToCp (z : PadicAlgCl p) : ‖algClToCp z‖ = ‖z‖ := by
  rw [algClToCp_apply]
  exact PadicComplex.norm_extends p z

theorem tParam_map_algClToCp (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    tParam (Affine.Point.map (algClToCp (p := p)) P) = algClToCp (tParam P) := by
  rw [tParam, tParam, Affine.Point.xCoord_map, Affine.Point.yCoord_map, map_div₀, map_neg]

theorem norm_intCast_algCl_eq_one {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) : ‖(k : PadicAlgCl p)‖ = 1 := by
  rw [← norm_algClToCp, map_intCast]
  exact norm_intCast_cp_eq_one hk

/-- **The `p`-torsion of `E(K̄)` on the circle `‖t‖^{p²−1} = ‖p‖`**, from `ℂ_p` through the
isometric embedding `K̄ → ℂ_p`. -/
theorem norm_tParam_of_torsion_algCl (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : p • P = 0) (hP0 : P ≠ 0) :
    tParam P ≠ 0 ∧ ‖tParam P‖ ^ (p ^ 2 - 1) = ‖(p : PadicAlgCl p)‖ ∧
      ‖((coeff (p ^ 2) (pSeries W p) : ℤ) : PadicAlgCl p) * tParam P ^ (p ^ 2 - 1) + p‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖tParam P‖ := by
  have hP'0 : Affine.Point.map (algClToCp (p := p)) P ≠ 0 := fun h ↦
    hP0 (Affine.Point.map_injective algClToCp (h.trans (map_zero _).symm))
  have hP'p : p • Affine.Point.map (algClToCp (p := p)) P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  obtain ⟨h1, h2, h3⟩ := norm_tParam_of_torsion' W hp2 hΔ hss hP'p hP'0
  rw [tParam_map_algClToCp] at h1 h2 h3
  have hn (z : PadicAlgCl p) : ‖z‖ = ‖algClToCp z‖ := (norm_algClToCp z).symm
  refine ⟨fun h ↦ h1 (by rw [h, map_zero]), ?_, ?_⟩
  · rw [hn (tParam P), hn (p : PadicAlgCl p), map_natCast]
    exact h2
  · rw [hn (_ + _), hn (p : PadicAlgCl p), hn (tParam P), map_natCast]
    simpa only [map_add, map_mul, map_pow, map_intCast, map_natCast] using h3

/-- **The formal group law on `E[p](K̄)`**: `t(P + Q) ≡ t(P) + t(Q)` up to `‖ϖ‖²` whenever
`‖p‖ ≤ ‖ϖ‖^{p²−1}`. -/
theorem norm_tParam_add_sub_le_algCl (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {ϖ : 𝒪[PadicAlgCl p]} (h0 : ϖ ≠ 0)
    (h1 : ‖(ϖ : PadicAlgCl p)‖ < 1)
    (hϖ : ‖(p : PadicAlgCl p)‖ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ (p ^ 2 - 1))
    {P Q : (W⁄(PadicAlgCl p)).toAffine.Point} (hP : p • P = 0) (hQ : p • Q = 0) :
    ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ 2 := by
  have hm : ‖algClToCp (ϖ : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_algClToCp]
    exact h1.le
  let ϖ' : 𝓞_ℂ_[p] := ⟨algClToCp (ϖ : PadicAlgCl p), PadicComplexInt.mem_iff_norm_le_one.2 hm⟩
  have e : ‖(ϖ' : ℂ_[p])‖ = ‖(ϖ : PadicAlgCl p)‖ := norm_algClToCp _
  have h0' : ϖ' ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞_ℂ_[p] ↦ ‖(z : ℂ_[p])‖) h
    simp only [e, ZeroMemClass.coe_zero, norm_zero, norm_eq_zero] at h'
    exact h0 (Subtype.ext h')
  have key := norm_tParam_add_sub_le_of_torsion W hp2 hΔ hss h0' (by rw [e]; exact h1)
    (by rw [e, ← map_natCast (algClToCp (p := p)) p, norm_algClToCp]; exact hϖ)
    (P := Affine.Point.map algClToCp P) (Q := Affine.Point.map algClToCp Q)
    (by rw [← map_nsmul, hP, map_zero]) (by rw [← map_nsmul, hQ, map_zero])
  rw [← map_add, tParam_map_algClToCp, tParam_map_algClToCp, tParam_map_algClToCp, ← map_sub,
    ← map_sub, norm_algClToCp, e] at key
  exact key

end transfer

/-! ## The nearest root of `X^{p²} + c p X` -/

section classes

theorem norm_sub_lt_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {r : ℝ}
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

theorem norm_add_lt_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {r : ℝ}
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

theorem norm_root_of_unity {ξ : 𝒪[PadicAlgCl p]} (hξ : ξ ^ (p ^ 2 - 1) = 1) :
    ‖(ξ : PadicAlgCl p)‖ = 1 := by
  have hn0 : p ^ 2 - 1 ≠ 0 := by have := one_lt_sq_sub_one (p := p); omega
  exact norm_eq_one_of_pow_eq hn0 (by rw [← SubmonoidClass.coe_pow, hξ]; simp)

theorem norm_p_lt_norm_alpha {c α : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) :
    ‖(p : PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖ ∧ ‖(α : PadicAlgCl p)‖ < 1 ∧
      ‖(α : PadicAlgCl p)‖ ^ (p ^ 2 - 1) = ‖(p : PadicAlgCl p)‖ := by
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have hαn : ‖(α : PadicAlgCl p)‖ ^ (p ^ 2 - 1) = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, ← SubmonoidClass.coe_pow, hα]
    simp [hcn]
  have hP0 := norm_natCast_p_pos (p := p)
  have hP1 := norm_natCast_p_lt_one (p := p)
  have hα1 : ‖(α : PadicAlgCl p)‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := p ^ 2 - 1) h
    linarith
  have hα0 : 0 < ‖(α : PadicAlgCl p)‖ := by
    by_contra h
    push Not at h
    have h' : ‖(α : PadicAlgCl p)‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h', zero_pow (by omega)] at hαn
    linarith
  refine ⟨?_, hα1, hαn⟩
  rw [← hαn]
  exact pow_lt_self_of_lt_one₀ hα0 hα1 (by omega)

/-- **Hensel's lemma at the supersingular radius**: if `‖t‖^{p²−1} = ‖p‖` and
`a t^{p²−1} ≡ −p` up to `‖p‖ ‖t‖` (`a ∈ ℤ` prime to `p`), and `c ≡ a⁻¹` lifts `u = ā⁻¹` with
`α^{p²−1} = −c p`, then `t` lies within `‖α‖` of a root `α ξ` (`ξ^{p²−1} = 1`) of
`X^{p²} + c p X`: `y = t/α` has `‖y^{p²−1} − 1‖ < 1`. -/
theorem exists_xi_near {c α : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hca : ‖(c : PadicAlgCl p) * a - 1‖ < 1) {t : PadicAlgCl p}
    (ht : ‖t‖ ^ (p ^ 2 - 1) = ‖(p : PadicAlgCl p)‖)
    (hat : ‖(a : PadicAlgCl p) * t ^ (p ^ 2 - 1) + p‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖) :
    ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      ‖t - (α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖ := by
  obtain ⟨-, hα1, hαn⟩ := norm_p_lt_norm_alpha hcn hα
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have hnd : ¬ p ∣ p ^ 2 - 1 := not_dvd_sq_sub_one
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  have hP0 := norm_natCast_p_pos (p := p)
  have hP1 := norm_natCast_p_lt_one (p := p)
  have haN : ‖(a : PadicAlgCl p)‖ = 1 := norm_intCast_algCl_eq_one ha
  have htα : ‖t‖ = ‖(α : PadicAlgCl p)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 (ht.trans hαn.symm)
  have hαpos : 0 < ‖(α : PadicAlgCl p)‖ := by
    by_contra h
    push Not at h
    have h' : ‖(α : PadicAlgCl p)‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h', zero_pow (by omega)] at hαn
    linarith
  have hα0 : (α : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 hαpos
  have ht1 : ‖t‖ < 1 := htα ▸ hα1
  have hy : ‖t / α‖ ≤ 1 := by rw [norm_div, htα, div_self hαpos.ne']
  let y : 𝒪[PadicAlgCl p] := ⟨t / α, Valued.integer.mem_iff.2 hy⟩
  have hkey : ‖t ^ (p ^ 2 - 1) + c * p‖ < ‖(p : PadicAlgCl p)‖ := by
    have e : (a : PadicAlgCl p) * (t ^ (p ^ 2 - 1) + c * p) =
        ((a : PadicAlgCl p) * t ^ (p ^ 2 - 1) + p) + p * (c * a - 1) := by ring
    have h1 : ‖(a : PadicAlgCl p) * (t ^ (p ^ 2 - 1) + c * p)‖ =
        ‖t ^ (p ^ 2 - 1) + c * p‖ := by rw [norm_mul, haN, one_mul]
    rw [← h1, e]
    refine norm_add_lt_of_lt ?_ ?_
    · calc _ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖ := hat
        _ < ‖(p : PadicAlgCl p)‖ * 1 := by gcongr
        _ = _ := mul_one _
    · rw [norm_mul]
      calc _ < ‖(p : PadicAlgCl p)‖ * 1 := by gcongr
        _ = _ := mul_one _
  have hy1 : ‖(y : PadicAlgCl p) ^ (p ^ 2 - 1) - 1‖ < 1 := by
    have hcp : -((c : PadicAlgCl p) * p) ≠ 0 := by rw [← hαK]; exact pow_ne_zero _ hα0
    have hc0 : (c : PadicAlgCl p) ≠ 0 := fun h ↦ hcp (by rw [h, zero_mul, neg_zero])
    have hp0 : (p : PadicAlgCl p) ≠ 0 := fun h ↦ hcp (by rw [h, mul_zero, neg_zero])
    have e : (y : PadicAlgCl p) ^ (p ^ 2 - 1) - 1 =
        (t ^ (p ^ 2 - 1) + c * p) / (-((c : PadicAlgCl p) * p)) := by
      show (t / α) ^ (p ^ 2 - 1) - 1 = _
      rw [div_pow, hαK]
      field_simp
      ring
    rw [e, norm_div, norm_neg, norm_mul, hcn, one_mul, div_lt_one hP0]
    exact hkey
  obtain ⟨ξ, hξ, hdist⟩ := exists_pow_eq_near_of_not_dvd hnd (c := 1) (y := y) (by simp)
    (by simpa using hy1)
  refine ⟨ξ, hξ, ?_⟩
  have e : t - (α : PadicAlgCl p) * ξ = α * ((y : PadicAlgCl p) - ξ) := by
    show t - (α : PadicAlgCl p) * ξ = α * (t / α - ξ)
    field_simp
  rw [e, norm_mul, hdist, OneMemClass.coe_one]
  exact mul_lt_of_lt_one_right hαpos hy1

open scoped Classical in
/-- **The class of the nearest root**: `[α ξ] ∈ O/p` for the root `α ξ` of `X^{p²} + c p X`
within `‖α‖` of `t`, and `0` if there is none. -/
noncomputable def ssClass (α : 𝒪[PadicAlgCl p]) (t : PadicAlgCl p) : WildPeriod p :=
  if h : ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      ‖t - (α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖ then
    Ideal.Quotient.mk (pIdeal p) (α * h.choose) else 0

theorem ssClass_eq {α ξ : 𝒪[PadicAlgCl p]} {t : PadicAlgCl p} (hξ : ξ ^ (p ^ 2 - 1) = 1)
    (h : ‖t - (α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖) :
    ssClass α t = Ideal.Quotient.mk (pIdeal p) (α * ξ) := by
  unfold ssClass
  split_ifs with hex
  swap
  · exact absurd ⟨ξ, hξ, h⟩ hex
  obtain ⟨hξ', h'⟩ := hex.choose_spec
  have hαpos : 0 < ‖(α : PadicAlgCl p)‖ := (norm_nonneg _).trans_lt h
  have hc : hex.choose = ξ := by
    refine eq_of_pow_eq_one_of_norm_sub_lt_one not_dvd_sq_sub_one hξ' hξ ?_
    have e : (α : PadicAlgCl p) * ((hex.choose : PadicAlgCl p) - ξ) =
        (t - α * ξ) - (t - α * hex.choose) := by ring
    have hb : ‖(α : PadicAlgCl p) * ((hex.choose : PadicAlgCl p) - ξ)‖ <
        ‖(α : PadicAlgCl p)‖ := by
      rw [e]
      exact norm_sub_lt_of_lt h h'
    rw [norm_mul] at hb
    exact (mul_lt_iff_lt_one_right hαpos).1 hb
  rw [hc]

theorem ssClass_of_norm_lt {α : 𝒪[PadicAlgCl p]} {t : PadicAlgCl p}
    (h : ‖t‖ < ‖(α : PadicAlgCl p)‖) : ssClass α t = 0 := by
  unfold ssClass
  split_ifs with hex
  swap
  · rfl
  exfalso
  obtain ⟨ξ, hξ, h'⟩ := hex
  have e : (α : PadicAlgCl p) * ξ = t - (t - α * ξ) := by ring
  have hb : ‖(α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖ := by
    rw [e]
    exact norm_sub_lt_of_lt h h'
  rw [norm_mul, norm_root_of_unity hξ, mul_one] at hb
  exact lt_irrefl _ hb

end classes

/-! ## Galois on the roots -/

section galois

open scoped Classical

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- A Teichmüller lift `c` (`c^{p−1} = 1`) of `u ∈ 𝔽_p` is fixed by every `σ ∈ G_{ℚ_p}`: `σ(c)` is
again a `(p − 1)`-st root of unity, congruent to `c` since `σ` fixes `𝔽_p ⊂ O/p`. -/
theorem galInteger_eq_self_of_pow {c : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1) {u : ZMod p}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u) :
    galInteger σ c = c := by
  have hn : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by have := hp.out.two_le; omega)
    (by have := hp.out.pos; omega)
  refine eq_of_pow_eq_one_of_norm_sub_lt_one hn (by rw [← map_pow, hc1, map_one]) hc1 ?_
  have h : Ideal.Quotient.mk (pIdeal p) (galInteger σ c) = Ideal.Quotient.mk (pIdeal p) c := by
    rw [← galWild_mk, hc]
    exact RingHom.congr_fun (Subsingleton.elim
      ((galWild σ).comp (algebraMap (ZMod p) (WildPeriod p))) (algebraMap _ _)) u
  exact (mk_eq_mk_iff.1 h).trans_lt norm_natCast_p_lt_one

/-- **`σ(α) = α η` with `η^{p²−1} = 1`** for every `σ ∈ G_{ℚ_p}`:
`σ(α)^{p²−1} = −σ(c) p = α^{p²−1}`.
On inertia `η = ω₂(σ)` (`gal_alpha`). -/
theorem exists_gal_alpha {c α : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1) {u : ZMod p}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p)) :
    ∃ η : 𝒪[PadicAlgCl p], η ^ (p ^ 2 - 1) = 1 ∧ σ (α : PadicAlgCl p) = α * η := by
  have hσc : σ (c : PadicAlgCl p) = c := by
    rw [← coe_galInteger_apply, galInteger_eq_self_of_pow σ hc1 hc]
  obtain ⟨hpα, -, -⟩ := norm_p_lt_norm_alpha hcn hα
  have hα0 : (α : PadicAlgCl p) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpα
    exact absurd hpα (not_lt.2 (norm_nonneg _))
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  have hn : ‖σ (α : PadicAlgCl p) / α‖ ≤ 1 := by
    rw [norm_div, AlgEquiv.norm_apply, div_self (norm_ne_zero_iff.2 hα0)]
  refine ⟨⟨σ α / α, Valued.integer.mem_iff.2 hn⟩, Subtype.ext ?_, ?_⟩
  · rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    show (σ (α : PadicAlgCl p) / α) ^ (p ^ 2 - 1) = 1
    rw [div_pow, ← map_pow, hαK, map_neg, map_mul, map_natCast, hσc, div_self]
    rw [← hαK]
    exact pow_ne_zero _ hα0
  · show σ (α : PadicAlgCl p) = α * (σ α / α)
    field_simp

theorem tParam_map_gal (W : WeierstrassCurve ℤ) (P : (W⁄(PadicAlgCl p)).toAffine.Point) :
    tParam (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) = σ (tParam P) := by
  rw [tParam, tParam, Affine.Point.xCoord_map, Affine.Point.yCoord_map, map_div₀, map_neg]
  rfl

/-- **`σ` moves the nearest root**: `[α ξ] ↦ [σ(α ξ)] = [α · η σ(ξ)]`. -/
theorem ssClass_gal {c α : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1) {u : ZMod p}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) (hα : α ^ (p ^ 2 - 1) = -(c * p)) {t : PadicAlgCl p}
    (ht : t = 0 ∨ ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      ‖t - (α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖) :
    ssClass α (σ t) = galWild σ (ssClass α t) := by
  obtain ⟨hpα, -, -⟩ := norm_p_lt_norm_alpha hcn hα
  have hαpos : 0 < ‖(α : PadicAlgCl p)‖ := (norm_nonneg _).trans_lt hpα
  rcases ht with rfl | ⟨ξ, hξ, h⟩
  · rw [map_zero, ssClass_of_norm_lt (by rwa [norm_zero]), map_zero]
  · obtain ⟨η, hη, hσα⟩ := exists_gal_alpha σ hc1 hc hcn hα
    have hη' : (η * galInteger σ ξ) ^ (p ^ 2 - 1) = 1 := by
      rw [mul_pow, hη, ← map_pow, hξ, map_one, one_mul]
    have hd : ‖σ t - (α : PadicAlgCl p) * ((η * galInteger σ ξ : 𝒪[PadicAlgCl p]) :
        PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖ := by
      have e : σ t - (α : PadicAlgCl p) * ((η * galInteger σ ξ : 𝒪[PadicAlgCl p]) :
          PadicAlgCl p) = σ (t - α * ξ) := by
        rw [map_sub, map_mul, hσα, Subring.coe_mul, coe_galInteger_apply]
        ring
      rw [e, AlgEquiv.norm_apply]
      exact h
    rw [ssClass_eq hξ h, galWild_mk, ssClass_eq hη' hd]
    congr 1
    apply Subtype.ext
    rw [coe_galInteger_apply, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, map_mul, hσα,
      coe_galInteger_apply]
    ring

end galois

/-! ## The comparison `T*(M(ū)) ≃ E[p]` -/

section comparison

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- `ū = ā⁻¹ ∈ 𝔽_p^×`, where `a` is the coefficient of `T^{p²}` in `[p]`. -/
noncomputable def ssUnit (W : WeierstrassCurve ℤ) (p : ℕ) : ZMod p :=
  ((coeff (p ^ 2) (pSeries W p) : ℤ) : ZMod p)⁻¹

theorem coeff_zmod_ne_zero (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ((coeff (p ^ 2) (pSeries W p) : ℤ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_coeff_pSeries W hΔ hss

theorem ssUnit_ne_zero (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ssUnit W p ≠ 0 :=
  inv_ne_zero (coeff_zmod_ne_zero W hΔ hss)

theorem norm_mul_coeff_sub_one_lt (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {c : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) (ssUnit W p)) :
    ‖(c : PadicAlgCl p) * ((coeff (p ^ 2) (pSeries W p) : ℤ) : PadicAlgCl p) - 1‖ < 1 := by
  have h : Ideal.Quotient.mk (pIdeal p)
      (c * ((coeff (p ^ 2) (pSeries W p) : ℤ) : 𝒪[PadicAlgCl p])) =
      Ideal.Quotient.mk (pIdeal p) 1 := by
    rw [map_mul, hc, map_intCast, ← map_intCast (algebraMap (ZMod p) (WildPeriod p)), ← map_mul,
      ssUnit, inv_mul_cancel₀ (coeff_zmod_ne_zero W hΔ hss), map_one, map_one]
  rw [mk_eq_mk_iff] at h
  push_cast at h
  exact h.trans_lt norm_natCast_p_lt_one

/-- **Every `p`-torsion point is `O` or near a root `α ξ`.** -/
theorem torsion_param (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {c α : 𝒪[PadicAlgCl p]}
    (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) (ssUnit W p))
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : p • P = 0) :
    (P = 0 ∧ tParam P = 0) ∨ (P ≠ 0 ∧ ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧
      ‖tParam P - (α : PadicAlgCl p) * ξ‖ < ‖(α : PadicAlgCl p)‖) := by
  by_cases hP0 : P = 0
  · exact Or.inl ⟨hP0, by rw [hP0, tParam_zero]⟩
  · obtain ⟨-, h2, h3⟩ := norm_tParam_of_torsion_algCl W hp2 hΔ hss hP hP0
    exact Or.inr ⟨hP0, exists_xi_near hcn hα (not_dvd_coeff_pSeries W hΔ hss)
      (norm_mul_coeff_sub_one_lt W hΔ hss hc) h2 h3⟩

theorem isElliptic_algCl (hΔ : W.Δ ≠ 0) : (W⁄(PadicAlgCl p)).IsElliptic :=
  ⟨by
    rw [isUnit_iff_ne_zero]
    simp only [baseChange, map_Δ, eq_intCast]
    exact_mod_cast hΔ⟩

theorem nat_card_torsion_algCl (hΔ : W.Δ ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ)) = p ^ 2 := by
  have := isElliptic_algCl (p := p) W hΔ
  have hN : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 norm_natCast_p_pos
  obtain ⟨e⟩ := torsion_addEquiv_prod (W⁄(PadicAlgCl p)) p hN
  have e' : Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ) ≃
      ZMod p × ZMod p := (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans e.toEquiv
  rw [Nat.card_congr e', Nat.card_prod, Nat.card_zmod, sq]

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

theorem ssEval_add {u : ZMod p} (f g : ssModule u ⟶ crisPeriod hϖ) :
    ssEval hϖ (f + g) = ssEval hϖ f + ssEval hϖ g := by
  show (f + g).hom _ = f.hom _ + g.hom _
  rw [hom_add]
  rfl

theorem ssEval_zero {u : ZMod p} : ssEval hϖ (0 : ssModule u ⟶ crisPeriod hϖ) = 0 := by
  show (0 : ssModule u ⟶ crisPeriod hϖ).hom _ = 0
  rw [hom_zero]
  rfl

/-- **The supersingular comparison** (`E[p] ≅ T*(M(ū))` as `G_{ℚ_p}`-modules): for `E/ℤ` with
good supersingular reduction at `p ≠ 2` and `ū = ā⁻¹` (`a` the coefficient of `T^{p²}` in
`[p]`), there is an additive bijection `Φ : T*(M(ū)) ≃ E[p](K̄)` with `Φ(f ≫ σ) = σ Φ(f)` for
every `σ ∈ G_{ℚ_p}`. A nonzero `P ∈ E[p]` goes to the morphism with `f(e₀) = [α ξ_P]`, where
`α ξ_P` is the root of `X^{p²} + c p X` nearest to `t(P) = −x/y`. -/
theorem exists_ss_comparison (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ∃ Φ : (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) ≃
        Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
      (∀ f g, Φ (f + g) = Φ f + Φ g) ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) f,
        (Φ (f ≫ crisPeriodGal σ hϖ) : (W⁄(PadicAlgCl p)).toAffine.Point) =
          Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) (Φ f) := by
  have hu := ssUnit_ne_zero W hΔ hss
  obtain ⟨c, α, -, hc1, hc, hα, -⟩ := exists_ss_data hu
  have hcn := norm_eq_one_of_mk_eq_algebraMap hu hc
  obtain ⟨hpα, hα1, hαn⟩ := norm_p_lt_norm_alpha hcn hα
  have hαpos : 0 < ‖(α : PadicAlgCl p)‖ := (norm_nonneg _).trans_lt hpα
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [ZeroMemClass.coe_zero, norm_zero] at hαpos
    exact lt_irrefl _ hαpos
  set E := Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ) with hE
  have htor (P : E) : p • (P : (W⁄(PadicAlgCl p)).toAffine.Point) = 0 := by
    rw [← natCast_zsmul]
    exact P.2
  have hlift (P : E) : ∃ β : 𝒪[PadicAlgCl p],
      Ideal.Quotient.mk (pIdeal p) β = ssClass α (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) ∧
      ‖tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) - β‖ < ‖(α : PadicAlgCl p)‖ ∧
      (β = 0 ∨ ∃ ξ : 𝒪[PadicAlgCl p], ξ ^ (p ^ 2 - 1) = 1 ∧ β = α * ξ) := by
    rcases torsion_param W hp2 hΔ hss hcn hc hα (htor P) with ⟨-, h0⟩ | ⟨-, ξ, hξ, h⟩
    · refine ⟨0, ?_, ?_, Or.inl rfl⟩
      · rw [h0, ssClass_of_norm_lt (by rwa [norm_zero]), map_zero]
      · rwa [h0, ZeroMemClass.coe_zero, sub_zero, norm_zero]
    · exact ⟨α * ξ, (ssClass_eq hξ h).symm, by rw [Subring.coe_mul]; exact h,
        Or.inr ⟨ξ, hξ, rfl⟩⟩
  have hsol (P : E) : ∃ f : ssModule (ssUnit W p) ⟶ crisPeriod hϖ,
      ssEval hϖ f = ssClass α (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) := by
    obtain ⟨β, hβ, -, h0 | ⟨ξ, hξ, rfl⟩⟩ := hlift P
    · refine ⟨0, ?_⟩
      rw [← hβ, h0, map_zero, ssEval_zero]
    · have hr := root_alpha_mul_pow hα hξ 1
      rw [pow_one] at hr
      obtain ⟨h, hφ⟩ := ss_sol_of_root hϖ hc hcn hr
      obtain ⟨f, hf⟩ := exists_ssEval_eq hϖ h hφ
      exact ⟨f, hf.trans hβ⟩
  choose Ψ hΨ using hsol
  have hadd (P Q : E) : ssClass α (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point)) =
      ssClass α (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) +
        ssClass α (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) := by
    obtain ⟨β₁, hβ₁, hd₁, -⟩ := hlift P
    obtain ⟨β₂, hβ₂, hd₂, -⟩ := hlift Q
    have hs : ssClass α (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) +
        ssClass α (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) =
          ssEval hϖ (Ψ P + Ψ Q) := by
      rw [← hΨ P, ← hΨ Q, ssEval_add]
    have hsβ : ssEval hϖ (Ψ P + Ψ Q) = Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) := by
      rw [← hs, map_add, hβ₁, hβ₂]
    obtain ⟨h, hφ⟩ := ss_cris_sol hϖ (Ψ P + Ψ Q)
    have herr := norm_tParam_add_sub_le_algCl W hp2 hΔ hss hα0 hα1 hαn.ge (htor P) (htor Q)
    have hα2 : ‖(α : PadicAlgCl p)‖ ^ 2 < ‖(α : PadicAlgCl p)‖ :=
      pow_lt_self_of_lt_one₀ hαpos hα1 (by norm_num)
    have h3 : ‖tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
        ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖ := by
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
          ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
          (tParam ((P : (W⁄(PadicAlgCl p)).toAffine.Point) +
              (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) -
            tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) -
            tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) +
          (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) - β₁) +
          (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point) - β₂) := by
        push_cast
        ring
      rw [e]
      exact norm_add_lt_of_lt (norm_add_lt_of_lt (herr.trans_lt hα2) hd₁) hd₂
    rw [hs]
    rcases exists_root_of_ss_sol hϖ hc hcn hα h hφ with h0 | ⟨ξ, hξ, hx⟩
    · rw [h0]
      have hb : ‖((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖ := by
        have h' : Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) = 0 := by rw [← hsβ, h0]
        exact (mk_eq_zero_iff.1 h').trans_lt hpα
      apply ssClass_of_norm_lt
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) =
          (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
            ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) +
          ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) := by ring
      rw [e]
      exact norm_add_lt_of_lt h3 hb
    · rw [hx]
      apply ssClass_eq hξ
      have hb : ‖((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - α * ξ‖ <
          ‖(α : PadicAlgCl p)‖ := by
        have h' : Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) =
            Ideal.Quotient.mk (pIdeal p) (α * ξ) := by rw [← hsβ, hx]
        have h'' := mk_eq_mk_iff.1 h'
        rw [Subring.coe_mul] at h''
        exact h''.trans_lt hpα
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) - α * ξ =
          (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
            ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) +
          (((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - α * ξ) := by ring
      rw [e]
      exact norm_add_lt_of_lt h3 hb
  have hker (P : E) (h : ssClass α (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) = 0) :
      P = 0 := by
    rcases torsion_param W hp2 hΔ hss hcn hc hα (htor P) with ⟨h0, -⟩ | ⟨-, ξ, hξ, hd⟩
    · exact Subtype.ext h0
    · exfalso
      rw [ssClass_eq hξ hd, mk_eq_zero_iff, Subring.coe_mul, norm_mul, norm_root_of_unity hξ,
        mul_one] at h
      exact absurd hpα (not_lt.2 h)
  have hΨadd (P Q : E) : Ψ (P + Q) = Ψ P + Ψ Q :=
    ssEval_injective hϖ (by rw [hΨ, hadd, ← hΨ P, ← hΨ Q, ssEval_add])
  let Ψh : E →+ (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) := AddMonoidHom.mk' Ψ hΨadd
  have hinj : Function.Injective Ψh := by
    refine (injective_iff_map_eq_zero Ψh).2 fun P hP ↦ hker P ?_
    rw [← hΨ P]
    change Ψ P = 0 at hP
    rw [hP, ssEval_zero]
  have hΔ0 : W.Δ ≠ 0 := fun h ↦ hΔ (h ▸ dvd_zero _)
  have hcardH := nat_card_hom_ss_cris hϖ hu
  have : Finite (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) :=
    Nat.finite_of_card_ne_zero (by rw [hcardH]; exact pow_ne_zero _ hp.out.ne_zero)
  have hbij : Function.Bijective Ψh :=
    hinj.bijective_of_nat_card_le (by rw [hcardH, nat_card_torsion_algCl W hΔ0])
  let e := AddEquiv.ofBijective Ψh hbij
  refine ⟨e.symm.toEquiv, fun f g ↦ map_add e.symm f g, fun σ f ↦ ?_⟩
  obtain ⟨P, rfl⟩ := e.surjective f
  have hσP : Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (P : (W⁄(PadicAlgCl p)).toAffine.Point) ∈ E := by
    refine (Submodule.mem_torsionBy_iff _ _).2 ?_
    rw [← map_zsmul]
    exact (congrArg _ ((Submodule.mem_torsionBy_iff _ _).1 P.2)).trans (map_zero _)
  have hΨσ : Ψ ⟨_, hσP⟩ = Ψ P ≫ crisPeriodGal σ hϖ := by
    apply ssEval_injective hϖ
    rw [hΨ]
    show ssClass α (tParam (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (P : (W⁄(PadicAlgCl p)).toAffine.Point))) = galWild σ (ssEval hϖ (Ψ P))
    rw [hΨ, tParam_map_gal]
    refine ssClass_gal σ hc1 hc hcn hα ?_
    rcases torsion_param W hp2 hΔ hss hcn hc hα (htor P) with ⟨-, h0⟩ | ⟨-, h⟩
    · exact Or.inl h0
    · exact Or.inr h
  have he : e ⟨_, hσP⟩ = e P ≫ crisPeriodGal σ hϖ := hΨσ
  show ((e.symm (e P ≫ crisPeriodGal σ hϖ) : E) : (W⁄(PadicAlgCl p)).toAffine.Point) =
    Affine.Point.map _ ((e.symm (e P) : E) : (W⁄(PadicAlgCl p)).toAffine.Point)
  rw [← he, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end comparison

/-! ## Inertia on `E[p]`: a character of exact order `p² − 1` -/

section inertia

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- In `O/p`, a `(p² − 1)`-st root of unity `δ` with `δ x = x` for `x = [α]`, `‖p‖ < ‖α‖`, is `1`:
a lift `d` has `‖d − 1‖ ≤ ‖p‖/‖α‖ < 1`, Hensel moves `d` within `‖p‖` to a root of unity `ω`,
and `ω ≡ 1 mod 𝔪` forces `ω = 1`. -/
theorem eq_one_of_mul_mk_eq {δ : WildPeriod p} (hδ : δ ^ (p ^ 2 - 1) = 1) {α : 𝒪[PadicAlgCl p]}
    (hpα : ‖(p : PadicAlgCl p)‖ < ‖(α : PadicAlgCl p)‖)
    (h : δ * Ideal.Quotient.mk (pIdeal p) α = Ideal.Quotient.mk (pIdeal p) α) : δ = 1 := by
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective δ
  have hαpos : 0 < ‖(α : PadicAlgCl p)‖ := (norm_nonneg _).trans_lt hpα
  have hd1 : ‖(d : PadicAlgCl p) - 1‖ < 1 := by
    rw [← map_mul, mk_eq_mk_iff, Subring.coe_mul] at h
    have e : (d : PadicAlgCl p) * α - α = ((d : PadicAlgCl p) - 1) * α := by ring
    rw [e, norm_mul] at h
    by_contra hge
    push Not at hge
    have : ‖(α : PadicAlgCl p)‖ ≤ ‖(d : PadicAlgCl p) - 1‖ * ‖(α : PadicAlgCl p)‖ :=
      le_mul_of_one_le_left hαpos.le hge
    linarith
  have hdn : ‖(d : PadicAlgCl p) ^ (p ^ 2 - 1) - ((1 : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
    rw [← SubmonoidClass.coe_pow, ← mk_eq_mk_iff, map_pow, hδ, map_one]
  obtain ⟨ω, hω, hdω⟩ := exists_pow_eq_near_of_not_dvd not_dvd_sq_sub_one (c := 1) (y := d)
    (by simp) (hdn.trans_lt norm_natCast_p_lt_one)
  have hω1 : ω = 1 := by
    refine eq_of_pow_eq_one_of_norm_sub_lt_one not_dvd_sq_sub_one hω (one_pow _) ?_
    have e : (ω : PadicAlgCl p) - ((1 : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
        -((d : PadicAlgCl p) - ω) + ((d : PadicAlgCl p) - 1) := by
      rw [OneMemClass.coe_one]
      ring
    rw [e]
    refine norm_add_lt_of_lt ?_ hd1
    rw [norm_neg, hdω]
    exact hdn.trans_lt norm_natCast_p_lt_one
  rw [← map_one (Ideal.Quotient.mk (pIdeal p)), mk_eq_mk_iff, ← hω1, hdω]
  exact hdn

/-- **Inertia acts on `E[p]` through a character of exact order `p² − 1`** (Serre's `ω₂`): some
`σ ∈ I_{ℚ_p}` has `σ^k` trivial on `E[p](K̄)` exactly when `p² − 1 ∣ k`. -/
theorem exists_inertia_torsion_order (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] ∧ ∀ k : ℕ,
      (∀ P ∈ Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
        (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p))^[k] P = P) ↔
        p ^ 2 - 1 ∣ k := by
  obtain ⟨ϖ, hϖ⟩ := exists_pow_eq_p (p := p)
  have hu := ssUnit_ne_zero W hΔ hss
  obtain ⟨Φ, -, hgal⟩ := exists_ss_comparison W hϖ hp2 hΔ hss
  obtain ⟨σ, hσ, ε, hε, hεf⟩ := exists_inertia_ss_primitive hϖ hu
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  set T : (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) → (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) :=
    fun f ↦ f ≫ crisPeriodGal σ hϖ with hT
  have hΦT : ∀ (n : ℕ) (f), (Φ (T^[n] f) : (W⁄(PadicAlgCl p)).toAffine.Point) =
      (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p))^[n] (Φ f) := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hgal]
  have hεT : ∀ (n : ℕ) (f), ssEval hϖ (T^[n] f) = ε ^ n * ssEval hϖ f := by
    intro n f
    induction n with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', hεf, ih]
      ring
  constructor
  · intro h
    obtain ⟨c, α, -, -, hc, hα, -⟩ := exists_ss_data hu
    have hcn := norm_eq_one_of_mk_eq_algebraMap hu hc
    have hr := root_alpha_mul_pow hα (one_pow (p ^ 2 - 1)) 0
    simp only [pow_zero, mul_one] at hr
    obtain ⟨hs, hφ⟩ := ss_sol_of_root hϖ hc hcn hr
    obtain ⟨f₀, hf₀⟩ := exists_ssEval_eq hϖ hs hφ
    have hfix : T^[k] f₀ = f₀ := by
      apply Φ.injective
      apply Subtype.ext
      rw [hΦT]
      exact h _ (Φ f₀).2
    have hεk : ε ^ k * Ideal.Quotient.mk (pIdeal p) α = Ideal.Quotient.mk (pIdeal p) α := by
      rw [← hf₀, ← hεT, hfix]
    have hδ : (ε ^ k) ^ (p ^ 2 - 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
    exact hε.dvd_of_pow_eq_one k
      (eq_one_of_mul_mk_eq hδ (norm_p_lt_norm_alpha hcn hα).1 hεk)
  · rintro ⟨m, rfl⟩ P hP
    obtain ⟨f, hf⟩ := Φ.surjective ⟨P, hP⟩
    have hPf : P = (Φ f : (W⁄(PadicAlgCl p)).toAffine.Point) := by rw [hf]
    rw [hPf, ← hΦT]
    congr 2
    apply ssEval_injective hϖ
    rw [hεT, pow_mul, hε.pow_eq_one, one_pow, one_mul]

end inertia

/-! ## The witness: `E_i : y² = x³ − x` at `p ≡ 3 mod 4` -/

section gaussian

open scoped Classical

theorem eval_Ψ₂Sq_curveX3SubX {F : Type*} [Field F] (x : F) :
    (CurveX3SubX.curve F).Ψ₂Sq.eval x = 4 * x ^ 3 - 4 * x := by
  simp only [Ψ₂Sq, b₂, b₄, b₆, CurveX3SubX.curve_a₁, CurveX3SubX.curve_a₂,
    CurveX3SubX.curve_a₃, CurveX3SubX.curve_a₄, CurveX3SubX.curve_a₆, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **`a_p(E_i) = 0` for `p ≡ 3 mod 4`**: `a_p = −Σ χ(4x³ − 4x)`, and `x ↦ −x` multiplies each
term by `χ(−1) = −1`. -/
theorem frobeniusTrace_curveX3SubX_zmod (hp4 : p % 4 = 3) :
    (CurveX3SubX.curve (ZMod p)).frobeniusTrace = 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rw [frobeniusTrace_eq_neg_sum_quadraticChar _ hF, neg_eq_zero]
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card]
    exact ZMod.χ₄_nat_three_mod_four hp4
  have h : ∑ x : ZMod p, quadraticChar (ZMod p) ((CurveX3SubX.curve (ZMod p)).Ψ₂Sq.eval x) =
      -∑ x : ZMod p, quadraticChar (ZMod p) ((CurveX3SubX.curve (ZMod p)).Ψ₂Sq.eval x) := by
    calc _ = ∑ x : ZMod p,
          quadraticChar (ZMod p) ((CurveX3SubX.curve (ZMod p)).Ψ₂Sq.eval (-x)) :=
          (Equiv.sum_comp (Equiv.neg (ZMod p)) _).symm
      _ = ∑ x : ZMod p,
          -quadraticChar (ZMod p) ((CurveX3SubX.curve (ZMod p)).Ψ₂Sq.eval x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [eval_Ψ₂Sq_curveX3SubX, eval_Ψ₂Sq_curveX3SubX,
          show 4 * (-x) ^ 3 - 4 * -x = (-1) * (4 * x ^ 3 - 4 * x) by ring, map_mul, hneg,
          neg_one_mul]
      _ = _ := by rw [Finset.sum_neg_distrib]
  linarith

theorem isSupersingular_curveX3SubX_zmod (hp4 : p % 4 = 3) :
    ((CurveX3SubX.curve ℤ).baseChange (ZMod p)).IsSupersingular p := by
  have : NeZero (2 : ZMod p) := ⟨by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne,
      CharP.cast_eq_zero_iff (ZMod p) p]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hp.out.two_le
    omega⟩
  rw [baseChange, CurveX3SubX.map_curve, isSupersingular_iff_dvd_frobeniusTrace,
    frobeniusTrace_curveX3SubX_zmod hp4]
  exact dvd_zero _

theorem not_dvd_Δ_curveX3SubX (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ (CurveX3SubX.curve ℤ).Δ := by
  rw [CurveX3SubX.Δ_curve, show (64 : ℤ) = ((2 ^ 6 : ℕ) : ℤ) by norm_num, Int.natCast_dvd_natCast]
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h))

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

/-- **`E_i[p] ≅ T*(M(ū))` for `p ≡ 3 mod 4`**: `y² = x³ − x` has good supersingular reduction
(`a_p = 0`, `Δ = 64`), so the comparison applies. -/
theorem exists_ss_comparison_curveX3SubX (hp4 : p % 4 = 3) :
    ∃ Φ : (ssModule (ssUnit (CurveX3SubX.curve ℤ) p) ⟶ crisPeriod hϖ) ≃
        Submodule.torsionBy ℤ ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
      (∀ f g, Φ (f + g) = Φ f + Φ g) ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) f,
        (Φ (f ≫ crisPeriodGal σ hϖ) : ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point) =
          Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) (Φ f) :=
  exists_ss_comparison _ hϖ (by omega) (not_dvd_Δ_curveX3SubX (by omega))
    (isSupersingular_curveX3SubX_zmod hp4)

/-- **Inertia on `E_i[p]`, `p ≡ 3 mod 4`, has exact order `p² − 1`.** -/
theorem exists_inertia_torsion_order_curveX3SubX (hp4 : p % 4 = 3) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] ∧ ∀ k : ℕ,
      (∀ P ∈ Submodule.torsionBy ℤ ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
        (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p))^[k] P = P) ↔
        p ^ 2 - 1 ∣ k :=
  exists_inertia_torsion_order _ (by omega) (not_dvd_Δ_curveX3SubX (by omega))
    (isSupersingular_curveX3SubX_zmod hp4)

end gaussian

end TauTrack.FontaineLaffaille
