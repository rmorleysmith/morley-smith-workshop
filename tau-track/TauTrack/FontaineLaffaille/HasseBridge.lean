module

public import TauTrack.FontaineLaffaille.OrdinaryFormal
public import TauTrack.BSDLadder.FormalEichlerShimura
public import TauCeti.RingTheory.FormalGroup.Point.Order

/-!
# `[p] = V ∘ F` on the formal group: `ā = ā_p` and `ū = −1`

Over `𝔽_p` the Frobenius endomorphism `π` of an elliptic curve acts on power-series points of its
formal group by `x ↦ x(T^p)` (Lane D, `frPoint_eq_applyPoint`), and `π² = a_p π − p`
(`frobenius_frobenius_applyPoint`). At the tautological point `X` this reads

  `p • X = F(a_p • X − F X)`, `F = (T ↦ T^p)`,

so **`[p](T) = V(T^p)`** with `V = [a_p](T) −_Ê T^p`: the factorisation `[p] = V ∘ F`. Reading off
coefficients (TauCeti's `le_order_val_sub_val_sub`: the formal group law is additive to first
order):

* **`coeff_p_nsmulSeries`**: the coefficient of `T^p` in `[p]` is `a_p` modulo `p`;
* **`coeff_sq_nsmulSeries`**: in the supersingular case the coefficient of `T^{p²}` is `−1`,
  since `[a_p]` then vanishes to order `p²`.

Over `ℤ`:

* **`coeff_pSeries_zmod`**: `ā = ā_p` for every curve with good reduction at `p`; so
  `ordUnit W p = ā_p⁻¹` (`ordUnit_eq`) and the connected part of the ordinary round is
  `ω ⊗ unr(ā_p⁻¹)` (`ordConn_arithFrob_trace`);
* **`coeff_invariantDifferential_eq_frobeniusTrace`**: with TauCeti's
  `coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential`, the Hasse invariant
  `coeff_{p−1} ω` is `a_p` modulo `p` (a second route to Lane E's Cartier–Hasse link);
* **`ssUnit_eq_neg_one`**: `ū = −1` for every supersingular reduction over `𝔽_p`, in particular
  **`ssUnit_curveX3SubX`**: `ū = −1` for `E_i : y² = x³ − x` at `p ≡ 3 (mod 4)`.

Classical: Silverman, *AEC* V.2.3.1 and IV.7 (`[p] = V ∘ F`, the Hasse invariant as the
`T^p`-coefficient); Katz, *p-adic properties of modular schemes* (1973) §2 `[memory]`.
-/

@[expose] public section

open WeierstrassCurve PowerSeries TauCeti TauCeti.Isogeny TauTrack.BSDLadder.FormalES

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Two facts about the order filtration on power-series points -/

section order

variable {R : Type*} [CommRing R] (G : FormalGroup R)

/-- **The formal group law is additive to first order, coefficientwise.** If `y` has no
constant term and `x − y` (in `G`) vanishes to order `N ≥ 1`, then the `T^N` coefficient of
`x − y` is the difference of the `T^N` coefficients. -/
theorem coeff_val_sub_of_le_order {N : ℕ} (hN : N ≠ 0) {x y : G.Point Unit}
    (hy : PowerSeries.constantCoeff (y.val : PowerSeries R) = 0)
    (h : (N : ℕ∞) ≤ PowerSeries.order ((x - y).val : PowerSeries R)) :
    coeff N ((x - y).val : PowerSeries R) =
      coeff N (x.val : PowerSeries R) - coeff N (y.val : PowerSeries R) := by
  have h' := G.le_order_val_sub_val_sub hN hy (by rwa [← PowerSeries.order_eq_order])
  have h0 := PowerSeries.coeff_of_lt_order (R := R) (φ := x.val - y.val - (x - y).val) N
    (by
      rw [PowerSeries.order_eq_order]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self N) h')
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Integer multiples of a point vanishing to order `N` vanish to order `N`. -/
theorem le_order_val_zsmul [G.IsComm] {N : ℕ∞} {x : G.Point Unit}
    (hx : N ≤ PowerSeries.order (x.val : PowerSeries R)) (n : ℤ) :
    N ≤ PowerSeries.order ((n • x).val : PowerSeries R) := by
  rw [PowerSeries.order_eq_order] at hx ⊢
  induction n using Int.induction_on with
  | zero => rw [zero_zsmul, FormalGroup.zero_apply, MvPowerSeries.order_zero]; exact le_top
  | succ k ih => rw [add_zsmul, one_zsmul]; exact G.le_order_val_add ih hx
  | pred k ih => rw [sub_zsmul, one_zsmul]; exact G.le_order_val_sub ih hx

end order

/-! ## `[p] = V ∘ F` over `𝔽_p` -/

section bridge

variable (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- **`[p] = V ∘ F` at the tautological point:** `p • X = F(a_p • X − F X)`, from
`π² = a_p π − p` and `π = F` on formal points. -/
theorem nsmul_tautologicalPoint :
    p • (formalGroup W).tautologicalPoint =
      frPoint (formalGroup W) p hp.out.ne_zero
        (W.frobeniusTrace • (formalGroup W).tautologicalPoint -
          frPoint (formalGroup W) p hp.out.ne_zero (formalGroup W).tautologicalPoint) := by
  have h := frobenius_frobenius_applyPoint W (formalGroup W).tautologicalPoint
  rw [← frPoint_eq_applyPoint W, ← frPoint_eq_applyPoint W, Nat.card_zmod] at h
  rw [map_sub, map_zsmul, h, sub_sub_cancel]

/-- The series `V = [a_p](T) −_Ê T^p` with `[p](T) = V(T^p)`. -/
noncomputable def verSeries : PowerSeries (ZMod p) :=
  (W.frobeniusTrace • (formalGroup W).tautologicalPoint -
    frPoint (formalGroup W) p hp.out.ne_zero (formalGroup W).tautologicalPoint).val

/-- **`[p](T) = V(T^p)`.** -/
theorem nsmulSeries_eq_expand :
    (formalGroup W).nsmulSeries p = expand p hp.out.ne_zero (verSeries W) := by
  have h := congrArg Subtype.val (nsmul_tautologicalPoint W)
  rw [← FormalGroup.subst_nsmulSeries, FormalGroup.val_tautologicalPoint, X_subst,
    val_frPoint] at h
  exact h

omit hp [W.IsElliptic] in
theorem val_zsmul_tautologicalPoint (n : ℤ) :
    ((n • (formalGroup W).tautologicalPoint).val : PowerSeries (ZMod p)) =
      (formalGroup W).zsmulSeries n := by
  rw [← FormalGroup.subst_zsmulSeries, FormalGroup.val_tautologicalPoint, X_subst]

omit [W.IsElliptic] in
theorem val_frPoint_tautologicalPoint :
    ((frPoint (formalGroup W) p hp.out.ne_zero (formalGroup W).tautologicalPoint).val :
      PowerSeries (ZMod p)) = X ^ p := by
  rw [val_frPoint, FormalGroup.val_tautologicalPoint, expand_X]

omit [W.IsElliptic] in
theorem constantCoeff_val_point (x : (formalGroup W).Point Unit) :
    PowerSeries.constantCoeff (x.val : PowerSeries (ZMod p)) = 0 :=
  x.prop.eq_zero

omit [W.IsElliptic] in
theorem one_le_order_val_point (x : (formalGroup W).Point Unit) :
    (1 : ℕ∞) ≤ PowerSeries.order (x.val : PowerSeries (ZMod p)) :=
  PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_val_point W x)

/-- **`ā = ā_p` over `𝔽_p`:** the coefficient of `T^p` in `[p]` is the trace of Frobenius. -/
theorem coeff_p_nsmulSeries :
    coeff p ((formalGroup W).nsmulSeries p) = (W.frobeniusTrace : ZMod p) := by
  have he := coeff_expand_mul p hp.out.ne_zero (verSeries W) 1
  rw [mul_one] at he
  rw [nsmulSeries_eq_expand, he, verSeries,
    coeff_val_sub_of_le_order _ one_ne_zero (constantCoeff_val_point W _)
      (by exact_mod_cast one_le_order_val_point W _),
    val_zsmul_tautologicalPoint, FormalGroup.coeff_one_zsmulSeries,
    val_frPoint_tautologicalPoint]
  simp [coeff_X_pow, hp.out.one_lt.ne]

/-- In the supersingular case `[a_p]` vanishes to order `p²`, as `p ∣ a_p`. -/
theorem le_order_zsmulSeries_trace (hss : W.IsSupersingular p) :
    ((p ^ 2 : ℕ) : ℕ∞) ≤ ((formalGroup W).zsmulSeries W.frobeniusTrace).order := by
  obtain ⟨b, hb⟩ := (isSupersingular_iff_dvd_frobeniusTrace p W).1 hss
  have h2 := ((formalGroup W).height_eq_natCast_iff (p := p) (h := 2)).1
    ((isSupersingular_iff_height_formalGroup_eq_two W).1 hss)
  have hpX : ((p ^ 2 : ℕ) : ℕ∞) ≤
      PowerSeries.order (((p : ℤ) • (formalGroup W).tautologicalPoint).val :
        PowerSeries (ZMod p)) := by
    rw [val_zsmul_tautologicalPoint, FormalGroup.zsmulSeries_natCast, h2]
  have h := le_order_val_zsmul (formalGroup W) hpX b
  rw [← mul_zsmul, show b * (p : ℤ) = W.frobeniusTrace by rw [hb, mul_comm],
    val_zsmul_tautologicalPoint] at h
  exact h

/-- **`ū = −1` over `𝔽_p`:** for a supersingular curve the coefficient of `T^{p²}` in `[p]` is
`−1`, since `[p] = [a_p] ∘ F − F²` and `[a_p]` vanishes to order `p²`. -/
theorem coeff_sq_nsmulSeries (hss : W.IsSupersingular p) :
    coeff (p ^ 2) ((formalGroup W).nsmulSeries p) = -1 := by
  have hp1 := hp.out.one_lt
  have hlt : (p : ℕ∞) < ((p ^ 2 : ℕ) : ℕ∞) := by
    have : p < p ^ 2 := by rw [sq]; nlinarith
    exact_mod_cast this
  have ha := le_order_zsmulSeries_trace W hss
  have hord : (p : ℕ∞) ≤ PowerSeries.order ((verSeries W : PowerSeries (ZMod p))) := by
    rw [PowerSeries.order_eq_order]
    refine (formalGroup W).le_order_val_sub ?_ ?_
    · rw [← PowerSeries.order_eq_order, val_zsmul_tautologicalPoint]
      exact hlt.le.trans ha
    · rw [← PowerSeries.order_eq_order, val_frPoint_tautologicalPoint, order_X_pow]
  rw [nsmulSeries_eq_expand, sq, coeff_expand_mul, verSeries,
    coeff_val_sub_of_le_order _ hp.out.ne_zero (constantCoeff_val_point W _) hord,
    val_zsmul_tautologicalPoint, coeff_of_lt_order _ (hlt.trans_le ha),
    val_frPoint_tautologicalPoint, coeff_X_pow_self, zero_sub]

end bridge

/-! ## Over `ℤ`: `ā = ā_p`, `ū = −1` -/

section integral

variable (W : WeierstrassCurve ℤ)

/-- **`ā = ā_p`**: for `E/ℤ` with good reduction at `p`, the coefficient of `T^p` in `[p]`
reduces to the trace of Frobenius of `E/𝔽_p`. -/
theorem coeff_pSeries_zmod (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    ((coeff p (pSeries W p) : ℤ) : ZMod p) =
      ((W.baseChange (ZMod p)).frobeniusTrace : ZMod p) := by
  have := isElliptic_baseChange_zmod W hΔ
  have h := congrArg (coeff p) (map_nsmulSeries_formalGroup W (Int.castRingHom (ZMod p)) p)
  rw [coeff_map, eq_intCast] at h
  exact h.trans (coeff_p_nsmulSeries (W.baseChange (ZMod p)))

/-- **The Hasse invariant is `a_p`**: with TauCeti's identification of the `T^p` coefficient of
`[p]` with `coeff_{p−1} ω`, the bridge gives `coeff_{p−1} ω ≡ a_p`. -/
theorem coeff_invariantDifferential_eq_frobeniusTrace (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    coeff (p - 1) (formalGroup W).invariantDifferential = (W.frobeniusTrace : ZMod p) := by
  rw [← coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential W hp.out,
    coeff_p_nsmulSeries]

/-- **`ordUnit W p = ā_p⁻¹`.** -/
theorem ordUnit_eq (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    ordUnit W p = ((W.baseChange (ZMod p)).frobeniusTrace : ZMod p)⁻¹ := by
  rw [ordUnit, coeff_pSeries_zmod W hΔ]

open scoped Valued Classical in
/-- **A Frobenius lift acts on `Ê[p]` by `ζ̄(σ) · ā_p⁻¹`** (good ordinary reduction):
`ordConn_arithFrob` with `ā = ā_p` (`ordUnit_eq`). With `kummerRed_eq_omega`:
`Ê[p] ≅ ω ⊗ unr(ā_p⁻¹)`. -/
theorem ordConn_arithFrob_trace (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ ordConn W hp2 hΔ hord) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P =
      (kummerRed σ π * ((W.baseChange (ZMod p)).frobeniusTrace : ZMod p)⁻¹).val • P := by
  rw [← ordUnit_eq W hΔ]
  exact ordConn_arithFrob hπ W hp2 hΔ hord σ hσ hP

/-- **`ū = −1`** for every curve over `ℤ` with good supersingular reduction at `p`. -/
theorem coeff_sq_pSeries_zmod (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ((coeff (p ^ 2) (pSeries W p) : ℤ) : ZMod p) = -1 := by
  have := isElliptic_baseChange_zmod W hΔ
  have h := congrArg (coeff (p ^ 2))
    (map_nsmulSeries_formalGroup W (Int.castRingHom (ZMod p)) p)
  rw [coeff_map, eq_intCast] at h
  exact h.trans (coeff_sq_nsmulSeries (W.baseChange (ZMod p)) hss)

theorem ssUnit_eq_neg_one (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) : ssUnit W p = -1 := by
  rw [ssUnit, coeff_sq_pSeries_zmod W hΔ hss, inv_neg, inv_one]

/-- **`ū = −1` for `E_i : y² = x³ − x` at `p ≡ 3 (mod 4)`.** -/
theorem ssUnit_curveX3SubX (hp4 : p % 4 = 3) : ssUnit (CurveX3SubX.curve ℤ) p = -1 :=
  ssUnit_eq_neg_one _ (not_dvd_Δ_curveX3SubX (by rintro rfl; norm_num at hp4))
    (isSupersingular_curveX3SubX_zmod hp4)

end integral

end TauTrack.FontaineLaffaille
