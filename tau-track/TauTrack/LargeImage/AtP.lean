module

public import TauTrack.LargeImage.TateTwist
public import TauTrack.FontaineLaffaille.SupersingularCurve
public import TauTrack.FontaineLaffaille.OrdinaryFormal

/-!
# Stable lines at a prime `p` of good reduction

For `W/ℤ` with good reduction at an odd prime `p` and `Q ∈ E(ℚ̄_p)[p]` spanning a line stable under
inertia `I_p`:

* **ordinary** (`ord_dichotomy`): the line is `Ê[p]` and `I_p` acts by `ω` (FL round's
  `ordConn_inertia`), or it meets `Ê[p]` trivially and `I_p` acts trivially, since `σ P − P ∈ Ê[p]`
  (`inertia_sub_mem_ordConn`);
* **supersingular** (`ss_no_line`): no such line exists. Some `σ ∈ I_p` has order exactly `p² − 1`
  on `E[p]` (`exists_inertia_torsion_order`, Serre's `ω₂`), while an automorphism of a group of
  order `p²` and exponent `p` with a stable line satisfies `T^{p(p−1)} = 1`
  (`pow_eq_of_stable_line`: it is upper triangular in a basis `Q, R`), and `p² − 1 ∤ p(p − 1)`.

`good_dichotomy` combines the two: the character of the line on `I_p` is `1` or `ω`.

Classical: Serre (1972, §1.11, Prop. 12); Mazur (1978).
-/

@[expose] public section

open TauCeti WeierstrassCurve
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Elementary lemmas on groups of exponent `p` -/

section Groups

variable {G : Type*} [AddCommGroup G]

theorem zsmul_eq_of_intCast_eq {Q : G} (hQ : p • Q = 0) {a b : ℤ} (h : (a : ZMod p) = b) :
    a • Q = b • Q := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).1 h
  rw [← sub_eq_zero, ← sub_smul, ← neg_sub, hc, neg_smul, mul_comm, mul_smul, natCast_zsmul, hQ,
    smul_zero, neg_zero]

/-- **A line whose displacements lie in a subgroup missing it** carries the trivial character. -/
theorem natCast_eq_one_of_sub_mem (U : AddSubgroup G) {Q : G} (hQ : p • Q = 0) (hQU : Q ∉ U)
    {n : ℕ} {R : G} (hR : R = n • Q) (hsub : R - Q ∈ U) : (n : ZMod p) = 1 := by
  by_contra hn1
  apply hQU
  set c : ZMod p := (n : ZMod p) - 1
  have hc : c ≠ 0 := sub_ne_zero.2 hn1
  set m := (c⁻¹).val
  have hm : ((m * n : ℕ) : ZMod p) = ((m + 1 : ℕ) : ZMod p) := by
    have e : (n : ZMod p) = c + 1 := by ring
    push_cast
    rw [ZMod.natCast_zmod_val, e, mul_add, inv_mul_cancel₀ hc, mul_one, add_comm]
  have e : Q = m • (R - Q) := by
    rw [hR, smul_sub, smul_smul, nsmul_eq_of_natCast_eq hQ hm, add_smul, one_smul,
      add_sub_cancel_left]
  rw [e]
  exact U.nsmul_mem hsub m

/-- **Upper triangular in a basis `Q, R`**: in a group `V` of order `p²` and exponent `p`, an
injective endomorphism `T` with `T Q = a Q` satisfies `T^{(p−1)p} = 1` on `V`. -/
theorem pow_eq_of_stable_line (V : AddSubgroup G) (hV : Nat.card V = p ^ 2)
    (hpV : ∀ P ∈ V, p • P = 0) (T : AddMonoid.End G) (hTinj : Function.Injective T)
    (hTV : ∀ P ∈ V, T P ∈ V) {Q : G} (hQV : Q ∈ V) (hQ0 : Q ≠ 0) {a : ℤ} (hTQ : T Q = a • Q) :
    ∀ P ∈ V, (T ^ ((p - 1) * p)) P = P := by
  have hp1 := hp.out.two_le
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; positivity)
  have hQp : p • Q = 0 := hpV Q hQV
  set L := AddSubgroup.zmultiples Q
  have hLV : L ≤ V := (AddSubgroup.zmultiples_le).2 hQV
  have : Finite L := Finite.of_injective _ (AddSubgroup.inclusion_injective hLV)
  have hcardL : Nat.card L = p := by
    rw [Nat.card_zmultiples, addOrderOf_eq_prime hQp hQ0]
  obtain ⟨R, hRV, hRL⟩ : ∃ R ∈ V, R ∉ L := by
    by_contra h
    push Not at h
    have := AddSubgroup.card_le_of_le (show V ≤ L from h)
    rw [hV, hcardL] at this
    nlinarith
  have hRp : p • R = 0 := hpV R hRV
  -- every element of `V` is `i Q + j R`
  have hspan : ∀ P ∈ V, ∃ i j : ℤ, P = i • Q + j • R := by
    set H := L ⊔ AddSubgroup.zmultiples R
    have hHV : H ≤ V := sup_le hLV ((AddSubgroup.zmultiples_le).2 hRV)
    have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hHV)
    have hRH : R ∈ H := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples R)
    have hcardH : Nat.card V ≤ Nat.card H := by
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).1
        (hV ▸ AddSubgroup.card_dvd_of_le hHV)
      have h2 : p ∣ Nat.card H := hcardL ▸ AddSubgroup.card_dvd_of_le le_sup_left
      rw [hV, hk']
      interval_cases k
      · rw [pow_zero] at hk'
        rw [hk'] at h2
        exact absurd (Nat.le_of_dvd one_pos h2) (by omega)
      · exfalso
        have hLH : L = H :=
          AddSubgroup.eq_of_le_of_card_ge le_sup_left (by rw [hk', hcardL, pow_one])
        exact hRL (hLH ▸ hRH)
      · exact le_rfl
    have hHV' : H = V := AddSubgroup.eq_of_le_of_card_ge hHV hcardH
    intro P hP
    rw [← hHV'] at hP
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hP
    obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨i, j, rfl⟩
  have ha : (a : ZMod p) ≠ 0 := by
    intro h0
    have : T Q = 0 := by
      rw [hTQ, zsmul_eq_of_intCast_eq hQp (b := 0) (by rw [h0, Int.cast_zero]), zero_smul]
    exact hQ0 (hTinj (this.trans (map_zero T).symm))
  obtain ⟨b, d, hTR⟩ := hspan (T R) (hTV R hRV)
  have hd : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdR : d • R = 0 := by
      rw [zsmul_eq_of_intCast_eq hRp (b := 0) (by rw [h0, Int.cast_zero]), zero_smul]
    set c : ℤ := (((b : ZMod p) * (a : ZMod p)⁻¹).val : ℤ)
    have hcz : ((c : ℤ) : ZMod p) = (b : ZMod p) * (a : ZMod p)⁻¹ := by
      simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hc : T (c • Q) = b • Q := by
      rw [map_zsmul, hTQ, smul_smul]
      refine zsmul_eq_of_intCast_eq hQp ?_
      push_cast
      rw [hcz, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    apply hRL
    rw [hTinj (hTR.trans ((by rw [hdR, add_zero]) : b • Q + d • R = b • Q) |>.trans hc.symm)]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples Q) c
  -- powers of `T` on `Q` and `R`
  have hpowQ : ∀ n : ℕ, (T ^ n) Q = (a ^ n) • Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, ih, map_zsmul, hTQ, smul_smul,
        pow_succ]
  have hpowR : ∀ n : ℕ, ∃ β : ℤ, (T ^ n) R = β • Q + (d ^ n) • R := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨β, hβ⟩ := ih
      refine ⟨β * a + d ^ n * b, ?_⟩
      rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, hβ, map_add, map_zsmul, map_zsmul,
        hTQ, hTR, smul_add, smul_smul, smul_smul, smul_smul, pow_succ, add_smul, add_assoc,
        mul_comm (d ^ n)]
  have hferm : ∀ x : ℤ, (x : ZMod p) ≠ 0 → ((x ^ (p - 1) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
    intro x hx
    push_cast
    exact ZMod.pow_card_sub_one_eq_one hx
  set S := T ^ (p - 1)
  have hSQ : S Q = Q := by
    rw [hpowQ, zsmul_eq_of_intCast_eq hQp (hferm a ha), one_smul]
  obtain ⟨β, hβ⟩ := hpowR (p - 1)
  have hSR : S R = β • Q + R := by
    rw [hβ, zsmul_eq_of_intCast_eq hRp (hferm d hd), one_smul]
  have hSmR : ∀ m : ℕ, (S ^ m) R = (m * β) • Q + R := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, ih, map_add, map_zsmul, hSQ, hSR]
      push_cast
      rw [add_mul, one_mul, add_smul]
      abel
  have hSmQ : ∀ m : ℕ, (S ^ m) Q = Q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, ih, hSQ]
  have hSpR : (S ^ p) R = R := by
    rw [hSmR, mul_comm, mul_smul, natCast_zsmul, hQp, smul_zero, zero_add]
  intro P hP
  obtain ⟨i, j, rfl⟩ := hspan P hP
  rw [pow_mul, map_add, map_zsmul, map_zsmul, hSmQ, hSpR]

/-- `p² − 1 ∤ (p − 1) p`. -/
theorem not_sq_sub_one_dvd : ¬ p ^ 2 - 1 ∣ (p - 1) * p := by
  intro h
  have hp1 := hp.out.two_le
  have e : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [Nat.one_le_two_pow, show 1 ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
    ring
  rw [e] at h
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left (by omega) h)
  omega

end Groups

/-! ### Points over `K̄` -/

theorem map_congr_alg {R S S' A : Type*} [CommRing R] [CommRing S] [CommRing S'] [Field A]
    [DecidableEq A] [Algebra R S] [Algebra R S'] [Algebra R A] [Algebra S A] [Algebra S' A]
    [IsScalarTower R S A] [IsScalarTower R S' A] {W : WeierstrassCurve R} (f : A →ₐ[S] A)
    (g : A →ₐ[S'] A) (hfg : ∀ x, f x = g x) (P : (W⁄A).toAffine.Point) :
    Affine.Point.map (W' := W) f P = Affine.Point.map (W' := W) g P := by
  cases P with
  | zero => rfl
  | some x y h => simp only [Affine.Point.map_some, hfg]

variable (W : WeierstrassCurve ℤ)

/-- **Ordinary reduction**: a stable line is `Ê[p]` (character `ω` on `I_p`) or meets it trivially
(character `1`). -/
theorem ord_dichotomy (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W⁄(ZMod p)).IsOrdinary p)
    {Q : (W⁄(PadicAlgCl p)).toAffine.Point} (hQ : p • Q = 0) (hQ0 : Q ≠ 0) :
    (∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] → ∀ n : ℕ,
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = n • Q →
        (n : ZMod p) = 1) ∨
    (∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] → ∀ n : ℕ,
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = n • Q →
        (n : ZMod p) = omegaLoc (ℓ := p) p σ) := by
  by_cases hU : Q ∈ ordConn W hp2 hΔ hord
  · right
    intro σ hσ n hn
    have h1 := ordConn_inertia W hp2 hΔ hord σ hσ hU
    have := natCast_eq_of_nsmul_eq hQ hQ0 (hn.symm.trans h1)
    rwa [ZMod.natCast_zmod_val] at this
  · left
    intro σ hσ n hn
    exact natCast_eq_one_of_sub_mem _ hQ hU hn
      (inertia_sub_mem_ordConn W hp2 hΔ hord hσ ((mem_torsAlg W).2 hQ))

/-- **Supersingular reduction: no inertia-stable line.** -/
theorem ss_no_line (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W⁄(ZMod p)).IsSupersingular p) {Q : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hQ : p • Q = 0) (hQ0 : Q ≠ 0) :
    ¬ ∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] →
      ∃ a : ℤ, Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = a • Q := by
  intro hst
  obtain ⟨σ, hσ, hk⟩ := exists_inertia_torsion_order W hp2 hΔ hss
  obtain ⟨a, ha⟩ := hst σ hσ
  have key := pow_eq_of_stable_line (torsAlg W p) (nat_card_torsAlg W hΔ)
    (fun P hP ↦ (mem_torsAlg W).1 hP)
    (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)) (Affine.Point.map_injective _)
    (fun P hP ↦ (mem_torsAlg W).2 (by
      have h := congrArg (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p))
        ((mem_torsAlg W).1 hP)
      rwa [map_nsmul, map_zero] at h))
    ((mem_torsAlg W).2 hQ) hQ0 ha
  refine not_sq_sub_one_dvd (p := p) ((hk ((p - 1) * p)).1 fun P hP ↦ ?_)
  have h := key P ((mem_torsAlg W).2 (by
    rw [← natCast_zsmul]; exact (Submodule.mem_torsionBy_iff _ _).1 hP))
  exact (congrFun (AddMonoid.End.coe_pow _ (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]]
    PadicAlgCl p) : AddMonoid.End _) ((p - 1) * p)) P).symm.trans h

/-- **Good reduction at `p`**: an `I_p`-stable line carries `1` or `ω` on all of `I_p`. -/
theorem good_dichotomy (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    {Q : (W⁄(PadicAlgCl p)).toAffine.Point} (hQ : p • Q = 0) (hQ0 : Q ≠ 0)
    (hst : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] →
      ∃ n : ℕ, Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = n • Q) :
    (∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] → ∀ n : ℕ,
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = n • Q →
        (n : ZMod p) = 1) ∨
    (∀ σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), σ ∈ inertiaSubgroup ℚ_[p] → ∀ n : ℕ,
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) Q = n • Q →
        (n : ZMod p) = omegaLoc (ℓ := p) p σ) := by
  by_cases hord : (W⁄(ZMod p)).IsOrdinary p
  · exact ord_dichotomy W hp2 hΔ hord hQ hQ0
  · refine absurd (fun σ hσ ↦ ?_) (ss_no_line W hp2 hΔ (not_isOrdinary.1 hord) hQ hQ0)
    obtain ⟨n, hn⟩ := hst σ hσ
    exact ⟨n, by rw [hn, natCast_zsmul]⟩

end TauTrack.LargeImage
