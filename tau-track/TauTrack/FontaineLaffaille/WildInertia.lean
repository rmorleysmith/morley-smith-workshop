module

public import TauTrack.FontaineLaffaille.SerreOmega
public import TauCeti.NumberTheory.LocalField.Tame.Character
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.Algebra.CharP.LocalRing

/-!
# Inertia and Frobenius on `T*(M_j(u))` over `O_{ℚ̄_p}/p`: `ω^j ⊗ unr((−1)^j u)`

* `exists_pow_eq_one_mk_eq`: every `a ∈ 𝔽_p^×` lifts to a `(p − 1)`-st root of unity in `O`.
* `inertia_apply_eq_self`: inertia (TauCeti's `inertiaSubgroup ℚ_p`) fixes the roots of unity of
  order prime to `p`; `coprime_ringChar_padic` supplies TauCeti's coprimality hypothesis.
* **`hom_rankOne_wild_inertia`**: `σ ∈ I_{ℚ_p}` acts on `T*(M_j(u))` by `ζ̄(σ)^j = ω(σ)^j`. Take
  `c` a `(p − 1)`-st root of unity lifting `(−1)^j u` and `α^{p−1} = c`; inertia fixes both.
* **`hom_rankOne_wild_frob`**: `σ` inducing `x ↦ x^p` on the residue field acts by
  `ζ̄(σ)^j (−1)^j u`, since `σ(α) ≡ α^p = c α`.
* **`coe_inertiaKummerCharacter_neg_p`**, `redRoot_inertiaKummerCharacter_neg_p`: on inertia,
  TauCeti's `inertiaKummerCharacter ℚ_p (p − 1) _ (−p)` is `σ(π)/π`, with reduction `ζ̄(σ)`.

* **`kummerRed_eq_omega`**: `ζ̄ = ω` for every prime (`SerreOmega` for `p` odd, here `p = 2`);
  **`redRoot_inertiaKummerCharacter_eq_omega`**: TauCeti's tame character of `−p` reduces to `ω`.

So on the genuine period, as on FLRankOne's tame model, the rank-one object of jump `j` with
`φ_j = u` goes to `ω^j ⊗ unr((−1)^j u)`.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing ValuativeRel

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-- An integer prime to `p` is prime to the residue characteristic of `ℚ_p`. -/
theorem coprime_ringChar_padic {m : ℕ} (hm : ¬ p ∣ m) : m.Coprime (ringChar 𝓀[ℚ_[p]]) := by
  have hu : IsUnit ((m : ℤ) : 𝒪[ℚ_[p]]) :=
    _root_.Padic.isUnit_intCast_integerRing (by exact_mod_cast hm)
  have hnd : ¬ ringChar 𝓀[ℚ_[p]] ∣ m :=
    IsLocalRing.isUnit_natCast_iff_not_dvd.1 (by exact_mod_cast hu)
  exact ((CharP.prime_ringChar 𝓀[ℚ_[p]]).coprime_iff_not_dvd.2 hnd).symm

theorem not_dvd_sub_one : ¬ p ∣ p - 1 := by
  have := hp.out.two_le
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem not_dvd_sub_one_sq : ¬ p ∣ (p - 1) ^ 2 := fun h ↦
  not_dvd_sub_one (hp.out.dvd_of_dvd_pow h)

/-- Inertia fixes the roots of unity of order prime to `p` (TauCeti). -/
theorem inertia_apply_eq_self {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {m : ℕ} (hm : ¬ p ∣ m) {x : PadicAlgCl p}
    (hx : x ^ m = 1) : σ x = x :=
  apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ (coprime_ringChar_padic hm) hx

theorem redRoot_one : redRoot (1 : PadicAlgCl p) = 1 := by
  have h := residue_eq_algebraMap_redRoot (η := (1 : Valued.integer (PadicAlgCl p))) (one_pow _)
  rw [map_one, OneMemClass.coe_one] at h
  exact (algebraMap (ZMod p) (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p)))).injective
    (by rw [← h, map_one])

/-- **A Teichmüller lift in `O`**: every `a ∈ 𝔽_p^×` is the reduction mod `p` of a `(p − 1)`-st root
of unity (Hensel's lemma through `exists_pow_eq_near`). -/
theorem exists_pow_eq_one_mk_eq {a : ZMod p} (ha : a ≠ 0) :
    ∃ c : Valued.integer (PadicAlgCl p), c ^ (p - 1) = 1 ∧
      Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) a := by
  set y : Valued.integer (PadicAlgCl p) := ((a.val : ℕ) : Valued.integer (PadicAlgCl p))
  have hy : Ideal.Quotient.mk (pIdeal p) y = algebraMap (ZMod p) (WildPeriod p) a :=
    mk_natCast_val a
  have hferm : Ideal.Quotient.mk (pIdeal p) (y ^ (p - 1)) = Ideal.Quotient.mk (pIdeal p) 1 := by
    rw [map_pow, hy, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, map_one]
  rw [mk_eq_mk_iff] at hferm
  have h1 : ‖(y : PadicAlgCl p) ^ (p - 1) - ((1 : Valued.integer (PadicAlgCl p)) : PadicAlgCl p)‖ <
      1 := by
    simpa using hferm.trans_lt norm_natCast_p_lt_one
  obtain ⟨β, hβ, hdist⟩ := exists_pow_eq_near (by simp) h1
  refine ⟨β, hβ, ?_⟩
  rw [← hy, mk_eq_mk_iff, norm_sub_rev, hdist]
  simpa using hferm

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {π : Valued.integer (PadicAlgCl p)}
  (hπ : π ^ (p - 1) = -(p : Valued.integer (PadicAlgCl p)))
include hπ

/-- **Inertia on `T*(M_j(u))` over `O_{ℚ̄_p}/p` acts by `ζ̄(σ)^j`**, `ζ̄(σ) = kummerRed σ π`, which
is `ω(σ)^j` by `kummerRed_eq_modularCyclotomicCharacter`. Choose `c` a `(p − 1)`-st root of unity
lifting `(−1)^j u` and `α^{p−1} = c`: inertia fixes `c` and `α` (roots of unity of order prime to
`p`), so the factor `kummerRed σ α` of `hom_rankOne_wild_galois` is `1`. -/
theorem hom_rankOne_wild_inertia (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {u : ZMod p} (hu : u ≠ 0)
    {j : ℕ} (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :
    (f ≫ wildPeriodGal σ hπ).hom 1 = kummerRed σ π ^ j • f.hom 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq
    (mul_ne_zero (pow_ne_zero j (neg_ne_zero.2 one_ne_zero)) hu)
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq hp1 (by rw [← SubmonoidClass.coe_pow, hc1]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq_of_norm_eq_one hcn
  have hσc : σ c = c := inertia_apply_eq_self hσ not_dvd_sub_one (m := p - 1)
    (by rw [← SubmonoidClass.coe_pow, hc1, OneMemClass.coe_one])
  have hσα : σ α = α := inertia_apply_eq_self hσ not_dvd_sub_one_sq (m := (p - 1) ^ 2)
    (by rw [pow_two, pow_mul, ← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, hα, hc1,
      OneMemClass.coe_one])
  have hα0 : (α : PadicAlgCl p) ≠ 0 := by
    intro h
    have := norm_eq_one_of_pow_eq hp1 (x := (α : PadicAlgCl p))
      (by rw [← SubmonoidClass.coe_pow, hα, hcn])
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [hom_rankOne_wild_galois σ hπ hu hj hc hα hσc f, kummerRed, kummerRed, hσα,
    div_self hα0, redRoot_one, mul_one]

omit hπ in
/-- A lift `c` of `a ∈ 𝔽_p` reduces to `a` in the residue field. -/
theorem residue_eq_algebraMap_of_mk_eq {c : Valued.integer (PadicAlgCl p)} {a : ZMod p}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) a) :
    residue (Valued.integer (PadicAlgCl p)) c =
      algebraMap (ZMod p) (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p))) a := by
  rw [← mk_natCast_val, mk_eq_mk_iff] at hc
  rw [← residue_natCast_val, Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
  exact hc.trans_lt norm_natCast_p_lt_one

/-- **Frobenius on `T*(M_j(u))` over `O_{ℚ̄_p}/p`**: if `σ` induces the Frobenius `x ↦ x^p` on the
residue field, it acts by `ζ̄(σ)^j · (−1)^j u`. With `hom_rankOne_wild_inertia` and
`kummerRed_eq_modularCyclotomicCharacter`: `T*(M_j(u)) = ω^j ⊗ unr((−1)^j u)`. The reason:
`σ(α) ≡ α^p = c α ≡ (−1)^j u α mod 𝔪`. -/
theorem hom_rankOne_wild_frob
    (hfrob : ∀ x : Valued.integer (PadicAlgCl p),
      residue (Valued.integer (PadicAlgCl p)) (galInteger σ x) =
        residue (Valued.integer (PadicAlgCl p)) x ^ p)
    {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2) {c α : Valued.integer (PadicAlgCl p)}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) (hσc : σ c = c)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :
    (f ≫ wildPeriodGal σ hπ).hom 1 = (kummerRed σ π ^ j * ((-1) ^ j * u)) • f.hom 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc
  have hαn : ‖(α : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq hp1 (by rw [← SubmonoidClass.coe_pow, hα, hcn])
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hαn
  obtain ⟨η, hσα, hη, hηK⟩ := exists_galInteger_eq_mul σ hα0 (by
    rw [← SubmonoidClass.coe_pow, hα, hσc])
  have hres0 : residue (Valued.integer (PadicAlgCl p)) α ≠ 0 := by
    rw [Ne, Valued.integer.residue_eq_zero_iff_norm_lt_one, hαn]
    exact lt_irrefl 1
  have h1 := hfrob α
  rw [hσα, map_mul] at h1
  have h2 : residue (Valued.integer (PadicAlgCl p)) α ^ p =
      residue (Valued.integer (PadicAlgCl p)) α *
        algebraMap (ZMod p) (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p)))
          ((-1) ^ j * u) := by
    rw [← residue_eq_algebraMap_of_mk_eq hc, ← hα, map_pow, ← pow_succ',
      Nat.sub_add_cancel hp.out.one_le]
  rw [h2, residue_eq_algebraMap_redRoot hη, hηK] at h1
  have h3 :=
    (algebraMap (ZMod p) (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p)))).injective
      (mul_left_cancel₀ hres0 h1)
  rw [hom_rankOne_wild_galois σ hπ hu hj hc hα hσc f]
  congr 2

/-- **The link with TauCeti's tame Kummer character**: on inertia, `inertiaKummerCharacter` of
`−p` at level `p − 1` is `σ(π)/π`, so its reduction is `kummerRed σ π` (and hence `ω`). -/
theorem coe_inertiaKummerCharacter_neg_p (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    ((inertiaKummerCharacter ℚ_[p] (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
        (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
        (PadicAlgCl p)ˣ) : PadicAlgCl p) = σ (π : PadicAlgCl p) / (π : PadicAlgCl p) := by
  refine coe_inertiaKummerCharacter_apply hσ ?_
  rw [← SubmonoidClass.coe_pow, hπ, Units.val_mk0, map_neg, map_natCast]
  simp

theorem redRoot_inertiaKummerCharacter_neg_p (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    redRoot ((inertiaKummerCharacter ℚ_[p] (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
        (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
        (PadicAlgCl p)ˣ) : PadicAlgCl p) = kummerRed σ π := by
  rw [coe_inertiaKummerCharacter_neg_p σ hπ hσ]
  rfl

/-- **`ζ̄ = ω` for every prime `p`**: `kummerRed_eq_modularCyclotomicCharacter` for `p` odd; for
`p = 2`, `π = −2` is fixed by `σ` and `(ZMod 2)ˣ` is trivial. -/
theorem kummerRed_eq_omega :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    kummerRed σ π = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p) := by
  intro _ _
  rcases eq_or_ne p 2 with rfl | hp2
  · have hπ2 : (π : PadicAlgCl 2) = -2 := by
      have h : π = -(2 : Valued.integer (PadicAlgCl 2)) := by simpa using hπ
      have h' := congrArg (Valued.integer (PadicAlgCl 2)).subtype h
      rw [map_neg, map_ofNat] at h'
      exact h'
    have hπ0 : (π : PadicAlgCl 2) ≠ 0 := by rw [hπ2]; norm_num
    have h1 : σ (π : PadicAlgCl 2) / (π : PadicAlgCl 2) = 1 := by
      rw [div_eq_one_iff_eq hπ0, hπ2, map_neg, map_ofNat]
    rw [kummerRed, h1, redRoot_one]
    exact congrArg Units.val (Subsingleton.elim 1 _)
  · exact kummerRed_eq_modularCyclotomicCharacter σ hπ hp2

/-- **TauCeti's tame character of `−p` reduces to `ω` on inertia**: the reduction mod `p` of
`inertiaKummerCharacter ℚ_p (p − 1) _ (−p)` is the mod-`p` cyclotomic character. -/
theorem redRoot_inertiaKummerCharacter_eq_omega (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    redRoot ((inertiaKummerCharacter ℚ_[p] (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
        (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) ⟨σ, hσ⟩ :
        (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      ((modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
          (ZMod p)ˣ) : ZMod p) := by
  intro _ _
  rw [redRoot_inertiaKummerCharacter_neg_p σ hπ hσ]
  exact kummerRed_eq_omega σ hπ

end TauTrack.FontaineLaffaille
