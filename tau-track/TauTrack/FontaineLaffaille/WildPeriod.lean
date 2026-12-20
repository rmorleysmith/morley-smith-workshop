module

public import TauTrack.GaloisSelmer.FLRankOne
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.CharP.Quotient
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.Integer

/-!
# The wild period `O_{ℚ̄_p}/p` for Fontaine–Laffaille

The genuine period ring of Fontaine–Laffaille's functor on objects killed by `p` (S74 §3c,
`docs/S74-GALOIS-SELMER.md`): `A = O/p`, for `O = 𝒪[ℚ̄_p] = {x : ‖x‖ ≤ 1}` in Mathlib's
`PadicAlgCl p` with its spectral norm, and `π ∈ O` a root of `X^{p−1} + p`. FLRankOne's `flPeriod`
on `A` is the period object; FLRankOne computed on the tame model `k[π]/(π^{p−1})`.

* `WildPeriod p = O ⧸ (p)`, with `CharP` and `Algebra (ZMod p)`; `mk_eq_zero_iff`, `mk_eq_mk_iff`:
  congruence mod `p` is `‖x − y‖ ≤ ‖p‖`.
* `exists_pow_eq_neg_p`: a root `π ∈ O` of `X^{p−1} + p`; `norm_pi_pow`: `‖π‖^{p−1} = ‖p‖`;
  `norm_pi_pow_mul_le_iff`: `π^j z ≡ 0 mod p` iff `‖z‖ ≤ ‖π‖^{p−1−j}`.
* **`wildPeriod hπ`**: `flPeriod` on `O/p`, `Fil^i = π^i (O/p)`, `φ_i(π^i y) = (−1)^i π^i y^p`.
* **`exists_pow_eq_near`**: for a unit `c` and `‖y^{p−1} − c‖ < 1` there is `β ∈ O` with
  `β^{p−1} = c` and `‖y − β‖ = ‖y^{p−1} − c‖`: Hensel's lemma in the henselian ring `O` (TauCeti)
  gives `β ≡ y mod 𝔪`, and `norm_pow_sub_pow_eq` (`Σ yⁱ β^{p−2−i} ≡ (p − 1) β^{p−2}` is a unit)
  gives the distance.
* **`redRoot η`**: the reduction mod `p` of a `(p − 1)`-st root of unity, `η ≡ redRoot η mod p`
  (`exists_zmod_norm_sub_le`, `norm_sub_redRoot_le`, `mk_eq_algebraMap_redRoot`): its residue is
  fixed by Frobenius, hence in `𝔽_p`, and Fermat's `ℓ^{p−1} ≡ 1` lifts the congruence to mod `p`.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open Polynomial IsLocalRing TauCeti
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The ring `O/p` -/

variable (p) in
/-- The ideal `p O` of the valuation ring `O = 𝒪[ℚ̄_p]`. -/
noncomputable abbrev pIdeal : Ideal 𝒪[PadicAlgCl p] := Ideal.span {(p : 𝒪[PadicAlgCl p])}

variable (p) in
/-- **The wild period ring** `O_{ℚ̄_p}/p`. -/
abbrev WildPeriod : Type := 𝒪[PadicAlgCl p] ⧸ pIdeal p

theorem norm_natCast_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_natCast_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_natCast_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem norm_natCast_p_pos : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [norm_natCast_p]
  have := hp.out.pos
  positivity

theorem mem_pIdeal_iff {x : 𝒪[PadicAlgCl p]} :
    x ∈ pIdeal p ↔ ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [Ideal.mem_span_singleton, Valued.integer.dvd_iff_norm_le]
  simp

theorem mk_eq_zero_iff {x : 𝒪[PadicAlgCl p]} :
    Ideal.Quotient.mk (pIdeal p) x = 0 ↔ ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_pIdeal_iff]

theorem mk_eq_mk_iff {x y : 𝒪[PadicAlgCl p]} :
    Ideal.Quotient.mk (pIdeal p) x = Ideal.Quotient.mk (pIdeal p) y ↔
      ‖(x : PadicAlgCl p) - y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroupClass.coe_sub]

instance : CharP (WildPeriod p) p :=
  CharP.quotient _ p (by
    rw [mem_nonunits_iff, Valued.integer.isUnit_iff_norm_eq_one]
    intro h
    have h' : ‖(p : PadicAlgCl p)‖ = 1 := by simpa using h
    exact (norm_natCast_p_lt_one (p := p)).ne h')

noncomputable instance : Algebra (ZMod p) (WildPeriod p) := ZMod.algebra _ p

theorem mk_natCast_val (l : ZMod p) :
    Ideal.Quotient.mk (pIdeal p) ((l.val : ℕ) : 𝒪[PadicAlgCl p]) =
      algebraMap (ZMod p) (WildPeriod p) l := by
  rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (WildPeriod p)), ZMod.natCast_zmod_val]

theorem residue_natCast_val (l : ZMod p) :
    residue 𝒪[PadicAlgCl p] ((l.val : ℕ) : 𝒪[PadicAlgCl p]) =
      algebraMap (ZMod p) 𝓀[PadicAlgCl p] l := by
  rw [map_natCast, ← map_natCast (algebraMap (ZMod p) 𝓀[PadicAlgCl p]), ZMod.natCast_zmod_val]

/-! ## Roots of `X^{p−1} − c` near an approximate root -/

theorem norm_natCast_p_sub_one : ‖((p - 1 : ℕ) : PadicAlgCl p)‖ = 1 := by
  have h1 : ((p - 1 : ℕ) : PadicAlgCl p) = (p : PadicAlgCl p) + (-1) := by
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one, sub_eq_add_neg]
  have hne : ‖(p : PadicAlgCl p)‖ ≠ ‖(-1 : PadicAlgCl p)‖ := by
    rw [norm_neg, norm_one]
    exact (norm_natCast_p_lt_one (p := p)).ne
  rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, norm_one,
    max_eq_right (norm_natCast_p_lt_one (p := p)).le]

theorem norm_eq_one_of_pow_eq {x : PadicAlgCl p} {n : ℕ} (hn : n ≠ 0) (h : ‖x ^ n‖ = 1) :
    ‖x‖ = 1 := by
  rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg x) hn] at h

/-- Two elements of `O` congruent mod `𝔪`, one a unit: their `(p − 1)`-st powers are exactly as
close as they are (`Σ yⁱ β^{p−2−i} ≡ (p − 1) β^{p−2}` is a unit). -/
theorem norm_pow_sub_pow_eq {y β : 𝒪[PadicAlgCl p]} (hβ : ‖(β : PadicAlgCl p)‖ = 1)
    (hyβ : ‖(y : PadicAlgCl p) - β‖ < 1) :
    ‖(y : PadicAlgCl p) ^ (p - 1) - (β : PadicAlgCl p) ^ (p - 1)‖ =
      ‖(y : PadicAlgCl p) - β‖ := by
  set G := ∑ i ∈ Finset.range (p - 1), y ^ i * β ^ (p - 1 - 1 - i) with hGdef
  have hG : G * (y - β) = y ^ (p - 1) - β ^ (p - 1) := geom_sum₂_mul y β (p - 1)
  have hres : residue 𝒪[PadicAlgCl p] y = residue 𝒪[PadicAlgCl p] β :=
    Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.2 hyβ
  have hGres : residue 𝒪[PadicAlgCl p] G =
      ((p - 1 : ℕ) : 𝓀[PadicAlgCl p]) * residue 𝒪[PadicAlgCl p] β ^ (p - 1 - 1) := by
    simp only [hGdef, map_sum, map_mul, map_pow, hres]
    exact geom_sum₂_self _ _
  have hGne : residue 𝒪[PadicAlgCl p] G ≠ 0 := by
    rw [hGres]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · rw [Ne, CharP.cast_eq_zero_iff 𝓀[PadicAlgCl p] p]
      intro h
      have h2 := hp.out.two_le
      have := Nat.le_of_dvd (by omega) h
      omega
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

/-- **Roots of `X^{p−1} − c` near an approximate root** (`c` a unit): if `‖y^{p−1} − c‖ < 1`
there is a root `β ∈ O` with `‖y − β‖ = ‖y^{p−1} − c‖` (Hensel's lemma in the henselian ring
`O`, then `norm_pow_sub_pow_eq`). -/
theorem exists_pow_eq_near {c y : 𝒪[PadicAlgCl p]} (hc : ‖(c : PadicAlgCl p)‖ = 1)
    (hy : ‖(y : PadicAlgCl p) ^ (p - 1) - c‖ < 1) :
    ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧
      ‖(y : PadicAlgCl p) - β‖ = ‖(y : PadicAlgCl p) ^ (p - 1) - c‖ := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hyn : ‖(y : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq hp1 ?_
    have hne : ‖(y : PadicAlgCl p) ^ (p - 1) - c‖ ≠ ‖(c : PadicAlgCl p)‖ := by
      rw [hc]; exact hy.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel, hc, max_eq_right hy.le] at this
    exact this
  obtain ⟨β, hroot, hm⟩ := HenselianLocalRing.is_henselian (X ^ (p - 1) - C c)
    (monic_X_pow_sub_C c hp1) y (by
      rw [Valued.integer.mem_maximalIdeal_iff]
      simpa using hy) (by
      rw [Valued.integer.isUnit_iff_norm_eq_one, derivative_sub, derivative_C, sub_zero,
        derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      simp [norm_natCast_p_sub_one, hyn])
  have hβ : β ^ (p - 1) = c := by
    have := hroot.eq_zero
    simpa [sub_eq_zero] using this
  have hβn : ‖(β : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq hp1 ?_
    rw [← SubmonoidClass.coe_pow, hβ, hc]
  have hyβ : ‖(y : PadicAlgCl p) - β‖ < 1 := by
    rw [norm_sub_rev]
    simpa using Valued.integer.mem_maximalIdeal_iff.1 hm
  refine ⟨β, hβ, ?_⟩
  rw [← norm_pow_sub_pow_eq hβn hyβ, ← SubmonoidClass.coe_pow β, hβ]

/-! ## Reduction of `(p − 1)`-st roots of unity -/

/-- A `(p − 1)`-st root of unity is congruent mod `p` to an element of `𝔽_p`: its residue is fixed
by Frobenius, hence in `𝔽_p`, and `norm_pow_sub_pow_eq` with Fermat's `ℓ^{p−1} ≡ 1` upgrades the
congruence mod `𝔪` to one mod `p`. -/
theorem exists_zmod_norm_sub_le {η : 𝒪[PadicAlgCl p]} (hη : η ^ (p - 1) = 1) :
    ∃ l : ZMod p, ‖(η : PadicAlgCl p) - ((l.val : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hηn : ‖(η : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq hp1 ?_
    rw [← SubmonoidClass.coe_pow, hη, OneMemClass.coe_one, norm_one]
  have hfix : residue 𝒪[PadicAlgCl p] η ^ p = residue 𝒪[PadicAlgCl p] η := by
    have h : residue 𝒪[PadicAlgCl p] η ^ (p - 1 + 1) = residue 𝒪[PadicAlgCl p] η := by
      rw [pow_succ, ← map_pow, hη, map_one, one_mul]
    rwa [Nat.sub_add_cancel hp.out.one_le] at h
  have hbot := (Subfield.mem_bot_iff_pow_eq_self 𝓀[PadicAlgCl p] p).2 hfix
  rw [Subfield.bot_eq_of_zmod_algebra p] at hbot
  obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.1 hbot
  refine ⟨l, ?_⟩
  set ℓ : 𝒪[PadicAlgCl p] := ((l.val : ℕ) : 𝒪[PadicAlgCl p]) with hℓ
  have hres : residue 𝒪[PadicAlgCl p] ℓ = residue 𝒪[PadicAlgCl p] η := by
    rw [hℓ, residue_natCast_val, hl]
  have hlη := Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.1 hres
  have hkey := norm_pow_sub_pow_eq hηn hlη
  rw [← SubmonoidClass.coe_pow η, hη, OneMemClass.coe_one] at hkey
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [hℓ, ZMod.val_zero, Nat.cast_zero, ZeroMemClass.coe_zero, zero_sub, norm_neg, hηn] at hlη
    exact lt_irrefl 1 hlη
  have hferm : Ideal.Quotient.mk (pIdeal p) (ℓ ^ (p - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, hℓ, mk_natCast_val, ← map_pow, ZMod.pow_card_sub_one_eq_one hl0,
      map_one, sub_self]
  rw [mk_eq_zero_iff] at hferm
  have hcoe : ((l.val : ℕ) : PadicAlgCl p) = (ℓ : PadicAlgCl p) := by
    rw [hℓ, Subring.coe_natCast]
  rw [hcoe, norm_sub_rev, ← hkey]
  simpa using hferm

/-- **The reduction mod `p` of a `(p − 1)`-st root of unity**: the `l ∈ 𝔽_p` with `η ≡ l mod p`
(`norm_sub_redRoot_le`). It is `0` off the roots of unity. -/
noncomputable def redRoot (η : PadicAlgCl p) : ZMod p :=
  open Classical in
  if h : ∃ l : ZMod p, ‖η - ((l.val : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ then h.choose
  else 0

theorem norm_sub_redRoot_le {η : PadicAlgCl p} (hη : η ^ (p - 1) = 1) :
    ‖η - (((redRoot η).val : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hηO : η ∈ 𝒪[PadicAlgCl p] := by
    rw [Valued.integer.mem_iff, norm_eq_one_of_pow_eq hp1 (by rw [hη, norm_one])]
  have h : ∃ l : ZMod p, ‖η - ((l.val : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ :=
    exists_zmod_norm_sub_le (η := ⟨η, hηO⟩) (Subtype.ext (by simpa using hη))
  unfold redRoot
  split_ifs
  exact h.choose_spec

/-- In `O/p`, a `(p − 1)`-st root of unity is the scalar `redRoot η ∈ 𝔽_p`. -/
theorem mk_eq_algebraMap_redRoot {η : 𝒪[PadicAlgCl p]} (hη : η ^ (p - 1) = 1) :
    Ideal.Quotient.mk (pIdeal p) η =
      algebraMap (ZMod p) (WildPeriod p) (redRoot (η : PadicAlgCl p)) := by
  rw [← mk_natCast_val, mk_eq_mk_iff, Subring.coe_natCast]
  exact norm_sub_redRoot_le (η := (η : PadicAlgCl p)) (by
    rw [← SubmonoidClass.coe_pow, hη, OneMemClass.coe_one])

/-! ## `π = (−p)^{1/(p−1)}` and the period object -/

/-- `X^{p−1} + p` has a root in `O` (`ℚ̄_p` is algebraically closed). -/
theorem exists_pow_eq_neg_p : ∃ π : 𝒪[PadicAlgCl p], π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]) := by
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : PadicAlgCl p)) hp1
  have hzn : ‖z‖ ^ (p - 1) = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hz, norm_neg]
  have hz1 : ‖z‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg z) hp1.ne').1 ?_
    rw [hzn]
    exact norm_natCast_p_lt_one.le
  exact ⟨⟨z, Valued.integer.mem_iff.2 hz1⟩, Subtype.ext (by simpa using hz)⟩

section pi

variable {π : 𝒪[PadicAlgCl p]}

theorem norm_pi_pow (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    ‖(π : PadicAlgCl p)‖ ^ (p - 1) = ‖(p : PadicAlgCl p)‖ := by
  rw [← norm_pow, ← SubmonoidClass.coe_pow, hπ]
  simp

theorem norm_pi_pos (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    0 < ‖(π : PadicAlgCl p)‖ := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
  have := norm_pi_pow hπ
  rw [← h, zero_pow hp1] at this
  exact norm_natCast_p_pos.ne this

theorem norm_pi_lt_one (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    ‖(π : PadicAlgCl p)‖ < 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  by_contra h
  push Not at h
  have := one_le_pow₀ (n := p - 1) h
  rw [norm_pi_pow hπ] at this
  exact (norm_natCast_p_lt_one (p := p)).not_ge this

/-- `‖π^j z‖ ≤ ‖p‖` exactly when `‖z‖ ≤ ‖π‖^{p−1−j}`. -/
theorem norm_pi_pow_mul_le_iff (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {j : ℕ}
    (hj : j ≤ p - 1) (z : PadicAlgCl p) :
    ‖(π : PadicAlgCl p) ^ j * z‖ ≤ ‖(p : PadicAlgCl p)‖ ↔
      ‖z‖ ≤ ‖(π : PadicAlgCl p)‖ ^ (p - 1 - j) := by
  have hpos := pow_pos (norm_pi_pos hπ) j
  rw [← norm_pi_pow hπ, norm_mul, norm_pow, show p - 1 = j + (p - 1 - j) by omega, pow_add,
    Nat.add_sub_cancel_left]
  exact mul_le_mul_iff_right₀ hpos

theorem mk_pi_pow_eq_zero (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    Ideal.Quotient.mk (pIdeal p) π ^ (p - 1) = 0 := by
  rw [← map_pow, hπ, map_neg, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    neg_zero]

/-- **The wild period object**: `O_{ℚ̄_p}/p` with `Fil^i = π^i (O/p)` and
`φ_i(π^i y) = (−1)^i π^i y^p`, FLRankOne's `flPeriod` on the genuine ring. -/
noncomputable def wildPeriod (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p) :=
  GaloisSelmer.flPeriod (Ideal.Quotient.mk (pIdeal p) π) (mk_pi_pow_eq_zero hπ)

end pi

end TauTrack.FontaineLaffaille
