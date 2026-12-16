import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauTrack.LevelEleven.Dimension

/-!
# The genus of `X₀(N)` as area plus corner defects

The modular triangle has angles `π/2`, `π/3` and `0` at `i`, `ρ` and the cusp, so its area is
`π − π/2 − π/3 = π/6`. Two of them make a fundamental domain of `SL(2, ℤ)`, of area `π/3`. For a
finite-index subgroup `H ≤ SL(2, ℤ)` the curve `X(H)` is tiled by `2d` modular triangles, where
`d = [SL(2, ℤ) : ±H]`. Gauss–Bonnet for the orbifold `H∖ℍ` reads

`area / 2π = 2g − 2 + ε₂ (1 − 1/2) + ε₃ (1 − 1/3) + ε∞`,

where `ε₂` and `ε₃` count the elliptic points (the images of the square corner `i` and of the
hexagonal corner `ρ` that keep a cone angle `π` or `2π/3`) and `ε∞` counts the cusps. So the genus,
an integer, is the area in units of `4π` corrected at the corners:

`g = 1 + d/12 − ε₂/4 − ε₃/3 − ε∞/2`.

## Main results

* `covolume_map_sl2zToPSL2R`: the area of `X(H)` is `2d · π/6`, from the index and TauCeti's
  `ModularGroup.covolume_psl2zToPSL2RRange` (`π/3` at level one).
* `gaussBonnet_map_sl2zToPSL2R`: the Gauss–Bonnet identity above. It combines the area with
  TauCeti's signature area formula `Subgroup.IsCofinite.covolume_eq_two_pi_mul_signature` and the
  elliptic defect `Subgroup.finsum_mem_ellipticOrbits_map_sl2zToPSL2R`.
* `twelve_mul_genus_add_corners`, `genus_eq_area_sub_corners`: the genus formula, read off from
  Gauss–Bonnet. TauCeti proves the same formula through Riemann–Hurwitz
  (`Subgroup.genus_compactifiedQuotient_map_sl2zToPSL2R_eq`); here it comes from the area.
* `genus_X0`: for `Γ₀(N)`, with `ε₂` and `ε₃` the numbers of roots of `x² + 1` and `x² − x + 1`
  modulo `N` (TauCeti's `card_orderTwoElliptic_Gamma0`, `card_orderThreeElliptic_Gamma0`) and
  `ε∞ = ∑_{g ∣ N} φ(gcd(g, N/g))` (`card_cuspOrbit_Gamma0`).
* `genus_X0_prime`: for every prime `p`,
  `g(X₀(p)) = (p + 1)/12 − (1 + χ₄(p))/4 − (1 + (p/3))/3`.
* `genus_X0_prime_of_five_le`: for `p ≥ 5`, `ε₂ = 1 + (−4/p)` is `2` or `0` as `p ≡ 1` or
  `3 (mod 4)`, and `ε₃ = 1 + (−3/p)` is `2` or `0` as `p ≡ 1` or `2 (mod 3)`.
* `genus_X0_prime_eq_zero_iff`, `genus_X0_prime_eq_one_iff`: `X₀(p)` has genus `0` exactly for
  `p ∈ {2, 3, 5, 7, 13}` and genus `1` exactly for `p ∈ {11, 17, 19}`; the area bound
  `12 g ≥ p − 13` makes each a finite check.
* `genus_X0_eleven_eq_finrank_cuspForm`: at `p = 11` the genus is `dim S₂(Γ₀(11)) = 1`
  (`TauTrack.finrank_cuspForm_Γ₁₁`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Prop. 1.40 and
  1.43 (Shimura's genus formula).
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Theorem 3.1.1 and §3.9.
* Gauss–Bonnet for Fuchsian groups: S. Katok, *Fuchsian Groups*, §4.3.

No novelty is claimed.
-/

noncomputable section

open MulAction UpperHalfPlane MeasureTheory TauCeti TauCeti.RiemannSurface CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.Corners.Integers

/-- The number `ε₂(H)` of elliptic points of order `2` of `X(H)`: the images of the square
corner `i` whose stabiliser in the effective image of `H` has order `2`. -/
abbrev eps2 (H : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2}

/-- The number `ε₃(H)` of elliptic points of order `3` of `X(H)`: the images of the hexagonal
corner `ρ` whose stabiliser in the effective image of `H` has order `3`. -/
abbrev eps3 (H : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3}

/-- The number `ε∞(H)` of cusps of `X(H)`. -/
abbrev epsInf (H : Subgroup SL(2, ℤ)) : ℕ := Nat.card (H.map sl2zToPSL2R).CuspOrbit

/-- The modular curve `X(H)`: the compactified quotient of `ℍ` by the effective image of `H`. -/
abbrev XH (H : Subgroup SL(2, ℤ)) : Type := (H.map sl2zToPSL2R).CompactifiedQuotient

/-- The modular curve `X₀(N)`. -/
abbrev X0 (N : ℕ) : Type := XH (Gamma0 N)

section General

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- **The area of a modular curve.** `X(H)` is tiled by `d = [SL(2, ℤ) : ±H]` copies of the
fundamental domain of `SL(2, ℤ)` (area `π/3`), that is by `2d` modular triangles of area `π/6`. -/
theorem covolume_map_sl2zToPSL2R :
    covolume (H.map sl2zToPSL2R) ℍ =
      ENNReal.ofReal (2 * H.withCenter.index * (Real.pi / 6)) := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [covolume_eq_index_mul_covolume (α := ℍ) (μ := volume) h,
    ModularGroup.covolume_psl2zToPSL2RRange, ← Subgroup.relIndex, H.relIndex_map_sl2zToPSL2R,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- **Gauss–Bonnet for `X(H)`.** The area `2d · π/6` of `X(H)` equals `2π` times
`2g − 2 + ε₂(1 − 1/2) + ε₃(1 − 1/3) + ε∞`: the Euler characteristic of the closed surface
corrected by the cone angles `π` at the images of `i`, `2π/3` at the images of `ρ`, and `0` at
the cusps. -/
theorem gaussBonnet_map_sl2zToPSL2R :
    (2 * H.withCenter.index * (Real.pi / 6) : ℝ) =
      2 * Real.pi * (2 * (genus (XH H) : ℝ) - 2 +
        eps2 H * (1 - 1 / 2) + eps3 H * (1 - 1 / 3) + epsInf H) := by
  have hΓ := H.isCofinite_map_sl2zToPSL2R
  have hsig := hΓ.covolume_eq_two_pi_mul_signature
  have hpos := hΓ.two_mul_genus_compactifiedQuotient_sub_two_add_pos
  rw [covolume_map_sl2zToPSL2R, H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R] at hsig
  rw [H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R] at hpos
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (mul_nonneg (by positivity) hpos.le)] at hsig
  rw [hsig]
  ring

/-- **The genus of `X(H)` from Gauss–Bonnet**, in integral form:
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + d`. -/
theorem twelve_mul_genus_add_corners :
    12 * genus (XH H) + 3 * eps2 H + 4 * eps3 H + 6 * epsInf H = 12 + H.withCenter.index := by
  have h := gaussBonnet_map_sl2zToPSL2R H
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : Real.pi * (12 * (genus (XH H) : ℝ) + 3 * eps2 H + 4 * eps3 H + 6 * epsInf H) =
      Real.pi * (12 + H.withCenter.index) := by
    linear_combination (-3 : ℝ) * h
  have := mul_left_cancel₀ hπ key
  exact_mod_cast this

/-- **The genus of `X(H)` as area plus corner defects**:
`g = 1 + d/12 − ε₂/4 − ε₃/3 − ε∞/2`, with `d/12` the area in units of `4π`. -/
theorem genus_eq_area_sub_corners :
    (genus (XH H) : ℚ) =
      1 + H.withCenter.index / 12 - eps2 H / 4 - eps3 H / 3 - epsInf H / 2 := by
  have h : ((12 * genus (XH H) + 3 * eps2 H + 4 * eps3 H + 6 * epsInf H : ℕ) : ℚ) =
      ((12 + H.withCenter.index : ℕ) : ℚ) := congrArg _ (twelve_mul_genus_add_corners H)
  push_cast at h
  linarith

end General

/-! ### `X₀(N)` -/

section Gamma0

variable (N : ℕ) [NeZero N]

omit [NeZero N] in
theorem withCenter_index_Gamma0 : (Gamma0 N).withCenter.index = (Gamma0 N).index := by
  rw [le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 N).le_withCenter]

/-- **The genus of `X₀(N)`** (Shimura's genus formula): `g = 1 + μ/12 − ε₂/4 − ε₃/3 − ε∞/2`,
where `μ = [SL(2, ℤ) : Γ₀(N)]`, `ε₂` and `ε₃` are the numbers of roots of `x² + 1` and of
`x² − x + 1` modulo `N`, and `ε∞ = ∑_{g ∣ N} φ(gcd(g, N/g))`. Derived here from the area
(`genus_eq_area_sub_corners`). -/
theorem genus_X0 :
    (genus (X0 N) : ℚ) =
      1 + (Gamma0 N).index / 12 - Nat.card {x : ZMod N // x ^ 2 + 1 = 0} / 4 -
        Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} / 3 -
        ((∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) : ℕ) : ℚ) / 2 := by
  have h := genus_eq_area_sub_corners (Gamma0 N)
  rw [eps2, eps3, epsInf, card_orderTwoElliptic_Gamma0, card_orderThreeElliptic_Gamma0,
    card_cuspOrbit_Gamma0, withCenter_index_Gamma0] at h
  exact h

/-- **The area of `X₀(N)`**: `2μ` modular triangles of area `π/6`. -/
theorem covolume_X0 :
    covolume ((Gamma0 N).map sl2zToPSL2R) ℍ =
      ENNReal.ofReal (2 * (Gamma0 N).index * (Real.pi / 6)) := by
  rw [covolume_map_sl2zToPSL2R, withCenter_index_Gamma0]

end Gamma0

/-! ### Prime level -/

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

theorem card_sq_add_one_prime :
    (Nat.card {x : ZMod p // x ^ 2 + 1 = 0} : ℤ) = 1 + ZMod.χ₄ p := by
  have h4 : ¬ 4 ∣ p := by
    intro h4
    have h2 : 2 ∣ p := (dvd_trans (by norm_num) h4)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2
    subst this
    norm_num at h4
  rw [TauCeti.ZMod.natCard_sq_add_one_eq_zero]
  simp only [h4, ↓reduceIte, hp.out.primeFactors, Finset.prod_singleton]

theorem card_sq_sub_self_add_one_prime :
    (Nat.card {x : ZMod p // x ^ 2 - x + 1 = 0} : ℤ) = 1 + legendreSym 3 p := by
  have h9 : ¬ 9 ∣ p := by
    intro h9
    have h3 : 3 ∣ p := (dvd_trans (by norm_num) h9)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp h3
    subst this
    norm_num at h9
  rw [TauCeti.ZMod.natCard_sq_sub_self_add_one_eq_zero]
  simp only [h9, ↓reduceIte, hp.out.primeFactors, Finset.prod_singleton]

theorem epsInf_Gamma0_prime :
    (∑ g ∈ p.divisors, Nat.totient (Nat.gcd g (p / g))) = 2 := by
  rw [← card_cuspOrbit_Gamma0, card_cuspOrbit_Gamma0_of_prime]

/-- **The genus of `X₀(p)` for prime `p`**: `g = (p + 1)/12 − ε₂/4 − ε₃/3`, with
`ε₂ = 1 + χ₄(p)` and `ε₃ = 1 + (p/3)`. The area of `X₀(p)` is `(p + 1)` fundamental domains, and
the two cusps contribute `−1`, which cancels the `1` of `1 − ε∞/2`. -/
theorem genus_X0_prime :
    (genus (X0 p) : ℚ) =
      ((p : ℚ) + 1) / 12 - (1 + (ZMod.χ₄ p : ℚ)) / 4 - (1 + (legendreSym 3 p : ℚ)) / 3 := by
  have h := genus_X0 p
  have h2 : ((Nat.card {x : ZMod p // x ^ 2 + 1 = 0} : ℤ) : ℚ) = ((1 + ZMod.χ₄ p : ℤ) : ℚ) :=
    congrArg _ (card_sq_add_one_prime p)
  have h3 : ((Nat.card {x : ZMod p // x ^ 2 - x + 1 = 0} : ℤ) : ℚ) =
      ((1 + legendreSym 3 p : ℤ) : ℚ) := congrArg _ (card_sq_sub_self_add_one_prime p)
  push_cast at h2 h3
  rw [Gamma0_prime_index p hp.out, epsInf_Gamma0_prime p, h2, h3] at h
  rw [h]
  push_cast
  ring

/-- `χ₄(n)` by the residue of `n` modulo `4`. -/
theorem chi4_nat (n : ℕ) :
    ZMod.χ₄ n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 :=
  ZMod.χ₄_nat_eq_if_mod_four n

/-- `(n/3)` by the residue of `n` modulo `3`. -/
theorem legendreSym_three_nat (n : ℕ) :
    legendreSym 3 n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  rw [legendreSym.mod]
  push_cast
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · have h' : (n : ℤ) % 3 = 0 := by omega
    rw [h', legendreSym.at_zero, ite_eq_left h]
  · have h' : (n : ℤ) % 3 = 1 := by omega
    rw [h', legendreSym.at_one, ite_eq_right (by omega), ite_eq_left h]
  · have h' : (n : ℤ) % 3 = 2 := by omega
    rw [h', ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

theorem chi4_of_five_le (h5 : 5 ≤ p) :
    (ZMod.χ₄ p : ℤ) = if p % 4 = 1 then 1 else -1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h <;> omega
  rw [chi4_nat, ite_eq_right (by omega)]

theorem legendreSym_three_of_five_le (h5 : 5 ≤ p) :
    legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.out.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  rw [legendreSym_three_nat, ite_eq_right h3]

/-- **The genus of `X₀(p)`, `p ≥ 5`, by the corners.** `ε₂ = 1 + (−4/p)` is `2` when
`p ≡ 1 (mod 4)` (the square corner `i` splits into two elliptic points) and `0` otherwise, and
`ε₃ = 1 + (−3/p)` is `2` when `p ≡ 1 (mod 3)` (the hexagonal corner `ρ` splits) and `0`
otherwise. -/
theorem genus_X0_prime_of_five_le (h5 : 5 ≤ p) :
    (genus (X0 p) : ℚ) =
      ((p : ℚ) + 1) / 12 - (if p % 4 = 1 then 2 else 0) / 4 -
        (if p % 3 = 1 then 2 else 0) / 3 := by
  rw [genus_X0_prime, chi4_of_five_le p h5, legendreSym_three_of_five_le p h5]
  split_ifs <;> push_cast <;> ring

/-- `12 g(X₀(p)) = p + 1 − 3 ε₂ − 4 ε₃` with `ε₂ = 1 + χ₄(p)`, `ε₃ = 1 + (p/3)`, in integers. -/
theorem twelve_mul_genus_X0_prime :
    (12 * genus (X0 p) : ℤ) = p + 1 - 3 * (1 + ZMod.χ₄ p) - 4 * (1 + legendreSym 3 p) := by
  have h := genus_X0_prime p
  have h' : ((12 * genus (X0 p) : ℤ) : ℚ) =
      ((p + 1 - 3 * (1 + ZMod.χ₄ p) - 4 * (1 + legendreSym 3 p) : ℤ) : ℚ) := by
    push_cast
    rw [h]
    ring
  exact_mod_cast h'

theorem chi4_mem (n : ℕ) : ZMod.χ₄ n = 0 ∨ ZMod.χ₄ n = 1 ∨ ZMod.χ₄ n = -1 := by
  rw [chi4_nat]
  split_ifs <;> simp

theorem legendreSym_three_mem (n : ℕ) :
    legendreSym 3 n = 0 ∨ legendreSym 3 n = 1 ∨ legendreSym 3 n = -1 := by
  rw [legendreSym_three_nat]
  split_ifs <;> simp

/-- **The area bound.** The corners subtract at most `3·2 + 4·2 = 14` from `p + 1`, so
`12 g(X₀(p)) ≥ p − 13`. -/
theorem sub_thirteen_le_twelve_mul_genus_X0_prime :
    (p : ℤ) - 13 ≤ 12 * genus (X0 p) := by
  rw [twelve_mul_genus_X0_prime]
  rcases chi4_mem p with h | h | h <;> rcases legendreSym_three_mem p with h' | h' | h' <;>
    rw [h, h'] <;> omega

/-- `12 g(X₀(p))` with the two corner symbols evaluated by residues. -/
theorem twelve_mul_genus_X0_prime_residues :
    (12 * genus (X0 p) : ℤ) = p + 1 -
      3 * (1 + if p % 2 = 0 then 0 else if p % 4 = 1 then 1 else -1) -
      4 * (1 + if p % 3 = 0 then 0 else if p % 3 = 1 then 1 else -1) := by
  rw [twelve_mul_genus_X0_prime, chi4_nat, legendreSym_three_nat]

end Prime

/-- **The genus-zero primes.** `X₀(p)` has genus `0` exactly for `p = 2, 3, 5, 7, 13`. By the area
bound, `g = 0` forces `p ≤ 13`; the remaining primes are checked by the corner count. -/
theorem genus_X0_prime_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] :
    genus (X0 p) = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  have h := twelve_mul_genus_X0_prime_residues p
  have hb := sub_thirteen_le_twelve_mul_genus_X0_prime p
  have hp2 := hp.out.two_le
  constructor
  · intro h0
    rw [h0] at hb
    have hp13 : p ≤ 13 := by omega
    have hpp := hp.out
    interval_cases p <;> first | (exfalso; norm_num at hpp; done) | (norm_num at h ⊢; try omega)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num at h <;> omega

/-- **The genus-one primes.** `X₀(p)` has genus `1` exactly for `p = 11, 17, 19`, the levels of
`11a`, `17a` and `19a`. -/
theorem genus_X0_prime_eq_one_iff (p : ℕ) [hp : Fact p.Prime] :
    genus (X0 p) = 1 ↔ p = 11 ∨ p = 17 ∨ p = 19 := by
  have h := twelve_mul_genus_X0_prime_residues p
  have hb := sub_thirteen_le_twelve_mul_genus_X0_prime p
  have hp2 := hp.out.two_le
  constructor
  · intro h1
    rw [h1] at hb
    have hp25 : p ≤ 25 := by omega
    have hpp := hp.out
    interval_cases p <;> first | (exfalso; norm_num at hpp; done) | (norm_num at h ⊢; try omega)
  · rintro (rfl | rfl | rfl) <;> norm_num at h <;> omega

/-- The genus of `X₀(37)` is `2`, of `X₀(389)` is `32`, and of `X₀(5077)` is `422`. -/
theorem genus_X0_37_389_5077 :
    genus (X0 37) = 2 ∧ genus (X0 389) = 32 ∧ genus (X0 5077) = 422 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5077) := ⟨by norm_num⟩
  have h37 := twelve_mul_genus_X0_prime_residues 37
  have h389 := twelve_mul_genus_X0_prime_residues 389
  have h5077 := twelve_mul_genus_X0_prime_residues 5077
  norm_num at h37 h389 h5077
  omega

end TauTrack.Corners.Integers

namespace TauTrack.Corners.Integers

/-- **At level `11` the genus is the dimension of the weight-two cusp forms**:
`g(X₀(11)) = dim S₂(Γ₀(11)) = 1`, with the dimension from `TauTrack.finrank_cuspForm_Γ₁₁`. -/
theorem genus_X0_eleven_eq_finrank_cuspForm :
    genus (X0 11) = Module.finrank ℂ (CuspForm TauTrack.Γ₁₁ 2) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [TauTrack.finrank_cuspForm_Γ₁₁]
  exact (genus_X0_prime_eq_one_iff 11).mpr (Or.inl rfl)

end TauTrack.Corners.Integers
