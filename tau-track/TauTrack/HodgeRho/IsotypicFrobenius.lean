module

public import TauTrack.HodgeRho.InertiaInvariants
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.GrossHeightPrime

/-!
# The `χ_ℓ²`-isotypic part of `⋀⁴ V` is the Tate span: one split Frobenius

`V = V_ℓ(E_i)² × V_ℓ(E_ρ)²` as in FourfoldGalois. FourfoldGalois computed the Tate classes inside
the span of the Tate (balanced) monomials of a CM eigenbasis. Here one element of `Gal(ℚ̄/K)`,
`K = ℚ(ζ₁₂)`, with the eigenvalues of a Frobenius at a prime split in `K`, shows that the whole
`χ_ℓ²`-isotypic part of `⋀⁴ V` lies in that span.

## Arithmetic

`Frob4 c₀ c₁ c₂ c₃ p a a'`: `c₀ c₁ = c₂ c₃ = p`, `c₀ + c₁ = a`, `c₂ + c₃ = a'`, with `a² ≠ 4p`,
`a'² ≠ 4p`, `a ≠ ±a'`. Then `c₀² ≠ p` (`Frob4.sq0`, …), `c_t c_s ≠ ±p` for `t ∈ {0, 1}`,
`s ∈ {2, 3}` (`Frob4.mix02`, `Frob4.neg02`, …), and each of the `16` unbalanced exponent patterns
`c₀^{n₀} c₁^{n₁} c₂^{n₂} c₃^{n₃} = p²` (`n_t ≤ 2`, `Σ n_t = 4`) is impossible (`Frob4.bad_…`,
certificates by polynomial division modulo `c₀c₁ − p`, `c₂c₃ − p`). `Frob4.bal4`: **a monomial
eigenvalue equals `p²` only on balanced monomials** (`n₀ = n₁`, `n₂ = n₃`); `Frob4.bal2`: equals
`p` only on balanced monomials of degree `2`.

## Linear algebra

`mem_range_of_eigen`: if `G` is diagonal in the basis, `⋀ⁿG x = μ x`, and every monomial with
eigenvalue `μ` lies in `𝒯`, then `x` lies in the span of the monomials of `𝒯`.

## The genuine statement

`SplitFrob ℓ ξ k σ p a a'`: `σ ∈ Gal(ℚ̄/K)`, `χ_ℓ(σ) = p`, and `ρ_i(σ)² = a ρ_i(σ) − p`,
`ρ_ρ(σ)² = a' ρ_ρ(σ) − p` on the Tate modules: the shape of an arithmetic Frobenius at a prime
`p` split in `K` with traces `a = a_p(E_i)`, `a' = a_p(E_ρ)`. `Nondeg p a a'`: `p ≠ 0`,
`a² ≠ 4p`, `a'² ≠ 4p`, `a ≠ ±a'`. At `p = 13`: `a = 6`, `a' = 5` (`nondeg_13`); at `p = 37`:
`a = −2`, `a' = 11` (`nondeg_37`).

* `isotypic4_eq`: **for every `F` with `σ ∈ Gal(ℚ̄/F)`, the `χ_ℓ²`-isotypic part of `⋀⁴ V` for
  `Gal(ℚ̄/F)` is FourfoldGalois' `tate4Classes F`**; `isotypic2_eq` for `⋀²` and `χ_ℓ`.
* `finrank_isotypic4`: **its rank is `18, 14, 14, 12, 11` over `K, ℚ(i), ℚ(ρ), ℚ(√3), ℚ`**, and
  `finrank_isotypic2`: `8, 7, 7, 6, 6`, given one such `σ` with `Nondeg`. These are the pole
  orders of STRUCTURES 1.169's `L(H⁴(A), s)` at `s = 3` (`ζ(s − 2)^11` over `ℚ`).

LocalFrobenius supplies `σ` (an arithmetic Frobenius at `13`, or at `37` when `ℓ = 13`) and states
the counts without hypotheses.

Classical sources: Deuring (1953) and Shimura–Taniyama (1961) for Frobenius as the CM element `π`;
Tate (1965) and Pohlmann (1968) for the Tate conjecture on CM abelian varieties.
-/

@[expose] public section

open Module

namespace TauTrack.HodgeRho.IsotypicFrobenius

open FourfoldClasses WedgeMonomial CMEigenbasis InertiaInvariants

/-! ### Arithmetic of the eigenvalues -/

section Arithmetic

variable {k : Type*} [Field k]

/-- **Frobenius data**: two pairs of roots of `X² − aX + p` and `X² − a'X + p`, nondegenerate. -/
structure Frob4 (c0 c1 c2 c3 p a a' : k) : Prop where
  h01 : c0 * c1 = p
  h23 : c2 * c3 = p
  s01 : c0 + c1 = a
  s23 : c2 + c3 = a'
  hp : p ≠ 0
  hd : a ^ 2 ≠ 4 * p
  hd' : a' ^ 2 ≠ 4 * p
  hne : a ≠ a'
  hne' : a ≠ -a'

variable {x y z w p a a' : k}

theorem ne_zero_of_mul_eq (hxy : x * y = p) (hp : p ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hp (by rw [← hxy, zero_mul])

theorem sq_ne (hxy : x * y = p) (hs : x + y = a) (hp : p ≠ 0) (hd : a ^ 2 ≠ 4 * p) :
    x ^ 2 ≠ p := by
  intro h
  have hx := ne_zero_of_mul_eq hxy hp
  have e : x * (x - y) = 0 := by linear_combination h - hxy
  have hxy' : x - y = 0 := (mul_eq_zero.mp e).resolve_left hx
  exact hd (by linear_combination -(x + y + a) * hs + (x - y) * hxy' + 4 * hxy)

theorem mix_ne (hxy : x * y = p) (hs : x + y = a) (hzw : z * w = p) (hs' : z + w = a')
    (hp : p ≠ 0) (hne : a ≠ a') : x * z ≠ p := by
  intro h
  have hx := ne_zero_of_mul_eq hxy hp
  have hzy : z = y := mul_left_cancel₀ hx (h.trans hxy.symm)
  have e : (a' - a) * y = 0 := by
    linear_combination y * hs - hxy - y * hs' + hzw - (w - y) * hzy
  rcases mul_eq_zero.mp e with h1 | h1
  · exact hne (sub_eq_zero.mp h1).symm
  · exact ne_zero_of_mul_eq (by rw [mul_comm]; exact hxy) hp h1

theorem neg_ne (hxy : x * y = p) (hs : x + y = a) (hzw : z * w = p) (hs' : z + w = a')
    (hp : p ≠ 0) (hne : a ≠ -a') : x * z ≠ -p := by
  intro h
  have hx := ne_zero_of_mul_eq hxy hp
  have hzy : z + y = 0 :=
    (mul_eq_zero.mp (by linear_combination h + hxy : x * (z + y) = 0)).resolve_left hx
  have e : (a + a') * y = 0 := by
    linear_combination z * hs' - hzw - (z - y - a') * hzy - y * hs + hxy
  rcases mul_eq_zero.mp e with h1 | h1
  · exact hne (eq_neg_of_add_eq_zero_left h1)
  · exact ne_zero_of_mul_eq (by rw [mul_comm]; exact hxy) hp h1

variable {c0 c1 c2 c3 : k}

namespace Frob4

variable (hF : Frob4 c0 c1 c2 c3 p a a')
include hF

theorem h10 : c1 * c0 = p := by rw [mul_comm]; exact hF.h01
theorem h32 : c3 * c2 = p := by rw [mul_comm]; exact hF.h23
theorem s10 : c1 + c0 = a := by rw [add_comm]; exact hF.s01
theorem s32 : c3 + c2 = a' := by rw [add_comm]; exact hF.s23

theorem sq0 : c0 ^ 2 ≠ p := sq_ne hF.h01 hF.s01 hF.hp hF.hd
theorem sq1 : c1 ^ 2 ≠ p := sq_ne hF.h10 hF.s10 hF.hp hF.hd
theorem sq2 : c2 ^ 2 ≠ p := sq_ne hF.h23 hF.s23 hF.hp hF.hd'
theorem sq3 : c3 ^ 2 ≠ p := sq_ne hF.h32 hF.s32 hF.hp hF.hd'

theorem mix02 : c0 * c2 ≠ p := mix_ne hF.h01 hF.s01 hF.h23 hF.s23 hF.hp hF.hne
theorem mix03 : c0 * c3 ≠ p := mix_ne hF.h01 hF.s01 hF.h32 hF.s32 hF.hp hF.hne
theorem mix12 : c1 * c2 ≠ p := mix_ne hF.h10 hF.s10 hF.h23 hF.s23 hF.hp hF.hne
theorem mix13 : c1 * c3 ≠ p := mix_ne hF.h10 hF.s10 hF.h32 hF.s32 hF.hp hF.hne

theorem neg02 : c0 * c2 ≠ -p := neg_ne hF.h01 hF.s01 hF.h23 hF.s23 hF.hp hF.hne'
theorem neg03 : c0 * c3 ≠ -p := neg_ne hF.h01 hF.s01 hF.h32 hF.s32 hF.hp hF.hne'
theorem neg12 : c1 * c2 ≠ -p := neg_ne hF.h10 hF.s10 hF.h23 hF.s23 hF.hp hF.hne'
theorem neg13 : c1 * c3 ≠ -p := neg_ne hF.h10 hF.s10 hF.h32 hF.s32 hF.hp hF.hne'

end Frob4

/-! #### The unbalanced patterns -/

theorem Frob4.bad_0112 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 1 * c2 ^ 1 * c3 ^ 2 = p ^ 2) : False := by
  have e : p ^ 1 * (c1 * c3 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c1*c3) * hF.h23
  exact hF.mix13 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0121 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 1 * c2 ^ 2 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c1 * c2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c1*c2) * hF.h23
  exact hF.mix12 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0202 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 2 * c2 ^ 0 * c3 ^ 2 = p ^ 2) : False := by
  have e : p ^ 0 * ((c1 * c3 - p) * (c1 * c3 + p)) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)) with h | h
  · exact hF.mix13 (sub_eq_zero.mp h)
  · exact hF.neg13 (eq_neg_of_add_eq_zero_left h)

theorem Frob4.bad_0211 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 2 * c2 ^ 1 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c1 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c1^2) * hF.h23
  exact hF.sq1 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0220 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 2 * c2 ^ 2 * c3 ^ 0 = p ^ 2) : False := by
  have e : p ^ 0 * ((c1 * c2 - p) * (c1 * c2 + p)) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)) with h | h
  · exact hF.mix12 (sub_eq_zero.mp h)
  · exact hF.neg12 (eq_neg_of_add_eq_zero_left h)

theorem Frob4.bad_1012 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 0 * c2 ^ 1 * c3 ^ 2 = p ^ 2) : False := by
  have e : p ^ 1 * (c0 * c3 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c0*c3) * hF.h23
  exact hF.mix03 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1021 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 0 * c2 ^ 2 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c0 * c2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c0*c2) * hF.h23
  exact hF.mix02 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1102 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 1 * c2 ^ 0 * c3 ^ 2 = p ^ 2) : False := by
  have e : p ^ 1 * (c3 ^ 2 - p) = 0 := by
    linear_combination hM - (c3^2) * hF.h01 - (0) * hF.h23
  exact hF.sq3 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1120 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 1 * c2 ^ 2 * c3 ^ 0 = p ^ 2) : False := by
  have e : p ^ 1 * (c2 ^ 2 - p) = 0 := by
    linear_combination hM - (c2^2) * hF.h01 - (0) * hF.h23
  exact hF.sq2 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1201 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 2 * c2 ^ 0 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c1 * c3 - p) = 0 := by
    linear_combination hM - (c1*c3) * hF.h01 - (0) * hF.h23
  exact hF.mix13 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1210 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 2 * c2 ^ 1 * c3 ^ 0 = p ^ 2) : False := by
  have e : p ^ 1 * (c1 * c2 - p) = 0 := by
    linear_combination hM - (c1*c2) * hF.h01 - (0) * hF.h23
  exact hF.mix12 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_2002 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 0 * c2 ^ 0 * c3 ^ 2 = p ^ 2) : False := by
  have e : p ^ 0 * ((c0 * c3 - p) * (c0 * c3 + p)) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)) with h | h
  · exact hF.mix03 (sub_eq_zero.mp h)
  · exact hF.neg03 (eq_neg_of_add_eq_zero_left h)

theorem Frob4.bad_2011 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 0 * c2 ^ 1 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c0 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (c0^2) * hF.h23
  exact hF.sq0 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_2020 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 0 * c2 ^ 2 * c3 ^ 0 = p ^ 2) : False := by
  have e : p ^ 0 * ((c0 * c2 - p) * (c0 * c2 + p)) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)) with h | h
  · exact hF.mix02 (sub_eq_zero.mp h)
  · exact hF.neg02 (eq_neg_of_add_eq_zero_left h)

theorem Frob4.bad_2101 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 1 * c2 ^ 0 * c3 ^ 1 = p ^ 2) : False := by
  have e : p ^ 1 * (c0 * c3 - p) = 0 := by
    linear_combination hM - (c0*c3) * hF.h01 - (0) * hF.h23
  exact hF.mix03 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_2110 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 1 * c2 ^ 1 * c3 ^ 0 = p ^ 2) : False := by
  have e : p ^ 1 * (c0 * c2 - p) = 0 := by
    linear_combination hM - (c0*c2) * hF.h01 - (0) * hF.h23
  exact hF.mix02 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0002 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 0 * c2 ^ 0 * c3 ^ 2 = p ^ 1) : False := by
  have e : p ^ 0 * (c3 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.sq3 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0020 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 0 * c2 ^ 2 * c3 ^ 0 = p ^ 1) : False := by
  have e : p ^ 0 * (c2 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.sq2 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0101 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 1 * c2 ^ 0 * c3 ^ 1 = p ^ 1) : False := by
  have e : p ^ 0 * (c1 * c3 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.mix13 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0110 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 1 * c2 ^ 1 * c3 ^ 0 = p ^ 1) : False := by
  have e : p ^ 0 * (c1 * c2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.mix12 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_0200 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 0 * c1 ^ 2 * c2 ^ 0 * c3 ^ 0 = p ^ 1) : False := by
  have e : p ^ 0 * (c1 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.sq1 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1001 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 0 * c2 ^ 0 * c3 ^ 1 = p ^ 1) : False := by
  have e : p ^ 0 * (c0 * c3 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.mix03 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_1010 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 1 * c1 ^ 0 * c2 ^ 1 * c3 ^ 0 = p ^ 1) : False := by
  have e : p ^ 0 * (c0 * c2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.mix02 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

theorem Frob4.bad_2000 (hF : Frob4 c0 c1 c2 c3 p a a')
    (hM : c0 ^ 2 * c1 ^ 0 * c2 ^ 0 * c3 ^ 0 = p ^ 1) : False := by
  have e : p ^ 0 * (c0 ^ 2 - p) = 0 := by
    linear_combination hM - (0) * hF.h01 - (0) * hF.h23
  exact hF.sq0 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hF.hp)))

/-- **Only balanced monomials of degree `4` have eigenvalue `p²`.** -/
theorem Frob4.bal4 (hF : Frob4 c0 c1 c2 c3 p a a') {n0 n1 n2 n3 : ℕ} (h0 : n0 ≤ 2) (h1 : n1 ≤ 2)
    (h2 : n2 ≤ 2) (h3 : n3 ≤ 2) (hs : n0 + n1 + n2 + n3 = 4)
    (hM : c0 ^ n0 * c1 ^ n1 * c2 ^ n2 * c3 ^ n3 = p ^ 2) : n0 = n1 ∧ n2 = n3 := by
  interval_cases n0 <;> interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;>
    first
    | omega
    | exact (hF.bad_0112 hM).elim
    | exact (hF.bad_0121 hM).elim
    | exact (hF.bad_0202 hM).elim
    | exact (hF.bad_0211 hM).elim
    | exact (hF.bad_0220 hM).elim
    | exact (hF.bad_1012 hM).elim
    | exact (hF.bad_1021 hM).elim
    | exact (hF.bad_1102 hM).elim
    | exact (hF.bad_1120 hM).elim
    | exact (hF.bad_1201 hM).elim
    | exact (hF.bad_1210 hM).elim
    | exact (hF.bad_2002 hM).elim
    | exact (hF.bad_2011 hM).elim
    | exact (hF.bad_2020 hM).elim
    | exact (hF.bad_2101 hM).elim
    | exact (hF.bad_2110 hM).elim

/-- **Only balanced monomials of degree `2` have eigenvalue `p`.** -/
theorem Frob4.bal2 (hF : Frob4 c0 c1 c2 c3 p a a') {n0 n1 n2 n3 : ℕ} (h0 : n0 ≤ 2) (h1 : n1 ≤ 2)
    (h2 : n2 ≤ 2) (h3 : n3 ≤ 2) (hs : n0 + n1 + n2 + n3 = 2)
    (hM : c0 ^ n0 * c1 ^ n1 * c2 ^ n2 * c3 ^ n3 = p ^ 1) : n0 = n1 ∧ n2 = n3 := by
  interval_cases n0 <;> interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;>
    first
    | omega
    | exact (hF.bad_0002 hM).elim
    | exact (hF.bad_0020 hM).elim
    | exact (hF.bad_0101 hM).elim
    | exact (hF.bad_0110 hM).elim
    | exact (hF.bad_0200 hM).elim
    | exact (hF.bad_1001 hM).elim
    | exact (hF.bad_1010 hM).elim
    | exact (hF.bad_2000 hM).elim

end Arithmetic

/-! ### A diagonal map on `⋀ⁿ` -/

/-- The monomials of degree `n`. -/
def allN (n : ℕ) : Finset (Finset (Fin 8)) := Finset.univ.powersetCard n

theorem card_of_mem_allN {n : ℕ} {S : Finset (Fin 8)} (h : S ∈ allN n) : S.card = n :=
  (Finset.mem_powersetCard.mp h).2

section Eigen

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (b : Basis (Fin 8) k V)

/-- **The monomials of degree `n` span `⋀ⁿ V`.** -/
theorem powN_le_range (n : ℕ) : ⋀[k]^n V ≤ LinearMap.range (coords b (allN n)) := by
  intro x hx
  have e := congrArg Subtype.val ((b.exteriorPower n).sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at e
  rw [← e]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
  have hs : s.1.card = n := Set.powersetCard.mem_iff.mp s.2
  have hm : s.1 ∈ allN n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  refine ⟨Pi.single ⟨s.1, hm⟩ 1, ?_⟩
  rw [coords_single b ⟨s.1, hm⟩, mono_eq_basis b _ hs]

variable {b}

theorem map_mono_diag {G : V →ₗ[k] V} {c : Fin 4 → k} (hG : ∀ j, G (b j) = c (cl j) • b j)
    (S : Finset (Fin 8)) :
    ExteriorAlgebra.map G (mono b S) = (∏ j ∈ S, c (cl j)) • mono b S := by
  have hG' (j : Fin 8) : G (b j) = c (cl j) • b (FourfoldClasses.flip (false, false) j) := by
    rw [flip_zero]
    exact hG j
  rw [map_mono (c := fun j ↦ c (cl j)) hG', pairSign_zero, flipSet_zero, Int.cast_one, one_mul]

/-- **An eigenvector of a diagonal map lies in the span of the monomials with that eigenvalue.** -/
theorem mem_range_of_eigen {n : ℕ} {𝒯 : Finset (Finset (Fin 8))} {G : V →ₗ[k] V}
    {c : Fin 4 → k} (hG : ∀ j, G (b j) = c (cl j) • b j) {μ : k}
    (hgood : ∀ S ∈ allN n, ∏ j ∈ S, c (cl j) = μ → S ∈ 𝒯) {x : ExteriorAlgebra k V}
    (hx : x ∈ ⋀[k]^n V) (hfix : ExteriorAlgebra.map G x = μ • x) :
    x ∈ LinearMap.range (coords b 𝒯) := by
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp (powN_le_range b n hx)
  have hinj := coords_injective b (n := n) (fun S hS ↦ card_of_mem_allN hS)
  have e : coords b (allN n) (fun U ↦ (∏ j ∈ (U : Finset (Fin 8)), c (cl j)) * f U) =
      coords b (allN n) (μ • f) := by
    rw [map_smul, ← hfix, coords_apply, coords_apply, map_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [map_smul, map_mono_diag hG, smul_smul, mul_comm]
  have hf (U : allN n) : (∏ j ∈ (U : Finset (Fin 8)), c (cl j)) * f U = μ * f U :=
    congrFun (hinj e) U
  rw [coords_apply]
  refine Submodule.sum_mem _ fun U _ ↦ ?_
  by_cases hU : (U : Finset (Fin 8)) ∈ 𝒯
  · exact Submodule.smul_mem _ _ ⟨Pi.single ⟨U, hU⟩ 1, coords_single b ⟨U, hU⟩⟩
  · have h1 : ∏ j ∈ (U : Finset (Fin 8)), c (cl j) ≠ μ := fun h ↦ hU (hgood U U.2 h)
    have h2 : (∏ j ∈ (U : Finset (Fin 8)), c (cl j) - μ) * f U = 0 := by
      linear_combination hf U
    rw [(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1), zero_smul]
    exact zero_mem _

end Eigen

theorem cnt_facts4 : ∀ S ∈ allN 4, cnt S 0 ≤ 2 ∧ cnt S 1 ≤ 2 ∧ cnt S 2 ≤ 2 ∧ cnt S 3 ≤ 2 ∧
    cnt S 0 + cnt S 1 + cnt S 2 + cnt S 3 = 4 := by
  decide +kernel

theorem cnt_facts2 : ∀ S ∈ allN 2, cnt S 0 ≤ 2 ∧ cnt S 1 ≤ 2 ∧ cnt S 2 ≤ 2 ∧ cnt S 3 ≤ 2 ∧
    cnt S 0 + cnt S 1 + cnt S 2 + cnt S 3 = 2 := by
  decide +kernel

theorem tate4_of_bal : ∀ S ∈ allN 4, cnt S 0 = cnt S 1 → cnt S 2 = cnt S 3 → S ∈ tate4 := by
  decide +kernel

theorem tate2_of_bal : ∀ S ∈ allN 2, cnt S 0 = cnt S 1 → cnt S 2 = cnt S 3 → S ∈ tate2 := by
  decide +kernel

/-! ### Frobenius at a split prime -/

/-- **Nondegenerate traces**: `p ≠ 0`, `a² ≠ 4p`, `a'² ≠ 4p`, `a ≠ ±a'`. -/
structure Nondeg (p a a' : ℤ) : Prop where
  hp : p ≠ 0
  hd : a ^ 2 ≠ 4 * p
  hd' : a' ^ 2 ≠ 4 * p
  hne : a ≠ a'
  hne' : a ≠ -a'

/-- At `13`: `a₁₃(E_i) = 6` (`13 = 3² + 2²`) and `a₁₃(E_ρ) = 5` (`13 = N(4 + 3ρ)`). -/
theorem nondeg_13 : Nondeg 13 6 5 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- At `37`: `a₃₇(E_i) = −2` (`37 = 1² + 6²`) and `a₃₇(E_ρ) = 11` (`4 · 37 = 11² + 27`). -/
theorem nondeg_37 : Nondeg 37 (-2) 11 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

section Roots

variable {k : Type*} [Field k] {x y a p : k}

theorem root_of_quadratic {W : Type*} [AddCommGroup W] [Module k W] {e : Basis (Fin 2) k W}
    {g : W →ₗ[k] W} {c : Fin 2 → k} (hg : ∀ t, g (e t) = c t • e (sw false t))
    (hq : g * g = a • g - p • 1) (t : Fin 2) : c t ^ 2 - a * c t + p = 0 := by
  have h := LinearMap.congr_fun hq (e t)
  have ht : g (e t) = c t • e t := by simpa [sw] using hg t
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, ht, map_smul] at h
  have h' : (c t ^ 2 - a * c t + p) • e t = 0 := by
    linear_combination (norm := module) h
  exact (smul_eq_zero.mp h').resolve_right (e.ne_zero t)

theorem add_eq_of_roots (h0 : x ^ 2 - a * x + p = 0) (h1 : y ^ 2 - a * y + p = 0)
    (hxy : x * y = p) (hd : a ^ 2 ≠ 4 * p) (hp : p ≠ 0) : x + y = a := by
  have e : (x - y) * (x + y - a) = 0 := by linear_combination h0 - h1
  rcases mul_eq_zero.mp e with h | h
  · exfalso
    have hx2 : x ^ 2 = p := by linear_combination hxy + x * h
    have hax : a * x = 2 * p := by linear_combination -h0 + hx2
    have hp' : p * (a ^ 2 - 4 * p) = 0 := by
      linear_combination (a * x + 2 * p) * hax - a ^ 2 * hx2
    exact hd (sub_eq_zero.mp ((mul_eq_zero.mp hp').resolve_left hp))
  · linear_combination h

end Roots

section Genuine

open FourfoldGalois

local notation "Qbar" => AlgebraicClosure ℚ

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] [CharZero k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)}
  {er : Basis (Fin 2) k (Vr ℓ k)}

variable (ℓ k ξ) in
/-- **A Frobenius at a prime `p` split in `K`, with traces `a`, `a'`**: `σ ∈ Gal(ℚ̄/K)`,
`χ_ℓ(σ) = p`, `ρ_i(σ)² = a ρ_i(σ) − p` and `ρ_ρ(σ)² = a' ρ_ρ(σ) − p` on the Tate modules. -/
structure SplitFrob (σ : Qbar ≃ₐ[ℚ] Qbar) (p a a' : ℤ) : Prop where
  mem : σ ∈ ΓK ξ
  chi : chiK ℓ k σ = p
  frobI : rhoI ℓ k σ * rhoI ℓ k σ = (a : k) • rhoI ℓ k σ - (p : k) • 1
  frobR : rhoR ℓ k σ * rhoR ℓ k σ = (a' : k) • rhoR ℓ k σ - (p : k) • 1

/-- **A split Frobenius is diagonal in the eigenbasis, with `Frob4` eigenvalues.** -/
theorem diag_of_splitFrob (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) {σ : Qbar ≃ₐ[ℚ] Qbar} {p a a' : ℤ}
    (hS : SplitFrob ℓ ξ k σ p a a') (hN : Nondeg p a a') :
    ∃ c : Fin 4 → k, (∀ j, galV ℓ k σ (basis8 ei er j) = c (cl j) • basis8 ei er j) ∧
      Frob4 (c 0) (c 1) (c 2) (c 3) (p : k) a a' := by
  have hm1 : (move (expo hξ σ)).1 = false := (fixes_iota_iff hξ σ).mp hS.mem.1
  have hm2 : (move (expo hξ σ)).2 = false := (fixes_zeta_iff hξ σ).mp hS.mem.2
  obtain ⟨ci, hci, hci'⟩ := pair_mono hei (ne_neg_of_sq hli) _ (rhoI_mul_cmI ℓ hξ k σ li)
  obtain ⟨cr, hcr, hcr'⟩ :=
    pair_mono her (other_root_ne hlr).symm _ (rhoR_mul_cmR ℓ hξ k σ lr)
  rw [hm1] at hci hci'
  rw [hm2] at hcr hcr'
  have hp : (p : k) ≠ 0 := by exact_mod_cast hN.hp
  have hd : (a : k) ^ 2 ≠ 4 * p := by exact_mod_cast hN.hd
  have hd' : (a' : k) ^ 2 ≠ 4 * p := by exact_mod_cast hN.hd'
  have hne : (a : k) ≠ a' := by exact_mod_cast hN.hne
  have hne' : (a : k) ≠ -a' := by exact_mod_cast hN.hne'
  have h01 : ci 0 * ci 1 = p := by rw [hci', det_rhoI, hS.chi]; simp [sgnB]
  have h23 : cr 0 * cr 1 = p := by rw [hcr', det_rhoR, hS.chi]; simp [sgnB]
  have s01 := add_eq_of_roots (root_of_quadratic hci hS.frobI 0)
    (root_of_quadratic hci hS.frobI 1) h01 hd hp
  have s23 := add_eq_of_roots (root_of_quadratic hcr hS.frobR 0)
    (root_of_quadratic hcr hS.frobR 1) h23 hd' hp
  refine ⟨![ci 0, ci 1, cr 0, cr 1], fun j ↦ ?_, ⟨h01, h23, s01, s23, hp, hd, hd', hne, hne'⟩⟩
  rw [galV, map4_basis8 hci hcr j, flip_zero]

/-- **The `χ_ℓ²`-isotypic part of `⋀⁴ V` for `Gal(ℚ̄/F)` is the Tate span's classes**, for every
`F` with a split Frobenius in `Gal(ℚ̄/F)`. -/
theorem isotypic4_eq (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) {σ : Qbar ≃ₐ[ℚ] Qbar} {p a a' : ℤ}
    (hS : SplitFrob ℓ ξ k σ p a a') (hN : Nondeg p a a') {ΓF : Set (Qbar ≃ₐ[ℚ] Qbar)}
    (hσ : σ ∈ ΓF) :
    ⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 ΓF = tate4Classes ei er ΓF := by
  refine le_antisymm (fun x hx ↦ ⟨?_, hx.2⟩) (fun x hx ↦ ⟨tate4Classes_le ΓF hx, hx.2⟩)
  obtain ⟨c, hc, hF⟩ := diag_of_splitFrob hli hlr hei her hS hN
  have hfix := (mem_twistFixed.mp hx.2) σ hσ
  rw [hS.chi] at hfix
  refine mem_range_of_eigen hc (fun S hS4 hM ↦ ?_) hx.1 hfix
  rw [prod_cl] at hM
  obtain ⟨h0, h1, h2, h3, hsum⟩ := cnt_facts4 S hS4
  obtain ⟨e1, e2⟩ := hF.bal4 h0 h1 h2 h3 hsum hM
  exact tate4_of_bal S hS4 e1 e2

/-- **The `χ_ℓ`-isotypic part of `⋀² V` is the span of the divisor classes.** -/
theorem isotypic2_eq (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) {σ : Qbar ≃ₐ[ℚ] Qbar} {p a a' : ℤ}
    (hS : SplitFrob ℓ ξ k σ p a a') (hN : Nondeg p a a') {ΓF : Set (Qbar ≃ₐ[ℚ] Qbar)}
    (hσ : σ ∈ ΓF) :
    ⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 ΓF = tate2Classes ei er ΓF := by
  refine le_antisymm (fun x hx ↦ ⟨?_, hx.2⟩) (fun x hx ↦ ⟨tate2Classes_le ΓF hx, hx.2⟩)
  obtain ⟨c, hc, hF⟩ := diag_of_splitFrob hli hlr hei her hS hN
  have hfix := (mem_twistFixed.mp hx.2) σ hσ
  rw [hS.chi] at hfix
  refine mem_range_of_eigen hc (fun S hS2 hM ↦ ?_) hx.1 hfix
  rw [prod_cl] at hM
  obtain ⟨h0, h1, h2, h3, hsum⟩ := cnt_facts2 S hS2
  obtain ⟨e1, e2⟩ := hF.bal2 h0 h1 h2 h3 hsum hM
  exact tate2_of_bal S hS2 e1 e2

theorem mem_Γ_of_mem_ΓK {σ : Qbar ≃ₐ[ℚ] Qbar} (h : σ ∈ ΓK ξ) :
    σ ∈ ΓI ξ ∧ σ ∈ ΓR ξ ∧ σ ∈ ΓS ξ ∧ σ ∈ ΓQ := by
  refine ⟨h.1, h.2, ?_, trivial⟩
  change σ (ξ ^ 3 * (1 + 2 * ξ ^ 4)) = ξ ^ 3 * (1 + 2 * ξ ^ 4)
  rw [map_mul, map_add, map_mul, h.1, h.2, map_one, map_ofNat]

/-- **The Tate conjecture count for `H⁴(E_i² × E_ρ²)`, `ℓ`-adically**: given a split Frobenius
with nondegenerate traces, the `χ_ℓ²`-isotypic part of `⋀⁴ V` for `Gal(ℚ̄/F)` has rank
`18, 14, 14, 12, 11` over `F = K, ℚ(i), ℚ(ρ), ℚ(√3), ℚ`. -/
theorem finrank_isotypic4 (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) {σ : Qbar ≃ₐ[ℚ] Qbar} {p a a' : ℤ}
    (hS : SplitFrob ℓ ξ k σ p a a') (hN : Nondeg p a a') :
    finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓK ξ)) = 18 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓI ξ)) = 14 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓR ξ)) = 14 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓS ξ)) = 12 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 ΓQ) = 11 := by
  obtain ⟨hI, hR, hS', hQ⟩ := mem_Γ_of_mem_ΓK hS.mem
  have e {ΓF : Set (Qbar ≃ₐ[ℚ] Qbar)} (h : σ ∈ ΓF) :=
    isotypic4_eq hli hlr hei her hS hN h
  rw [e hS.mem, e hI, e hR, e hS', e hQ]
  exact finrank_tate4Classes hli hlr hei her

/-- **The divisor count, `ℓ`-adically**: `8, 7, 7, 6, 6`. -/
theorem finrank_isotypic2 (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) {σ : Qbar ≃ₐ[ℚ] Qbar} {p a a' : ℤ}
    (hS : SplitFrob ℓ ξ k σ p a a') (hN : Nondeg p a a') :
    finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓK ξ)) = 8 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓI ξ)) = 7 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓR ξ)) = 7 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓS ξ)) = 6 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 ΓQ) = 6 := by
  obtain ⟨hI, hR, hS', hQ⟩ := mem_Γ_of_mem_ΓK hS.mem
  have e {ΓF : Set (Qbar ≃ₐ[ℚ] Qbar)} (h : σ ∈ ΓF) :=
    isotypic2_eq hli hlr hei her hS hN h
  rw [e hS.mem, e hI, e hR, e hS', e hQ]
  exact finrank_tate2Classes hli hlr hei her

end Genuine

end TauTrack.HodgeRho.IsotypicFrobenius
