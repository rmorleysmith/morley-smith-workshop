module

public import TauTrack.BSDLadder.Newform389
public import TauTrack.BSDLadder.X0ThirtySevenShells
public import TauTrack.Szpiro.CartierHasse
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.GrossZagier.RankinSelbergOne

/-!
# `X₀(389)` and 389a1: the integral series of the parametrization, and the identity to `q²⁰`

Let `θₖ = Σ rₖ(2m) qᵐ ∈ ℤ⟦q⟧` be the theta series of the lattices `Lₖ` of `Newform389Data.lean`
(`thetaZ389`), `φ = Σ vₖθₖ = 2f` (`phiZ`, with coefficients `R m`), and

* `F = Σ cᵢⱼ θᵢθⱼ = 4q² − 8q⁴ − 4q⁵ + ⋯` (`F389`, 82 terms `cF`),
* `G = Σ dᵢⱼ θᵢθⱼ = 4 + 8q + 8q² + 8q³ + ⋯` (`G389`, 88 terms `cG`),

integer combinations, with coefficients in `[−5, 5]`, of products of the theta series of the 14
lattices with `vₖ ≠ 0`. With `θ = q d/dq` put `h = F·θG − G·θF` (`hint389`) and
`I = 4G³ + 4G²F − 8GF² + F³` (`inner389`).

* `Rel389`: **the identity `4h² = φ²·F·I` in `ℤ⟦q⟧`**, i.e. `H² = f²F(4G³ + 4G²F − 8GF² + F³)`:
  for `x = G/F` and `2y + 1 = H/(F²f)` this is the curve `(2y + 1)² = 4x³ + 4x² − 8x + 1`, that
  is `y² + y = x³ + x² − 2x` (389a1), and `θx = f·(2y + 1)`.
* `Coeffs389`: the same identity for the coefficients `q⁰, …, q⁶⁵⁰`, the Sturm bound of
  `M₂₀(Γ₀(389))`. `X0ThreeEightyNineCurve.rel389_of_coeffs`: `Coeffs389 → Rel389`.
* `coeffs389_le_20`: **the identity for `q⁰, …, q²⁰`**, by the kernel (witness for `Coeffs389`).
* `shell_k`, `agree_theta_k`: the shells `rₖ(2m)`, `m ≤ 20`, of the 14 lattices (boxes for
  `Q ≤ 40`); `tF_spec`, …, `tR_spec`: the product tables.
* `coeff_zero_F389`, `coeff_one_F389`, `coeff_two_F389`, `constantCoeff_G389`, `coeff_zero_phiZ`,
  `coeff_one_phiZ`: `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2q + ⋯`.

`F` and `G` were found by exact linear algebra on the 54-dimensional span of the products `θᵢθⱼ`
(scripts; `Traces389Feasibility.lean` §3): they are a short integral solution of
`q²G = A·F` for `A = q²x`; the identity was checked by exact arithmetic up to `q⁷¹⁹` `[script]`.

## The named input

`Coeffs389`: `coeff n (4h²) = coeff n (φ²·F·I)` for `n ≤ 650`. True: the identity holds for all
`n` because it is the equation of 389a1 pulled back by the modular parametrization of degree 40
(`[memory]`), and it was checked up to `q⁷¹⁹` by exact arithmetic (`[script]`). It does not
contain any conclusion about Frobenius traces or `L`-functions: it is a finite statement about
representation numbers of 14 quaternary forms. Witness: `coeffs389_le_20`. What remains is a
finite kernel computation (`Traces389Feasibility.lean` §5).

Classical sources: M. Eichler (1955) and A. Pizer (1980) for the theta series of the maximal order
of level 389; D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28
(1985) for the degree 40; J. Buhler, B. Gross, D. Zagier, Math. Comp. 44 (1985) for 389a1
(`[memory]`). Template: `X0ThirtySevenCurve.lean` (level 37).

Lane D of the 8 Dec 2026 push, round 5.

**Update (14 Dec 2026).** The named inputs of the 389a1 strand are theorems: `coeffs389 : Coeffs389`,
`rel389`, `traces389` and the rank clause `analyticOrderNatAt_eq_finrank_389a1` with no hypothesis are in
`BSDLadder/Coeffs389/Proof.lean` (Kronecker certificate to `q⁶⁵⁰`). The conditional statements of this file
are kept as stated; they are the steps of that proof.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.X0ThreeEightyNine

open TauTrack.S52 TauTrack.BSDLadder.Newform389 TauTrack.BSDLadder.X0ThirtySeven

/-! ## The integral series -/

/-- `θₖ` with integer coefficients: `Σ rₖ(2m) qᵐ`. -/
noncomputable def thetaZ389 (k : ℕ) : ℤ⟦X⟧ := mk fun m ↦ (rep (Gs k) (2 * m) : ℤ)

/-- `φ = Σ vₖθₖ = 2f`, with coefficients `R m`. -/
noncomputable def phiZ : ℤ⟦X⟧ := mk fun m ↦ R m

/-- `Σ c θᵢθⱼ` over a list of triples `(i, j, c)`. -/
noncomputable def pairSum (l : List (ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2.2 * (thetaZ389 t.1 * thetaZ389 t.2.1)).sum

/-- The 82 terms `(i, j, cᵢⱼ)` of `F`. -/
def cF : List (ℕ × ℕ × ℤ) := [(0, 0, -1), (0, 1, 2), (0, 2, -1), (0, 4, -2), (0, 5, 1), (0, 8, -2),
    (0, 9, -1), (0, 11, 1), (0, 13, 2), (0, 15, -1), (0, 20, 3), (1, 1, -2), (1, 4, 1), (1, 6, 2),
    (1, 8, 4), (1, 9, -1), (1, 11, 1), (1, 13, -2), (1, 14, -5), (1, 15, 2), (1, 17, 3),
    (1, 20, -5), (2, 2, 1), (2, 5, 3), (2, 6, -1), (2, 8, -1), (2, 11, -3), (2, 13, 3), (2, 15, 1),
    (2, 17, -1), (2, 20, 4), (4, 6, 1), (4, 8, -2), (4, 9, 1), (4, 13, 1), (4, 14, 3), (4, 15, -1),
    (4, 17, -2), (5, 5, -2), (5, 6, -2), (5, 8, 1), (5, 9, -1), (5, 13, -1), (5, 14, 5),
    (5, 17, -1), (5, 20, 1), (6, 8, -1), (6, 9, 2), (6, 11, -4), (6, 13, 2), (6, 14, -1),
    (6, 15, 2), (6, 17, -3), (6, 20, -1), (8, 9, 3), (8, 13, -3), (8, 14, 1), (8, 15, -2),
    (8, 17, -1), (8, 20, 1), (9, 9, 1), (9, 11, 4), (9, 13, 1), (9, 14, -2), (9, 17, 1),
    (9, 20, -5), (11, 13, -3), (11, 15, 2), (11, 17, 3), (11, 20, -1), (13, 13, -3), (13, 14, 3),
    (13, 17, 1), (13, 20, -2), (14, 14, 3), (14, 15, -3), (14, 17, -1), (14, 20, -2), (15, 17, 1),
    (15, 20, -1), (17, 17, 1), (20, 20, 1)]

/-- The 88 terms `(i, j, dᵢⱼ)` of `G`. -/
def cG : List (ℕ × ℕ × ℤ) := [(0, 1, -2), (0, 2, 5), (0, 4, -1), (0, 6, -1), (0, 8, 1), (0, 13, -1),
    (0, 14, 2), (0, 15, 2), (0, 17, -2), (0, 20, 1), (1, 2, -1), (1, 4, 1), (1, 5, 4), (1, 6, -1),
    (1, 8, 1), (1, 9, -1), (1, 11, -1), (1, 13, -2), (1, 15, 3), (1, 17, -3), (2, 2, 1), (2, 5, -1),
    (2, 6, -4), (2, 8, -1), (2, 9, 4), (2, 11, 1), (2, 13, 3), (2, 14, -2), (2, 15, -3), (2, 17, 2),
    (2, 20, 1), (4, 4, -2), (4, 5, 3), (4, 6, -1), (4, 8, 2), (4, 9, 1), (4, 11, -3), (4, 14, 2),
    (4, 15, 1), (4, 17, -1), (5, 5, -2), (5, 6, 1), (5, 8, -1), (5, 9, 1), (5, 11, -3), (5, 13, -5),
    (5, 15, -2), (5, 17, 2), (5, 20, 3), (6, 6, 1), (6, 8, 4), (6, 9, -3), (6, 11, 1), (6, 13, -4),
    (6, 14, 1), (6, 15, -3), (6, 17, 3), (6, 20, -3), (8, 8, 2), (8, 9, 1), (8, 11, -3), (8, 13, 2),
    (8, 14, -1), (8, 15, 1), (8, 17, 3), (8, 20, 1), (9, 11, 1), (9, 13, -3), (9, 14, 1),
    (9, 15, -5), (9, 20, 3), (11, 13, 2), (11, 14, 1), (11, 15, 2), (11, 17, 1), (11, 20, 1),
    (13, 13, -2), (13, 14, 1), (13, 15, -2), (13, 20, -1), (14, 14, -1), (14, 20, -1), (15, 15, 1),
    (15, 17, -1), (15, 20, 3), (17, 17, 3), (17, 20, -2), (20, 20, -2)]

/-- `F = 4q² − 8q⁴ − ⋯`, of weight 4. -/
noncomputable def F389 : ℤ⟦X⟧ := pairSum cF

/-- `G = 4 + 8q + ⋯`, of weight 4; `x = G/F`. -/
noncomputable def G389 : ℤ⟦X⟧ := pairSum cG

/-- `h = F·θG − G·θF` (weight 10): `θx = h/F²`. -/
noncomputable def hint389 : ℤ⟦X⟧ :=
  F389 * Szpiro.Cartier.theta G389 - G389 * Szpiro.Cartier.theta F389

/-- `I = 4G³ + 4G²F − 8GF² + F³`. -/
noncomputable def inner389 : ℤ⟦X⟧ :=
  4 * G389 ^ 3 + 4 * G389 ^ 2 * F389 - 8 * G389 * F389 ^ 2 + F389 ^ 3

/-- **The weight-20 identity** `4h² = φ²·F·I` in `ℤ⟦q⟧`. -/
def Rel389 : Prop := 4 * hint389 ^ 2 = phiZ ^ 2 * (F389 * inner389)

/-- **The named input**: the weight-20 identity for the coefficients `q⁰, …, q⁶⁵⁰`. -/
def Coeffs389 : Prop :=
  ∀ n ≤ 650, coeff n (4 * hint389 ^ 2) = coeff n (phiZ ^ 2 * (F389 * inner389))

/-! ## Agreement with tables -/

/-- `A` has the coefficients `a` up to `q^N`. -/
def AgreeTo (N : ℕ) (A : ℤ⟦X⟧) (a : ℕ → ℤ) : Prop := ∀ n ≤ N, coeff n A = a n

namespace AgreeTo

variable {N : ℕ} {A B : ℤ⟦X⟧} {a b : ℕ → ℤ}

theorem mul (hA : AgreeTo N A a) (hB : AgreeTo N B b) : AgreeTo N (A * B) (cv a b) := by
  intro n hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (hi'.trans hn), hB (n - i) ((Nat.sub_le n i).trans hn)]

theorem theta (hA : AgreeTo N A a) : AgreeTo N (Szpiro.Cartier.theta A) (th a) := by
  intro n hn
  rw [Szpiro.Cartier.coeff_theta, hA n hn, th]

theorem congr (hA : AgreeTo N A a) (h : ∀ n ≤ N, a n = b n) : AgreeTo N A b :=
  fun n hn ↦ (hA n hn).trans (h n hn)

end AgreeTo

/-! ## The shells `rₖ(2m)`, `m ≤ 20` -/

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 0`. -/
def sh0 : List ℕ := [1, 2, 0, 0, 2, 0, 4, 0, 4, 2, 0, 0, 4, 0, 0, 0, 2, 0, 6, 8, 0]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 1`. -/
def sh1 : List ℕ := [1, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 4, 2, 0, 0, 4, 0, 4, 0, 0]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 2`. -/
def sh2 : List ℕ := [1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 4, 4, 0, 0, 0, 8, 4, 2, 0, 4]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 4`. -/
def sh4 : List ℕ := [1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 2, 4, 0, 0, 0, 2, 4, 0, 4]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 5`. -/
def sh5 : List ℕ := [1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 6`. -/
def sh6 : List ℕ := [1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 4, 2, 0, 0, 4, 2, 2]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 8`. -/
def sh8 : List ℕ := [1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 9`. -/
def sh9 : List ℕ := [1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 11`. -/
def sh11 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 4, 2, 4, 0, 0, 2, 2]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 13`. -/
def sh13 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 4, 2, 0, 0, 2, 2, 4, 2, 2]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 14`. -/
def sh14 : List ℕ := [1, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 4]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 15`. -/
def sh15 : List ℕ := [1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 2, 0, 2, 2, 2, 2, 0, 0, 4]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 17`. -/
def sh17 : List ℕ := [1, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 6]

/-- `rₖ(2m)`, `m ≤ 20`, for `k = 20`. -/
def sh20 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 8, 6, 0, 2, 0, 0, 4]

/-- The shells, indexed by the lattice (empty off the support of `v`). -/
def shAll : List (List ℕ) :=
  [sh0, sh1, sh2, [], sh4, sh5, sh6, [], sh8, sh9, [], sh11, [], sh13, sh14, sh15, [], sh17, [],
    [], sh20, []]

/-- The shells of `Lₖ`. -/
def sh (k : ℕ) : List ℕ := shAll.getD k []

/-- The support of `v`. -/
def S14 : List ℕ := [0, 1, 2, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 20]

/-- A shell table read off a box large enough for `Q ≤ 40`. -/
theorem agree_of_shell (c : Gram389) {k : ℕ} (hk : Gs k = c.G) (b0 b1 b2 b3 : ℕ)
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 40 * c.A 0 0 < 389 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 40 * c.A 1 1 < 389 * ((b1 : ℤ) + 1) ^ 2) (h2 : 40 * c.A 2 2 < 389 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : 40 * c.A 3 3 < 389 * ((b3 : ℤ) + 1) ^ 2)
    (hs : ∀ m : ℕ, m < 21 → shellCount c.G b0 b1 b2 b3 (2 * (m : ℤ)) = (sh k).getD m 0) :
    AgreeTo 20 (thetaZ389 k) (zN (sh k)) := by
  intro n hn
  have hn' : 2 * (n : ℤ) ≤ 40 := by omega
  have hle (i : Fin 4) : 2 * (n : ℤ) * c.A i i ≤ 40 * c.A i i :=
    mul_le_mul_of_nonneg_right hn' (hA i)
  rw [thetaZ389, coeff_mk, hk, c.rep_eq_shellCount _ b0 b1 b2 b3 ((hle 0).trans_lt h0)
    ((hle 1).trans_lt h1) ((hle 2).trans_lt h2) ((hle 3).trans_lt h3), hs n (by omega), zN]

theorem shell_0 : ∀ m : ℕ, m < 21 →
    shellCount L0.G 4 1 1 0 (2 * (m : ℤ)) = (sh 0).getD m 0 := by
  decide +kernel

theorem agree_theta_0 : AgreeTo 20 (thetaZ389 0) (zN (sh 0)) :=
  agree_of_shell L0 rfl 4 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_0

theorem shell_1 : ∀ m : ℕ, m < 21 →
    shellCount L1.G 3 2 0 0 (2 * (m : ℤ)) = (sh 1).getD m 0 := by
  decide +kernel

theorem agree_theta_1 : AgreeTo 20 (thetaZ389 1) (zN (sh 1)) :=
  agree_of_shell L1 rfl 3 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_1

theorem shell_2 : ∀ m : ℕ, m < 21 →
    shellCount L2.G 3 1 1 0 (2 * (m : ℤ)) = (sh 2).getD m 0 := by
  decide +kernel

theorem agree_theta_2 : AgreeTo 20 (thetaZ389 2) (zN (sh 2)) :=
  agree_of_shell L2 rfl 3 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_2

theorem shell_4 : ∀ m : ℕ, m < 21 →
    shellCount L4.G 2 1 1 0 (2 * (m : ℤ)) = (sh 4).getD m 0 := by
  decide +kernel

theorem agree_theta_4 : AgreeTo 20 (thetaZ389 4) (zN (sh 4)) :=
  agree_of_shell L4 rfl 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_4

theorem shell_5 : ∀ m : ℕ, m < 21 →
    shellCount L5.G 2 1 1 0 (2 * (m : ℤ)) = (sh 5).getD m 0 := by
  decide +kernel

theorem agree_theta_5 : AgreeTo 20 (thetaZ389 5) (zN (sh 5)) :=
  agree_of_shell L5 rfl 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_5

theorem shell_6 : ∀ m : ℕ, m < 21 →
    shellCount L6.G 1 1 1 1 (2 * (m : ℤ)) = (sh 6).getD m 0 := by
  decide +kernel

theorem agree_theta_6 : AgreeTo 20 (thetaZ389 6) (zN (sh 6)) :=
  agree_of_shell L6 rfl 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_6

theorem shell_8 : ∀ m : ℕ, m < 21 →
    shellCount L8.G 2 1 1 0 (2 * (m : ℤ)) = (sh 8).getD m 0 := by
  decide +kernel

theorem agree_theta_8 : AgreeTo 20 (thetaZ389 8) (zN (sh 8)) :=
  agree_of_shell L8 rfl 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_8

theorem shell_9 : ∀ m : ℕ, m < 21 →
    shellCount L9.G 2 1 1 1 (2 * (m : ℤ)) = (sh 9).getD m 0 := by
  decide +kernel

theorem agree_theta_9 : AgreeTo 20 (thetaZ389 9) (zN (sh 9)) :=
  agree_of_shell L9 rfl 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_9

theorem shell_11 : ∀ m : ℕ, m < 21 →
    shellCount L11.G 1 1 1 1 (2 * (m : ℤ)) = (sh 11).getD m 0 := by
  decide +kernel

theorem agree_theta_11 : AgreeTo 20 (thetaZ389 11) (zN (sh 11)) :=
  agree_of_shell L11 rfl 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_11

theorem shell_13 : ∀ m : ℕ, m < 21 →
    shellCount L13.G 1 1 1 1 (2 * (m : ℤ)) = (sh 13).getD m 0 := by
  decide +kernel

theorem agree_theta_13 : AgreeTo 20 (thetaZ389 13) (zN (sh 13)) :=
  agree_of_shell L13 rfl 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_13

theorem shell_14 : ∀ m : ℕ, m < 21 →
    shellCount L14.G 2 1 1 1 (2 * (m : ℤ)) = (sh 14).getD m 0 := by
  decide +kernel

theorem agree_theta_14 : AgreeTo 20 (thetaZ389 14) (zN (sh 14)) :=
  agree_of_shell L14 rfl 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_14

theorem shell_15 : ∀ m : ℕ, m < 21 →
    shellCount L15.G 2 1 1 1 (2 * (m : ℤ)) = (sh 15).getD m 0 := by
  decide +kernel

theorem agree_theta_15 : AgreeTo 20 (thetaZ389 15) (zN (sh 15)) :=
  agree_of_shell L15 rfl 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_15

theorem shell_17 : ∀ m : ℕ, m < 21 →
    shellCount L17.G 2 1 1 1 (2 * (m : ℤ)) = (sh 17).getD m 0 := by
  decide +kernel

theorem agree_theta_17 : AgreeTo 20 (thetaZ389 17) (zN (sh 17)) :=
  agree_of_shell L17 rfl 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_17

theorem shell_20 : ∀ m : ℕ, m < 21 →
    shellCount L20.G 1 1 1 1 (2 * (m : ℤ)) = (sh 20).getD m 0 := by
  decide +kernel

theorem agree_theta_20 : AgreeTo 20 (thetaZ389 20) (zN (sh 20)) :=
  agree_of_shell L20 rfl 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    shell_20

/-! ## Tables -/

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tF : List ℤ := [0, 0, 4, 0, -8, -4, 4, 4, 0, 0, -4, -12, -8, 8, 4, 12, 36, 28, -16, -8, -8]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tG : List ℤ := [4, 8, 8, 8, 16, 12, 16, 44, 52, 32, 52, 56, 32, 48, 84, 64, 112, 136, 136, 160,
    184]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tPhi : List ℤ := [0, 2, -4, -4, 4, -6, 8, -10, 0, 2, 12, -8, -8, -6, 20, 12, -8, -12, -4, 10,
    -12]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tH : List ℤ := [0, 0, -32, -32, 128, 304, 288, 32, 0, 592, 896, 352, 1152, 1600, -512, -1152,
    -800, -6096, -6048, -2512, -8608]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tHH : List ℤ := [0, 0, 0, 0, 1024, 2048, -7168, -27648, -21504, 57344, 164096, 145408, 7168,
    90112, 494080, 799744, 993280, 1476608, 2003200, 1891328, 899072]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tP2 : List ℤ := [0, 0, 4, -16, 0, 48, -40, 48, -40, -32, 188, -144, 40, -208, 276, 16, 120,
    -608, 188, 112, 512]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tG2 : List ℤ := [16, 64, 128, 192, 320, 480, 640, 1056, 1824, 2432, 3120, 4416, 5472, 6304,
    8880, 11776, 13584, 17248, 22304, 24992, 30032]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tF2 : List ℤ := [0, 0, 0, 0, 16, 0, -64, -32, 96, 96, -48, -96, -48, -64, 16, 288, 224, -96, 0,
    0, -688]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tIn : List ℤ := [256, 1536, 4864, 10752, 19456, 32768, 55616, 93184, 151936, 244544, 383680,
    570560, 816320, 1154688, 1624832, 2252288, 3081856, 4201472, 5664768, 7414592, 9600832]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tFIn : List ℤ := [0, 0, 1024, 6144, 17408, 29696, 33792, 32768, 49408, 95232, 151552, 209920,
    260096, 201728, -34304, -296960, -438784, -659456, -1230336, -2068480, -3301120]

/-- A coefficient table, `q⁰, …, q²⁰`. -/
def tR : List ℤ := [0, 0, 0, 0, 4096, 8192, -28672, -110592, -86016, 229376, 656384, 581632, 28672,
    360448, 1976320, 3198976, 3973120, 5906432, 8012800, 7565312, 3596288]


theorem agree_theta {k : ℕ} (hk : k ∈ S14) : AgreeTo 20 (thetaZ389 k) (zN (sh k)) := by
  simp only [S14, List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hk
  exacts [agree_theta_0, agree_theta_1, agree_theta_2, agree_theta_4, agree_theta_5,
    agree_theta_6, agree_theta_8, agree_theta_9, agree_theta_11, agree_theta_13, agree_theta_14,
    agree_theta_15, agree_theta_17, agree_theta_20]

/-! ## The product sums -/

/-- The coefficients of `Σ c θᵢθⱼ` from the shell tables. -/
def pairC (l : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (l.map fun t ↦ t.2.2 * cv (zN (sh t.1)) (zN (sh t.2.1)) n).sum

theorem agree_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ∈ S14 ∧ t.2.1 ∈ S14) :
    AgreeTo 20 (pairSum l) (pairC l) := by
  induction l with
  | nil =>
    intro n _
    simp [pairSum, pairC]
  | cons t l ih =>
    intro n hn
    have ht := hl t List.mem_cons_self
    have h := ((agree_theta ht.1).mul (agree_theta ht.2)) n hn
    have hr := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) n hn
    simp only [pairSum, pairC, List.map_cons, List.sum_cons, map_add, coeff_C_mul] at hr ⊢
    rw [h, hr]

theorem cF_mem : ∀ t ∈ cF, t.1 ∈ S14 ∧ t.2.1 ∈ S14 := by decide +kernel

theorem cG_mem : ∀ t ∈ cG, t.1 ∈ S14 ∧ t.2.1 ∈ S14 := by decide +kernel

theorem tF_spec : ∀ n ≤ 20, pairC cF n = zT tF n := by decide +kernel

theorem tG_spec : ∀ n ≤ 20, pairC cG n = zT tG n := by decide +kernel

theorem tPhi_spec : ∀ n ≤ 20, ∑ k ∈ Finset.range 22, vv k * zN (sh k) n = zT tPhi n := by
  decide +kernel

theorem tH_spec : ∀ n ≤ 20,
    cv (zT tF) (th (zT tG)) n - cv (zT tG) (th (zT tF)) n = zT tH n := by
  decide +kernel

theorem tHH_spec : ∀ n ≤ 20, cv (zT tH) (zT tH) n = zT tHH n := by decide +kernel

theorem tP2_spec : ∀ n ≤ 20, cv (zT tPhi) (zT tPhi) n = zT tP2 n := by decide +kernel

theorem tG2_spec : ∀ n ≤ 20, cv (zT tG) (zT tG) n = zT tG2 n := by decide +kernel

theorem tF2_spec : ∀ n ≤ 20, cv (zT tF) (zT tF) n = zT tF2 n := by decide +kernel

theorem tIn_spec : ∀ n ≤ 20, 4 * cv (zT tG2) (zT tG) n + 4 * cv (zT tG2) (zT tF) n -
    8 * cv (zT tG) (zT tF2) n + cv (zT tF2) (zT tF) n = zT tIn n := by
  decide +kernel

theorem tFIn_spec : ∀ n ≤ 20, cv (zT tF) (zT tIn) n = zT tFIn n := by decide +kernel

theorem tR_spec : ∀ n ≤ 20, cv (zT tP2) (zT tFIn) n = zT tR n := by decide +kernel

theorem table20 : ∀ n ≤ 20, 4 * zT tHH n = zT tR n := by decide +kernel

/-! ## The series up to `q²⁰` -/

theorem agree_F389 : AgreeTo 20 F389 (zT tF) := (agree_pairSum cF cF_mem).congr tF_spec

theorem agree_G389 : AgreeTo 20 G389 (zT tG) := (agree_pairSum cG cG_mem).congr tG_spec

theorem agree_phiZ : AgreeTo 20 phiZ (zT tPhi) := by
  intro n hn
  rw [phiZ, coeff_mk, R, ← tPhi_spec n hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk22 : k < 22 := Finset.mem_range.mp hk
  by_cases hS : k ∈ S14
  · have h := agree_theta hS n hn
    rw [thetaZ389, coeff_mk] at h
    rw [h]
  · have hv : vv k = 0 := by
      interval_cases k <;> first | rfl | exact absurd (by decide) hS
    rw [hv, zero_mul, zero_mul]

theorem agree_hint389 : AgreeTo 20 hint389 (zT tH) := by
  intro n hn
  rw [hint389, map_sub, (agree_F389.mul agree_G389.theta) n hn,
    (agree_G389.mul agree_F389.theta) n hn, tH_spec n hn]

theorem agree_inner389 : AgreeTo 20 inner389 (zT tIn) := by
  intro n hn
  have hG2 := (agree_G389.mul agree_G389).congr tG2_spec
  have hF2 := (agree_F389.mul agree_F389).congr tF2_spec
  have e : inner389 = 4 * (G389 * G389 * G389) + 4 * (G389 * G389 * F389) -
      8 * (G389 * (F389 * F389)) + F389 * F389 * F389 := by
    rw [inner389]
    ring
  rw [e, map_add, map_sub, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
    (hG2.mul agree_G389) n hn, (hG2.mul agree_F389) n hn, (agree_G389.mul hF2) n hn,
    (hF2.mul agree_F389) n hn, tIn_spec n hn]

/-- **Witness for `Coeffs389`**: the weight-20 identity for `q⁰, …, q²⁰`. -/
theorem coeffs389_le_20 :
    ∀ n ≤ 20, coeff n (4 * hint389 ^ 2) = coeff n (phiZ ^ 2 * (F389 * inner389)) := by
  intro n hn
  have hL := ((agree_hint389.mul agree_hint389).congr tHH_spec) n hn
  have hP2 := (agree_phiZ.mul agree_phiZ).congr tP2_spec
  have hFI := (agree_F389.mul agree_inner389).congr tFIn_spec
  rw [sq, sq, coeff_ofNat_mul, hL, (hP2.mul hFI) n hn, tR_spec n hn, table20 n hn]

/-! ## Low coefficients -/

theorem coeff_zero_F389 : coeff 0 F389 = 0 := agree_F389 0 (by norm_num)

theorem coeff_one_F389 : coeff 1 F389 = 0 := agree_F389 1 (by norm_num)

theorem coeff_two_F389 : coeff 2 F389 = 4 := agree_F389 2 (by norm_num)

theorem constantCoeff_G389 : constantCoeff G389 = 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply, agree_G389 0 (by norm_num)]
  rfl

theorem coeff_zero_phiZ : coeff 0 phiZ = 0 := agree_phiZ 0 (by norm_num)

theorem coeff_one_phiZ : coeff 1 phiZ = 2 := by
  rw [phiZ, coeff_mk, R_one]

theorem coeff_phiZ (m : ℕ) : coeff m phiZ = R m := by
  rw [phiZ, coeff_mk]

end TauTrack.BSDLadder.X0ThreeEightyNine
