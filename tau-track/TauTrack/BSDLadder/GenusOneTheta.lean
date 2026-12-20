module

public import TauTrack.BSDLadder.KroneckerTheta
public import TauTrack.BSDLadder.X0ThirtySevenCurve
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# A parametrization of `X₀(N)` of genus one by two theta series: the weight-28 identity

Let `a, b : EvenQuatGram N` be two even quaternary lattices of determinant `N²` and level `N`,
with theta series `θ_a, θ_b ∈ M₂(Γ₀(N))`, and put `φ = θ_a − θ_b`. When `X₀(N)` has genus one
and `N` is prime, `M₂(Γ₀(N))` has dimension 2, `θ_a/φ` is a function on `X₀(N)` with simple
poles at the two cusps and no others, and its derivative with respect to the invariant
differential `φ dq/q` is `W/φ³` with

  `W = θ_a·θ(θ_b) − θ_b·θ(θ_a)`,  `θ = q d/dq`,

a cusp form of weight 6 (the Rankin–Cohen bracket of the two theta series). A Weierstrass
coordinate of `X₀(N)` with its pole at `∞` is therefore

  `x = G/F`,  `F = φ³`,  `G = αφ³ + βθ_aφ² + γθ_a²φ + δW`

for integers `α, β, γ, δ` (`Params`). With `h = F·θG − G·θF` and
`I = 4G³ + c₂G²F + c₄GF² + c₆F³`, the equation of the curve and the differential equation
`θx = (φ/2)·(2y + a₁x + a₃)` are the one identity

  `4h² = φ²·F·I`  in `ℤ⟦q⟧`  (`Rel`),

between modular forms of weight 28 on `Γ₀(N)` (`c₂ = b₂`, `c₄ = 2b₄`, `c₆ = b₆`).

## Main results

* `phiZ`, `wZ`, `fZ`, `gZ`, `hintZ`, `innerZ`, `Rel`: the integral series and the identity.
* `DV`, `Cert2`, `eS`, `mS`, `cert_S`, `coeffs_of_cert`: **the Kronecker certificate** of
  `S = 4h² − φ²·F·I` from the tables of `θ_a`, `θ_b` up to `q^K`: if `B^{K+1}` divides `eS` and
  `mS < B`, the coefficients `q⁰, …, q^K` of the two sides agree. A `DV` carries the evaluation
  and the `ℓ¹` bound of a series and of its `θ`-derivative; `W` needs the second derivative of
  the tables (`packDD`, `cert_theta_theta_of_agree`).
* `phiMF`, `wMF`, `fMF`, `gMF`, `hMF`, `iMF`, `lhs28`, `rhs28`: the modular forms on `Γ₀(N)`
  (Serre derivatives; the `E₂` terms cancel in `W` and in `h`), with their `q`-expansions.
* `rel_of_coeffs`: **`Rel` from the coefficients up to Sturm's bound** `⌊28(N + 1)/12⌋`, for
  `N` prime.
* `coeff_zero_phiZ`, `coeff_zero_gZ`, `coeff_one_gZ`, `coeff_lt_fZ`, `coeff_three_fZ`: the low
  coefficients `F = 8q³ + ⋯`, `G = 2(γ − δ)q + ⋯` when `φ = 2q + ⋯`.

The levels 17 and 19 are instances (`X0Seventeen.lean`, `X0Nineteen.lean`).

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); M. Eichler (1955) for
theta series of quaternion orders; H. Cohen, *Sums involving the values at negative integers of
`L`-functions of quadratic characters*, Math. Ann. 217 (1975), for the bracket (`[memory]`).
Templates: `X0FortyThreeShells.lean`, `X0FortyThreeCurve.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.BSDLadder.GenusOne

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.X0ThirtySeven (zN cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

local notation "ϑ" => Szpiro.Cartier.theta

/-- The integers of the parametrization: `G = αφ³ + βθ_aφ² + γθ_a²φ + δW` and the cubic
`4x³ + c₂x² + c₄x + c₆`. -/
structure Params where
  /-- The coefficient of `φ³` in `G`. -/
  α : ℤ
  /-- The coefficient of `θ_aφ²` in `G`. -/
  β : ℤ
  /-- The coefficient of `θ_a²φ` in `G`. -/
  γ : ℤ
  /-- The coefficient of `W` in `G`. -/
  δ : ℤ
  /-- `b₂` of the curve. -/
  c2 : ℤ
  /-- `2b₄` of the curve. -/
  c4 : ℤ
  /-- `b₆` of the curve. -/
  c6 : ℤ

/-! ## The integral series -/

section Series

variable {N : ℕ} (a b : EvenQuatGram N) (P : Params)

/-- `φ = θ_a − θ_b`. -/
def phiZ : ℤ⟦X⟧ := thetaZ a - thetaZ b

/-- `W = θ_a·θ(θ_b) − θ_b·θ(θ_a)`, of weight 6. -/
def wZ : ℤ⟦X⟧ := thetaZ a * ϑ (thetaZ b) - thetaZ b * ϑ (thetaZ a)

/-- `F = φ³`, of weight 6. -/
def fZ : ℤ⟦X⟧ := phiZ a b * (phiZ a b * phiZ a b)

/-- `G = αφ³ + βθ_aφ² + γθ_a²φ + δW`, of weight 6; `x = G/F`. -/
def gZ : ℤ⟦X⟧ :=
  C P.α * fZ a b + C P.β * (thetaZ a * (phiZ a b * phiZ a b)) +
    C P.γ * (thetaZ a * thetaZ a * phiZ a b) + C P.δ * wZ a b

/-- `h = F·θG − G·θF`, of weight 14: `θx = h/F²`. -/
def hintZ : ℤ⟦X⟧ := fZ a b * ϑ (gZ a b P) - gZ a b P * ϑ (fZ a b)

/-- `I = 4G³ + c₂G²F + c₄GF² + c₆F³`, of weight 18. -/
def innerZ : ℤ⟦X⟧ :=
  C 4 * (gZ a b P * gZ a b P * gZ a b P) + C P.c2 * (gZ a b P * gZ a b P * fZ a b) +
    C P.c4 * (gZ a b P * (fZ a b * fZ a b)) + C P.c6 * (fZ a b * fZ a b * fZ a b)

/-- **The weight-28 identity** `4h² = φ²·F·I` in `ℤ⟦q⟧`. -/
def Rel : Prop := 4 * hintZ a b P ^ 2 = phiZ a b ^ 2 * (fZ a b * innerZ a b P)

/-- `S = 4h² − φ²·F·I`, written with products of two factors. -/
def sZ : ℤ⟦X⟧ :=
  C 4 * (hintZ a b P * hintZ a b P) - phiZ a b * phiZ a b * (fZ a b * innerZ a b P)

theorem sZ_eq : sZ a b P = 4 * hintZ a b P ^ 2 - phiZ a b ^ 2 * (fZ a b * innerZ a b P) := by
  rw [sZ]
  simp only [map_ofNat]
  ring

/-! ### Low coefficients -/

theorem constantCoeff_thetaZ [NeZero N] : constantCoeff (thetaZ a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_thetaZ]
  simp [a.representationNumber_lattice_zero]

theorem constantCoeff_phiZ [NeZero N] : constantCoeff (phiZ a b) = 0 := by
  rw [phiZ, map_sub, constantCoeff_thetaZ, constantCoeff_thetaZ, sub_self]

theorem coeff_zero_phiZ [NeZero N] : coeff 0 (phiZ a b) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_phiZ]

variable {a b}

/-- `φ = X·φ₁`. -/
theorem phiZ_eq_X_mul [NeZero N] :
    phiZ a b = X * PowerSeries.mk fun n ↦ coeff (n + 1) (phiZ a b) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_zero_phiZ]
  · rw [coeff_succ_X_mul, coeff_mk]

/-- `F = φ³` vanishes to order 3 at `∞`. -/
theorem coeff_lt_fZ [NeZero N] {n : ℕ} (hn : n < 3) : coeff n (fZ a b) = 0 := by
  have h : fZ a b = X ^ 3 * (PowerSeries.mk fun n ↦ coeff (n + 1) (phiZ a b)) ^ 3 := by
    rw [fZ]
    nth_rewrite 1 2 3 [phiZ_eq_X_mul]
    ring
  rw [h, coeff_X_pow_mul']
  simp [show ¬ 3 ≤ n by omega]

/-- `F = 8q³ + ⋯` when `φ = 2q + ⋯`. -/
theorem coeff_three_fZ [NeZero N] (h1 : coeff 1 (phiZ a b) = 2) : coeff 3 (fZ a b) = 8 := by
  have h : fZ a b = X ^ 3 * (PowerSeries.mk fun n ↦ coeff (n + 1) (phiZ a b)) ^ 3 := by
    rw [fZ]
    nth_rewrite 1 2 3 [phiZ_eq_X_mul]
    ring
  rw [h, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
    zero_add, h1]
  norm_num

theorem constantCoeff_wZ : constantCoeff (wZ a b) = 0 := by
  rw [wZ, map_sub, map_mul, map_mul, Szpiro.Cartier.constantCoeff_theta,
    Szpiro.Cartier.constantCoeff_theta, mul_zero, mul_zero, sub_zero]

theorem coeff_one_wZ [NeZero N] : coeff 1 (wZ a b) = -coeff 1 (phiZ a b) := by
  rw [wZ, phiZ, map_sub, map_sub, coeff_one_mul, coeff_one_mul,
    Szpiro.Cartier.constantCoeff_theta, Szpiro.Cartier.constantCoeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, constantCoeff_thetaZ,
    constantCoeff_thetaZ]
  push_cast
  ring

/-- `G` vanishes at `∞`. -/
theorem coeff_zero_gZ [NeZero N] : coeff 0 (gZ a b P) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, gZ, fZ]
  simp only [map_add, map_mul, constantCoeff_phiZ, constantCoeff_wZ, mul_zero, add_zero]

/-- `G = 2(γ − δ)q + ⋯` when `φ = 2q + ⋯`. -/
theorem coeff_one_gZ [NeZero N] (h1 : coeff 1 (phiZ a b) = 2) :
    coeff 1 (gZ a b P) = 2 * (P.γ - P.δ) := by
  rw [gZ, fZ]
  simp only [map_add, coeff_C_mul, coeff_one_mul, map_mul, constantCoeff_phiZ,
    constantCoeff_thetaZ, coeff_one_wZ, h1, mul_zero, add_zero, zero_add, mul_one]
  ring

end Series

/-! ## The Kronecker certificate -/

section Certificate

/-- The evaluation `e` and the `ℓ¹` bound `m` of a series, and the same (`de`, `dm`) for its
`θ`-derivative. -/
structure DV where
  /-- The evaluation of the series. -/
  e : ℤ
  /-- The `ℓ¹` bound of the series. -/
  m : ℤ
  /-- The evaluation of its `θ`-derivative. -/
  de : ℤ
  /-- The `ℓ¹` bound of its `θ`-derivative. -/
  dm : ℤ

namespace DV

/-- The data of a product (Leibniz). -/
def mul (u v : DV) : DV :=
  ⟨u.e * v.e, u.m * v.m, u.de * v.e + u.e * v.de, u.dm * v.m + u.m * v.dm⟩

/-- The data of a sum. -/
def add (u v : DV) : DV := ⟨u.e + v.e, u.m + v.m, u.de + v.de, u.dm + v.dm⟩

/-- The data of a difference. -/
def sub (u v : DV) : DV := ⟨u.e - v.e, u.m + v.m, u.de - v.de, u.dm + v.dm⟩

/-- The data of an integer multiple. -/
def smul (c : ℤ) (u : DV) : DV := ⟨c * u.e, |c| * u.m, c * u.de, |c| * u.dm⟩

end DV

/-- Certificates of a series and of its `θ`-derivative. -/
def Cert2 (B : ℤ) (K : ℕ) (A : ℤ⟦X⟧) (v : DV) : Prop :=
  Cert B K A v.e v.m ∧ Cert B K (ϑ A) v.de v.dm

namespace Cert2

variable {B : ℤ} {K : ℕ} {A A' : ℤ⟦X⟧} {u v : DV}

theorem mul (h : Cert2 B K A u) (h' : Cert2 B K A' v) : Cert2 B K (A * A') (u.mul v) :=
  ⟨h.1.mul h'.1, by
    rw [Szpiro.Cartier.theta_mul]
    exact (h.2.mul h'.1).add (h.1.mul h'.2)⟩

theorem add (h : Cert2 B K A u) (h' : Cert2 B K A' v) : Cert2 B K (A + A') (u.add v) :=
  ⟨h.1.add h'.1, by
    rw [Szpiro.Cartier.theta_add]
    exact h.2.add h'.2⟩

theorem sub (h : Cert2 B K A u) (h' : Cert2 B K A' v) : Cert2 B K (A - A') (u.sub v) :=
  ⟨h.1.sub h'.1, by
    rw [Szpiro.Cartier.theta_sub]
    exact h.2.sub h'.2⟩

theorem C_mul (c : ℤ) (h : Cert2 B K A u) : Cert2 B K (C c * A) (u.smul c) :=
  ⟨h.1.C_mul c, by
    rw [Szpiro.Cartier.theta_C_mul]
    exact h.2.C_mul c⟩

end Cert2

/-- Horner's rule for the second derivative: `Σ (i₀ + i)² shᵢ Bⁱ`. -/
def packDD (B : ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | i, x :: xs => (i : ℤ) * ((i : ℤ) * (x : ℤ)) + B * packDD B (i + 1) xs

theorem sum_getD_eq_packDD (B : ℤ) (l : List ℕ) (i : ℕ) :
    ∑ n ∈ Finset.range l.length,
      ((i + n : ℕ) : ℤ) * (((i + n : ℕ) : ℤ) * ((l.getD n 0 : ℕ) : ℤ)) * B ^ n =
      packDD B i l := by
  induction l generalizing i with
  | nil => simp [packDD]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packDD, ← ih (i + 1), Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]
      push_cast
      ring

/-- The certificate of `θθA` for a series with a table of non-negative coefficients. -/
theorem cert_theta_theta_of_agree (B : ℤ) {K : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ}
    (h : AgreeTo K A (zN sh)) (hlen : sh.length = K + 1) :
    Cert B K (ϑ (ϑ A)) (packDD B 0 sh) (packDD 1 0 sh) := by
  constructor
  · have hE : ev B K (ϑ (ϑ A)) = packDD B 0 sh := by
      rw [ev, ← sum_getD_eq_packDD, hlen]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
        h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN, zero_add]
    rw [hE]
  · rw [nu, ← sum_getD_eq_packDD, hlen]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).le
    rw [Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
      h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zN, zero_add, one_pow, mul_one, abs_mul,
      abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    simp

variable (B : ℤ) (sha shb : List ℕ) (P : Params)

/-- The data of a theta series from its table. -/
def baseDV (sh : List ℕ) : DV := ⟨packI B sh, packI 1 sh, packD B 0 sh, packD 1 0 sh⟩

/-- The data of `φ`. -/
def phiDV : DV := (baseDV B sha).sub (baseDV B shb)

/-- The data of `W` (its derivative is `θ_a·θθ(θ_b) − θ_b·θθ(θ_a)`). -/
def wDV : DV :=
  ⟨packI B sha * packD B 0 shb - packI B shb * packD B 0 sha,
    packI 1 sha * packD 1 0 shb + packI 1 shb * packD 1 0 sha,
    packI B sha * packDD B 0 shb - packI B shb * packDD B 0 sha,
    packI 1 sha * packDD 1 0 shb + packI 1 shb * packDD 1 0 sha⟩

/-- The data of `F`. -/
def fDV : DV := (phiDV B sha shb).mul ((phiDV B sha shb).mul (phiDV B sha shb))

/-- The data of `G`. -/
def gDV : DV :=
  ((((fDV B sha shb).smul P.α).add
    (((baseDV B sha).mul ((phiDV B sha shb).mul (phiDV B sha shb))).smul P.β)).add
    ((((baseDV B sha).mul (baseDV B sha)).mul (phiDV B sha shb)).smul P.γ)).add
    ((wDV B sha shb).smul P.δ)

/-- The evaluation of `h`. -/
def hE : ℤ := (fDV B sha shb).e * (gDV B sha shb P).de - (gDV B sha shb P).e * (fDV B sha shb).de

/-- The bound of `h`. -/
def hM : ℤ := (fDV B sha shb).m * (gDV B sha shb P).dm + (gDV B sha shb P).m * (fDV B sha shb).dm

/-- The evaluation of `I`. -/
def innerE : ℤ :=
  4 * ((gDV B sha shb P).e * (gDV B sha shb P).e * (gDV B sha shb P).e) +
    P.c2 * ((gDV B sha shb P).e * (gDV B sha shb P).e * (fDV B sha shb).e) +
    P.c4 * ((gDV B sha shb P).e * ((fDV B sha shb).e * (fDV B sha shb).e)) +
    P.c6 * ((fDV B sha shb).e * (fDV B sha shb).e * (fDV B sha shb).e)

/-- The bound of `I`. -/
def innerM : ℤ :=
  |4| * ((gDV B sha shb P).m * (gDV B sha shb P).m * (gDV B sha shb P).m) +
    |P.c2| * ((gDV B sha shb P).m * (gDV B sha shb P).m * (fDV B sha shb).m) +
    |P.c4| * ((gDV B sha shb P).m * ((fDV B sha shb).m * (fDV B sha shb).m)) +
    |P.c6| * ((fDV B sha shb).m * (fDV B sha shb).m * (fDV B sha shb).m)

/-- The evaluation of `S = 4h² − φ²·F·I`. -/
def eS : ℤ :=
  4 * (hE B sha shb P * hE B sha shb P) -
    (phiDV B sha shb).e * (phiDV B sha shb).e * ((fDV B sha shb).e * innerE B sha shb P)

/-- The bound of `S`. -/
def mS : ℤ :=
  |4| * (hM B sha shb P * hM B sha shb P) +
    (phiDV B sha shb).m * (phiDV B sha shb).m * ((fDV B sha shb).m * innerM B sha shb P)

variable {N : ℕ} {a b : EvenQuatGram N} {B sha shb} {K : ℕ}

theorem cert2_base {c : EvenQuatGram N} {sh : List ℕ} (h : AgreeTo K (thetaZ c) (zN sh))
    (hl : sh.length = K + 1) : Cert2 B K (thetaZ c) (baseDV B sh) :=
  ⟨cert_of_agree B h hl, cert_theta_of_agree B h hl⟩

variable (ha : AgreeTo K (thetaZ a) (zN sha)) (hb : AgreeTo K (thetaZ b) (zN shb))
  (hla : sha.length = K + 1) (hlb : shb.length = K + 1)
include ha hb hla hlb

theorem cert2_phi : Cert2 B K (phiZ a b) (phiDV B sha shb) :=
  (cert2_base ha hla).sub (cert2_base hb hlb)

theorem cert2_w : Cert2 B K (wZ a b) (wDV B sha shb) := by
  have hA := cert2_base (B := B) ha hla
  have hB := cert2_base (B := B) hb hlb
  refine ⟨(hA.1.mul hB.2).sub (hB.1.mul hA.2), ?_⟩
  have e : ϑ (wZ a b) = thetaZ a * ϑ (ϑ (thetaZ b)) - thetaZ b * ϑ (ϑ (thetaZ a)) := by
    rw [wZ, Szpiro.Cartier.theta_sub, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_mul]
    ring
  rw [e]
  exact (hA.1.mul (cert_theta_theta_of_agree B hb hlb)).sub
    (hB.1.mul (cert_theta_theta_of_agree B ha hla))

theorem cert2_f : Cert2 B K (fZ a b) (fDV B sha shb) :=
  (cert2_phi ha hb hla hlb).mul ((cert2_phi ha hb hla hlb).mul (cert2_phi ha hb hla hlb))

theorem cert2_g : Cert2 B K (gZ a b P) (gDV B sha shb P) := by
  have hA := cert2_base (B := B) ha hla
  have hφ := cert2_phi (B := B) ha hb hla hlb
  exact ((((cert2_f ha hb hla hlb).C_mul P.α).add ((hA.mul (hφ.mul hφ)).C_mul P.β)).add
    (((hA.mul hA).mul hφ).C_mul P.γ)).add ((cert2_w ha hb hla hlb).C_mul P.δ)

/-- **The certificate of `S = 4h² − φ²·F·I`.** -/
theorem cert_S : Cert B K (sZ a b P) (eS B sha shb P) (mS B sha shb P) := by
  have hF := cert2_f (B := B) ha hb hla hlb
  have hG := cert2_g (B := B) (P := P) ha hb hla hlb
  have hφ := cert2_phi (B := B) ha hb hla hlb
  have hH : Cert B K (hintZ a b P) (hE B sha shb P) (hM B sha shb P) :=
    (hF.1.mul hG.2).sub (hG.1.mul hF.2)
  have h1 := ((hG.1.mul hG.1).mul hG.1).C_mul 4
  have h2 := ((hG.1.mul hG.1).mul hF.1).C_mul P.c2
  have h3 := (hG.1.mul (hF.1.mul hF.1)).C_mul P.c4
  have h4 := ((hF.1.mul hF.1).mul hF.1).C_mul P.c6
  exact ((hH.mul hH).C_mul 4).sub ((hφ.1.mul hφ.1).mul (hF.1.mul (((h1.add h2).add h3).add h4)))

/-- **The weight-28 identity for the coefficients `q⁰, …, q^K`**, from two integer facts. -/
theorem coeffs_of_cert (he : eS B sha shb P % B ^ (K + 1) = 0) (hm : mS B sha shb P < B) :
    ∀ n ≤ K, coeff n (4 * hintZ a b P ^ 2) = coeff n (phiZ a b ^ 2 * (fZ a b * innerZ a b P)) := by
  intro n hn
  have h := (cert_S (P := P) ha hb hla hlb).coeff_eq_zero he hm n hn
  rw [sZ_eq, map_sub, sub_eq_zero] at h
  exact h

end Certificate

/-! ## Modular forms on `Γ₀(N)` -/

section Forms

variable {N : ℕ} [NeZero N]

/-- `Γ₀(N)` in `GL₂(ℝ)`. -/
abbrev Γ0 (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

omit [NeZero N] in
theorem Γ0_le : Γ0 N ≤ 𝒮ℒ := Subgroup.map_le_range _ _

theorem isQNice {k : ℤ} (f : ModularForm (Γ0 N) k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N)
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm (Γ0 N) k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_mulN {k l : ℤ} (f : ModularForm (Γ0 N) k) (g : ModularForm (Γ0 N) l) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map N) f g

theorem qExpansion_smulN {k : ℤ} (c : ℂ) (f : ModularForm (Γ0 N) k) :
    qExpansion 1 ⇑(c • f) = C c * qExpansion 1 f := by
  rw [qExpansion_eq_qExpansionAt (c • f), map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]

theorem qExpansion_addN {k : ℤ} (f g : ModularForm (Γ0 N) k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f + g), map_add, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_subN {k : ℤ} (f g : ModularForm (Γ0 N) k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f - g), map_sub, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

/-- `F·ϑ_kG − G·ϑ_kF` for two forms of weight `k`: a form of weight `2k + 2` (the `E₂` terms
cancel). -/
def bracket {k : ℤ} (l : ℤ) (hl : k + (k + 2) = l) (f g : ModularForm (Γ0 N) k) :
    ModularForm (Γ0 N) l :=
  ModularForm.mcast hl (f.mul (Derivative.serreDerivativeMF k g Γ0_le)) -
    ModularForm.mcast hl (g.mul (Derivative.serreDerivativeMF k f Γ0_le))

open Derivative in
theorem coe_bracket {k : ℤ} (l : ℤ) (hl : k + (k + 2) = l) (f g : ModularForm (Γ0 N) k) :
    ⇑(bracket l hl f g) = ⇑f * D ⇑g - ⇑g * D ⇑f := by
  funext τ
  simp only [bracket, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change f τ * serreDerivative k g τ - g τ * serreDerivative k f τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_bracket {k : ℤ} (l : ℤ) (hl : k + (k + 2) = l) (f g : ModularForm (Γ0 N) k) :
    qExpansion 1 (bracket l hl f g) = qExpansion 1 f * TauTrack.theta (qExpansion 1 g) -
      qExpansion 1 g * TauTrack.theta (qExpansion 1 f) := by
  have hf := isQNice f
  have hg := isQNice g
  rw [coe_bracket, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

/-- If `f`, `g` have the integral `q`-expansions `A`, `A'`, their bracket has
`A·θA' − A'·θA`. -/
theorem map_bracket {k : ℤ} (l : ℤ) (hl : k + (k + 2) = l) {f g : ModularForm (Γ0 N) k}
    {A A' : ℤ⟦X⟧} (hf : PowerSeries.map (Int.castRingHom ℂ) A = qExpansion 1 f)
    (hg : PowerSeries.map (Int.castRingHom ℂ) A' = qExpansion 1 g) :
    PowerSeries.map (Int.castRingHom ℂ) (A * ϑ A' - A' * ϑ A) =
      qExpansion 1 (bracket l hl f g) := by
  rw [map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta, hf, hg,
    qExpansion_bracket, cartier_theta_eq, cartier_theta_eq]

variable (a b : EvenQuatGram N) (P : Params)

/-- `φ = θ_a − θ_b`, of weight 2. -/
def phiMF : ModularForm (Γ0 N) 2 := a.thetaForm - b.thetaForm

theorem map_phiZ : PowerSeries.map (Int.castRingHom ℂ) (phiZ a b) = qExpansion 1 (phiMF a b) := by
  rw [phiZ, map_sub, map_thetaZ, map_thetaZ, phiMF, qExpansion_subN]

/-- `W = θ_a·ϑ₂θ_b − θ_b·ϑ₂θ_a`, of weight 6. -/
def wMF : ModularForm (Γ0 N) 6 := bracket 6 (by norm_num) a.thetaForm b.thetaForm

theorem map_wZ : PowerSeries.map (Int.castRingHom ℂ) (wZ a b) = qExpansion 1 (wMF a b) :=
  map_bracket 6 (by norm_num) (map_thetaZ a) (map_thetaZ b)

/-- `F = φ³`, of weight 6. -/
def fMF : ModularForm (Γ0 N) 6 :=
  ModularForm.mcast (by norm_num) ((phiMF a b).mul ((phiMF a b).mul (phiMF a b)))

theorem map_fZ : PowerSeries.map (Int.castRingHom ℂ) (fZ a b) = qExpansion 1 (fMF a b) := by
  rw [fMF, ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_mulN, fZ, map_mul, map_mul,
    map_phiZ]

/-- `θ_aφ²`, of weight 6. -/
def t1MF : ModularForm (Γ0 N) 6 :=
  ModularForm.mcast (by norm_num) (a.thetaForm.mul ((phiMF a b).mul (phiMF a b)))

/-- `θ_a²φ`, of weight 6. -/
def t2MF : ModularForm (Γ0 N) 6 :=
  ModularForm.mcast (by norm_num) ((a.thetaForm.mul a.thetaForm).mul (phiMF a b))

/-- `G = αφ³ + βθ_aφ² + γθ_a²φ + δW`, of weight 6. -/
def gMF : ModularForm (Γ0 N) 6 :=
  (P.α : ℂ) • fMF a b + (P.β : ℂ) • t1MF a b + (P.γ : ℂ) • t2MF a b + (P.δ : ℂ) • wMF a b

theorem map_gZ : PowerSeries.map (Int.castRingHom ℂ) (gZ a b P) = qExpansion 1 (gMF a b P) := by
  rw [gMF, qExpansion_addN, qExpansion_addN, qExpansion_addN, qExpansion_smulN, qExpansion_smulN,
    qExpansion_smulN, qExpansion_smulN, ← map_fZ, ← map_wZ, t1MF, t2MF,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_mulN,
    qExpansion_mulN, qExpansion_mulN, ← map_phiZ, ← map_thetaZ, gZ]
  simp only [map_add, map_mul, PowerSeries.map_C]
  simp only [eq_intCast]

/-- `h = F·ϑ₆G − G·ϑ₆F`, of weight 14. -/
def hMF : ModularForm (Γ0 N) 14 := bracket 14 (by norm_num) (fMF a b) (gMF a b P)

theorem map_hintZ :
    PowerSeries.map (Int.castRingHom ℂ) (hintZ a b P) = qExpansion 1 (hMF a b P) :=
  map_bracket 14 (by norm_num) (map_fZ a b) (map_gZ a b P)

/-- `I = 4G³ + c₂G²F + c₄GF² + c₆F³`, of weight 18. -/
def iMF : ModularForm (Γ0 N) 18 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (((gMF a b P).mul (gMF a b P)).mul (gMF a b P)) +
    (P.c2 : ℂ) • ModularForm.mcast (by norm_num) (((gMF a b P).mul (gMF a b P)).mul (fMF a b)) +
    (P.c4 : ℂ) • ModularForm.mcast (by norm_num) ((gMF a b P).mul ((fMF a b).mul (fMF a b))) +
    (P.c6 : ℂ) • ModularForm.mcast (by norm_num) (((fMF a b).mul (fMF a b)).mul (fMF a b))

theorem qExpansion_iMF :
    qExpansion 1 (iMF a b P) = PowerSeries.map (Int.castRingHom ℂ) (innerZ a b P) := by
  rw [iMF]
  simp only [qExpansion_addN, qExpansion_smulN, ModularForm.qExpansion_mcast, qExpansion_mulN,
    ← map_fZ, ← map_gZ, innerZ, map_add, map_mul, PowerSeries.map_C]
  simp only [eq_intCast, Int.cast_ofNat]

/-- `4h²`, of weight 28. -/
def lhs28 : ModularForm (Γ0 N) 28 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) ((hMF a b P).mul (hMF a b P))

/-- `φ²·F·I`, of weight 28. -/
def rhs28 : ModularForm (Γ0 N) 28 :=
  ModularForm.mcast (by norm_num) (((phiMF a b).mul (phiMF a b)).mul ((fMF a b).mul (iMF a b P)))

theorem qExpansion_lhs28 :
    qExpansion 1 (lhs28 a b P) = PowerSeries.map (Int.castRingHom ℂ) (4 * hintZ a b P ^ 2) := by
  rw [lhs28, qExpansion_smulN, ModularForm.qExpansion_mcast, qExpansion_mulN, map_mul, map_pow,
    map_hintZ, map_ofNat, map_ofNat]
  ring

theorem qExpansion_rhs28 :
    qExpansion 1 (rhs28 a b P) =
      PowerSeries.map (Int.castRingHom ℂ) (phiZ a b ^ 2 * (fZ a b * innerZ a b P)) := by
  rw [rhs28, ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_mulN, qExpansion_mulN,
    qExpansion_iMF, map_mul, map_mul, map_pow, map_phiZ, map_fZ]
  ring

variable {a b P}

/-- **The weight-28 identity in `M₂₈(Γ₀(N))`**, `N` prime, from the coefficients up to Sturm's
bound `⌊28(N + 1)/12⌋`. -/
theorem sturm28 (hN : N.Prime) {K : ℕ} (hK : 28 * (N + 1) / 12 ≤ K)
    (h : ∀ n ≤ K, coeff n (4 * hintZ a b P ^ 2) =
      coeff n (phiZ a b ^ 2 * (fZ a b * innerZ a b P))) :
    lhs28 a b P = rhs28 a b P := by
  have hw : (Γ0 N).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index N hN] at hi
  have hiK : i ≤ K := by
    refine le_trans hi (le_trans (le_of_eq ?_) hK)
    norm_cast
  rw [hw, qExpansion_lhs28, qExpansion_rhs28, coeff_map, coeff_map, h i hiK]

/-- **The identity `4h² = φ²·F·I` in `ℤ⟦q⟧`** from its coefficients up to Sturm's bound. -/
theorem rel_of_coeffs (hN : N.Prime) {K : ℕ} (hK : 28 * (N + 1) / 12 ≤ K)
    (h : ∀ n ≤ K, coeff n (4 * hintZ a b P ^ 2) =
      coeff n (phiZ a b ^ 2 * (fZ a b * innerZ a b P))) : Rel a b P := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs28, ← qExpansion_rhs28, sturm28 hN hK h]

end Forms

end TauTrack.BSDLadder.GenusOne
