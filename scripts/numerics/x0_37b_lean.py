"""The parametrization of 37b1 by X_0(37), and the Lean file with its finite check.

37b1 is  y^2 + y = x^3 + x^2 - 23x - 50  (conductor 37, rank 0).  Let theta_A, ..., theta_D be the
theta series of the four quaternary lattices of level 37 (S52/Theta37.lean) and
f_b = (theta_A - theta_B)/2 = q + q^3 - 2q^4 - ... the newform `cusp37b`.

1. x(q), y(q) are computed from  q dx/dq = f_b (2y + 1)  and the equation of the curve, with
   x = q^-2 + ..., y = -q^-3 + ... (exact rational arithmetic; the coefficients are integers).
2. Exact linear algebra on the span of the products theta_i theta_j (and E_4(z), E_4(37z)) finds
   the pairs (F, G) of weight 4 with G = x F: a line, spanned by
     F = -3AA - 6AB + 10AC + BB + 4BC - 6CC = -148 (q^5 - 2q^9 + ...),
     G = 13AA - 11AB - 31AC + 8BB - 5BC + 26CC = -148 (q^3 - q^5 + ...).
3. With h = F thG - G thF (th = q d/dq) the weight-20 identity
     4 h^2 = (theta_A - theta_B)^2 F (4G^3 + 4G^2 F - 92 G F^2 - 199 F^3)
   is checked up to q^NCHECK; Sturm's bound for M_20(Gamma_0(37)) is 63.
4. Writes tau-track/TauTrack/BSDLadder/X0ThirtySevenBShells.lean: the shells r(2m), m <= 63, of
   A, B, C (one packed histogram each) and the Kronecker certificate of the identity up to q^63.

Run from the repository root:  ~/Math/.venv/bin/python scripts/numerics/x0_37b_lean.py
"""
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

from sympy import QQ, ilcm, igcd, Rational
from sympy.polys.matrices import DomainMatrix

ROOT = Path(__file__).resolve().parents[2] / "tau-track" / "TauTrack" / "BSDLadder"
NCHECK = 400   # the identity is checked up to q^NCHECK
N = 63         # Sturm's bound for M_20(Gamma_0(37)): floor(20 * 38 / 12)
HB = 16        # histogram base 2^16
LOGB = 160     # evaluation base 2^160

LAT = {
    "A": ([[2, 0, 1, 1], [0, 4, -1, -2], [1, -1, 10, 1], [1, -2, 1, 20]], [20, 10, 4, 2]),
    "B": ([[4, 1, -1, -1], [1, 6, -3, 2], [-1, -3, 8, 4], [-1, 2, 4, 14]], [10, 10, 8, 4]),
    "C": ([[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]], [20, 6, 4, 4]),
    "D": ([[4, -1, -1, 0], [-1, 4, 2, 1], [-1, 2, 6, -2], [0, 1, -2, 20]], [10, 12, 8, 2]),
}
A2, A4, A6 = 1, -23, -50            # 37b1
B2, B4, B6 = 4 * A2, 2 * A4, 1 + 4 * A6
CF = [(0, 0, -3), (0, 1, -6), (0, 2, 10), (1, 1, 1), (1, 2, 4), (2, 2, -6)]
CG = [(0, 0, 13), (0, 1, -11), (0, 2, -31), (1, 1, 8), (1, 2, -5), (2, 2, 26)]


def box(diag, n):
    bs = []
    for a in diag:
        b = 0
        while not 2 * n * a < 37 * (b + 1) ** 2:
            b += 1
        bs.append(b)
    return bs


def theta(name, n):
    G, diag = LAT[name]
    bs = box(diag, n)
    r = [0] * (n + 1)
    for x in product(*[range(-b, b + 1) for b in bs]):
        q = sum(G[i][j] * x[i] * x[j] for i in range(4) for j in range(4))
        if q <= 2 * n:
            assert q % 2 == 0
            r[q // 2] += 1
    return r


def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a[: n + 1]):
        if x:
            for j in range(n + 1 - i):
                c[i + j] += x * b[j]
    return c


def lin(cs, ss):
    return [sum(c * s[i] for c, s in zip(cs, ss)) for i in range(len(ss[0]))]


def th(a):
    return [i * x for i, x in enumerate(a)]


def xy(fb, n):
    """A = q^2 x and B = q^3 (2y + 1) up to q^n, from thA - 2A = (f_b/q) B and the curve."""
    h = [Fr(v) for v in fb[1:]]
    A, B = [Fr(1)], [Fr(-2)]
    for k in range(1, n + 1):
        A.append(Fr(0))
        B.append(Fr(0))
        A2_, B2_ = mul(A, A, k), mul(B, B, k)
        r = Fr(4 * mul(A2_, A, k)[k] - B2_[k])
        if k >= 2:
            r += B2 * A2_[k - 2]
        if k >= 4:
            r += 2 * B4 * A[k - 4]
        if k == 6:
            r += B6
        k2 = sum(h[i] * B[k - i] for i in range(1, k + 1))
        A[k] = (k2 - r / 4) / (k + 1)
        B[k] = -3 * A[k] - r / 4
    return A, B


TEMPLATE = r'''import TauTrack.BSDLadder.KroneckerCert
import TauTrack.BSDLadder.X0ThirtySevenCurve
import TauTrack.Heegner.Level37Forms

/-!
# `X₀(37)` and 37b1: the integral series of the parametrization, and the identity to `q⁶³`

Let `θ_A, θ_B, θ_C ∈ ℤ⟦q⟧` be the theta series of three of the four quaternary lattices of level
37 (`tA`, `tB`, `tC` of `X0ThirtySevenCurve.lean`), `φ_b = θ_A − θ_B = 2f_b` (`phib2`; `f_b` is the
newform `cusp37b` of 37b1) and

* `F = −3θ_A² − 6θ_Aθ_B + 10θ_Aθ_C + θ_B² + 4θ_Bθ_C − 6θ_C² = −148(q⁵ − 2q⁹ + 2q¹⁰ − ⋯)` (`Fb`),
* `G = 13θ_A² − 11θ_Aθ_B − 31θ_Aθ_C + 8θ_B² − 5θ_Bθ_C + 26θ_C² = −148(q³ − q⁵ + q⁶ + ⋯)` (`Gb`).

With `θ = q d/dq` put `h = F·θG − G·θF` (`hintb`) and `I = 4G³ + 4G²F − 92GF² − 199F³`
(`innerb`).

* `Rel37b`: **the identity `4h² = φ_b²·F·I` in `ℤ⟦q⟧`**: for `x = G/F = q⁻² − 1 + q + 5q² − ⋯` and
  `2y + 1 = h/(F²f_b)` this is `(2y + 1)² = 4x³ + 4x² − 92x − 199`, that is
  `y² + y = x³ + x² − 23x − 50` (37b1), together with `θx = f_b·(2y + 1)`.
* `coeffs37b`: **the identity for the coefficients `q⁰, …, q⁶³`**, the Sturm bound of
  `M₂₀(Γ₀(37))`. `X0ThirtySevenBCurve.rel37b` deduces `Rel37b`.
* `agree63A`, `agree63B`, `agree63C`: the theta series up to `q⁶³`, one packed histogram per
  lattice (`Kronecker.boxPow`, through `agree_of_boxPow37`).
* `cert_S`, `eS_mod`, `mS_lt`: the Kronecker certificate (`KroneckerCert.lean`) of
  `S = 4h² − φ_b²·F·I` in base `2¹⁶⁰`; the kernel checks `B⁶⁴ ∣ e_S` and `m_S < B`.
* `coeff_Fb_lt`, `coeff_five_Fb`, `coeff_Gb_lt`, `coeff_three_Gb`, `coeff_zero_phib2`,
  `coeff_one_phib2`: `F = −148q⁵ + ⋯`, `G = −148q³ + ⋯`, `φ_b = 2q + ⋯`.

`F` and `G` were found by exact linear algebra: among the combinations of the products `θᵢθⱼ`,
`E₄(z)` and `E₄(37z)`, the pairs with `G = x·F` form a line, where `x(q)` is the solution of
`θx = f_b(2y + 1)` on the curve. The map `X₀(37) → 37b1` has degree 2; it is the quotient by the
product of `w₃₇` and the hyperelliptic involution (B. Mazur, H. P. F. Swinnerton-Dyer, *Arithmetic
of Weil curves*, Invent. Math. 25 (1974) `[memory]`).

This file is generated by `scripts/numerics/x0_37b_lean.py`, which also checks the identity up to
`q⁴⁰⁰` in exact integer arithmetic.
-/

open PowerSeries

namespace TauTrack.BSDLadder.X0ThirtySevenB

open TauTrack.S52 TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.Heegner.Level37
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

/-! ## Theta series of level 37 from a packed histogram -/

/-- **The theta series of a lattice of level 37 up to `q^N`, from one packed histogram.** -/
theorem agree_of_boxPow37 {B N : ℕ} (hB : 1 < B) (c : Gram37)
    (f : ℤ → ℤ → ℤ → ℤ → ℤ) (hf : ∀ a b c' d, qf c.G a b c' d = f a b c' d) (b0 b1 b2 b3 : ℕ)
    (sh : List ℕ) (hlen : sh.length = N + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) < B)
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (N : ℤ) * c.A 0 0 < 37 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (N : ℤ) * c.A 1 1 < 37 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (N : ℤ) * c.A 2 2 < 37 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : 2 * (N : ℤ) * c.A 3 3 < 37 * ((b3 : ℤ) + 1) ^ 2)
    (h : boxPow B N f b0 b1 b2 b3 = pack B sh) :
    AgreeTo N (thetaZ c) (zN sh) := by
  have hfun : qf c.G = f := by
    funext a b c' d
    exact hf a b c' d
  intro n hn
  have hn' : 2 * (n : ℤ) ≤ 2 * (N : ℤ) := by omega
  have hle (i : Fin 4) : ((2 * n : ℕ) : ℤ) * c.A i i ≤ 2 * (N : ℤ) * c.A i i := by
    push_cast
    exact mul_le_mul_of_nonneg_right hn' (hA i)
  have hrep := c.representationNumber_eq_shellCount (2 * n) b0 b1 b2 b3
    ((hle 0).trans_lt (by exact_mod_cast h0)) ((hle 1).trans_lt (by exact_mod_cast h1))
    ((hle 2).trans_lt (by exact_mod_cast h2)) ((hle 3).trans_lt (by exact_mod_cast h3))
  push_cast at hrep
  rw [thetaZ, coeff_mk, hrep,
    shellCount_eq_of_boxPow hB c.G b0 b1 b2 b3 sh hlen hsh hbox (hfun ▸ h) n hn, zN]

/-! ## The shells `r(2m)`, `m ≤ 63`, of `A`, `B`, `C` -/

@@SHELLS@@
/-! ## The series -/

/-- The lattices `A`, `B`, `C`, indexed by `0, 1, 2`. -/
def lat37 : ℕ → Gram37
  | 0 => gramA
  | 1 => gramB
  | _ => gramC

/-- `θ_A, θ_B, θ_C`, indexed by `0, 1, 2`. -/
noncomputable def th37 (k : ℕ) : ℤ⟦X⟧ := thetaZ (lat37 k)

/-- `Σ c θᵢθⱼ` over a list of triples `(i, j, c)`. -/
noncomputable def pairSum37 (l : List (ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2.2 * (th37 t.1 * th37 t.2.1)).sum

/-- The coefficients of `F`. -/
def cFb : List (ℕ × ℕ × ℤ) := [(0, 0, -3), (0, 1, -6), (0, 2, 10), (1, 1, 1), (1, 2, 4), (2, 2, -6)]

/-- The coefficients of `G`. -/
def cGb : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 13), (0, 1, -11), (0, 2, -31), (1, 1, 8), (1, 2, -5), (2, 2, 26)]

/-- `F = −3θ_A² − 6θ_Aθ_B + 10θ_Aθ_C + θ_B² + 4θ_Bθ_C − 6θ_C² = −148q⁵ + ⋯`. -/
noncomputable def Fb : ℤ⟦X⟧ := pairSum37 cFb

/-- `G = 13θ_A² − 11θ_Aθ_B − 31θ_Aθ_C + 8θ_B² − 5θ_Bθ_C + 26θ_C² = −148q³ + ⋯`. -/
noncomputable def Gb : ℤ⟦X⟧ := pairSum37 cGb

/-- `h = F·θG − G·θF`. -/
noncomputable def hintb : ℤ⟦X⟧ :=
  Fb * Szpiro.Cartier.theta Gb - Gb * Szpiro.Cartier.theta Fb

/-- `I = 4G³ + 4G²F − 92GF² − 199F³`. -/
noncomputable def innerb : ℤ⟦X⟧ := 4 * Gb ^ 3 + 4 * Gb ^ 2 * Fb - 92 * Gb * Fb ^ 2 - 199 * Fb ^ 3

/-- **The weight-20 identity `4h² = φ_b²·F·I`**, the equation of 37b1 pulled back to `X₀(37)`. -/
def Rel37b : Prop := 4 * hintb ^ 2 = phib2 ^ 2 * (Fb * innerb)

/-! ## The tables -/

/-- The tables `r(2m)`, `m ≤ 63`, of `A`, `B`, `C`. -/
def sh63 : ℕ → List ℕ
  | 0 => sh63A
  | 1 => sh63B
  | _ => sh63C

theorem agree63 (k : ℕ) : AgreeTo 63 (th37 k) (zN (sh63 k)) := by
  rcases k with _ | _ | k
  exacts [agree63A, agree63B, agree63C]

theorem length_sh63 (k : ℕ) : (sh63 k).length = 63 + 1 := by
  rcases k with _ | _ | k <;> rfl

/-- The coefficients of `Σ c θᵢθⱼ` from the shell tables. -/
def pairC37 (l : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (l.map fun t ↦ t.2.2 * cv (zN (sh63 t.1)) (zN (sh63 t.2.1)) n).sum

theorem agree_pairSum37 (l : List (ℕ × ℕ × ℤ)) : AgreeTo 63 (pairSum37 l) (pairC37 l) := by
  induction l with
  | nil =>
    intro n _
    simp [pairSum37, pairC37]
  | cons t l ih =>
    intro n hn
    have h := ((agree63 t.1).mul (agree63 t.2.1)) n hn
    have hr := ih n hn
    simp only [pairSum37, pairC37, List.map_cons, List.sum_cons, map_add, coeff_C_mul] at hr ⊢
    rw [h, hr]

/-! ## Low coefficients -/

theorem pairC37_cFb : (∀ n < 5, pairC37 cFb n = 0) ∧ pairC37 cFb 5 = -148 := by decide +kernel

theorem pairC37_cGb : (∀ n < 3, pairC37 cGb n = 0) ∧ pairC37 cGb 3 = -148 := by decide +kernel

/-- `F` vanishes to order 5 at `∞`. -/
theorem coeff_Fb_lt {n : ℕ} (hn : n < 5) : coeff n Fb = 0 := by
  rw [Fb, agree_pairSum37 cFb n (by omega), pairC37_cFb.1 n hn]

theorem coeff_five_Fb : coeff 5 Fb = -148 := by
  rw [Fb, agree_pairSum37 cFb 5 (by norm_num), pairC37_cFb.2]

/-- `G` vanishes to order 3 at `∞`. -/
theorem coeff_Gb_lt {n : ℕ} (hn : n < 3) : coeff n Gb = 0 := by
  rw [Gb, agree_pairSum37 cGb n (by omega), pairC37_cGb.1 n hn]

theorem coeff_three_Gb : coeff 3 Gb = -148 := by
  rw [Gb, agree_pairSum37 cGb 3 (by norm_num), pairC37_cGb.2]

theorem phib2_eq : phib2 = th37 0 - th37 1 := rfl

theorem coeff_zero_phib2 : coeff 0 phib2 = 0 := by
  rw [phib2_eq, map_sub, agree63 0 0 (by norm_num), agree63 1 0 (by norm_num)]
  rfl

theorem coeff_one_phib2 : coeff 1 phib2 = 2 := by
  rw [phib2_eq, map_sub, agree63 0 1 (by norm_num), agree63 1 1 (by norm_num)]
  rfl

/-! ## The base certificates -/

/-- The evaluation base `2¹⁶⁰`. -/
def BB : ℤ := 2 ^ 160

/-- `θ_k(B)`, truncated at `q⁶³`. -/
def E (k : ℕ) : ℤ := packI BB (sh63 k)

/-- The `ℓ¹` norm of `θ_k` up to `q⁶³`. -/
def M (k : ℕ) : ℤ := packI 1 (sh63 k)

/-- `(q dθ_k/dq)(B)`, truncated at `q⁶³`. -/
def DE (k : ℕ) : ℤ := packD BB 0 (sh63 k)

/-- The `ℓ¹` norm of `q dθ_k/dq` up to `q⁶³`. -/
def DM (k : ℕ) : ℤ := packD 1 0 (sh63 k)

theorem cert_th (k : ℕ) : Cert BB 63 (th37 k) (E k) (M k) :=
  cert_of_agree BB (agree63 k) (length_sh63 k)

theorem cert_dth (k : ℕ) : Cert BB 63 (Szpiro.Cartier.theta (th37 k)) (DE k) (DM k) :=
  cert_theta_of_agree BB (agree63 k) (length_sh63 k)

/-! ## Sums of products -/

/-- The evaluation of `Σ c θᵢθⱼ`. -/
def pairE (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ t.2.2 * (E t.1 * E t.2.1)).sum

/-- The bound of `Σ c θᵢθⱼ`. -/
def pairM (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ |t.2.2| * (M t.1 * M t.2.1)).sum

/-- The evaluation of `θ(Σ c θᵢθⱼ)`. -/
def pairDE (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (DE t.1 * E t.2.1 + E t.1 * DE t.2.1)).sum

/-- The bound of `θ(Σ c θᵢθⱼ)`. -/
def pairDM (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (DM t.1 * M t.2.1 + M t.1 * DM t.2.1)).sum

theorem pairSum37_cons (t : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    pairSum37 (t :: l) = C t.2.2 * (th37 t.1 * th37 t.2.1) + pairSum37 l := by
  rw [pairSum37, pairSum37, List.map_cons, List.sum_cons]

theorem cert_pairSum37 (l : List (ℕ × ℕ × ℤ)) : Cert BB 63 (pairSum37 l) (pairE l) (pairM l) := by
  induction l with
  | nil => exact Cert.zero BB 63
  | cons t l ih =>
    have h := ((cert_th t.1).mul (cert_th t.2.1)).C_mul t.2.2
    rw [pairSum37_cons, pairE, pairM, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add ih

theorem theta_zero : Szpiro.Cartier.theta (0 : ℤ⟦X⟧) = 0 := by
  have h := Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
  simpa using h

theorem cert_theta_pairSum37 (l : List (ℕ × ℕ × ℤ)) :
    Cert BB 63 (Szpiro.Cartier.theta (pairSum37 l)) (pairDE l) (pairDM l) := by
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum37 []) = 0 := theta_zero
    rw [h]
    exact Cert.zero BB 63
  | cons t l ih =>
    have h := (((cert_dth t.1).mul (cert_th t.2.1)).add
      ((cert_th t.1).mul (cert_dth t.2.1))).C_mul t.2.2
    rw [pairSum37_cons, Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_mul, pairDE, pairDM, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    exact h.add ih

/-! ## The certificate of the identity -/

/-- The evaluation of `F`. -/
def eF : ℤ := pairE cFb

/-- The evaluation of `G`. -/
def eG : ℤ := pairE cGb

/-- The evaluation of `h = F·θG − G·θF`. -/
def eH : ℤ := eF * pairDE cGb - eG * pairDE cFb

/-- The evaluation of `φ_b = θ_A − θ_B`. -/
def ePhi : ℤ := E 0 - E 1

/-- The evaluation of `S = 4h² − φ_b²·F·(4G³ + 4G²F − 92GF² − 199F³)`. -/
def eS : ℤ :=
  4 * (eH * eH) - ePhi * ePhi * (eF * (4 * (eG * eG * eG) + 4 * (eG * eG * eF) -
    92 * (eG * (eF * eF)) - 199 * (eF * eF * eF)))

/-- The bound of `F`. -/
def mF : ℤ := pairM cFb

/-- The bound of `G`. -/
def mG : ℤ := pairM cGb

/-- The bound of `h`. -/
def mH : ℤ := mF * pairDM cGb + mG * pairDM cFb

/-- The bound of `φ_b`. -/
def mPhi : ℤ := M 0 + M 1

/-- The bound of `S`. -/
def mS : ℤ :=
  |4| * (mH * mH) + mPhi * mPhi * (mF * (|4| * (mG * mG * mG) + |4| * (mG * mG * mF) +
    |92| * (mG * (mF * mF)) + |199| * (mF * mF * mF)))

/-- `S = 4h² − φ_b²·F·I`, written with products of two factors. -/
noncomputable def S37b : ℤ⟦X⟧ :=
  C 4 * (hintb * hintb) - phib2 * phib2 * (Fb * (C 4 * (Gb * Gb * Gb) +
    C 4 * (Gb * Gb * Fb) - C 92 * (Gb * (Fb * Fb)) - C 199 * (Fb * Fb * Fb)))

theorem S37b_eq : S37b = 4 * hintb ^ 2 - phib2 ^ 2 * (Fb * innerb) := by
  rw [S37b, innerb]
  simp only [map_ofNat]
  ring

theorem cert_S : Cert BB 63 S37b eS mS := by
  have hF : Cert BB 63 Fb eF mF := cert_pairSum37 cFb
  have hG : Cert BB 63 Gb eG mG := cert_pairSum37 cGb
  have hDF : Cert BB 63 (Szpiro.Cartier.theta Fb) (pairDE cFb) (pairDM cFb) :=
    cert_theta_pairSum37 cFb
  have hDG : Cert BB 63 (Szpiro.Cartier.theta Gb) (pairDE cGb) (pairDM cGb) :=
    cert_theta_pairSum37 cGb
  have hH : Cert BB 63 hintb eH mH := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB 63 phib2 ePhi mPhi := (cert_th 0).sub (cert_th 1)
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul 4
  have h3 := (hG.mul (hF.mul hF)).C_mul 92
  have h4 := ((hF.mul hF).mul hF).C_mul 199
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).sub h3).sub h4)))

set_option maxRecDepth 100000 in
/-- **`B⁶⁴` divides the evaluation of `S`** (kernel). -/
theorem eS_mod : eS % BB ^ (63 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : mS < BB := by decide +kernel

/-- **The weight-20 identity for the coefficients `q⁰, …, q⁶³`.** -/
theorem coeffs37b :
    ∀ n ≤ 63, coeff n (4 * hintb ^ 2) = coeff n (phib2 ^ 2 * (Fb * innerb)) := by
  intro n hn
  have h := cert_S.coeff_eq_zero eS_mod mS_lt n hn
  rw [S37b_eq, map_sub, sub_eq_zero] at h
  exact h

end TauTrack.BSDLadder.X0ThirtySevenB
'''

# ---------------------------------------------------------------- 1. x and y
TH = {k: theta(k, NCHECK) for k in "ABCD"}
assert all(a + b == c + d for a, b, c, d in zip(TH["A"], TH["B"], TH["C"], TH["D"]))
fb = [(a - b) // 2 for a, b in zip(TH["A"], TH["B"])]
assert fb[:13] == [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2]
M = NCHECK - 8
Ax, Bx = xy(fb, M)
assert all(v.denominator == 1 for v in Ax + Bx)
print("q^2 x      =", [int(v) for v in Ax[:12]])
print("q^3 (2y+1) =", [int(v) for v in Bx[:12]])

# ---------------------------------------------------------------- 2. F and G
PAIRS = [(i, j) for i in range(3) for j in range(i, 3)]
NAMES = "ABC"
PROD = {(i, j): mul(TH[NAMES[i]], TH[NAMES[j]], NCHECK) for i, j in PAIRS}


def sigma3(n):
    return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)


e4 = [1] + [240 * sigma3(n) for n in range(1, NCHECK + 1)]
e4b = [e4[n // 37] if n % 37 == 0 else 0 for n in range(NCHECK + 1)]
V = [PROD[p] for p in PAIRS] + [e4, e4b]
K = 120
rows = [[-v for v in mul([int(a) for a in Ax[: K + 1]], s, K)] for s in V] + [[0, 0] + s[: K - 1] for s in V]
ker = DomainMatrix([[QQ(v) for v in r] for r in rows], (len(rows), K + 1), QQ).transpose().nullspace()
assert ker.shape[0] == 1, "the pairs (F, G) with G = x F form a line"
v = ker.to_Matrix().tolist()[0]
den = ilcm(*[Rational(c).q for c in v])
v = [int(c * den) for c in v]
g = igcd(*v)
v = [c // g for c in v]
if v[3] < 0:
    v = [-c for c in v]
assert v[6:8] == [0, 0] and v[14:16] == [0, 0], "E_4(z), E_4(37z) do not enter"
assert v[:6] == [c for _, _, c in CF] and v[8:14] == [c for _, _, c in CG]
print("F =", dict(zip(PAIRS, v[:6])), " G =", dict(zip(PAIRS, v[8:14])))

F = lin([c for _, _, c in CF], [PROD[(i, j)] for i, j, _ in CF])
G = lin([c for _, _, c in CG], [PROD[(i, j)] for i, j, _ in CG])
assert F[:6] == [0, 0, 0, 0, 0, -148] and G[:4] == [0, 0, 0, -148]
assert all(c % 148 == 0 for c in F + G)
# G = x F up to q^M
assert mul([int(a) for a in Ax], F[5:], M) == G[3 : M + 4]

# ---------------------------------------------------------------- 3. the weight-20 identity
phi = [a - b for a, b in zip(TH["A"], TH["B"])]


def identity(n):
    P = lambda a, b: mul(a, b, n)
    f, g, p = F[: n + 1], G[: n + 1], phi[: n + 1]
    h = [a - b for a, b in zip(P(f, th(g)), P(g, th(f)))]
    g2, f2 = P(g, g), P(f, f)
    inner = lin([4, B2, 2 * B4, B6], [P(g2, g), P(g2, f), P(g, f2), P(f2, f)])
    return [4 * c for c in P(h, h)] == P(P(p, p), P(f, inner))


assert (B2, 2 * B4, B6) == (4, -92, -199)
assert identity(NCHECK)
print(f"4h^2 = phi^2 F (4G^3 + 4G^2F - 92GF^2 - 199F^3) up to q^{NCHECK}: True")

# ---------------------------------------------------------------- 4. the certificate up to q^63
SH = {k: TH[k][: N + 1] for k in "ABC"}
BOX = {k: box(LAT[k][1], N) for k in "ABC"}
for k in "ABC":
    pts = 1
    for b in BOX[k]:
        pts *= 2 * b + 1
    assert pts < 2 ** HB and max(SH[k]) < 2 ** HB
    assert theta(k, N) == SH[k]

BB = 2 ** LOGB
ev = lambda s: sum(c * BB ** i for i, c in enumerate(s))
l1 = lambda s: sum(abs(c) for c in s)
E = [ev(SH[k]) for k in "ABC"]
Mn = [l1(SH[k]) for k in "ABC"]
DE = [ev(th(SH[k])) for k in "ABC"]
DM = [l1(th(SH[k])) for k in "ABC"]
pairE = lambda l: sum(c * E[i] * E[j] for i, j, c in l)
pairM = lambda l: sum(abs(c) * Mn[i] * Mn[j] for i, j, c in l)
pairDE = lambda l: sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in l)
pairDM = lambda l: sum(abs(c) * (DM[i] * Mn[j] + Mn[i] * DM[j]) for i, j, c in l)
eF, eG, mF, mG = pairE(CF), pairE(CG), pairM(CF), pairM(CG)
eH = eF * pairDE(CG) - eG * pairDE(CF)
mH = mF * pairDM(CG) + mG * pairDM(CF)
eP, mP = E[0] - E[1], Mn[0] + Mn[1]
eS = 4 * eH * eH - eP * eP * (eF * (4 * eG ** 3 + 4 * eG * eG * eF - 92 * eG * eF * eF - 199 * eF ** 3))
mS = 4 * mH * mH + mP * mP * (mF * (4 * mG ** 3 + 4 * mG * mG * mF + 92 * mG * mF * mF + 199 * mF ** 3))
assert eS % BB ** (N + 1) == 0 and mS < BB
print(f"certificate: B = 2^{LOGB}, l^1 bound has {mS.bit_length()} bits, B^{N + 1} | e_S: True")


def fmt(lst, width=100, indent="    "):
    out, line = [], indent
    for i, v in enumerate(lst):
        tok = str(v) + ("," if i + 1 < len(lst) else "")
        if len(line) + len(tok) + 1 > width and line.strip():
            out.append(line.rstrip())
            line = indent
        line += tok + " "
    out.append(line.rstrip())
    return "\n".join(out)


def qform(G):
    return (f"{G[0][0]} * a * a + {G[1][1]} * b * b + {G[2][2]} * c * c + {G[3][3]} * d * d + "
            f"({2 * G[0][1]}) * a * b +\n  ({2 * G[0][2]}) * a * c + ({2 * G[0][3]}) * a * d + "
            f"({2 * G[1][2]}) * b * c + ({2 * G[1][3]}) * b * d + ({2 * G[2][3]}) * c * d")


blocks = []
for k in "ABC":
    b = BOX[k]
    blocks.append(f"""/-- `r_{k}(2m)` for `m = 0, …, 63`. -/
def sh63{k} : List ℕ := [
{fmt(SH[k])}]

/-- The quadratic form of the lattice `{k}` with explicit coefficients. -/
def q37{k} (a b c d : ℤ) : ℤ :=
  {qform(LAT[k][0])}

theorem qf_gram{k} (a b c d : ℤ) : qf gram{k}.G a b c d = q37{k} a b c d := by
  simp [qf, q37{k}, gram{k}]

/-- **The packed histogram of `{k}` for `Q ≤ 126`**: one pass over the box
`|x| ≤ ({b[0]}, {b[1]}, {b[2]}, {b[3]})`, in base `2¹⁶`. -/
theorem hist63{k} : boxPow (2 ^ {HB}) 63 q37{k} {b[0]} {b[1]} {b[2]} {b[3]} = pack (2 ^ {HB}) sh63{k} := by
  decide +kernel

/-- **`θ_{k}` up to `q⁶³`.** -/
theorem agree63{k} : AgreeTo 63 t{k} (zN sh63{k}) :=
  agree_of_boxPow37 (by norm_num) gram{k} q37{k} qf_gram{k} {b[0]} {b[1]} {b[2]} {b[3]} sh63{k}
    (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist63{k}
""")

template = TEMPLATE
out = template.replace("@@SHELLS@@", "\n".join(blocks))
(ROOT / "X0ThirtySevenBShells.lean").write_text(out)
print("wrote", ROOT / "X0ThirtySevenBShells.lean")
