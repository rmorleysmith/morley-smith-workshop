"""Generate the Lean files that prove `Coeffs389` (the weight-20 identity for 389a1 up to q^650).

Reads the lattices `L_k`, the lists `cF`, `cG` and the eigenvector `vList` from the Lean sources,
computes the theta series r_k(2m) for m <= 650 of the 14 lattices in the support of v, checks the
identity 4 h^2 = phi^2 F (4G^3 + 4G^2 F - 8 G F^2 + F^3) coefficient by coefficient up to q^650 in
exact integer arithmetic, computes the l^1 bound used by the Kronecker certificate, and writes

  tau-track/TauTrack/BSDLadder/Coeffs389/Theta<k>.lean   (one per lattice)
  tau-track/TauTrack/BSDLadder/Coeffs389/Proof.lean

Run from the repository root:  ~/Math/.venv/bin/python scripts/numerics/coeffs389_lean.py
"""
import re
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "tau-track" / "TauTrack" / "BSDLadder"
N = 650
HB = 24  # histogram base 2^24

data = (ROOT / "Newform389Data.lean").read_text()
shells = (ROOT / "X0ThreeEightyNineShells.lean").read_text()


def mat(s):
    return [[int(v) for v in row.split(",")] for row in s.split(";")]


LAT = {}
for m in re.finditer(r"def L(\d+) : Gram389 where\s+G := !!\[(.*?)\]\s+A := !!\[(.*?)\]", data, re.S):
    LAT[int(m.group(1))] = (mat(m.group(2)), mat(m.group(3)))
assert len(LAT) == 22

vlist = [int(v) for v in re.search(r"def vList : List ℤ := \[(.*?)\]", data, re.S).group(1).split(",")]
S14 = [k for k in range(22) if vlist[k] != 0]
assert S14 == [0, 1, 2, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 20]


def triples(name):
    body = re.search(r"def " + name + r" : List \(ℕ × ℕ × ℤ\) := \[(.*?)\]\n", shells, re.S).group(1)
    return [tuple(int(v) for v in t) for t in re.findall(r"\((-?\d+), (-?\d+), (-?\d+)\)", body)]


cF, cG = triples("cF"), triples("cG")
assert len(cF) == 82 and len(cG) == 88


def box(A):
    bs = []
    for i in range(4):
        b = 0
        while not 2 * N * A[i][i] < 389 * (b + 1) ** 2:
            b += 1
        bs.append(b)
    return bs


def theta(G, bs):
    r = [0] * (N + 1)
    g = G
    for a in range(-bs[0], bs[0] + 1):
        for b in range(-bs[1], bs[1] + 1):
            qab = g[0][0]*a*a + g[1][1]*b*b + 2*g[0][1]*a*b
            for c in range(-bs[2], bs[2] + 1):
                qabc = qab + g[2][2]*c*c + 2*g[0][2]*a*c + 2*g[1][2]*b*c
                lin = 2*(g[0][3]*a + g[1][3]*b + g[2][3]*c)
                for d in range(-bs[3], bs[3] + 1):
                    q = qabc + g[3][3]*d*d + lin*d
                    assert q >= 0 and q % 2 == 0
                    if q <= 2 * N:
                        r[q // 2] += 1
    return r


TH, BOX = {}, {}
for k in S14:
    G, A = LAT[k]
    BOX[k] = box(A)
    TH[k] = theta(G, BOX[k])
    old = re.search(r"def sh%d : List ℕ := \[(.*?)\]" % k, shells, re.S)
    assert [int(v) for v in old.group(1).split(",")] == TH[k][:21], k
    assert max(TH[k]) < 2 ** HB
    assert (2*BOX[k][0]+1)*(2*BOX[k][1]+1)*(2*BOX[k][2]+1)*(2*BOX[k][3]+1) < 2 ** HB


def mul(a, b):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                c[i + j] += x * b[j]
    return c


def lin(*terms):
    c = [0] * (N + 1)
    for coef, a in terms:
        for i in range(N + 1):
            c[i] += coef * a[i]
    return c


def D(a):
    return [n * x for n, x in enumerate(a)]


def pair(l):
    c = [0] * (N + 1)
    for i, j, co in l:
        p = mul(TH[i], TH[j])
        for n in range(N + 1):
            c[n] += co * p[n]
    return c


F, G_ = pair(cF), pair(cG)
phi = lin(*[(vlist[k], TH[k]) for k in S14])
assert F[:6] == [0, 0, 4, 0, -8, -4] and G_[:4] == [4, 8, 8, 8] and phi[:4] == [0, 2, -4, -4]
h = lin((1, mul(F, D(G_))), (-1, mul(G_, D(F))))
G2, F2 = mul(G_, G_), mul(F, F)
inner = lin((4, mul(G2, G_)), (4, mul(G2, F)), (-8, mul(G_, F2)), (1, mul(F2, F)))
lhs = [4 * x for x in mul(h, h)]
rhs = mul(mul(phi, phi), mul(F, inner))
assert lhs == rhs, "the identity fails"
print("identity 4h^2 = phi^2 F I holds for q^0..q^%d; max |coefficient| has %d digits"
      % (N, len(str(max(abs(x) for x in lhs)))))

# the l^1 bound of the certificate, by the same recipe as the Lean term
M = {k: sum(TH[k]) for k in S14}
DM = {k: sum(n * x for n, x in enumerate(TH[k])) for k in S14}
mF = sum(abs(c) * M[i] * M[j] for i, j, c in cF)
mG = sum(abs(c) * M[i] * M[j] for i, j, c in cG)
mDF = sum(abs(c) * (DM[i] * M[j] + M[i] * DM[j]) for i, j, c in cF)
mDG = sum(abs(c) * (DM[i] * M[j] + M[i] * DM[j]) for i, j, c in cG)
mPhi = sum(abs(vlist[k]) * M[k] for k in S14)
mH = mF * mDG + mG * mDF
mS = 4 * (mH * mH) + (mPhi * mPhi) * (mF * (4 * (mG*mG*mG) + 4 * (mG*mG*mF) + 8 * (mG*(mF*mF)) + mF*mF*mF))
W = mS.bit_length() + 1
print("l^1 bound has %d bits; evaluation base 2^%d" % (mS.bit_length(), W))

# sanity: the Kronecker evaluation itself
BBv = 2 ** W
E = {k: sum(x * BBv ** n for n, x in enumerate(TH[k])) for k in S14}
DE = {k: sum(n * x * BBv ** n for n, x in enumerate(TH[k])) for k in S14}
eF = sum(c * E[i] * E[j] for i, j, c in cF)
eG = sum(c * E[i] * E[j] for i, j, c in cG)
eDF = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cF)
eDG = sum(c * (DE[i] * E[j] + E[i] * DE[j]) for i, j, c in cG)
ePhi = sum(vlist[k] * E[k] for k in S14)
eH = eF * eDG - eG * eDF
eS = 4 * (eH * eH) - (ePhi * ePhi) * (eF * (4 * (eG*eG*eG) + 4 * (eG*eG*eF) - 8 * (eG*(eF*eF)) + eF*eF*eF))
assert eS % BBv ** (N + 1) == 0 and mS < BBv


def wrap(items, indent=4, width=100):
    lines, cur = [], " " * indent
    for idx, it in enumerate(items):
        tok = it + ("," if idx < len(items) - 1 else "")
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def qexpr(G):
    def t(c, mon):
        return ("(%d)" % c if c < 0 else "%d" % c) + mon
    return (" + ".join([t(G[0][0], " * a * a"), t(G[1][1], " * b * b"), t(G[2][2], " * c * c"),
                        t(G[3][3], " * d * d"), t(2*G[0][1], " * a * b"), t(2*G[0][2], " * a * c"),
                        t(2*G[0][3], " * a * d"), t(2*G[1][2], " * b * c"), t(2*G[1][3], " * b * d"),
                        t(2*G[2][3], " * c * d")]))


OUT = ROOT / "Coeffs389"
OUT.mkdir(exist_ok=True)
for k in S14:
    G, A = LAT[k]
    b = BOX[k]
    pts = (2*b[0]+1)*(2*b[1]+1)*(2*b[2]+1)*(2*b[3]+1)
    q = qexpr(G)
    qlines = wrap(q.split(" + "), indent=2).replace(",", " +")
    (OUT / f"Theta{k}.lean").write_text(f"""import TauTrack.BSDLadder.KroneckerCert

/-!
# The theta series of the lattice `L{k}` of level 389 up to `q⁶⁵⁰`

`sh650_{k}` lists the representation numbers `r(2m)`, `0 ≤ m ≤ 650`, of the quaternary form of
`L{k}` (`Newform389Data.lean`). `hist650_{k}` is one kernel computation: the packed histogram of the
form over the box `|x| ≤ ({b[0]}, {b[1]}, {b[2]}, {b[3]})` ({pts} points) in base `2²⁴` equals the
packed table. `agree650_{k}` is the consequence for `thetaZ389 {k}`
(`Kronecker.agree_of_boxPow`).

Generated by `scripts/numerics/coeffs389_lean.py`.
-/

namespace TauTrack.BSDLadder.X0ThreeEightyNine

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Newform389 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven

/-- `r(2m)`, `m ≤ 650`, for the lattice `L{k}`. -/
def sh650_{k} : List ℕ := [
{wrap([str(v) for v in TH[k]])}]

/-- The quadratic form of `L{k}` with explicit coefficients. -/
def q389_{k} (a b c d : ℤ) : ℤ :=
{qlines}

theorem qf_L{k} (a b c d : ℤ) : qf L{k}.G a b c d = q389_{k} a b c d := by
  simp [qf, q389_{k}, L{k}]

set_option maxRecDepth 100000 in
/-- **The packed histogram of `L{k}` for `Q ≤ 1300`.** -/
theorem hist650_{k} :
    boxPow (2 ^ 24) 650 q389_{k} {b[0]} {b[1]} {b[2]} {b[3]} = pack (2 ^ 24) sh650_{k} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ_{k}` up to `q⁶⁵⁰`.** -/
theorem agree650_{k} : AgreeTo 650 (thetaZ389 {k}) (zN sh650_{k}) :=
  agree_of_boxPow (by norm_num) L{k} rfl q389_{k} qf_L{k} {b[0]} {b[1]} {b[2]} {b[3]} sh650_{k}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist650_{k}

end TauTrack.BSDLadder.X0ThreeEightyNine
""")

phiL = ", ".join("(%d, %d)" % (k, vlist[k]) for k in S14)
imports = "\n".join(f"import TauTrack.BSDLadder.Coeffs389.Theta{k}" for k in S14)
shall = ", ".join((f"sh650_{k}" if k in S14 else "[]") for k in range(22))
agrees = ", ".join(f"agree650_{k}" for k in S14)
cases = " | ".join(["rfl"] * len(S14))
(OUT / "Proof.lean").write_text(f"""{imports}
import TauTrack.BSDLadder.X0ThreeEightyNineCurve

/-!
# `Coeffs389`: the weight-20 identity for 389a1 up to `q⁶⁵⁰`, and its consequences

`Coeffs389` (`X0ThreeEightyNineShells.lean`) asserts that the coefficients `q⁰, …, q⁶⁵⁰` of
`4h²` and of `φ²·F·(4G³ + 4G²F − 8GF² + F³)` agree, where `F`, `G` are integer combinations of
products of the theta series of 14 quaternary lattices of level 389, `h = F·θG − G·θF` and
`φ = 2f`. It was the one named input of `X0ThreeEightyNineCurve.lean`. This file proves it.

## Proof

* The theta series `θₖ` up to `q⁶⁵⁰` are the tables `sh650_k` (`Coeffs389/Theta<k>.lean`, one
  packed histogram per lattice).
* Put `B = 2^{W}`. Each `θₖ` and `q dθₖ/dq` has a Kronecker certificate (`Kronecker.Cert`): its
  evaluation at `B` (`E k`, `DE k`) and its `ℓ¹` norm (`M k`, `DM k`), read off the table.
* Certificates pass through sums and products, so the series
  `S = 4h² − φ²·F·(4G³ + 4G²F − 8GF² + F³)` has the certificate `(eS, mS)` (`cert_S`).
* The kernel checks `B⁶⁵¹ ∣ eS` (`eS_mod`) and `mS < B` (`mS_lt`). Hence the coefficients
  `q⁰, …, q⁶⁵⁰` of `S` vanish (`Kronecker.Cert.coeff_eq_zero`).

## Consequences (all without hypotheses)

* `rel389`: the identity `4h² = φ²·F·I` in `ℤ⟦q⟧` (Sturm's bound for `M₂₀(Γ₀(389))`).
* `traces389`: `a_p(f) = a_p(E)` at every prime, for `E` = 389a1 and the theta newform `f`
  (Honda's route).
* `coeff_eq_LFunction_389a1`: modularity of 389a1, `aₙ(f) = aₙ(E)` for every `n`.
* `analyticOrderNatAt_eq_finrank_389a1`, `analyticOrderNatAt_eq_two_389a1`: every continuation
  of `L(E, s)` to an open set containing 1 vanishes there to order `rank E(ℚ) = 2`.

The tables and this file are generated by `scripts/numerics/coeffs389_lean.py`, which also checks
the identity in exact integer arithmetic.
-/

open PowerSeries

namespace TauTrack.BSDLadder.X0ThreeEightyNine

open TauTrack.BSDLadder.Newform389 TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven

/-! ## The tables -/

/-- The tables `r_k(2m)`, `m ≤ 650`, indexed by the lattice (empty off the support of `v`). -/
def shAll650 : List (List ℕ) :=
  [{shall}]

/-- The table of `L_k`. -/
def sh650 (k : ℕ) : List ℕ := shAll650.getD k []

theorem agree650 {{k : ℕ}} (hk : k ∈ S14) : AgreeTo 650 (thetaZ389 k) (zN (sh650 k)) := by
  simp only [S14, List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain {cases} := hk
  exacts [{agrees}]

set_option maxRecDepth 100000 in
theorem length_sh650 : ∀ k ∈ S14, (sh650 k).length = 650 + 1 := by decide +kernel

/-! ## The base certificates -/

/-- The evaluation base `2^{W}`. -/
def BB : ℤ := 2 ^ {W}

/-- `θ_k(B)`, truncated at `q⁶⁵⁰`. -/
def E (k : ℕ) : ℤ := packI BB (sh650 k)

/-- The `ℓ¹` norm of `θ_k` up to `q⁶⁵⁰`. -/
def M (k : ℕ) : ℤ := packI 1 (sh650 k)

/-- `(q dθ_k/dq)(B)`, truncated at `q⁶⁵⁰`. -/
def DE (k : ℕ) : ℤ := packD BB 0 (sh650 k)

/-- The `ℓ¹` norm of `q dθ_k/dq` up to `q⁶⁵⁰`. -/
def DM (k : ℕ) : ℤ := packD 1 0 (sh650 k)

theorem cert_th {{k : ℕ}} (hk : k ∈ S14) : Cert BB 650 (thetaZ389 k) (E k) (M k) :=
  cert_of_agree BB (agree650 hk) (length_sh650 k hk)

theorem cert_dth {{k : ℕ}} (hk : k ∈ S14) : Cert BB 650 (Szpiro.Cartier.theta (thetaZ389 k)) (DE k) (DM k) :=
  cert_theta_of_agree BB (agree650 hk) (length_sh650 k hk)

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

theorem pairSum_cons (t : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    pairSum (t :: l) = C t.2.2 * (thetaZ389 t.1 * thetaZ389 t.2.1) + pairSum l := by
  rw [pairSum, pairSum, List.map_cons, List.sum_cons]

theorem theta_zero : Szpiro.Cartier.theta (0 : ℤ⟦X⟧) = 0 := by
  have h := Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
  simpa using h

theorem cert_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ∈ S14 ∧ t.2.1 ∈ S14) :
    Cert BB 650 (pairSum l) (pairE l) (pairM l) := by
  induction l with
  | nil => exact Cert.zero BB 650
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := ((cert_th ht.1).mul (cert_th ht.2)).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum_cons, pairE, pairM, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

theorem cert_theta_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ∈ S14 ∧ t.2.1 ∈ S14) :
    Cert BB 650 (Szpiro.Cartier.theta (pairSum l)) (pairDE l) (pairDM l) := by
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum []) = 0 := theta_zero
    rw [h]
    exact Cert.zero BB 650
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := (((cert_dth ht.1).mul (cert_th ht.2)).add
      ((cert_th ht.1).mul (cert_dth ht.2))).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum_cons, Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_mul, pairDE, pairDM, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

/-! ## `φ = Σ vₖθₖ` -/

/-- The support of `v` with its values. -/
def phiL : List (ℕ × ℤ) := [{phiL}]

/-- `Σ v θₖ` over a list of pairs `(k, v)`. -/
noncomputable def linSum (l : List (ℕ × ℤ)) : ℤ⟦X⟧ := (l.map fun t ↦ C t.2 * thetaZ389 t.1).sum

/-- The evaluation of `Σ v θₖ`. -/
def linE (l : List (ℕ × ℤ)) : ℤ := (l.map fun t ↦ t.2 * E t.1).sum

/-- The bound of `Σ v θₖ`. -/
def linM (l : List (ℕ × ℤ)) : ℤ := (l.map fun t ↦ |t.2| * M t.1).sum

theorem cert_linSum (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ∈ S14) :
    Cert BB 650 (linSum l) (linE l) (linM l) := by
  induction l with
  | nil => exact Cert.zero BB 650
  | cons t l ih =>
    have h := (cert_th (hl t List.mem_cons_self)).C_mul t.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [linSum, linE, linM, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    exact h.add hr

theorem phiZ_eq_linSum : phiZ = linSum phiL := by
  ext n
  simp only [phiZ, coeff_mk, R, linSum, phiL, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_add, coeff_C_mul, thetaZ389, add_zero]
  simp [Finset.sum_range_succ, vv, vList]
  ring

theorem phiL_mem : ∀ t ∈ phiL, t.1 ∈ S14 := by decide

/-! ## The certificate of the identity -/

/-- The evaluation of `F`. -/
def eF : ℤ := pairE cF

/-- The evaluation of `G`. -/
def eG : ℤ := pairE cG

/-- The evaluation of `h = F·θG − G·θF`. -/
def eH : ℤ := eF * pairDE cG - eG * pairDE cF

/-- The evaluation of `φ`. -/
def ePhi : ℤ := linE phiL

/-- The evaluation of `S = 4h² − φ²·F·(4G³ + 4G²F − 8GF² + F³)`. -/
def eS : ℤ :=
  4 * (eH * eH) - ePhi * ePhi * (eF * (4 * (eG * eG * eG) + 4 * (eG * eG * eF) -
    8 * (eG * (eF * eF)) + eF * eF * eF))

/-- The bound of `F`. -/
def mF : ℤ := pairM cF

/-- The bound of `G`. -/
def mG : ℤ := pairM cG

/-- The bound of `h`. -/
def mH : ℤ := mF * pairDM cG + mG * pairDM cF

/-- The bound of `φ`. -/
def mPhi : ℤ := linM phiL

/-- The bound of `S`. -/
def mS : ℤ :=
  |4| * (mH * mH) + mPhi * mPhi * (mF * (|4| * (mG * mG * mG) + |4| * (mG * mG * mF) +
    |8| * (mG * (mF * mF)) + mF * mF * mF))

/-- `S = 4h² − φ²·F·I`, written with products of two factors. -/
noncomputable def S389 : ℤ⟦X⟧ :=
  C 4 * (hint389 * hint389) - phiZ * phiZ * (F389 * (C 4 * (G389 * G389 * G389) +
    C 4 * (G389 * G389 * F389) - C 8 * (G389 * (F389 * F389)) + F389 * F389 * F389))

theorem S389_eq : S389 = 4 * hint389 ^ 2 - phiZ ^ 2 * (F389 * inner389) := by
  rw [S389, inner389]
  simp only [map_ofNat]
  ring

theorem cert_S : Cert BB 650 S389 eS mS := by
  have hF : Cert BB 650 F389 eF mF := cert_pairSum cF cF_mem
  have hG : Cert BB 650 G389 eG mG := cert_pairSum cG cG_mem
  have hDF : Cert BB 650 (Szpiro.Cartier.theta F389) (pairDE cF) (pairDM cF) := cert_theta_pairSum cF cF_mem
  have hDG : Cert BB 650 (Szpiro.Cartier.theta G389) (pairDE cG) (pairDM cG) := cert_theta_pairSum cG cG_mem
  have hH : Cert BB 650 hint389 eH mH := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB 650 phiZ ePhi mPhi := by
    rw [phiZ_eq_linSum]
    exact cert_linSum phiL phiL_mem
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul 4
  have h3 := (hG.mul (hF.mul hF)).C_mul 8
  have h4 := (hF.mul hF).mul hF
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).sub h3).add h4)))

set_option maxRecDepth 100000 in
/-- **`B⁶⁵¹` divides the evaluation of `S`** (kernel). -/
theorem eS_mod : eS % BB ^ (650 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : mS < BB := by decide +kernel

/-! ## The identity and its consequences -/

/-- **The weight-20 identity for the coefficients `q⁰, …, q⁶⁵⁰`.** -/
theorem coeffs389 : Coeffs389 := by
  intro n hn
  have h := cert_S.coeff_eq_zero eS_mod mS_lt n hn
  rw [S389_eq, map_sub, sub_eq_zero] at h
  exact h

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S52 TauTrack.BSDLadder.Rank389 TauTrack.S51
open scoped MatrixGroups

/-- **The weight-20 identity `4h² = φ²·F·I` in `ℤ⟦q⟧`.** -/
theorem rel389 : Rel389 := rel389_of_coeffs coeffs389

/-- **Eichler–Shimura for 389a1**: `a_p(f) = a_p(E)` at every prime. -/
theorem traces389 : Traces389 newform389 := traces389_of_coeffs coeffs389

/-- **Modularity of 389a1**: `aₙ(f) = aₙ(E)` for every `n`, for the theta newform `f` of level
389. -/
theorem coeff_eq_LFunction_389a1 (n : ℕ) :
    (qExpansion 1 newform389.toCuspForm).coeff n = (E389Q.LFunction n : ℂ) :=
  coeff_eq_LFunction_of_coeffs coeffs389 n

/-- **The rank clause of the Birch–Swinnerton-Dyer conjecture for 389a1**: every continuation of
`L(E, s)` to an open set containing 1 vanishes there to order `rank E(ℚ) = 2`. -/
theorem analyticOrderNatAt_eq_finrank_389a1 ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E389Q.toAffine.Point :=
  analyticOrderNatAt_eq_finrank_389a1_of_coeffs coeffs389 hF h₁

/-- **`ord_{{s = 1}} L(389a1, s) = 2`**: every continuation of `L(E, s)` to an open set containing 1
vanishes there to order exactly 2. -/
theorem analyticOrderNatAt_eq_two_389a1 ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = 2 := by
  rw [analyticOrderNatAt_eq_finrank_389a1 hF h₁]
  exact finrank_point_curve389a1

end TauTrack.BSDLadder.X0ThreeEightyNine
""")
print("wrote", len(S14), "theta files and Proof.lean; W =", W)
