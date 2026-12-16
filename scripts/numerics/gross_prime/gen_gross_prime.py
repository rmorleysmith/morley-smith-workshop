"""Generator for Gross's formula at a prime level p (Lean modules in tau-track/TauTrack/GrossPrime/).

From the generated quaternion data of level p (`TernarySplit/Q{p}*.lean`: the lattices
L_ij = I_i^{-1} I_j, the weights w_i, Gross's ternary lattices S_i, the Brandt eigenline psi of
the elliptic curve of conductor p with its line certificate at ell = 2) this script writes:

  Q{p}Theta2_{g}   r_ij(2m) for m <= M2 = ell (sturmN p - 1), by packed histograms (kernel checked);
  Q{p}Hecke        the table, r_ij(2m) = table for m <= M2, the Hecke table check (one kernel
                   evaluation) and `heckeThetaRel{p}`: T_ell theta_ij = sum_k B(ell)_jk theta_ik;
  Q{p}Gross        `gross_formula_{p}`: for every negative fundamental D with chi_D(p) = -1,
                   Gross's Prop. 6.4 for the Gross point c_D gives
                   sqrt|D| L(f,1) L(f x chi_D,1) = 2 pi^2 <f,f> (sum_i psi_i e_i(D))^2 / <psi,psi>.

Every number written into a Lean file is recomputed here and checked: the histograms against the
level's existing theta tables (to Sturm's bound), the Hecke relation exactly over Q, and
<psi, psi>. Credit: Gross (1987), Eichler (1955), Pizer (1980), Sturm (1987).

Run: ~/Math/.venv/bin/python -I gen_gross_prime.py <p> [--out DIR] [--per-file K]
"""
import os
import re
import sys
import glob
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
TS = os.path.join(ROOT, "tau-track", "TauTrack", "TernarySplit")
OUT = os.path.join(ROOT, "tau-track", "TauTrack", "GrossPrime")

# The corpus newform of each level: (namespace, cusp form, newform, coe lemma, character lemma).
NEWFORM = {
    17: ("TauTrack.BSDLadder.Level17", "cusp17", "newform17", "coe_newform17", "data17.newform_χ"),
    19: ("TauTrack.BSDLadder.Level19", "cusp19", "newform19", "coe_newform19", "data19.newform_χ"),
    67: ("TauTrack.Level67", "cusp67", "newform67", "coe_newform67", "newform67_χ"),
    73: ("TauTrack.Level73", "cusp73", "newform73", "coe_newform73", "newform73_χ"),
    109: ("TauTrack.Level109", "cusp109", "newform109", "coe_newform109", "newform109_χ"),
    89: ("TauTrack.Level89", "cusp89", "newform89", "coe_newform89", "newform89_χ"),
    113: ("TauTrack.Level113", "cusp113", "newform113", "coe_newform113", "newform113_χ"),
}
# Levels whose Eigen file does not identify the Brandt form with the corpus newform: the Gross
# module proves `form_eq` and Eichler's identity itself, importing the newform's file.
NEWFORM_IMPORT = {89: "TauTrack.Level89.Newform89", 113: "TauTrack.Level113.Newform113",
                  11: "TauTrack.GrossZagier.GrossProjections"}
# Levels whose form is not given as a TauCeti `Newform`: the Hecke-sequence lemma of the corpus.
NEWFORM[11] = ("TauTrack", "eta11Form", None, None, None)
HECKE = {11: "TauTrack.GrossZagier.GrossProjections.isWeightTwoHeckeSeq_eta11Form"}


def say(*a):
    print(*a, file=sys.stderr)


def mat(s):
    rows = [r.strip() for r in s.replace("\n", " ").split(";")]
    return [[int(x) for x in r.split(",")] for r in rows]


def sturmN(p):
    return 2 * (p + 1) // 12 + 1


def load(p, c=0):
    files = sorted(glob.glob(os.path.join(TS, f"Q{p}[A-Z]*.lean")))
    src = "".join(open(f).read() for f in files)
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    h = len(w)
    S = [mat(re.search(rf"def S{p}_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[(.*?)\]", src, re.S).group(1))
         for i in range(h)]
    G, A = {}, {}
    for i in range(h):
        for j in range(i, h):
            m = re.search(rf"def L{p}_{i}_{j} : EvenQuatGram {p} where\s*G := !!\[(.*?)\]\s*A := !!\[(.*?)\]",
                          src, re.S)
            G[(i, j)], A[(i, j)] = mat(m.group(1)), mat(m.group(2))
    sh = {}
    for i in range(h):
        for j in range(i, h):
            m = re.search(rf"def sh{p}_{i}_{j} : List ℕ := \[(.*?)\]", src)
            sh[(i, j)] = [int(x) for x in m.group(1).split(",")]
    psi = [int(x) for x in re.search(rf"def psi{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src).group(1).split(",")]
    ells = [int(x) for x in re.search(rf"def ells{p}_{c} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    aps = [int(x) for x in re.search(rf"def aps{p}_{c} : Fin \d+ → ℤ := !\[(.*?)\]", src).group(1).split(",")]
    m = re.search(rf"theorem kerCert{p}_{c} : LineCert kerN{p}_{c} kerC{p}_{c} (\d+) psi{p}_{c} (\d+)", src)
    d, a0 = int(m.group(1)), int(m.group(2))
    lam = [int(x) for x in re.search(rf"def lamList{p}_{c} : List ℤ := \[(.*?)\]", src).group(1).split(",")]
    has_eq = re.search(rf"theorem form{p}_{c}_eq\b", src) is not None
    return dict(has_eq=has_eq, p=p, c=c, h=h, w=w, S=S, G=G, A=A, sh=sh, psi=psi, ells=ells, aps=aps, d=d, a0=a0, lam=lam)


def box_counts(G, A, p, M):
    bs = []
    for k in range(4):
        b = 0
        while not (2 * M * A[k][k] < p * (b + 1) ** 2):
            b += 1
        bs.append(b)
    cnt = [0] * (M + 1)
    R = [range(-b, b + 1) for b in bs]
    for x0 in R[0]:
        for x1 in R[1]:
            for x2 in R[2]:
                for x3 in R[3]:
                    x = (x0, x1, x2, x3)
                    q = sum(G[a][b] * x[a] * x[b] for a in range(4) for b in range(4))
                    if q <= 2 * M:
                        assert q % 2 == 0
                        cnt[q // 2] += 1
    npts = 1
    for b in bs:
        npts *= 2 * b + 1
    return bs, cnt, npts


def hecke_check(Lv, tab, ell):
    h, w, S = Lv["h"], Lv["w"], sturmN(Lv["p"])
    T = lambda i, j: tab[(min(i, j), max(i, j))]
    for i in range(h):
        for j in range(h):
            for m in range(S):
                lhs = T(i, j)[ell * m] + (ell * T(i, j)[m // ell] if m % ell == 0 else 0)
                rhs = 0
                for k in range(h):
                    r = T(j, k)[ell]
                    assert r % (2 * w[k]) == 0
                    rhs += r // (2 * w[k]) * T(i, k)[m]
                assert lhs == rhs, (i, j, m, lhs, rhs)


def header(p, title, body, imports):
    imp = "".join(f"import {x}\n" for x in imports)
    return f"""{imp}
/-!
# {title}

{body}
Generated by `scripts/numerics/gross_prime/gen_gross_prime.py {p}`.
-/
"""


def theta2_module(Lv, prs, data, M2, part):
    p = Lv["p"]
    F = [header(p, f"Level {p}: the theta series of `I_i⁻¹ I_j` up to `q^{M2}` (part {part})",
                f"""For each lattice `L{p}_i_j = I_i⁻¹ I_j` below (`TernarySplit/Q{p}Pair*`):

* `sh2_{p}_i_j`: the representation numbers `r(2m)`, `0 ≤ m ≤ {M2}`;
* `hist2_{p}_i_j`: one kernel computation, the packed histogram of the form over a box containing
  every vector with `Q ≤ {2 * M2}`;
* `agree2_{p}_i_j`: `thetaZ L{p}_i_j` has the coefficients `sh2_{p}_i_j` up to `q^{M2}`
  (`Kronecker.agree_thetaZ_of_boxPow`).

`{M2} = 2·({sturmN(p)} − 1)`: the theta relation for `T_2` below Sturm's bound `{sturmN(p)}` reads the
coefficients up to `q^{M2}`.
""", [f"TauTrack.TernarySplit.Q{p}ThetaTable", "TauTrack.BSDLadder.KroneckerTheta"])]
    F.append(f"""
namespace TauTrack.GrossPrime.Q{p}

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.TernarySplit.Q{p}
""")
    for (i, j) in prs:
        bs, cnt, npts = data[(i, j)]
        Bk = 1
        while 2 ** Bk <= max(npts, max(cnt)):
            Bk += 1
        X = f"{p}_{i}_{j}"
        F.append(f"""
/-- `r(2m)`, `m ≤ {M2}`, for `I_{i}⁻¹ I_{j}`. -/
def sh2_{X} : List ℕ := [{", ".join(str(x) for x in cnt)}]

set_option maxRecDepth 100000 in
/-- The packed histogram of `I_{i}⁻¹ I_{j}` for `Q ≤ {2 * M2}`: the box
`|x| ≤ ({bs[0]}, {bs[1]}, {bs[2]}, {bs[3]})` has {npts} points. -/
theorem hist2_{X} :
    boxPow (2 ^ {Bk}) {M2} q{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} = pack (2 ^ {Bk}) sh2_{X} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`θ` of `I_{i}⁻¹ I_{j}` up to `q^{M2}`.** -/
theorem agree2_{X} : AgreeTo {M2} (thetaZ L{X}) (zN sh2_{X}) :=
  agree_thetaZ_of_boxPow (by norm_num) L{X} q{X} qf{X} {bs[0]} {bs[1]} {bs[2]} {bs[3]} sh2_{X}
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist2_{X}
""")
    F.append(f"\nend TauTrack.GrossPrime.Q{p}\n")
    return "".join(F)


def hecke_module(Lv, parts, M2, ell):
    p, h = Lv["p"], Lv["h"]
    F = [header(p, f"Level {p}: the Hecke operator `T_{ell}` on the theta series",
                f"""* `shAll2_{p} i j`: `r_ij(2m)` for `m ≤ {M2}`, and `rep2_latAll{p}`: **the table is the theta
  series** (`agree2_{p}_i_j`, `Q{p}Theta2_*`).
* `heckeTable{p}`: **`r_ij(2{ell}n) + {ell}·r_ij(2n/{ell}) = Σ_k B({ell})_jk r_ik(2n)` for `n < {sturmN(p)}`**,
  one kernel evaluation (`GrossPrime.HeckeTableCheck`).
* `heckeThetaRel{p}`: **`T_{ell} θ_ij = Σ_k B({ell})_jk θ_ik`** in `M₂(Γ₀({p}))` for all `i, j`
  (`GrossPrime.heckeThetaRel_of_check`, Sturm's bound).

Classical links (recalled): M. Eichler (1955), the Brandt matrices as the Hecke operators on theta
series; B. Gross (1987), Prop. 4.4; J. Sturm (1987). No novelty is claimed.
""", [f"TauTrack.GrossPrime.{x}" for x in parts] + ["TauTrack.GrossPrime.HeckeTheta",
                                                     f"TauTrack.TernarySplit.Q{p}System"])]
    F.append(f"""
namespace TauTrack.GrossPrime.Q{p}

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.TernarySplit.ThetaBrandt
open TauTrack.TernarySplit.Q{p}
""")
    for k in range(h):
        items = [f"sh2_{p}_{min(k, j)}_{max(k, j)}" for j in range(h)]
        F.append(f"""
/-- Row `{k}` of `shUp2_{p}` (entries `j < {k}` are placeholders, never used). -/
def shUp2_{p}Row_{k} : Fin {h} → List ℕ :=
  ![{", ".join(items)}]
""")
    F.append(f"""
/-- The table `shUp2_{p}` (entries `(i, j)`, `i ≤ j`). -/
def shUp2_{p} : Fin {h} → Fin {h} → List ℕ :=
  ![{", ".join(f"shUp2_{p}Row_{k}" for k in range(h))}]
""")
    for k in range(h):
        cases = []
        for j in range(h):
            if j < k:
                cases.append("  · exact absurd hj (by decide)")
            else:
                cases.append(f"  · exact agree2_{p}_{k}_{j}")
        F.append(f"""
set_option maxRecDepth 20000 in
theorem agreeUpRow2_{p}_{k} (j : Fin {h}) (hj : {k} ≤ (j : ℕ)) :
    AgreeTo {M2} (thetaZ (latUp{p} {k} j)) (zN (shUp2_{p} {k} j)) := by
  fin_cases j
""" + "\n".join(cases) + "\n")
    F.append(f"""
/-- **`θ` of `I_i⁻¹ I_j` up to `q^{M2}`**, `i ≤ j`. -/
theorem agreeUp2_{p} (i j : Fin {h}) (h : i ≤ j) :
    AgreeTo {M2} (thetaZ (latUp{p} i j)) (zN (shUp2_{p} i j)) := by
  fin_cases i
""" + "\n".join(f"  · exact agreeUpRow2_{p}_{k} j h" for k in range(h)) + f"""

/-- `r_ij(2m)`, `m ≤ {M2}`, for all `i, j`. -/
def shAll2_{p} (i j : Fin {h}) : List ℕ := if i ≤ j then shUp2_{p} i j else shUp2_{p} j i

theorem agreeAll2_{p} (i j : Fin {h}) : AgreeTo {M2} (thetaZ (latAll{p} i j)) (zN (shAll2_{p} i j)) := by
  unfold latAll{p} shAll2_{p}
  split_ifs with h
  · exact agreeUp2_{p} i j h
  · exact agreeUp2_{p} j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ {M2}`**, from the theta table. -/
theorem rep2_latAll{p} (i j : Fin {h}) {{m : ℕ}} (hm : m ≤ {M2}) :
    r2 (latAll{p} i j) m = (shAll2_{p} i j).getD m 0 := by
  have h := agreeAll2_{p} i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-- **The theta relation of `T_{ell}` below Sturm's bound**, on the table. -/
theorem heckeTable{p} : HeckeTableCheck shAll2_{p} w{p} {ell} (sturmN {p}) := by
  decide +kernel

/-- **`T_{ell} θ_ij = Σ_k B({ell})_jk θ_ik`** at level {p}. -/
theorem heckeThetaRel{p} : HeckeThetaRel thetaData{p} (by norm_num : Nat.Prime {ell}) :=
  heckeThetaRel_of_check prime_{p} thetaData{p} _ (by norm_num)
    (heckeCheck_of_table thetaData{p} (by norm_num) shAll2_{p}
      (fun i j _ hm ↦ rep2_latAll{p} i j hm) (by decide) (by norm_num) heckeTable{p})

end TauTrack.GrossPrime.Q{p}
""")
    return "".join(F)


def gross_module(Lv, ell):
    p, h, c = Lv["p"], Lv["h"], Lv["c"]
    St = sturmN(p)
    ns_, cusp_, nf_, coe_, chi_ = NEWFORM[p]
    hecke = HECKE.get(p) or f"isWeightTwoHeckeSeq_of_newform {nf_} {cusp_} {coe_} {chi_}"
    eq_block = ""
    if not Lv["has_eq"]:
        an = NEWFORM[p][1].replace("cusp", "an")
        eq_block = f"""
theorem lamList{p}_{c}_corpus : ∀ m ≤ {St - 1}, {an}.getD m 0 = lamList{p}_{c}.getD m 0 := by
  decide

/-- **Eichler's identity at level {p}**: the Brandt form `form{p}_{c}` is the corpus newform
`{NEWFORM[p][1]}` (Sturm's bound {St}). -/
theorem form{p}_{c}_eq : form{p}_{c} = {NEWFORM[p][1]} :=
  thetaData{p}.eigenForm_eq_of_coeff (by norm_num) psi{p}_{c}_ne sum_psi{p}_{c} heig{p}_{c} hline{p}_{c}
    hcomm{p}_{c} _ fun m hm ↦ by
      have hm' : m ≤ {St - 1} := by simp only [sturmN] at hm; omega
      rw [qExpansion_{NEWFORM[p][1]}_coeff_eq m (by omega),
        show thetaData{p}.lam psi{p}_{c} {Lv['a0']} m = lam{p}_{c} m from rfl, lam{p}_{c}_eq m hm',
        ← lamList{p}_{c}_corpus m hm']
      norm_cast

/-- **Eichler's theta identity**: `Σ_j (φ_j/2w_j) θ_{{L_ij}} = φ_i f` on `ℍ`, every row `i`. -/
theorem eichler{p}_{c} (i : Fin {h}) (τ : ℍ) :
    ∑ j, ((phi{p}_{c} j : ℂ) / (2 * w{p} j)) * (latAll{p} i j).thetaForm τ =
      (phi{p}_{c} i : ℂ) * {NEWFORM[p][1]} τ := by
  rw [← form{p}_{c}_eq]
  exact theta_form{p}_{c} i τ
"""
    ns, cusp, nf, coe, chi = NEWFORM[p]
    psi, w = Lv["psi"], Lv["w"]
    pp = sum(w[i] * psi[i] ** 2 for i in range(h))
    assert Lv["ells"] == [ell]
    F = [header(p, f"Gross's formula at level {p}",
                f"""Let `f = {cusp}`, the newform of level {p} (`{ns}`), `ψ = psi{p}_{c}` its Brandt eigenline in
Gross coordinates (`TernarySplit/Q{p}Eigen`), `w = w{p}`, and for a negative fundamental
discriminant `D` let `e_i(D) = #{{y : yᵀ S_i y = |D|}}` (`emb{p}`), the number of embeddings of
`O_D` into `O_i` counted on Gross's ternary lattice `S{p} i` (`TernarySplit.Q{p}.gross{p}`,
`norm_tau{p}`), and `c_D = (e_i(D) / 2w_i)_i` the Gross point.

* `gross_formula_{p}`: **for every negative fundamental `D` with `χ_D({p}) = −1`, Gross's Proposition 6.4
  for `c_D` gives**
  `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² · ⟨f, f⟩ · (Σ_i ψ_i e_i(D))² / {pp}`,
  i.e. `8π² ⟨f, f⟩ ⟨ψ, c_D⟩² / ⟨ψ, ψ⟩` with `⟨ψ, ψ⟩ = Σ_i w_i ψ_i² = {pp}` (`wpair_psi{p}`).

The inputs are generated: Eichler's identity `eichler{p}_{c}`, the line certificate `kerCert{p}_{c}`,
the theta relation `heckeThetaRel{p}` (`Q{p}Hecke`), and the Hecke eigenvalue `a_{ell}(f) = {Lv['aps'][0]}`.
Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`) is the named hypothesis: it is Gross's
Prop. 6.4 (Gross 1987), proved in this corpus at 11 and 37 for every `D`, and checked numerically
here for every `|D| ≤ 120` (`scripts/numerics/gross_prime/gross_prime_check.py`).

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 6.4 and Prop. 11.2; M. Eichler (1955); B. Gross and D. Zagier (1986); J.-L. Waldspurger (1981);
A. Pizer (1980). No novelty is claimed.
""", [f"TauTrack.GrossPrime.Q{p}Hecke", "TauTrack.GrossPrime.Formula",
      f"TauTrack.TernarySplit.Q{p}Eigen"] + ([NEWFORM_IMPORT[p]] if p in NEWFORM_IMPORT else []))]
    F.append(f"""
open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime.Q{p}

open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q{p}
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open {ns}
{eq_block}
/-- `e_i(D) = #{{y : yᵀ S_i y = |D|}}`, the embeddings of `O_D` into `O_i`, on Gross's lattice. -/
noncomputable def emb{p} (D : ℤ) (i : Fin {h}) : ℕ := (ternSet (S{p} i) (-D)).ncard

/-- `f` is a normalised eigenform. -/
theorem isWeightTwoHeckeSeq{p} : IsWeightTwoHeckeSeq {p} (fun m ↦ (qExpansion 1 {cusp}).coeff m) :=
  {hecke}

/-- The coefficients of `f` are the Brandt eigenvalues `λ_m ∈ ℚ`. -/
theorem coeff{p}_rat (m : ℕ) : (qExpansion 1 {cusp}).coeff m = ((lam{p}_{c} m : ℚ) : ℂ) := by
  rw [← form{p}_{c}_eq]
  exact coeff_form{p}_{c} m

theorem real{p} (m : ℕ) : conj ((qExpansion 1 {cusp}).coeff m) = (qExpansion 1 {cusp}).coeff m := by
  rw [coeff{p}_rat]
  exact map_ratCast (starRingEnd ℂ) _

theorem coeff{p}_ells (k : Fin 1) :
    (qExpansion 1 {cusp}).coeff (ells{p}_{c} k) = ((aps{p}_{c} k : ℤ) : ℂ) := by
  rw [Subsingleton.elim k 0, coeff{p}_rat, show ells{p}_{c} 0 = {ell} from rfl, lam{p}_{c}_eq {ell} (by norm_num)]
  simp [lamList{p}_{c}, aps{p}_{c}]

theorem cert{p} : LineCert (fun k ↦ thetaData{p}.eigN (ells{p}_{c} k) (aps{p}_{c} k)) kerC{p}_{c} {Lv['d']}
    psi{p}_{c} {Lv['a0']} := by
  rw [show (fun k ↦ thetaData{p}.eigN (ells{p}_{c} k) (aps{p}_{c} k)) = kerN{p}_{c} from funext eigN{p}_{c}]
  exact kerCert{p}_{c}

/-- `⟨ψ, ψ⟩ = Σ_i w_i ψ_i² = {pp}`. -/
theorem wpair_psi{p} :
    wpair thetaData{p}.w (fun j ↦ (psi{p}_{c} j : ℚ)) (fun j ↦ (psi{p}_{c} j : ℚ)) = {pp} := by
  simp [wpair, Fin.sum_univ_succ, thetaData{p}, w{p}, psi{p}_{c}]
  norm_num

/-- **Gross's formula at level {p}**: for every negative fundamental discriminant `D` with
`χ_D({p}) = −1`, Gross's Proposition 6.4 for the Gross point `c_D` gives
`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² · ⟨f, f⟩ · (Σ_i ψ_i e_i(D))² / {pp}`. -/
theorem gross_formula_{p} {{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)
    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D))) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos {cusp} 1 *
        ModularForm.L two_pos (twistChiD {p} hD_fund {cusp}) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp}) *
        (((∑ i, (psi{p}_{c} i : ℚ) * emb{p} D i) ^ 2 / {pp} : ℚ) : ℂ) := by
  have h := gross_formula (by norm_num : Nat.Prime {p}) hD_neg hD_fund hχ {cusp} isWeightTwoHeckeSeq{p} real{p}
    thetaData{p} psi{p}_{c} eichler{p}_{c} (ℓ := ells{p}_{c})
    (fun k ↦ by rw [Subsingleton.elim k 0]; exact (by norm_num : Nat.Prime {ell}))
    (fun k ↦ by rw [Subsingleton.elim k 0]; exact (by norm_num : Nat.Coprime {ell} {p})) (fun k ↦ by fin_cases k; exact heckeThetaRel{p})
    coeff{p}_ells (by norm_num) psi{p}_{c}_ne cert{p} (emb{p} D) hP
  rw [wpair_psi{p}] at h
  exact h

end TauTrack.GrossPrime.Q{p}
""")
    return "".join(F)


def tdet(S):
    return (S[0][0] * (S[1][1] * S[2][2] - S[1][2] ** 2) - S[0][1] * (S[0][1] * S[2][2] - S[1][2] * S[0][2])
            + S[0][2] * (S[0][1] * S[1][2] - S[1][1] * S[0][2]))


def tern_count(S, n):
    """#{y : y^T S y = n} over the box |y_k| <= b_k, b_k minimal with A_kk n < det (b_k + 1)^2."""
    d = tdet(S)
    A = [S[1][1] * S[2][2] - S[1][2] ** 2, S[0][0] * S[2][2] - S[0][2] ** 2, S[0][0] * S[1][1] - S[0][1] ** 2]
    assert d > 0 and min(A) > 0 and S[1][1] > 0 and S[2][2] > 0
    assert all(S[a][b] == S[b][a] for a in range(3) for b in range(3))
    bs = []
    for k in range(3):
        b = 0
        while not (A[k] * n < d * (b + 1) ** 2):
            b += 1
        bs.append(b)
    cnt = 0
    for x in range(-bs[0], bs[0] + 1):
        for y in range(-bs[1], bs[1] + 1):
            for z in range(-bs[2], bs[2] + 1):
                v = (x, y, z)
                if sum(S[a][b] * v[a] * v[b] for a in range(3) for b in range(3)) == n:
                    cnt += 1
    return bs, cnt


def chi4(d):
    return 1 if d % 4 == 1 else (-1 if d % 4 == 3 else 0)


def chi3(d):
    return 1 if d % 3 == 1 else (-1 if d % 3 == 2 else 0)


SMALL = {-4: dict(tag="neg_four", chi=chi4, chiL="chi4Int", T=Fr(1, 4), T_L="1 / 4",
                  hD="TauTrack.CentralValue32.isFundamentalDiscr_neg_four", prop="grossProp64_neg_four",
                  hchi="chiD_neg_four_of_mod", mod=(4, 3)),
         -3: dict(tag="neg_three", chi=chi3, chiL="chi3Int", T=Fr(1, 6), T_L="1 / 6",
                  hD="isFundamentalDiscr_neg_three", prop="grossProp64_neg_three",
                  hchi="chiD_neg_three_of_mod", mod=(3, 2))}


def small_ds(p):
    S = sturmN(p)
    return [D for D in (-4, -3) if p % SMALL[D]["mod"][0] == SMALL[D]["mod"][1] and (S - 1) * abs(D) <= p]


def small_module(Lv):
    p, h, c = Lv["p"], Lv["h"], Lv["c"]
    ns, cusp, nf, coe, chi = NEWFORM[p]
    psi, w = Lv["psi"], Lv["w"]
    pp = sum(w[i] * psi[i] ** 2 for i in range(h))
    St = sturmN(p)
    T = lambda i, j: Lv["sh"][(min(i, j), max(i, j))]
    blocks, summary = [], []
    for D in small_ds(p):
        X = SMALL[D]
        n = abs(D)
        boxes = [tern_count(Lv["S"][i], n) for i in range(h)]
        e = [cnt for _, cnt in boxes]
        cD = [Fr(e[i], 2 * w[i]) for i in range(h)]
        for m in range(St):
            lhs = sum(cD[i] * cD[j] * T(i, j)[m] for i in range(h) for j in range(h)) / 2
            rhs = 2 * X["T"] ** 2 if m == 0 else 2 * X["T"] * sum(X["chi"](d) for d in range(1, m + 1) if m % d == 0)
            assert lhs == rhs, (p, D, m, lhs, rhs)
        Ssum = sum(psi[i] * e[i] for i in range(h))
        ratio = Fr(Ssum ** 2, pp)
        summary.append((D, e, Ssum, ratio))
        tag = X["tag"]
        ev = ", ".join(str(x) for x in e)
        B = [f"""
/-! ### `D = {D}` -/
"""]
        for i, (bs, cnt) in enumerate(boxes):
            B.append(f"""
/-- `e_{i}({D}) = {cnt}`: the vectors of `S{p} {i}` with `yᵀ S y = {n}` lie in the box
`|y| ≤ ({bs[0]}, {bs[1]}, {bs[2]})`. -/
theorem emb{p}_{tag}_{i} : (ternSet (S{p} {i}) {n}).ncard = {cnt} := by
  rw [ncard_ternSet_eq (S{p} {i}) {n} {bs[0]} {bs[1]} {bs[2]} (tf_box (S{p} {i}) {n} {bs[0]} {bs[1]} {bs[2]}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  decide +kernel
""")
        B.append(f"""
/-- **The embedding numbers at `D = {D}`**: `e({D}) = ({ev})`. -/
theorem emb{p}_{tag} : emb{p} ({D}) = ![{ev}] := by
  funext i
  fin_cases i
""" + "\n".join(f"  · rw [emb{p}, neg_neg]; exact emb{p}_{tag}_{i}" for i in range(h)) + f"""

/-- The height form of `c_{{{D}}}` below Sturm's bound: `2T²` at `0` and `2T r_K(m)` at `m`,
`T = {X['T_L']}`. -/
theorem smallD{p}_{tag} :
    SmallDCheck shAll{p} (grossPoint w{p} ![{ev}]) ({X['T_L']}) {X['chiL']} (sturmN {p}) := by
  decide +kernel

/-- **Gross's Prop. 6.4 at level {p} for `D = {D}`.** -/
theorem prop64_{p}_{tag} :
    GrossProp64 {p} latAll{p} {X['hD']} (grossPoint w{p} (emb{p} ({D}))) := by
  rw [emb{p}_{tag}]
  exact {X['prop']} (by norm_num) (by norm_num) (by decide) latAll{p} shAll{p}
    (fun i j _ hm ↦ rep_latAll{p} i j hm) (by decide) _ smallD{p}_{tag}

/-- **Gross's formula at level {p} for `D = {D}`**, unconditionally:
`√{n} · L(f, 1) · L(f ⊗ χ_{{{D}}}, 1) = 2π² ⟨f, f⟩ · ({Ssum})² / {pp}`. -/
theorem gross_formula_{p}_{tag} :
    (Real.sqrt (({D} : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos {cusp} 1 *
        ModularForm.L two_pos (twistChiD {p} {X['hD']} {cusp}) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp}) *
        ((({Ssum} : ℚ) ^ 2 / {pp} : ℚ) : ℂ) := by
  have h := gross_formula_{p} (D := {D}) (by norm_num) {X['hD']} ({X['hchi']} (M := {p}) (by norm_num))
    prop64_{p}_{tag}
  have hs : (∑ i, (psi{p}_{c} i : ℚ) * ((emb{p} ({D}) i : ℕ) : ℚ)) = {Ssum} := by
    rw [emb{p}_{tag}]
    decide +kernel
  rw [hs] at h
  exact h
""")
        if Ssum != 0:
            B.append(f"""
/-- **`L(f, 1) ≠ 0` and `L(f ⊗ χ_{{{D}}}, 1) ≠ 0`**, from Gross's formula at `D = {D}`:
`Σ_i ψ_i e_i({D}) = {Ssum} ≠ 0`. -/
theorem central_values_ne_zero_{p}_{tag} :
    ModularForm.L two_pos {cusp} 1 ≠ 0 ∧
      ModularForm.L two_pos (twistChiD {p} {X['hD']} {cusp}) 1 ≠ 0 :=
  central_values_ne_zero (ne_zero_of_heckeSeq isWeightTwoHeckeSeq{p}) (by norm_num)
    gross_formula_{p}_{tag}
""")
        blocks.append("".join(B))
    if not blocks:
        return None, summary
    body = "\n".join(f"* `D = {D}`: `e = ({', '.join(map(str, e))})`, `Σ ψ_i e_i = {S}`, so "
                     f"`√{abs(D)} L(f,1) L(f ⊗ χ_{{{D}}},1) = 2π²⟨f,f⟩·{r}`."
                     for D, e, S, r in summary)
    F = [header(p, f"Gross's formula at level {p} for `D = {', '.join(str(D) for D, *_ in summary)}`, unconditionally",
                f"""For `D = −3, −4` and the level {p}, `m|D| ≤ {p}` below Sturm's bound `{St}`, so Gross's
Proposition 6.4 for the Gross point `c_D` is a finite check (`GrossPrime.SmallD`): the embedding
numbers `e_i(D)` are kernel counts over the boxes of Gross's ternary forms (`tf_box`), and the
height form's coefficients below Sturm's bound are `2T²` and `2T r_K(m)` (`SmallDCheck`).

{body}

Classical links (recalled): B. Gross (1987), Prop. 6.4 and Prop. 11.2; M. Eichler (1955);
J. Sturm (1987). No novelty is claimed.
""", [f"TauTrack.GrossPrime.Q{p}Gross", "TauTrack.GrossPrime.SmallD"])]
    F.append(f"""
open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime.Q{p}

open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q{p}
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.CentralValue32 (chi4Int)
open {ns}
""")
    F.extend(blocks)
    F.append(f"\nend TauTrack.GrossPrime.Q{p}\n")
    return "".join(F), summary


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, int(n ** 0.5) + 1))


def euler_chi(q, n):
    r = n % q
    if r == 0:
        return 0
    return 1 if pow(r, q // 2, q) == 1 else -1


def rk_int(chi, m):
    return sum(chi(d) for d in range(1, m + 1) if m % d == 0)


def prime_ds(p, qmax):
    """The q = 3 mod 4 primes 7 <= q <= qmax with chi_{-q}(p) = -1."""
    return [q for q in range(7, qmax + 1) if is_prime(q) and q % 4 == 3 and q != p and euler_chi(q, p) == -1]


def prime_module(Lv, qmax):
    p, h, c = Lv["p"], Lv["h"], Lv["c"]
    ns, cusp, nf, coe, chi = NEWFORM[p]
    psi, w = Lv["psi"], Lv["w"]
    pp = sum(w[i] * psi[i] ** 2 for i in range(h))
    St = sturmN(p)
    Tab = lambda i, j: Lv["sh"][(min(i, j), max(i, j))]
    blocks, summary = [], []
    for q in prime_ds(p, qmax):
        D = -q
        ch = lambda d, q=q: euler_chi(q, d)
        Bq = Fr(sum(ch(a) * a for a in range(q)), q)
        T = -Bq / 2
        boxes = [tern_count(Lv["S"][i], q) for i in range(h)]
        e = [cnt for _, cnt in boxes]
        cD = [Fr(e[i], 2 * w[i]) for i in range(h)]
        for m in range(St):
            lhs = sum(cD[i] * cD[j] * Tab(i, j)[m] for i in range(h) for j in range(h)) / 2
            if m == 0:
                rhs = 2 * T ** 2
            else:
                inter = 0
                for n1 in range(1, m * q):
                    if (m * q - n1) % p:
                        continue
                    n2 = (m * q - n1) // p
                    inter += (1 + (1 if n1 % q == 0 else 0)) * rk_int(ch, n1) * rk_int(ch, n2)
                rhs = 2 * T * rk_int(ch, m) + (2 * T * rk_int(ch, m // p) if m % p == 0 else 0) + inter
            assert lhs == rhs, (p, D, m, lhs, rhs)
        Ssum = sum(psi[i] * e[i] for i in range(h))
        summary.append((D, e, Ssum, Fr(Ssum ** 2, pp), T))
        tag = f"m{q}"
        ev = ", ".join(str(x) for x in e)
        TL = f"{T.numerator}" if T.denominator == 1 else f"{T.numerator} / {T.denominator}"
        BL = f"{Bq.numerator}" if Bq.denominator == 1 else f"{Bq.numerator} / {Bq.denominator}"
        B = [f"""
/-! ### `D = {D}` -/

instance instNeZero_{tag} : NeZero ({D} : ℤ).natAbs := ⟨by decide⟩

theorem hDq_{tag} : ({D} : ℤ) = -(({q} : ℕ) : ℤ) := by norm_num

theorem isPrimeDiscr_{tag} : TauCeti.Multiquadratic.IsPrimeDiscriminant ({D}) :=
  isPrimeDiscriminant_neg_prime (q := {q}) (by norm_num) (by norm_num) hDq_{tag}

theorem fund_{tag} : Int.IsFundamentalDiscr ({D}) := isPrimeDiscr_{tag}.isFundamentalDiscr

theorem chiNat_{tag} (n : ℕ) : chiD fund_{tag} ((n : ℕ) : ZMod ({D} : ℤ).natAbs) = (eulerChi {q} n : ℂ) :=
  chiD_natCast_of_neg_prime (q := {q}) (by norm_num) (by norm_num) hDq_{tag} fund_{tag} n

/-- `χ_{{{D}}}({p}) = −1`. -/
theorem chi{p}_{tag} : chiD fund_{tag} (({p} : ℕ) : ZMod ({D} : ℤ).natAbs) = -1 := by
  rw [chiNat_{tag}, show eulerChi {q} {p} = -1 by decide]
  push_cast
  rfl

/-- `T = −B_{{1,χ}}/2 = {TL}` (`B_{{1,χ}} = {BL}`). -/
theorem T_{tag} : thetaKConstTerm fund_{tag} = (({TL} : ℚ) : ℂ) := by
  rw [thetaKConstTerm, generalizedBernoulli_one_eq_sum (by norm_num) fund_{tag} chiNat_{tag}]
  have hB : ((∑ a ∈ Finset.range ({D} : ℤ).natAbs, (eulerChi {q} a : ℚ) * a) /
      ({D} : ℤ).natAbs : ℚ) = {BL} := by
    decide +kernel
  rw [hB]
  push_cast
  ring
"""]
        for i, (bs, cnt) in enumerate(boxes):
            B.append(f"""
/-- `e_{i}({D}) = {cnt}`: the box `|y| ≤ ({bs[0]}, {bs[1]}, {bs[2]})`. -/
theorem emb{p}_{tag}_{i} : (ternSet (S{p} {i}) {q}).ncard = {cnt} := by
  rw [ncard_ternSet_eq (S{p} {i}) {q} {bs[0]} {bs[1]} {bs[2]} (tf_box (S{p} {i}) {q} {bs[0]} {bs[1]} {bs[2]}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  decide +kernel
""")
        B.append(f"""
/-- **The embedding numbers at `D = {D}`**: `e({D}) = ({ev})`. -/
theorem emb{p}_{tag} : emb{p} ({D}) = ![{ev}] := by
  funext i
  fin_cases i
""" + "\n".join(f"  · rw [emb{p}, neg_neg]; exact emb{p}_{tag}_{i}" for i in range(h)) + f"""

/-- The height form of `c_{{{D}}}` below Sturm's bound is Gross's trace (`PrimeDCheck`). -/
theorem primeD{p}_{tag} :
    PrimeDCheck shAll{p} (grossPoint w{p} ![{ev}]) ({TL}) (eulerChi {q}) {p} ({D} : ℤ).natAbs
      (primeOfPrimeDiscr ({D})) (sturmN {p}) := by
  decide +kernel

/-- **Gross's Prop. 6.4 at level {p} for `D = {D}`.** -/
theorem prop64_{p}_{tag} :
    GrossProp64 {p} latAll{p} fund_{tag} (grossPoint w{p} (emb{p} ({D}))) := by
  rw [emb{p}_{tag}]
  exact grossProp64_of_primeDCheck (by norm_num) (by norm_num) fund_{tag} isPrimeDiscr_{tag} chi{p}_{tag}
    T_{tag} (rK_of_neg_prime (q := {q}) (by norm_num) (by norm_num) hDq_{tag} fund_{tag}) latAll{p}
    shAll{p} (fun i j _ hm ↦ rep_latAll{p} i j hm) (by decide) _ primeD{p}_{tag}

/-- **Gross's formula at level {p} for `D = {D}`**, unconditionally:
`√{q} · L(f, 1) · L(f ⊗ χ_{{{D}}}, 1) = 2π² ⟨f, f⟩ · ({Ssum})² / {pp}`. -/
theorem gross_formula_{p}_{tag} :
    (Real.sqrt (({D} : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos {cusp} 1 *
        ModularForm.L two_pos (twistChiD {p} fund_{tag} {cusp}) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF {cusp} (CuspForm.toModularFormₗ {cusp}) *
        ((({Ssum} : ℚ) ^ 2 / {pp} : ℚ) : ℂ) := by
  have h := gross_formula_{p} (D := {D}) (by norm_num) fund_{tag} chi{p}_{tag} prop64_{p}_{tag}
  have hs : (∑ i, (psi{p}_{c} i : ℚ) * ((emb{p} ({D}) i : ℕ) : ℚ)) = {Ssum} := by
    rw [emb{p}_{tag}]
    decide +kernel
  rw [hs] at h
  exact h
""")
        if Ssum != 0:
            B.append(f"""
/-- **`L(f, 1) ≠ 0` and `L(f ⊗ χ_{{{D}}}, 1) ≠ 0`**: `Σ_i ψ_i e_i({D}) = {Ssum} ≠ 0`. -/
theorem central_values_ne_zero_{p}_{tag} :
    ModularForm.L two_pos {cusp} 1 ≠ 0 ∧
      ModularForm.L two_pos (twistChiD {p} fund_{tag} {cusp}) 1 ≠ 0 :=
  central_values_ne_zero (ne_zero_of_heckeSeq isWeightTwoHeckeSeq{p}) (by norm_num)
    gross_formula_{p}_{tag}
""")
        else:
            B.append(f"""
/-- **`L(f, 1) · L(f ⊗ χ_{{{D}}}, 1) = 0`**: `Σ_i ψ_i e_i({D}) = 0`. -/
theorem central_values_mul_eq_zero_{p}_{tag} :
    ModularForm.L two_pos {cusp} 1 * ModularForm.L two_pos (twistChiD {p} fund_{tag} {cusp}) 1 = 0 := by
  have h := gross_formula_{p}_{tag}
  have h2 : (Real.sqrt (({D} : ℤ).natAbs : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have h0 : (Real.sqrt (({D} : ℤ).natAbs : ℝ) : ℂ) * (ModularForm.L two_pos {cusp} 1 *
      ModularForm.L two_pos (twistChiD {p} fund_{tag} {cusp}) 1) = 0 := by
    rw [← mul_assoc, h]
    push_cast
    ring
  exact (mul_eq_zero.mp h0).resolve_left h2
""")
        blocks.append("".join(B))
    nz = [D for D, e, S, r, T in summary if S != 0]
    for D, e, S, r, T in summary:
        if S == 0 and nz:
            q, q0 = -D, -nz[0]
            blocks.append(f"""
/-- **`L(f ⊗ χ_{{{D}}}, 1) = 0`**: `L(f, 1) ≠ 0` (`D = {nz[0]}`) and `L(f, 1) L(f ⊗ χ_{{{D}}}, 1) = 0`. -/
theorem twist_central_value_eq_zero_{p}_m{q} :
    ModularForm.L two_pos (twistChiD {p} fund_m{q} {cusp}) 1 = 0 :=
  (mul_eq_zero.mp central_values_mul_eq_zero_{p}_m{q}).resolve_left
    (central_values_ne_zero_{p}_m{q0}).1
""")
    if not blocks:
        return None, summary
    body = "\n".join(f"* `D = {D}` (`T = h/w = {T}`): `e = ({', '.join(map(str, e))})`, `Σ ψ_i e_i = {S}`, so "
                     f"`√{abs(D)} L(f,1) L(f ⊗ χ_{{{D}}},1) = 2π²⟨f,f⟩·{r}`."
                     for D, e, S, r, T in summary)
    F = [header(p, f"Gross's formula at level {p} for prime discriminants, unconditionally",
                f"""For the prime discriminants `D = −q` below (`q ≡ 3 (mod 4)`, `χ_D({p}) = −1`), Gross's
Proposition 6.4 for the Gross point `c_D` is one kernel check below Sturm's bound `{St}`
(`GrossPrime.PrimeD`): the trace's interior sum is genus theory with one prime, `χ_D` is Euler's
criterion, and `T = −B_{{1,χ}}/2` is a finite sum.

{body}

Classical links (recalled): B. Gross (1987), Prop. 6.4 and Prop. 11.2; M. Eichler (1955);
J. Sturm (1987). No novelty is claimed.
""", [f"TauTrack.GrossPrime.Q{p}Gross", "TauTrack.GrossPrime.PrimeD"])]
    F.append(f"""
open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime.Q{p}

open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q{p}
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open {ns}
""")
    F.extend(blocks)
    F.append(f"\nend TauTrack.GrossPrime.Q{p}\n")
    return "".join(F), summary


def main():
    args = sys.argv[1:]
    p = int(args[0])
    opt = {args[k]: args[k + 1] for k in range(1, len(args) - 1, 2) if args[k].startswith("--")}
    out = opt.get("--out", OUT)
    per = int(opt.get("--per-file", 12))
    Lv = load(p, int(opt.get("--class", 0)))
    ell = Lv["ells"][0]
    M2 = ell * (sturmN(p) - 1)
    h = Lv["h"]
    pairs = [(i, j) for i in range(h) for j in range(i, h)]
    data, tab = {}, {}
    for (i, j) in pairs:
        bs, cnt, npts = box_counts(Lv["G"][(i, j)], Lv["A"][(i, j)], p, M2)
        old = Lv["sh"][(i, j)]
        assert cnt[:len(old)] == old, (i, j)
        data[(i, j)] = (bs, cnt, npts)
        tab[(i, j)] = cnt
        say("theta2", p, i, j, npts)
    hecke_check(Lv, tab, ell)
    say(f"{p}: the Hecke relation at ell = {ell} holds below Sturm's bound {sturmN(p)}")
    groups = [pairs[k:k + per] for k in range(0, len(pairs), per)]
    parts = []
    for g, prs in enumerate(groups):
        name = f"Q{p}Theta2_{g}"
        open(os.path.join(out, name + ".lean"), "w").write(theta2_module(Lv, prs, data, M2, g))
        parts.append(name)
    open(os.path.join(out, f"Q{p}Hecke.lean"), "w").write(hecke_module(Lv, parts, M2, ell))
    if p in NEWFORM:
        open(os.path.join(out, f"Q{p}Gross.lean"), "w").write(gross_module(Lv, ell))
        txt, summary = small_module(Lv)
        if txt:
            open(os.path.join(out, f"Q{p}GrossSmall.lean"), "w").write(txt)
        for D, e, S, r in summary:
            say(f"{p}: D = {D}, e = {e}, sum psi e = {S}, ratio {r}")
        qmax = int(opt.get("--qmax", 0))
        if qmax:
            txt, summary = prime_module(Lv, qmax)
            if txt:
                open(os.path.join(out, f"Q{p}GrossPrimeD.lean"), "w").write(txt)
            for D, e, S, r, T in summary:
                say(f"{p}: D = {D}, T = {T}, e = {e}, sum psi e = {S}, ratio {r}")
    say("wrote", parts, f"Q{p}Hecke", f"Q{p}Gross" if p in NEWFORM else "")


if __name__ == "__main__":
    main()
