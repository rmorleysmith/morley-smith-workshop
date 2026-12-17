"""Generate tau-track/TauTrack/Corners/Simplex/Level{p}.lean from the corpus's per-D Gross data.

For each level p in LEVELS the script reads the embedding vectors e(D) proved in
GrossPrime/Q{p}GrossSmall.lean and GrossPrime/Q{p}GrossPrimeD.lean (lines
`theorem emb{p}_<tag> : emb{p} (D) = ![...]`), and writes one Lean module with

* h = 2 (11, 17, 19): the equilibrium criterion L(f ⊗ χ_D, 1) = 0 <=> e(D) on the equilibrium
  line, for every inert D given GrossProp64 and unconditionally for the listed D;
* h >= 3 (67, 73, 89, 109, 113): the hyperplane criterion and the instance-level mirror
  invariance e(D) ∘ σ = e(D) for the listed D, with σ the mirror permutation as data;
* at every level: the pure vertices (e(D) supported on one class).

Before writing, the script asserts on the parsed data: Σψ = 0; the amplitudes; that every listed
e(D) is σ-invariant; that σ is an involution preserving the weights; and that every pure vertex is
a σ-fixed class.

Usage (from the repository root):  python scripts/numerics/convex_hulls/gen_simplex_levels.py
"""

import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TT = ROOT / "tau-track" / "TauTrack"
OUT = TT / "Corners" / "Simplex"

# Mirror permutations sigma (B(p) = P_sigma), computed exactly by
# scripts/numerics/convex_hulls/gross_points.py (isometry pairing of the classes).
MIRROR = {
    67: [0, 1, 3, 2, 5, 4],
    73: [0, 1, 3, 2, 5, 4],
    89: [0, 1, 3, 2, 4, 5, 6, 7],
    109: [0, 2, 1, 5, 4, 3, 8, 7, 6],
    113: [0, 1, 3, 2, 4, 6, 5, 7, 9, 8],
}

LEVELS = [11, 17, 19, 67, 73, 89, 109, 113]


def parse_vec(s):
    return [int(x) for x in s.split(",")]


def read_def_vec(path, name):
    txt = path.read_text()
    m = re.search(r"^def " + name + r" : Fin \d+ → ℤ := !\[([^\]]*)\]", txt, re.M)
    if m is None:
        m = re.search(r"^def " + name + r" : Fin \d+ → ℕ := !\[([^\]]*)\]", txt, re.M)
    assert m, (path, name)
    return parse_vec(m.group(1))


def gross_info(p):
    """Form name, q = <psi, psi>, opens, from GrossPrime/Q{p}Gross.lean."""
    txt = (TT / "GrossPrime" / f"Q{p}Gross.lean").read_text()
    form = re.search(r"ModularForm\.L two_pos ([A-Za-z0-9]+) 1", txt).group(1)
    q = int(re.search(r"\^ 2 / (\d+) : ℚ\) : ℂ\)", txt).group(1))
    ns = txt.index(f"namespace TauTrack.GrossPrime.Q{p}")
    opens = []
    for line in txt[ns:].splitlines()[1:]:
        if line.startswith("open "):
            opens.append(line)
        elif line.startswith("/--") or line.startswith("theorem") or line.startswith("noncomputable"):
            break
    return form, q, opens


def per_d(p):
    """List of (tag, D, e, source) for the D of the corpus lists."""
    out = []
    for fname in (f"Q{p}GrossSmall.lean", f"Q{p}GrossPrimeD.lean"):
        path = TT / "GrossPrime" / fname
        if not path.exists():
            continue
        txt = path.read_text()
        for m in re.finditer(
                rf"^theorem emb{p}_(m\d+|neg_three|neg_four) : emb{p} \((-\d+)\) = !\[([^\]]*)\]",
                txt, re.M):
            out.append((m.group(1), int(m.group(2)), parse_vec(m.group(3)), fname))
    return out


def fund_chi_prop(p, tag):
    if tag == "neg_three":
        return ("isFundamentalDiscr_neg_three",
                f"(chiD_neg_three_of_mod (M := {p}) (by norm_num))", f"prop64_{p}_neg_three")
    if tag == "neg_four":
        return ("TauTrack.CentralValue32.isFundamentalDiscr_neg_four",
                f"(chiD_neg_four_of_mod (M := {p}) (by norm_num))", f"prop64_{p}_neg_four")
    return (f"fund_{tag}", f"chi{p}_{tag}", f"prop64_{p}_{tag}")


def l_one_source(p, data, psi):
    for tag, D, e, _ in data:
        if sum(a * b for a, b in zip(psi, e)) != 0:
            return f"central_values_ne_zero_{p}_{tag}", D
    raise AssertionError(p)


def vec_str(v):
    return "(" + ", ".join(str(x) for x in v) + ")"


def lean_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


HEADER = """/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def gen_level(p):
    form, q, opens = gross_info(p)
    psi = read_def_vec(TT / "TernarySplit" / f"Q{p}Eigen.lean", f"psi{p}_0")
    orders = TT / "TernarySplit" / f"Q{p}Orders.lean"
    w = read_def_vec(orders, f"w{p}")
    h = len(w)
    assert len(psi) == h and sum(psi) == 0
    assert q == sum(wi * x * x for wi, x in zip(w, psi)), (p, q)
    data = per_d(p)
    assert data, p
    lsrc, lD = l_one_source(p, data, psi)
    sig = MIRROR.get(p)
    if sig is not None:
        assert sorted(sig) == list(range(h))
        assert all(sig[sig[i]] == i for i in range(h))
        assert all(w[sig[i]] == w[i] for i in range(h))
    amp = {}
    for tag, D, e, _ in data:
        assert len(e) == h
        amp[tag] = sum(a * b for a, b in zip(psi, e))
        if sig is not None:
            assert all(e[sig[i]] == e[i] for i in range(h)), (p, D)
    verts = [(tag, D, e, [i for i in range(h) if e[i] != 0][0]) for tag, D, e, _ in data
             if sum(1 for x in e if x != 0) == 1]
    if sig is not None:
        for _, _, _, c in verts:
            assert sig[c] == c
    equil = [(tag, D, e) for tag, D, e, _ in data if len(set(e)) == 1]
    plane = [(tag, D, e) for tag, D, e, _ in data if amp[tag] == 0 and len(set(e)) > 1]
    two = h == 2

    L = []
    L.append(HEADER)
    L.append("import TauTrack.Corners.Simplex.GrossLine")
    L.append(f"import TauTrack.GrossPrime.Q{p}GrossPrimeD")
    if (TT / "GrossPrime" / f"Q{p}GrossSmall.lean").exists():
        L.append(f"import TauTrack.GrossPrime.Q{p}GrossSmall")
    L.append("")
    L.append("/-!")
    if two:
        L.append(f"# Level {p}: the Gross point at the equilibrium")
        L.append("")
        L.append(f"At level `{p}` there are two classes, weights `w = {vec_str(w)}`, and one newform `f = {form}`,")
        L.append(f"with Brandt eigenvector `ψ = psi{p}_0 = {vec_str(psi)}` of degree zero and `⟨ψ, ψ⟩ = {q}`.")
        L.append("For two classes the hyperplane `ψ^⊥` is the equilibrium line (`Simplex.Basic`), so Gross's")
        L.append("formula reads: **the central value of the twist vanishes exactly when the Gross point is at the")
        L.append("equilibrium**.")
        L.append("")
        L.append(f"* `twist_eq_zero_iff_equilibrium_{p}`: for every negative fundamental `D` with `χ_D({p}) = −1` and")
        L.append("  Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`, the hypothesis of")
        L.append(f"  `GrossPrime.Q{p}.gross_formula_{p}`): **`L(f ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium line**;")
        L.append(f"  `twist_eq_zero_iff_emb_eq_{p}`: the same as `e_0(D) = e_1(D)`;")
        L.append(f"  `twist_eq_zero_iff_simplexPoint_{p}`: the same as `μ(e(D)) = μ₀` in the simplex (`e(D) ≠ 0`);")
        L.append(f"  `twist_eq_zero_iff_equilibrium_{p}_of_forall`: the same with Proposition 6.4 for every inert `D`")
        L.append("  as one hypothesis, the form in which a general proof of it applies.")
        L.append(f"* `L_one_ne_zero_{p}`: `L(f, 1) ≠ 0`, from Gross's formula at `D = {lD}`.")
        L.append(f"* `twist_eq_zero_iff_equilibrium_{p}_<D>`: the criterion, unconditionally, for every `D` of the")
        L.append("  corpus's lists:")
    else:
        L.append(f"# Level {p}: the hyperplane of the Gross point, the mirror, the pure vertices")
        L.append("")
        L.append(f"At level `{p}` there are {h} classes, weights `w = {vec_str(w)}`. The corpus has the Brandt")
        L.append(f"eigenvector `ψ = psi{p}_0 = {vec_str(psi)}` (degree zero, `⟨ψ, ψ⟩ = {q}`) of the newform")
        L.append(f"`f = {form}`. Gross's formula reads: **`L(f, 1) · L(f ⊗ χ_D, 1) = 0` exactly when `e(D)` lies on")
        L.append("the hyperplane `ψ^⊥`**. The equilibrium line lies in `ψ^⊥` (`Simplex.Basic`); for `h ≥ 3` it is")
        L.append("smaller, and the corpus's lists contain Gross points on `ψ^⊥` away from the equilibrium.")
        L.append("")
        L.append(f"* `mul_eq_zero_iff_mem_hyperplane_{p}`: for every negative fundamental `D` with `χ_D({p}) = −1` and")
        L.append("  Gross's Proposition 6.4 for `c_D` (`GrossPrime.GrossProp64`):")
        L.append("  **`L(f, 1) · L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`**;")
        L.append(f"  `twist_eq_zero_iff_mem_hyperplane_{p}`: with `L(f, 1) ≠ 0` (`L_one_ne_zero_{p}`, from `D = {lD}`),")
        L.append("  **`L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`**;")
        L.append(f"  `twist_eq_zero_of_equilibrium_{p}`: a Gross point at the equilibrium has `L(f ⊗ χ_D, 1) = 0`.")
        L.append(f"* `mul_eq_zero_iff_mem_hyperplane_{p}_<D>`: the criterion, unconditionally, for every `D` of the")
        L.append("  corpus's lists:")
    for tag, D, e, _ in data:
        extra = ""
        if len(set(e)) == 1:
            extra = " (equilibrium)"
        elif amp[tag] == 0:
            extra = " (on `ψ^⊥`, off the equilibrium)"
        L.append(f"  `D = {D}`: `e = {vec_str(e)}`, `Σ ψ_i e_i = {amp[tag]}`{extra};")
    L[-1] = L[-1][:-1] + "."
    if equil:
        L.append(f"* `equilibrium_{p}_<D>`, `twist_eq_zero_{p}_<D>`, `simplexPoint_eq_equilibrium_{p}_<D>`: the listed `D`")
        L.append("  whose Gross point is the equilibrium: " + ", ".join(f"`{D}`" for _, D, _ in equil) + ".")
    if plane:
        L.append(f"* `mem_hyperplane_{p}_<D>`, `not_mem_eisLine_{p}_<D>`, `twist_eq_zero_{p}_<D>`: the listed `D` whose")
        L.append("  Gross point lies on `ψ^⊥` but not on the equilibrium line: "
                 + ", ".join(f"`{D}`" for _, D, _ in plane) + ";")
        L.append("  for them `L(f ⊗ χ_D, 1) = 0`, so one hyperplane does not cut out the equilibrium line.")
    if verts:
        L.append(f"* `vertex_{p}_<D>`: **the pure vertices**, Gross points supported on one class `c`, which are the")
        L.append("  vertex `δ_c` of the simplex: " + ", ".join(f"`{D}` at class `{c}` (`w = {w[c]}`)" for _, D, _, c in verts) + ".")
    if sig is not None:
        L.append(f"* `mirror{p}`: the mirror permutation `σ = {vec_str(sig)}` as data (the Brandt matrix `B({p})` is the")
        L.append(f"  permutation matrix `P_σ`, computed in `scripts/numerics/convex_hulls/gross_points.py`; the mirror in")
        L.append(f"  general is not proved here); `mirror{p}_involutive`, `w{p}_comp_mirror`: `σ` is an involution preserving the")
        L.append(f"  weights; `emb{p}_comp_mirror_<D>`: **`e(D) ∘ σ = e(D)` for every listed `D`**; with")
        L.append("  `Simplex.fixed_of_comp_eq_of_single`, the pure vertices sit on fixed classes of `σ`.")
    L.append("")
    L.append("Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),")
    L.append("Prop. 11.2 and Cor. 11.6; J.-L. Waldspurger (1981); W. Duke (1988) and P. Michel (2004) for the")
    L.append("equidistribution of the Gross points towards the equilibrium. No novelty is claimed.")
    L.append("")
    L.append("Generated by `scripts/numerics/convex_hulls/gen_simplex_levels.py`.")
    L.append("-/")
    L.append("")
    L.append("open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti")
    L.append("open scoped MatrixGroups")
    L.append("")
    L.append(f"namespace TauTrack.Corners.Simplex.Q{p}")
    L.append("")
    L.append("open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime")
    L.append(f"open TauTrack.GrossPrime.Q{p}")
    L.extend(opens)
    L.append("")
    L.append(f"theorem w{p}_pos' : ∀ i, 0 < w{p} i := by decide")
    L.append("")
    L.append(f"theorem psi{p}_deg : (fun i ↦ (psi{p}_0 i : ℚ)) ∈ (degZero : Submodule ℚ (Fin {h} → ℚ)) :=")
    L.append("  intCast_mem_degZero (by decide)")
    L.append("")
    L.append(f"/-- `L(f, 1) ≠ 0`, from Gross's formula at `D = {lD}`. -/")
    L.append(f"theorem L_one_ne_zero_{p} : ModularForm.L two_pos {form} 1 ≠ 0 :=")
    L.append(f"  {lsrc}.1")
    L.append("")
    hyps = (f"{{D : ℤ}} [NeZero D.natAbs] (hD_neg : D < 0)\n"
            f"    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1)\n"
            f"    (hP : GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D)))")
    eD = f"(fun i ↦ (emb{p} D i : ℚ))"
    tw = f"ModularForm.L two_pos (twistChiD {p} hD_fund {form}) 1"
    if two:
        L.append(f"theorem psi{p}_sum : psi{p}_0 0 + psi{p}_0 1 = 0 := by decide")
        L.append("")
        L.append(f"theorem psi{p}_ne_zero : psi{p}_0 ≠ 0 := fun h ↦ psi{p}_0_ne (congrFun h _)")
        L.append("")
        L.append(f"/-- **Level {p}: the central value of the twist vanishes exactly at the equilibrium.** For every")
        L.append(f"negative fundamental `D` with `χ_D({p}) = −1`, Gross's Proposition 6.4 for `c_D` gives")
        L.append("`L(f ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium line (the constant vectors). -/")
        L.append(f"theorem twist_eq_zero_iff_equilibrium_{p} {hyps} :")
        L.append(f"    {tw} = 0 ↔")
        L.append(f"      {eD} ∈ (eisLine : Submodule ℚ (Fin 2 → ℚ)) :=")
        L.append(f"  twist_eq_zero_iff_mem_eisLine_of_fin_two (ne_zero_of_heckeSeq isWeightTwoHeckeSeq{p})")
        L.append(f"    hD_neg.ne (by norm_num) L_one_ne_zero_{p} psi{p}_sum psi{p}_ne_zero (emb{p} D)")
        L.append(f"    (gross_formula_{p} hD_neg hD_fund hχ hP)")
        L.append("")
        L.append(f"/-- **Level {p}**: `L(f ⊗ χ_D, 1) = 0 ⟺ e_0(D) = e_1(D)`. -/")
        L.append(f"theorem twist_eq_zero_iff_emb_eq_{p} {hyps} :")
        L.append(f"    {tw} = 0 ↔ emb{p} D 0 = emb{p} D 1 := by")
        L.append(f"  rw [twist_eq_zero_iff_equilibrium_{p} hD_neg hD_fund hχ hP, natCast_mem_eisLine_iff]")
        L.append("  constructor")
        L.append("  · exact fun h ↦ h 0 1")
        L.append("  · intro h i j")
        L.append("    fin_cases i <;> fin_cases j <;> simp [h]")
        L.append("")
        L.append(f"/-- **Level {p}, in the simplex**: for `e(D) ≠ 0` (Eichler's mass formula gives")
        L.append("`Σ_i e_i(D)/w_i > 0` for every inert `D`), `L(f ⊗ χ_D, 1) = 0 ⟺ μ(e(D)) = μ₀`. -/")
        L.append(f"theorem twist_eq_zero_iff_simplexPoint_{p} {hyps}")
        L.append(f"    (he : emb{p} D ≠ 0) :")
        L.append(f"    {tw} = 0 ↔")
        L.append(f"      simplexPoint (fun i ↦ (w{p} i : ℚ)) {eD} = equilibrium (fun i ↦ (w{p} i : ℚ)) := by")
        L.append(f"  rw [twist_eq_zero_iff_equilibrium_{p} hD_neg hD_fund hχ hP,")
        L.append(f"    simplexPoint_eq_equilibrium_iff_of_nat w{p}_pos' he]")
        L.append("")
        L.append(f"/-- **Level {p}, for every inert `D` at once**, from Gross's Proposition 6.4 for every inert `D`")
        L.append("(`hAll`; Gross 1987, Prop. 6.4). -/")
        L.append(f"theorem twist_eq_zero_iff_equilibrium_{p}_of_forall")
        L.append(f"    (hAll : ∀ {{D : ℤ}} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D), D < 0 →")
        L.append(f"      chiD hD_fund ({p} : ZMod D.natAbs) = -1 →")
        L.append(f"        GrossProp64 {p} latAll{p} hD_fund (grossPoint w{p} (emb{p} D)))")
        L.append("    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)")
        L.append(f"    (hχ : chiD hD_fund ({p} : ZMod D.natAbs) = -1) :")
        L.append(f"    {tw} = 0 ↔")
        L.append(f"      {eD} ∈ (eisLine : Submodule ℚ (Fin 2 → ℚ)) :=")
        L.append(f"  twist_eq_zero_iff_equilibrium_{p} hD_neg hD_fund hχ (hAll hD_fund hD_neg hχ)")
        L.append("")
        L.append("/-! ### The `D` of the corpus's lists, unconditionally -/")
        L.append("")
        for tag, D, e, _ in data:
            fund, chi, prop = fund_chi_prop(p, tag)
            eDD = f"(fun i ↦ (emb{p} ({D}) i : ℚ))"
            L.append(f"/-- `D = {D}`: `e = {vec_str(e)}`. -/")
            L.append(f"theorem twist_eq_zero_iff_equilibrium_{p}_{tag} :")
            L.append(f"    ModularForm.L two_pos (twistChiD {p} {fund} {form}) 1 = 0 ↔")
            L.append(f"      {eDD} ∈ (eisLine : Submodule ℚ (Fin 2 → ℚ)) :=")
            L.append(f"  twist_eq_zero_iff_equilibrium_{p} (by norm_num) {fund} {chi} {prop}")
            L.append("")
    else:
        L.append(f"/-- **Level {p}: the hyperplane `ψ^⊥`.** For every negative fundamental `D` with `χ_D({p}) = −1`,")
        L.append("Gross's Proposition 6.4 for `c_D` gives `L(f, 1) · L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`. -/")
        L.append(f"theorem mul_eq_zero_iff_mem_hyperplane_{p} {hyps} :")
        L.append(f"    ModularForm.L two_pos {form} 1 * {tw} = 0 ↔")
        L.append(f"      {eD} ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) := by")
        L.append("  rw [mem_hyperplane]")
        L.append(f"  exact mul_eq_zero_iff_of_gross_formula (ne_zero_of_heckeSeq isWeightTwoHeckeSeq{p}) hD_neg.ne")
        L.append(f"    (by norm_num) (gross_formula_{p} hD_neg hD_fund hχ hP)")
        L.append("")
        L.append(f"/-- **Level {p}**: `L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥` (`L(f, 1) ≠ 0`). -/")
        L.append(f"theorem twist_eq_zero_iff_mem_hyperplane_{p} {hyps} :")
        L.append(f"    {tw} = 0 ↔")
        L.append(f"      {eD} ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) := by")
        L.append(f"  rw [← mul_eq_zero_iff_mem_hyperplane_{p} hD_neg hD_fund hχ hP, mul_eq_zero,")
        L.append(f"    or_iff_right L_one_ne_zero_{p}]")
        L.append("")
        L.append(f"/-- **Level {p}: a Gross point at the equilibrium has `L(f ⊗ χ_D, 1) = 0`.** -/")
        L.append(f"theorem twist_eq_zero_of_equilibrium_{p} {hyps}")
        L.append(f"    (he : {eD} ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ))) :")
        L.append(f"    {tw} = 0 :=")
        L.append(f"  (twist_eq_zero_iff_mem_hyperplane_{p} hD_neg hD_fund hχ hP).mpr")
        L.append(f"    (eisLine_le_hyperplane psi{p}_deg he)")
        L.append("")
        L.append("/-! ### The `D` of the corpus's lists, unconditionally -/")
        L.append("")
        for tag, D, e, _ in data:
            fund, chi, prop = fund_chi_prop(p, tag)
            eDD = f"(fun i ↦ (emb{p} ({D}) i : ℚ))"
            L.append(f"/-- `D = {D}`: `e = {vec_str(e)}`, `Σ ψ_i e_i = {amp[tag]}`. -/")
            L.append(f"theorem mul_eq_zero_iff_mem_hyperplane_{p}_{tag} :")
            L.append(f"    ModularForm.L two_pos {form} 1 * ModularForm.L two_pos (twistChiD {p} {fund} {form}) 1 = 0 ↔")
            L.append(f"      {eDD} ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) :=")
            L.append(f"  mul_eq_zero_iff_mem_hyperplane_{p} (by norm_num) {fund} {chi} {prop}")
            L.append("")
        for tag, D, e in plane:
            fund, chi, prop = fund_chi_prop(p, tag)
            eDD = f"(fun i ↦ (emb{p} ({D}) i : ℚ))"
            L.append(f"/-- `D = {D}`: `e(D) = {vec_str(e)}` lies on `ψ^⊥`. -/")
            L.append(f"theorem mem_hyperplane_{p}_{tag} : {eDD} ∈ hyperplane (fun i ↦ (psi{p}_0 i : ℚ)) := by")
            L.append(f"  rw [natCast_mem_hyperplane_iff, emb{p}_{tag}]")
            L.append("  decide")
            L.append("")
            L.append(f"/-- `D = {D}`: `e(D) = {vec_str(e)}` is not on the equilibrium line. -/")
            L.append(f"theorem not_mem_eisLine_{p}_{tag} : {eDD} ∉ (eisLine : Submodule ℚ (Fin {h} → ℚ)) := by")
            L.append(f"  rw [natCast_mem_eisLine_iff, emb{p}_{tag}]")
            L.append("  decide")
            L.append("")
            L.append(f"/-- `D = {D}`: **`L(f ⊗ χ_D, 1) = 0` with the Gross point off the equilibrium.** -/")
            L.append(f"theorem twist_eq_zero_{p}_{tag} : ModularForm.L two_pos (twistChiD {p} {fund} {form}) 1 = 0 :=")
            L.append(f"  (twist_eq_zero_iff_mem_hyperplane_{p} (by norm_num) {fund} {chi} {prop}).mpr")
            L.append(f"    mem_hyperplane_{p}_{tag}")
            L.append("")
    for tag, D, e in equil:
        fund, chi, prop = fund_chi_prop(p, tag)
        eDD = f"(fun i ↦ (emb{p} ({D}) i : ℚ))"
        L.append(f"/-- `D = {D}`: **the Gross point `e(D) = {vec_str(e)}` is the equilibrium.** -/")
        L.append(f"theorem equilibrium_{p}_{tag} : {eDD} ∈ (eisLine : Submodule ℚ (Fin {h} → ℚ)) := by")
        L.append(f"  rw [natCast_mem_eisLine_iff, emb{p}_{tag}]")
        L.append("  decide")
        L.append("")
        L.append(f"/-- `D = {D}`: **`L(f ⊗ χ_D, 1) = 0`, read off the equilibrium.** -/")
        L.append(f"theorem twist_eq_zero_{p}_{tag} : ModularForm.L two_pos (twistChiD {p} {fund} {form}) 1 = 0 :=")
        if two:
            L.append(f"  (twist_eq_zero_iff_equilibrium_{p}_{tag}).mpr equilibrium_{p}_{tag}")
        else:
            L.append(f"  twist_eq_zero_of_equilibrium_{p} (by norm_num) {fund} {chi} {prop} equilibrium_{p}_{tag}")
        L.append("")
        L.append(f"/-- `D = {D}`: `μ(e(D)) = μ₀` in the simplex. -/")
        L.append(f"theorem simplexPoint_eq_equilibrium_{p}_{tag} :")
        L.append(f"    simplexPoint (fun i ↦ (w{p} i : ℚ)) {eDD} = equilibrium (fun i ↦ (w{p} i : ℚ)) :=")
        L.append(f"  (simplexPoint_eq_equilibrium_iff_of_nat w{p}_pos' (by rw [emb{p}_{tag}]; decide)).mpr")
        L.append(f"    equilibrium_{p}_{tag}")
        L.append("")
    if verts:
        L.append("/-! ### Pure vertices -/")
        L.append("")
    for tag, D, e, c in verts:
        eDD = f"(fun i ↦ (emb{p} ({D}) i : ℚ))"
        L.append(f"/-- `D = {D}`: `e(D) = {vec_str(e)}` is supported on class `{c}` (`w = {w[c]}`), so the Gross point")
        L.append(f"is the vertex `δ_{c}` of the simplex. -/")
        L.append(f"theorem vertex_{p}_{tag} : simplexPoint (fun i ↦ (w{p} i : ℚ)) {eDD} = Pi.single {c} 1 := by")
        L.append(f"  rw [emb{p}_{tag}]")
        L.append(f"  exact simplexPoint_eq_single_of_nat _ _ {c} (by decide) (by decide) (by decide)")
        L.append("")
    if sig is not None:
        L.append("/-! ### The mirror, as data -/")
        L.append("")
        L.append(f"/-- The mirror permutation `σ` at level `{p}`: the matrix of `B({p})` is `P_σ` (computed exactly in")
        L.append("`scripts/numerics/convex_hulls/gross_points.py`; taken here as data). -/")
        L.append(f"def mirror{p} : Fin {h} → Fin {h} := {lean_vec(sig)}")
        L.append("")
        L.append(f"theorem mirror{p}_involutive : ∀ i, mirror{p} (mirror{p} i) = i := by decide")
        L.append("")
        L.append(f"/-- `σ` preserves the weights: `w ∘ σ = w`. -/")
        L.append(f"theorem w{p}_comp_mirror : w{p} ∘ mirror{p} = w{p} := by decide")
        L.append("")
        for tag, D, e, _ in data:
            L.append(f"/-- `D = {D}`: `e(D) ∘ σ = e(D)`. -/")
            L.append(f"theorem emb{p}_comp_mirror_{tag} : emb{p} ({D}) ∘ mirror{p} = emb{p} ({D}) := by")
            L.append(f"  rw [emb{p}_{tag}]")
            L.append("  decide")
            L.append("")
    L.append(f"end TauTrack.Corners.Simplex.Q{p}")
    L.append("")
    (OUT / f"Level{p}.lean").write_text("\n".join(L))
    print(p, "h =", h, "D:", len(data), "equilibria:", [D for _, D, _ in equil],
          "plane:", [D for _, D, _ in plane], "vertices:", [(D, c) for _, D, _, c in verts])


if __name__ == "__main__":
    for p in LEVELS:
        gen_level(p)
