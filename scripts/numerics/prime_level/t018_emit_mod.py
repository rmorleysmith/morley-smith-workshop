"""T018 Modularity & Period-Bridge Lean emitters (100% PolyTruncPure + BrandtPlaneEigen + BrandtFricke).

Emits shared per-level files:
  - Lattices{N}_Raw.lean      (zero-heavy-import Gram matrices `Gmat{N}_{k}` and `Gs{N}`)
  - Lattices{N}.lean          (`EvenQuatGram N`, Fricke dual involution `dualIdx{N}` / `dualU{N}`)
  - Blocks{N}_{c}.lean        (chunked Eichler isotropic-plane `checkBlock` certificates)
  - Theta{N}_{k}_*.lean       (`FastThetaPure` for Mk > 450, `BoxSlicePure` for Mk <= 450)
  - Theta{N}_Facts_Raw.lean   (zero-import lengths & bounds)
  - Theta{N}.lean             (`AgreeTo`, `TCert`, and `FrickeDualMF N 2` for every used lattice)
  - EtaCert{N}_Raw.lean / EtaCert{N}.lean (certified `pent`, `E4`, `E6` tables + `TCert`)

And per-class files (`tag = spec.tag`, e.g. `353`, `431`, `503a`, `503b`, `307a..d`):
  - Newform{tag}.lean         (`BrandtPlaneEigen N`, `BrandtFricke` `a_N = 1`, `an{tag}`)
  - X0{tag}_Raw.lean / X0{tag}.lean (100% `PolyTruncPure` Weierstrass differential identity;
                                     reduced weight `6*kD+4` with zero-Sturm `hD` for `sqrt_*`)
  - Modularity{tag}.lean      (`PrimeLevelModularityInput` + `O(p)` `frobeniusTrace_eq_of_legendre`)
  - Bridge{tag}.lean          (`PeriodBridge`, `FrickeRelation`, `L{tag}_re_bounds`, `RealPeriodBounds`)
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import common
import emit_modularity
import t018_registry as reg

HEADER = """/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


def _fmt_mat4(M: Sequence[Sequence[int]]) -> str:
    rows = [", ".join(str(x) for x in row) for row in M]
    return "!![" + "; ".join(rows) + "]"


def _fmt_int_paren(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def _fmt_rat_arg(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def _fold_tree(parts: Sequence[str], combine) -> str:
    assert len(parts) > 0
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    return combine(_fold_tree(parts[:mid], combine), _fold_tree(parts[mid:], combine))


def _norm_tag(tag) -> Tuple[Tuple, ...]:
    if isinstance(tag[0], str):
        return (tag,)
    return tag


# ---------------------------------------------------------------------------
# 0. Exact per-lattice & Eisenstein truncation planning
# ---------------------------------------------------------------------------

def compute_truncation_plan(
    level_data: Dict,
    specs: Sequence[reg.T018Spec],
    mod_by_tag: Dict[str, Dict],
    br_by_tag: Dict[str, Dict],
) -> Dict:
    """Compute exact minimum truncation order `lat_M[k]` for each lattice `k` and
    `M_pent`, `M_e4`, `M_e6` across all specs at level `N`.
    """
    N = level_data["N"]
    n_total = level_data["n_total"]
    full_dual_idx = level_data["full_dual_idx"]
    lat_M: Dict[int, int] = {}
    M_pent = 0
    M_e4 = 0
    M_e6 = 0

    def bump_lat(k: int, m: int) -> None:
        if m > lat_M.get(k, 0):
            lat_M[k] = m

    def bump_tag(tg: Tuple, m: int) -> None:
        nonlocal M_e4, M_e6
        for g in _norm_tag(tg):
            if g[0] == "th":
                bump_lat(g[1], m)
            elif g[0] in ("e4", "e4N"):
                M_e4 = max(M_e4, m)
            elif g[0] in ("e6", "e6N"):
                M_e6 = max(M_e6, m)

    M_an_by_tag: Dict[str, int] = {}
    for sp in specs:
        md = mod_by_tag[sp.tag]
        br = br_by_tag[sp.tag]
        eig = level_data["spec_eigens"][sp.tag]
        gmap = eig["genus_map"]
        M_x0 = md["M_x0"]
        M_bez = md["M_bez"]
        M_cm = max(md["M_cm14"], md.get("M_cm20", 0))
        M_L = br["L_cert"]["M"]
        # Bad primes dividing lead_c also need qExpansion_cusp_coeff_eq
        bad_ps = [p for p in common.factorint(md["lead_c"]).keys() if p != N]
        M_an = max(M_x0, M_L, max(bad_ps) if bad_ps else 2, 10)
        M_an_by_tag[sp.tag] = M_an

        # Support lattices of cusp form f (mapped via genus_map!)
        for k in eig["supp"]:
            bump_lat(gmap[k], max(M_an, M_cm))

        # D and A monomials
        ell_max = max(sp.ells) if sp.ells else 1
        M_D_need = max(M_x0, M_cm, (ell_max * M_bez + ell_max) if sp.ells else M_bez)
        for tg, c in zip(md["D_tags"], md["cD"]):
            if c != 0:
                bump_tag(tg, M_D_need)
                if sp.chart_kind == "wt4_fricke":
                    for g in _norm_tag(tg):
                        if g[0] == "th":
                            bump_lat(full_dual_idx[g[1]], M_bez)
                        elif g[0] in ("e4", "e4N"):
                            M_e4 = max(M_e4, M_bez)
                        elif g[0] in ("e6", "e6N"):
                            M_e6 = max(M_e6, M_bez)
        for tg, c in zip(md["A_tags"], md["cA"]):
            if c != 0:
                bump_tag(tg, max(M_x0, M_cm))

        # Bezout U, V monomials and etaMin
        M_pent = max(M_pent, M_bez)
        bez = md["bezout"]
        for tg, c in zip(bez["U_tags"], bez["cU"]):
            if c != 0:
                bump_tag(tg, M_bez)
        for vtags, cv in zip(bez["V_tags_list"], bez["cV_list"]):
            for tg, c in zip(vtags, cv):
                if c != 0:
                    bump_tag(tg, M_bez)

        # CM ideal monomials + E4/E6/Delta
        M_e4 = max(M_e4, M_cm)
        M_e6 = max(M_e6, M_cm)
        M_pent = max(M_pent, M_cm)
        for ev in md["cm_eval"]["evals"].values():
            M_ev = ev["M"]
            for tg_list, c0_list, c1_list in (
                (ev["t1"], ev["cA10"], ev["cA11"]),
                (ev["t2"], ev["cA20"], ev["cA21"]),
                (ev["t3"], ev["cA30"], ev["cA31"]),
            ):
                for tg, c0, c1 in zip(tg_list, c0_list, c1_list):
                    if c0 != 0 or c1 != 0:
                        bump_tag(tg, M_ev)

    return {
        "lat_M": lat_M,
        "M_pent": M_pent,
        "M_e4": M_e4,
        "M_e6": M_e6,
        "M_an_by_tag": M_an_by_tag,
    }


# ---------------------------------------------------------------------------
# 1. Lattices{N}_Raw.lean & Lattices{N}.lean
# ---------------------------------------------------------------------------

def emit_lattices(out_dir: Path, level_data: Dict) -> List[Path]:
    N = level_data["N"]
    r_genus = level_data["r_genus"]
    n_total = level_data["n_total"]
    grams = level_data["grams"]
    adjs = level_data["adjs"]
    dual_idx = level_data["dual_idx"]
    dual_U = level_data["dual_U"]
    full_dual_idx = level_data["full_dual_idx"]
    full_dual_U = level_data["full_dual_U"]

    # 1a. Lattices{N}_Raw.lean (lightweight: ONLY imports Newform389Check for Matrix (Fin 4) (Fin 4) Z)
    rlines = [
        HEADER,
        "import TauTrack.BSDLadder.Newform389Check",
        "",
        "/-!",
        f"# Lightweight raw Gram matrices for level {N} (`r_genus = {r_genus}`, `n_total = {n_total}`)",
        "-/",
        "",
        "open Matrix",
        "",
        f"namespace TauTrack.Level{N}",
        "",
    ]
    for k in range(n_total):
        rlines.append(f"def Gmat{N}_{k} : Matrix (Fin 4) (Fin 4) ℤ := {_fmt_mat4(grams[k])}")
    rlines.extend([
        "",
        f"/-- Genus Gram matrices `0..{r_genus - 1}` padded with `0` (matches `BrandtPlaneEigen.Gs`). -/",
        f"def Gs{N} : ℕ → Matrix (Fin 4) (Fin 4) ℤ",
    ])
    for k in range(r_genus):
        rlines.append(f"  | {k} => Gmat{N}_{k}")
    rlines.append("  | _ => 0")
    for bk, eb in level_data.get("extra_bases", {}).items():
        rlines.extend(["", f"def Gs{N}_{bk} : ℕ → Matrix (Fin 4) (Fin 4) ℤ"])
        for k, gi in enumerate(eb["genus_map"]):
            rlines.append(f"  | {k} => Gmat{N}_{gi}")
        rlines.append("  | _ => 0")
    rlines.extend([
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    p_raw = out_dir / f"Lattices{N}_Raw.lean"
    _write(p_raw, "\n".join(rlines))

    # 1b. Lattices{N}.lean
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Lattices{N}_Raw",
        "import TauTrack.Siegel.EvenQuatGramCusp",
        "",
        "/-!",
        f"# {n_total} quaternary Gram matrices of level {N} (`r_genus = {r_genus}`, `dim M₂ = {level_data['dim_M2']}`)",
        "-/",
        "",
        "open Matrix TauTrack.Siegel",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"theorem prime_{N} : Nat.Prime {N} := by norm_num",
        "",
    ]
    for k in range(n_total):
        G = grams[k]
        A = adjs[k]
        ds, us = common.ldl_witness(G)
        lines.extend([
            f"/-- Lattice `{k}` of level {N}. -/",
            f"def g{N}_{k} : EvenQuatGram {N} where",
            f"  G := Gmat{N}_{k}",
            f"  A := {_fmt_mat4(A)}",
            "  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl",
            "  even := by decide",
            "  evenA := by decide",
            "  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide",
            "  det := by simp [Gmat" + f"{N}_{k}" + ", Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]",
            "  pos := fun x hx ↦ by",
            "    refine lt_of_lt_of_eq (pos_of_squares x hx",
            f"      (d0 := {_fmt_rat_arg(ds[0])}) (d1 := {_fmt_rat_arg(ds[1])}) (d2 := {_fmt_rat_arg(ds[2])}) (d3 := {_fmt_rat_arg(ds[3])})",
            "      (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"      {' '.join(_fmt_rat_arg(u) for u in us)}) ?_",
            f"    simp [Gmat{N}_{k}, Fin.sum_univ_four]",
            "    ring",
            "",
        ])

    # Genus lattice lookup `genusLat{N} : Fin r_genus → EvenQuatGram N`
    lines.append(f"/-- The {r_genus} maximal-order genus lattices `L_0, …, L_{r_genus - 1}`. -/")
    lines.append(f"def genusLat{N} (k : Fin {r_genus}) : EvenQuatGram {N} :=")
    lines.append("  match k.val with")
    for k in range(r_genus - 1):
        lines.append(f"  | {k} => g{N}_{k}")
    lines.append(f"  | _ => g{N}_{r_genus - 1}")
    lines.append("")
    lines.extend([
        f"theorem genusLat{N}_G (j : ℕ) :",
        f"    (if hj : j < {r_genus} then (genusLat{N} ⟨j, hj⟩).G else 0) = Gs{N} j := by",
        f"  by_cases hj : j < {r_genus}",
        "  · interval_cases j <;> rfl",
        "  · simp only [hj, ↓reduceDIte]",
        f"    rcases Nat.exists_eq_add_of_le' (Nat.not_lt.mp hj) with ⟨m, rfl⟩",
        "    rfl",
        "",
    ])

    # Fricke dual involution on Fin r_genus
    lines.append(f"/-- Fricke dual involution on `Fin {r_genus}`. -/")
    lines.append(f"def dualIdx{N} (k : Fin {r_genus}) : Fin {r_genus} :=")
    lines.append("  match k.val with")
    for k in range(r_genus - 1):
        lines.append(f"  | {k} => ⟨{dual_idx[k]}, by decide⟩")
    lines.append(f"  | _ => ⟨{dual_idx[r_genus - 1]}, by decide⟩")
    lines.append("")
    lines.append(f"theorem dualIdx{N}_inv (k : Fin {r_genus}) : dualIdx{N} (dualIdx{N} k) = k := by")
    lines.append("  fin_cases k <;> rfl")
    lines.append("")

    # Unimodular Fricke isometries on ALL n_total lattices (if full_dual_U has all n_total)
    n_dual = len(full_dual_U)
    for k in range(n_dual):
        lines.append(f"def dualU{N}_{k} : Matrix (Fin 4) (Fin 4) ℤ := {_fmt_mat4(full_dual_U[k])}")
    lines.append("")
    for k in range(n_dual):
        dj = full_dual_idx[k]
        lines.append(
            f"theorem dualU{N}_{k}_det : dualU{N}_{k}.det = 1 ∨ dualU{N}_{k}.det = -1 := by"
        )
        lines.append(
            f"  simp [dualU{N}_{k}, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]"
        )
        lines.append(
            f"theorem dualU{N}_{k}_isom : dualU{N}_{k}ᵀ * g{N}_{dj}.G * dualU{N}_{k} = g{N}_{k}.A := by"
        )
        lines.append(
            f"  ext i j; fin_cases i <;> fin_cases j <;> decide"
        )
    lines.append("")
    lines.append(f"def dualU{N} (k : Fin {r_genus}) : Matrix (Fin 4) (Fin 4) ℤ :=")
    lines.append("  match k.val with")
    for k in range(r_genus - 1):
        lines.append(f"  | {k} => dualU{N}_{k}")
    lines.append(f"  | _ => dualU{N}_{r_genus - 1}")
    lines.append("")
    lines.extend([
        f"theorem dualU{N}_det (k : Fin {r_genus}) : (dualU{N} k).det = 1 ∨ (dualU{N} k).det = -1 := by",
        "  fin_cases k",
    ])
    for k in range(r_genus):
        lines.append(f"  · exact dualU{N}_{k}_det")
    lines.extend([
        "",
        f"theorem dualU{N}_isom (k : Fin {r_genus}) :",
        f"    (dualU{N} k)ᵀ * (genusLat{N} (dualIdx{N} k)).G * dualU{N} k = (genusLat{N} k).A := by",
        "  fin_cases k",
    ])
    for k in range(r_genus):
        lines.append(f"  · exact dualU{N}_{k}_isom")

    # Optional extra base order(s) (e.g. 307b1) reusing the exact same g{N}_{k} pool!
    for bk, eb in level_data.get("extra_bases", {}).items():
        r_eb = eb["r_genus"]
        gmap_eb = eb["genus_map"]
        didx_eb = eb["dual_idx"]
        dU_eb = eb["dual_U"]
        lines.extend(["", f"def genusLat{N}_{bk} (k : Fin {r_eb}) : EvenQuatGram {N} :=", "  match k.val with"])
        for k in range(r_eb - 1):
            lines.append(f"  | {k} => g{N}_{gmap_eb[k]}")
        lines.append(f"  | _ => g{N}_{gmap_eb[r_eb - 1]}")
        lines.extend([
            "",
            f"theorem genusLat{N}_{bk}_G (j : ℕ) :",
            f"    (if hj : j < {r_eb} then (genusLat{N}_{bk} ⟨j, hj⟩).G else 0) = Gs{N}_{bk} j := by",
            f"  by_cases hj : j < {r_eb}",
            "  · interval_cases j <;> rfl",
            "  · simp only [hj, ↓reduceDIte]",
            f"    rcases Nat.exists_eq_add_of_le' (Nat.not_lt.mp hj) with ⟨m, rfl⟩",
            "    rfl",
            "",
            f"def dualIdx{N}_{bk} (k : Fin {r_eb}) : Fin {r_eb} :=",
            "  match k.val with",
        ])
        for k in range(r_eb - 1):
            lines.append(f"  | {k} => ⟨{didx_eb[k]}, by decide⟩")
        lines.append(f"  | _ => ⟨{didx_eb[r_eb - 1]}, by decide⟩")
        lines.extend([
            "",
            f"theorem dualIdx{N}_{bk}_inv (k : Fin {r_eb}) : dualIdx{N}_{bk} (dualIdx{N}_{bk} k) = k := by",
            "  fin_cases k <;> rfl",
            "",
        ])
        for k in range(r_eb):
            lines.append(f"def dualU{N}_{bk}_{k} : Matrix (Fin 4) (Fin 4) ℤ := {_fmt_mat4(dU_eb[k])}")
            lines.append(
                f"theorem dualU{N}_{bk}_{k}_det : dualU{N}_{bk}_{k}.det = 1 ∨ dualU{N}_{bk}_{k}.det = -1 := by"
            )
            lines.append(
                f"  simp [dualU{N}_{bk}_{k}, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]"
            )
            lines.append(
                f"theorem dualU{N}_{bk}_{k}_isom : dualU{N}_{bk}_{k}ᵀ * g{N}_{gmap_eb[didx_eb[k]]}.G * dualU{N}_{bk}_{k} = g{N}_{gmap_eb[k]}.A := by"
            )
            lines.append("  ext i j; fin_cases i <;> fin_cases j <;> decide")
        lines.extend(["", f"def dualU{N}_{bk} (k : Fin {r_eb}) : Matrix (Fin 4) (Fin 4) ℤ :=", "  match k.val with"])
        for k in range(r_eb - 1):
            lines.append(f"  | {k} => dualU{N}_{bk}_{k}")
        lines.append(f"  | _ => dualU{N}_{bk}_{r_eb - 1}")
        lines.extend([
            "",
            f"theorem dualU{N}_{bk}_det (k : Fin {r_eb}) : (dualU{N}_{bk} k).det = 1 ∨ (dualU{N}_{bk} k).det = -1 := by",
            "  fin_cases k",
        ])
        for k in range(r_eb):
            lines.append(f"  · exact dualU{N}_{bk}_{k}_det")
        lines.extend([
            "",
            f"theorem dualU{N}_{bk}_isom (k : Fin {r_eb}) :",
            f"    (dualU{N}_{bk} k)ᵀ * (genusLat{N}_{bk} (dualIdx{N}_{bk} k)).G * dualU{N}_{bk} k = (genusLat{N}_{bk} k).A := by",
            "  fin_cases k",
        ])
        for k in range(r_eb):
            lines.append(f"  · exact dualU{N}_{bk}_{k}_isom")

    lines.extend(["", f"end TauTrack.Level{N}", ""])
    p_lat = out_dir / f"Lattices{N}.lean"
    _write(p_lat, "\n".join(lines))
    return [p_raw, p_lat]


# ---------------------------------------------------------------------------
# 2. Chunked Eichler isotropic-plane blocks `Blocks{N}_{c}.lean`
# ---------------------------------------------------------------------------

def emit_blocks(
    out_dir: Path, level_data: Dict, max_blocks_per_file: int = 45
) -> Tuple[List[Path], Dict[Optional[str], List[List[int]]]]:
    """Emit zero-heavy-import `Blocks{N}_{c}.lean` (and `Blocks{N}_{bk}_{c}.lean` for any
    `extra_bases`) grouped by prime `p in PR`.
    """
    N = level_data["N"]
    PR = level_data["PR"]
    written: List[Path] = []
    chunks_by_base: Dict[Optional[str], List[List[int]]] = {}

    def _emit_base(bk: Optional[str], supp_list: List[int], blocks_dict: Dict) -> List[List[int]]:
        chunks: List[List[int]] = []
        cur: List[int] = []
        cur_cnt = 0
        for p in PR:
            cnt_p = len(supp_list)
            wt_p = cnt_p * max(1, (p + 15) // 16)
            if cur and cur_cnt + wt_p > max_blocks_per_file:
                chunks.append(cur)
                cur = [p]
                cur_cnt = wt_p
            else:
                cur.append(p)
                cur_cnt += wt_p
        if cur:
            chunks.append(cur)

        Gs_nm = f"Gs{N}" if bk is None else f"Gs{N}_{bk}"
        mod_pfx = f"Blocks{N}" if bk is None else f"Blocks{N}_{bk}"
        sfx = f"{N}" if bk is None else f"{N}_{bk}"
        for c_idx, p_list in enumerate(chunks):
            lines = [
                HEADER,
                f"import TauTrack.Level{N}.Lattices{N}_Raw",
                "",
                "/-!",
                f"# Level-{N} Eichler isotropic-plane certificates ({'main' if bk is None else bk} chunk `{c_idx}`: primes `{p_list}`)",
                "-/",
                "",
                "open TauTrack.BSDLadder.Newform389",
                "",
                f"namespace TauTrack.Level{N}",
                "",
            ]
            for p in p_list:
                for i in supp_list:
                    hA, hAp, pl = blocks_dict[(i, p)]
                    lines.append(f"def hA{sfx}_{i}_{p} : List ℤ := [{', '.join(str(x) for x in hA)}]")
                    lines.append(f"def hAp{sfx}_{i}_{p} : List ℤ := [{', '.join(str(x) for x in hAp)}]")
                    lines.append(f"def pl{sfx}_{i}_{p} : List ℕ := [{', '.join(str(x) for x in pl)}]")
                    lines.append("set_option maxRecDepth 100000 in")
                    lines.append(
                        f"theorem blk{sfx}_{i}_{p} : checkBlock ({Gs_nm} {i}) {Gs_nm} {p} hA{sfx}_{i}_{p} hAp{sfx}_{i}_{p} pl{sfx}_{i}_{p} = true := by"
                    )
                    lines.append("  decide +kernel")
                    lines.append("")
                lines.append(f"def blkFn{sfx}_{p} : ℕ → List ℤ × List ℤ × List ℕ")
                for i in supp_list:
                    lines.append(f"  | {i} => (hA{sfx}_{i}_{p}, hAp{sfx}_{i}_{p}, pl{sfx}_{i}_{p})")
                lines.append("  | _ => ([], [], [])")
                lines.append("")
            lines.append(f"end TauTrack.Level{N}")
            lines.append("")
            pc = out_dir / f"{mod_pfx}_{c_idx}.lean"
            _write(pc, "\n".join(lines))
            written.append(pc)
        return chunks

    union_supp_main = sorted(
        set().union(*(eig["supp"] for eig in level_data["spec_eigens"].values() if eig.get("base_key") is None))
    )
    chunks_by_base[None] = _emit_base(None, union_supp_main, level_data["blocks"])
    for bk, eb in level_data.get("extra_bases", {}).items():
        chunks_by_base[bk] = _emit_base(bk, sorted(eb["supp"]), eb["blocks"])

    return written, chunks_by_base


# ---------------------------------------------------------------------------
# 3. Theta files (ONLY for used lattices, each to its exact `lat_M[k]`)
# ---------------------------------------------------------------------------

def emit_theta_files(out_dir: Path, level_data: Dict, plan: Dict) -> List[Path]:
    N = level_data["N"]
    grams = level_data["grams"]
    adjs = level_data["adjs"]
    lat_M: Dict[int, int] = plan["lat_M"]
    used_ks = sorted(lat_M.keys())
    full_dual_idx = level_data["full_dual_idx"]

    written: List[Path] = []
    bits_by_k: Dict[int, int] = {}
    bs_by_k: Dict[int, Tuple[int, int, int, int]] = {}
    fast_by_k: Dict[int, bool] = {}

    for k in used_ks:
        G = grams[k]
        A = adjs[k]
        Mk = lat_M[k]
        sh = [1] + [2 * int(x) for x in common.pari.qfrep(common.pari_mat(G), Mk, 1)]
        assert len(sh) == Mk + 1
        b0, b1, b2, b3 = common.box_bounds(A, N, Mk)
        bs_by_k[k] = (b0, b1, b2, b3)
        box_vol = (2 * b0 + 1) * (2 * b1 + 1) * (2 * b2 + 1) * (2 * b3 + 1)
        max_sh = max(sh)
        bits = max(17, max(box_vol, max_sh).bit_length() + 1)
        assert box_vol < (1 << bits) and max_sh < (1 << bits)
        bits_by_k[k] = bits

        use_fast = Mk > 450
        fast_by_k[k] = use_fast

        sl_zero = emit_modularity._slice_hist_for_a(G, (b0, b1, b2, b3), Mk, 0)
        q_expr = (
            f"  {G[0][0]} * a * a + {G[1][1]} * b * b + {G[2][2]} * c * c + {G[3][3]} * d * d + "
            f"({2 * G[0][1]}) * a * b + ({2 * G[0][2]}) * a * c + ({2 * G[0][3]}) * a * d + "
            f"({2 * G[1][2]}) * b * c + ({2 * G[1][3]}) * b * d + ({2 * G[2][3]}) * c * d"
        )

        if use_fast:
            W = (Mk // 64) + 1
            ch = common.lower_cholesky(G)
            ch_str = ", ".join(
                str(ch[key])
                for key in ("D", "w0", "w1", "w2", "w3", "v10", "v11", "v20", "v21", "v22", "v30", "v31", "v32", "v33")
            )
            PART_BUDGET = 12000
            a_hists = [emit_modularity._slice_hist_for_a(G, (b0, b1, b2, b3), Mk, a_v) for a_v in range(1, b0 + 1)]
            slice_lens: List[int] = []
            slice_hists: List[List[int]] = []
            idx_a = 0
            while idx_a < b0:
                ln = 0
                pts = 0
                h_acc = [0] * (Mk + 1)
                while idx_a + ln < b0:
                    ha = a_hists[idx_a + ln]
                    pa = sum(ha)
                    if ln > 0 and pts + pa > PART_BUDGET:
                        break
                    for m in range(Mk + 1):
                        h_acc[m] += ha[m]
                    pts += pa
                    ln += 1
                slice_lens.append(ln)
                slice_hists.append(h_acc)
                idx_a += ln
            assert sum(slice_lens) == b0
            for m in range(Mk + 1):
                assert sl_zero[m] + 2 * sum(h[m] for h in slice_hists) == sh[m]

            def_lines = [
                HEADER,
                "import TauTrack.HeegnerDenom.FastThetaPure",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure",
                "",
                f"def sh{N}_{k} : List Nat := {common.fmt_list_nat(sh)}",
                "",
                f"def q{N}_{k} (a b c d : Int) : Int :=",
                q_expr,
                "",
                f"theorem q{N}_{k}_even (a b c d : Int) :",
                f"    q{N}_{k} (-a) (-b) (-c) (-d) = q{N}_{k} a b c d := by",
                f"  simp only [q{N}_{k}, Int.mul_neg, Int.neg_mul, Int.neg_neg]",
                "",
                f"def chol{N}_{k} : Chol4 := ⟨{ch_str}⟩",
                "",
                f"end TauTrack.Level{N}",
                "",
            ]
            p_def = out_dir / f"Theta{N}_{k}_Def_Raw.lean"
            _write(p_def, "\n".join(def_lines))
            written.append(p_def)

            parts_spec = [(b0, 1, sl_zero)]
            cur_lo = b0 + 1
            for ln, hs in zip(slice_lens, slice_hists):
                parts_spec.append((cur_lo, ln, hs))
                cur_lo += ln

            for p_idx, (lo_v, ln_v, hs_v) in enumerate(parts_spec):
                plines = [
                    HEADER,
                    f"import TauTrack.Level{N}.Theta{N}_{k}_Def_Raw",
                    "",
                    f"namespace TauTrack.Level{N}",
                    "",
                    "open TauTrack.HeegnerDenom.FastThetaPure",
                    "",
                    f"def sl{N}_{k}_{p_idx} : List Nat := {common.fmt_list_nat(hs_v)}",
                    "",
                    "set_option maxRecDepth 100000 in",
                    f"theorem fastHist{N}_{k}_{p_idx} :",
                    f"    boxB64SliceP {bits} {W} {Mk} q{N}_{k} chol{N}_{k} {b0} {b1} {b2} {b3} {lo_v} {ln_v} B64.zero =",
                    f"      B64.packList {bits} {W} sl{N}_{k}_{p_idx} := by",
                    "  decide +kernel",
                    "",
                    f"end TauTrack.Level{N}",
                    "",
                ]
                pp = out_dir / f"Theta{N}_{k}_Part{p_idx}_Raw.lean"
                _write(pp, "\n".join(plines))
                written.append(pp)

            nsl = len(slice_lens)
            ls_str = "[" + ", ".join(str(x) for x in slice_lens) + "]"
            raw_lines = [HEADER, f"import TauTrack.Level{N}.Theta{N}_{k}_Def_Raw"]
            for p_idx in range(len(parts_spec)):
                raw_lines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Part{p_idx}_Raw")
            raw_lines.extend([
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure",
                "",
                "set_option maxRecDepth 200000 in",
                f"theorem hist{N}_{k}_of_chol",
                f"    (hchol : ∀ a b c d : Int,",
                f"      chol{N}_{k}.D * q{N}_{k} a b c d =",
                f"        chol{N}_{k}.w0 * (a * a) +",
                f"        chol{N}_{k}.w1 * ((chol{N}_{k}.v10 * a + chol{N}_{k}.v11 * b) * (chol{N}_{k}.v10 * a + chol{N}_{k}.v11 * b)) +",
                f"        chol{N}_{k}.w2 * ((chol{N}_{k}.v20 * a + chol{N}_{k}.v21 * b + chol{N}_{k}.v22 * c) * (chol{N}_{k}.v20 * a + chol{N}_{k}.v21 * b + chol{N}_{k}.v22 * c)) +",
                f"        chol{N}_{k}.w3 * ((chol{N}_{k}.v30 * a + chol{N}_{k}.v31 * b + chol{N}_{k}.v32 * c + chol{N}_{k}.v33 * d) *",
                f"                 (chol{N}_{k}.v30 * a + chol{N}_{k}.v31 * b + chol{N}_{k}.v32 * c + chol{N}_{k}.v33 * d))) :",
                f"    boxPowP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} = packP (2 ^ {bits}) sh{N}_{k} := by",
            ])
            for p_idx, (lo_v, ln_v, _) in enumerate(parts_spec):
                raw_lines.append(
                    f"  have h{p_idx} := boxPowSliceP_eq_packP_of_boxB64SliceP {bits} {W} {Mk} (by decide) (by decide) "
                    f"q{N}_{k} chol{N}_{k} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) "
                    f"hchol {b0} {b1} {b2} {b3} {lo_v} {ln_v} sl{N}_{k}_{p_idx} (by decide +kernel) fastHist{N}_{k}_{p_idx}"
                )
            for j in range(nsl, 0, -1):
                lo_j, ln_j, _ = parts_spec[j]
                prev_lo_expr = f"({b0} + 1)" if j == 1 else f"({parts_spec[j - 1][0]} + {parts_spec[j - 1][1]})"
                if j == nsl:
                    raw_lines.append(
                        f"  have s{j} := boxPowSlicesP_singleton_packP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} "
                        f"{prev_lo_expr} {lo_j} {ln_j} sl{N}_{k}_{j} rfl h{j}"
                    )
                else:
                    rest_str = "[" + ", ".join(str(x) for x in slice_lens[j:]) + "]"
                    raw_lines.append(
                        f"  have s{j} := boxPowSlicesP_cons_packP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} "
                        f"{prev_lo_expr} {lo_j} {ln_j} {rest_str} sl{N}_{k}_{j} _ rfl h{j} s{j + 1} (by decide +kernel)"
                    )
            raw_lines.extend([
                f"  exact boxPowP_eq_packP_of_even_parts (2 ^ {bits}) {Mk} q{N}_{k} q{N}_{k}_even {b0} {b1} {b2} {b3} "
                f"{ls_str} (by decide) sl{N}_{k}_0 _ sh{N}_{k} h0 s1 (by decide +kernel) (by decide +kernel)",
                "",
                f"end TauTrack.Level{N}",
                "",
            ])
            p = out_dir / f"Theta{N}_{k}_Raw.lean"
            _write(p, "\n".join(raw_lines))
            written.append(p)
        else:
            inner_vol = (2 * b1 + 1) * (2 * b2 + 1) * (2 * b3 + 1)
            step = 2 if inner_vol <= 8000 else 1
            slice_lens = []
            slice_hists = []
            pos = 1
            while pos <= b0:
                ln = min(step, b0 - pos + 1)
                h_acc = [0] * (Mk + 1)
                for a_v in range(pos, pos + ln):
                    ha = emit_modularity._slice_hist_for_a(G, (b0, b1, b2, b3), Mk, a_v)
                    for m in range(Mk + 1):
                        h_acc[m] += ha[m]
                slice_lens.append(ln)
                slice_hists.append(h_acc)
                pos += ln
            assert sum(slice_lens) == b0
            for m in range(Mk + 1):
                assert sl_zero[m] + 2 * sum(h[m] for h in slice_hists) == sh[m]

            lines = [
                HEADER,
                "import TauTrack.HeegnerDenom.BoxSlicePure",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.BoxSlicePure",
                "",
                f"def sh{N}_{k} : List Nat := {common.fmt_list_nat(sh)}",
                "",
                f"def q{N}_{k} (a b c d : Int) : Int :=",
                q_expr,
                "",
                f"private theorem q{N}_{k}_even (a b c d : Int) :",
                f"    q{N}_{k} (-a) (-b) (-c) (-d) = q{N}_{k} a b c d := by",
                f"  simp only [q{N}_{k}, Int.mul_neg, Int.neg_mul, Int.neg_neg]",
                "",
                f"private def sl{N}_{k}_zero : List Nat := {common.fmt_list_nat(sl_zero)}",
                "",
                "set_option maxRecDepth 100000 in",
                f"private theorem hist{N}_{k}_zero :",
                f"    boxPowSliceP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} {b0} 1 =",
                f"      packP (2 ^ {bits}) sl{N}_{k}_zero := by",
                "  decide +kernel",
                "",
            ]
            cur_lo = b0 + 1
            for s_idx, (ln, hs) in enumerate(zip(slice_lens, slice_hists)):
                lines.extend([
                    f"private def sl{N}_{k}_{s_idx} : List Nat := {common.fmt_list_nat(hs)}",
                    "",
                    "set_option maxRecDepth 100000 in",
                    f"private theorem hist{N}_{k}_{s_idx} :",
                    f"    boxPowSliceP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} {cur_lo} {ln} =",
                    f"      packP (2 ^ {bits}) sl{N}_{k}_{s_idx} := by",
                    "  decide +kernel",
                    "",
                ])
                cur_lo += ln
            nsl = len(slice_lens)
            ls_str = "[" + ", ".join(str(x) for x in slice_lens) + "]"
            h_names = ", ".join([f"hist{N}_{k}_zero"] + [f"hist{N}_{k}_{i}" for i in range(nsl)])
            lines.extend([
                "set_option maxRecDepth 100000 in",
                f"theorem hist{N}_{k}_pure : boxPowP (2 ^ {bits}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} = packP (2 ^ {bits}) sh{N}_{k} := by",
                f"  rw [boxPowP_eq_even_slicesP _ _ _ q{N}_{k}_even _ _ _ _ {ls_str} (by decide)]",
                f"  simp only [boxPowSlicesP, Nat.reduceAdd, {h_names}]",
                "  rw [Nat.add_zero]",
            ])
            for _ in range(nsl - 1):
                lines.append("  rw [packP_add _ _ _ (by decide +kernel)]")
            lines.extend([
                "  rw [mul_packP, packP_add _ _ _ (by decide +kernel)]",
                f"  exact congrArg (packP (2 ^ {bits})) (by decide +kernel)",
                "",
                f"end TauTrack.Level{N}",
                "",
            ])
            p = out_dir / f"Theta{N}_{k}_Raw.lean"
            _write(p, "\n".join(lines))
            written.append(p)

    # Theta{N}_Facts_Raw.lean
    flines = [HEADER]
    for k in used_ks:
        flines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
    flines.extend(["", f"namespace TauTrack.Level{N}", ""])
    for k in used_ks:
        flines.append("set_option maxRecDepth 100000 in")
        flines.append(f"theorem sh{N}_{k}_len : sh{N}_{k}.length = {lat_M[k] + 1} := by decide +kernel")
    flines.append("")
    for k in used_ks:
        flines.append("set_option maxRecDepth 100000 in")
        flines.append(f"theorem sh{N}_{k}_lt : ∀ x ∈ sh{N}_{k}, x < 2 ^ {bits_by_k[k]} := by decide +kernel")
    flines.extend(["", f"end TauTrack.Level{N}", ""])
    pf = out_dir / f"Theta{N}_Facts_Raw.lean"
    _write(pf, "\n".join(flines))
    written.append(pf)

    # Theta{N}.lean (AgreeTo + TCert + FrickeDualMF N 2!)
    tlines = [
        HEADER,
        f"import TauTrack.Level{N}.Lattices{N}",
        "import TauTrack.HeegnerDenom.BoxSliceBridge",
        "import TauTrack.HeegnerDenom.PolyTruncBridge",
        "import TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "import TauTrack.HeegnerDenom.WeightTwelveChart",
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker",
        "  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine",
        "open TauTrack.HeegnerDenom.BoxSliceBridge TauTrack.HeegnerDenom.PolyTruncPure",
        "  TauTrack.HeegnerDenom.PolyTruncBridge TauTrack.HeegnerDenom.WeightTwelve",
        "",
    ]
    for k in used_ks:
        b0, b1, b2, b3 = bs_by_k[k]
        Mk = lat_M[k]
        tlines.extend([
            f"theorem qf_g{N}_{k} (a b c d : ℤ) : qf g{N}_{k}.G a b c d = q{N}_{k} a b c d := by",
            f"  simp [qf, q{N}_{k}, g{N}_{k}, Gmat{N}_{k}]",
            "",
        ])
        if fast_by_k[k]:
            tlines.extend([
                f"theorem hist{N}_{k}_pure :",
                f"    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ {bits_by_k[k]}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} =",
                f"      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ {bits_by_k[k]}) sh{N}_{k} :=",
                f"  hist{N}_{k}_of_chol fun a b c d ↦ by",
                f"    dsimp only [chol{N}_{k}, q{N}_{k}]",
                "    ring",
                "",
            ])
        tlines.extend([
            f"theorem agree{N}_{k} : AgreeTo {Mk} (thetaZ g{N}_{k}) (zN sh{N}_{k}) :=",
            f"  agree_thetaZ_of_boxPowP (by norm_num) g{N}_{k} q{N}_{k} qf_g{N}_{k} {b0} {b1} {b2} {b3} sh{N}_{k}",
            f"    sh{N}_{k}_len sh{N}_{k}_lt (by norm_num) (by decide) (by decide) (by decide)",
            f"    (by decide) (by decide) hist{N}_{k}_pure",
            "",
            f"theorem tcert_th{N}_{k} : TCert {Mk} (thetaZ g{N}_{k}) (ofNatList sh{N}_{k}) :=",
            f"  TCert.of_agreeTo_zN agree{N}_{k}",
            "",
        ])

    # FrickeDualMF N 2 for every lattice with dual isometry
    n_dual = len(full_dual_idx)
    tlines.append("noncomputable section")
    tlines.append("")
    for k in range(n_dual):
        dj = full_dual_idx[k]
        tlines.extend([
            f"def thFD_{N}_{k} : FrickeDualMF {N} 2 :=",
            f"  FrickeDualMF.ofThetaIsom g{N}_{k} g{N}_{dj} dualU{N}_{k} dualU{N}_{k}_det dualU{N}_{k}_isom",
            "",
        ])
    tlines.extend(["end", "", f"end TauTrack.Level{N}", ""])
    pt = out_dir / f"Theta{N}.lean"
    _write(pt, "\n".join(tlines))
    written.append(pt)
    return written


# ---------------------------------------------------------------------------
# 4. EtaCert{N}_Raw.lean & EtaCert{N}.lean
# ---------------------------------------------------------------------------

def emit_eta_cert(out_dir: Path, N: int, plan: Dict) -> List[Path]:
    M_pent = max(plan["M_pent"], 10)
    M_e4 = max(plan["M_e4"], 10)
    M_e6 = max(plan["M_e6"], 10)
    pent = common.pent_series(M_pent)
    pentN = common.expand_ser(pent, N, M_pent)
    e4 = common.e4_series(M_e4)
    e4N = common.expand_ser(e4, N, M_e4)
    e6 = common.e6_series(M_e6)
    e6N = common.expand_ser(e6, N, M_e6)

    k_pent = 1
    while (k_pent + 1) * (3 * (k_pent + 1) - 1) // 2 <= M_pent:
        k_pent += 1
    assert M_pent < (k_pent + 1) * (3 * (k_pent + 1) - 1) // 2

    rlines = [
        HEADER,
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"def pentTab{N} : List Int := {common.fmt_list_int(pent)}",
        "",
        f"def pentNTab{N} : List Int := {common.fmt_list_int(pentN)}",
        "",
        f"def e4Tab{N} : List Int := {common.fmt_list_int(e4)}",
        "",
        f"def e4NTab{N} : List Int := {common.fmt_list_int(e4N)}",
        "",
        f"def e6Tab{N} : List Int := {common.fmt_list_int(e6)}",
        "",
        f"def e6NTab{N} : List Int := {common.fmt_list_int(e6N)}",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem pentTab{N}_ok : checkPentP {k_pent} {M_pent} pentTab{N} = true := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem pentNTab{N}_ok : eqTruncT {M_pent + 1} pentNTab{N} (expandT {N} {M_pent + 1} pentTab{N}) = true := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem e4Tab{N}_ok : checkEisP 240 3 {M_e4} e4Tab{N} = true := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem e4NTab{N}_ok : eqTruncT {M_e4 + 1} e4NTab{N} (expandT {N} {M_e4 + 1} e4Tab{N}) = true := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem e6Tab{N}_ok : checkEisP (-504) 5 {M_e6} e6Tab{N} = true := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem e6NTab{N}_ok : eqTruncT {M_e6 + 1} e6NTab{N} (expandT {N} {M_e6 + 1} e6Tab{N}) = true := by decide +kernel",
        "",
        f"end TauTrack.Level{N}",
        "",
    ]
    pr = out_dir / f"EtaCert{N}_Raw.lean"
    _write(pr, "\n".join(rlines))

    elines = [
        HEADER,
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        "import TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "",
        "open PowerSeries",
        "open TauTrack.BSDLadder.X0ThirtySeven (zT)",
        "open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN",
        "open TauTrack.HeegnerDenom.PolyTruncBridge TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"theorem tcert_pent{N} : TCert {M_pent} (pentagonalSeries ℤ) pentTab{N} :=",
        f"  tcert_pent_of_checkPentP (by decide) pentTab{N}_ok",
        "",
        f"theorem tcert_pentN{N} : TCert {M_pent} (PowerSeries.expand {N} (by norm_num) (pentagonalSeries ℤ)) pentNTab{N} :=",
        f"  tcert_expand_of_eqTruncT (by norm_num) tcert_pent{N} pentNTab{N}_ok",
        "",
        f"theorem tcert_e4_{N} : TCert {M_e4} e4Z e4Tab{N} :=",
        f"  tcert_e4_of_checkEisP e4Tab{N}_ok",
        "",
        f"theorem tcert_e4N_{N} : TCert {M_e4} (e4NZ {N}) e4NTab{N} :=",
        f"  tcert_expand_of_eqTruncT (by norm_num) tcert_e4_{N} e4NTab{N}_ok",
        "",
        f"theorem tcert_e6_{N} : TCert {M_e6} e6Z e6Tab{N} :=",
        f"  tcert_e6_of_checkEisP e6Tab{N}_ok",
        "",
        f"theorem tcert_e6N_{N} : TCert {M_e6} (e6NZ {N}) e6NTab{N} :=",
        f"  tcert_expand_of_eqTruncT (by norm_num) tcert_e6_{N} e6NTab{N}_ok",
        "",
        f"theorem agreeZ_pent{N} : AgreeTo {M_pent} (pentagonalSeries ℤ) (zT pentTab{N}) := agreeTo_zT_of_tcert tcert_pent{N}",
        f"theorem agreeZ_pentN{N} : AgreeTo {M_pent} (PowerSeries.expand {N} (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab{N}) := agreeTo_zT_of_tcert tcert_pentN{N}",
        f"theorem agreeZ_e4_{N} : AgreeTo {M_e4} e4Z (zT e4Tab{N}) := agreeTo_zT_of_tcert tcert_e4_{N}",
        f"theorem agreeZ_e4N_{N} : AgreeTo {M_e4} (e4NZ {N}) (zT e4NTab{N}) := agreeTo_zT_of_tcert tcert_e4N_{N}",
        f"theorem agreeZ_e6_{N} : AgreeTo {M_e6} e6Z (zT e6Tab{N}) := agreeTo_zT_of_tcert tcert_e6_{N}",
        f"theorem agreeZ_e6N_{N} : AgreeTo {M_e6} (e6NZ {N}) (zT e6NTab{N}) := agreeTo_zT_of_tcert tcert_e6N_{N}",
        "",
        f"end TauTrack.Level{N}",
        "",
    ]
    pe = out_dir / f"EtaCert{N}.lean"
    _write(pe, "\n".join(elines))
    return [pr, pe]


# ---------------------------------------------------------------------------
# 5. Newform{tag}.lean (`BrandtPlaneEigen` + `BrandtFricke`)
# ---------------------------------------------------------------------------

def emit_newform(
    out_dir: Path,
    level_data: Dict,
    spec: reg.T018Spec,
    mod_data: Dict,
    plan: Dict,
    block_chunks_by_base: Dict[Optional[str], List[List[int]]],
) -> List[Path]:
    N = spec.N
    tag = spec.tag
    S = level_data["S"]
    PR = level_data["PR"]
    eig = level_data["spec_eigens"][tag]
    bk = eig.get("base_key")
    gmap = eig["genus_map"]
    if bk is None:
        r_genus = level_data["r_genus"]
        r2_genus = level_data["r2_genus"]
        genusLat_nm = f"genusLat{N}"
        Gs_nm = f"Gs{N}"
        dualIdx_nm = f"dualIdx{N}"
        dualU_nm = f"dualU{N}"
        blk_mod_pfx = f"Blocks{N}"
        sfx = f"{N}"
        block_chunks = block_chunks_by_base[None]
    else:
        eb = level_data["extra_bases"][bk]
        r_genus = eb["r_genus"]
        r2_genus = eb["r2_genus"]
        genusLat_nm = f"genusLat{N}_{bk}"
        Gs_nm = f"Gs{N}_{bk}"
        dualIdx_nm = f"dualIdx{N}_{bk}"
        dualU_nm = f"dualU{N}_{bk}"
        blk_mod_pfx = f"Blocks{N}_{bk}"
        sfx = f"{N}_{bk}"
        block_chunks = block_chunks_by_base[bk]
    v = eig["v"]
    d_scale = eig["d"]
    supp = eig["supp"]
    lam = eig["lam"]
    M_an = plan["M_an_by_tag"][tag]
    an = mod_data["an"][: M_an + 1]

    # 5a. Lightweight Newform{tag}_Blk_Raw.lean (ONLY Blocks + PolyTruncExtraPure, zero Theta/ModularForms!)
    rlines = [HEADER, "import TauTrack.PrimeLevel.PolyTruncExtraPure"]
    for c_idx in range(len(block_chunks)):
        rlines.append(f"import TauTrack.Level{N}.{blk_mod_pfx}_{c_idx}")
    rlines.extend([
        "",
        "/-!",
        f"# Lightweight Brandt block/eigenvalue certificates for `{spec.label}`",
        "-/",
        "",
        "open TauTrack.BSDLadder.Newform389 TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"/-- Left eigenvector `v` for `{spec.label}` on the {r_genus} genus lattices (`d = {d_scale}`). -/",
        f"def vList{tag} : List ℤ := [{', '.join(str(x) for x in v)}]",
        "",
        f"def vFn{tag} (k : Fin {r_genus}) : ℤ := vList{tag}.getD k.val 0",
        "",
        f"def vNat{tag} (j : ℕ) : ℤ := if j < {r_genus} then vList{tag}.getD j 0 else 0",
        "",
        f"theorem sum_v_{tag} : ∑ k : Fin {r_genus}, vFn{tag} k = 0 := by decide",
        "",
        f"def lam{tag} : ℕ → ℤ",
    ])
    for p in PR:
        rlines.append(f"  | {p} => {lam[p]}")
    rlines.extend([
        "  | _ => 0",
        "",
        f"def blk{tag} : ℕ → ℕ → List ℤ × List ℤ × List ℕ",
    ])
    for p in PR:
        rlines.append(f"  | {p} => blkFn{sfx}_{p}")
    rlines.extend([
        "  | _ => fun _ ↦ ([], [], [])",
        "",
        f"theorem prime_lt_S_{tag} {{p : ℕ}} (hp : p.Prime) (hS : p < {S}) :",
        f"    p ∈ ({'{' + ', '.join(str(p) for p in PR) + '}'} : Finset ℕ) := by",
        "  interval_cases p <;> first | decide | (exfalso; norm_num at hp)",
        "",
    ])
    for p in PR:
        rlines.append("set_option maxRecDepth 100000 in")
        rlines.append(
            f"theorem comb{tag}_{p} : checkCombFastP {r_genus} vList{tag} {_fmt_int_paren(lam[p])} (fun i ↦ (blkFn{sfx}_{p} i).2.2) = true := by"
        )
        rlines.append("  decide +kernel")
    rlines.append("")
    for p in PR:
        rlines.extend([
            f"private theorem hblk_{tag}_{p} (i : ℕ) (hi : i < {r_genus}) (hvi : vFn{tag} ⟨i, hi⟩ ≠ 0) :",
            f"    checkBlock ({Gs_nm} i) {Gs_nm} {p} (blkFn{sfx}_{p} i).1 (blkFn{sfx}_{p} i).2.1 (blkFn{sfx}_{p} i).2.2 = true := by",
            "  interval_cases i",
        ])
        for i in range(r_genus):
            if i in supp:
                rlines.append(f"  · exact blk{sfx}_{i}_{p}")
            else:
                rlines.append(f"  · exact absurd (by decide : vFn{tag} ⟨{i}, by decide⟩ = 0) hvi")
        rlines.append("")
    rlines.extend([
        f"theorem hblk_raw_{tag} (p : ℕ) (hp : p.Prime) (hS : p < {S}) (i : ℕ) (hi : i < {r_genus}) (hvi : vFn{tag} ⟨i, hi⟩ ≠ 0) :",
        f"    checkBlock ({Gs_nm} i) {Gs_nm} p (blk{tag} p i).1 (blk{tag} p i).2.1 (blk{tag} p i).2.2 = true := by",
        f"  have hmem := prime_lt_S_{tag} hp hS",
        "  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem",
        "  rcases hmem with " + " | ".join("rfl" for _ in PR),
    ])
    for p in PR:
        rlines.append(f"  · exact hblk_{tag}_{p} i hi hvi")
    rlines.extend([
        "",
        f"theorem hcomb_raw_{tag} (p : ℕ) (hp : p.Prime) (hS : p < {S}) :",
        f"    checkCombFastP {r_genus} vList{tag} (lam{tag} p) (fun i ↦ (blk{tag} p i).2.2) = true := by",
        f"  have hmem := prime_lt_S_{tag} hp hS",
        "  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem",
        "  rcases hmem with " + " | ".join("rfl" for _ in PR),
    ])
    for p in PR:
        rlines.append(f"  · exact comb{tag}_{p}")
    rlines.extend([
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    p_blk_raw = out_dir / f"Newform{tag}_Blk_Raw.lean"
    _write(p_blk_raw, "\n".join(rlines))

    # 5b. Zero-import linear-time Newform{tag}_An_Raw.lean (ONLY Theta_Facts_Raw + PolyTruncExtraPure!)
    pair_items = ", ".join(f"({_fmt_int_paren(v[k])}, sh{N}_{gmap[k]})" for k in supp)
    alines = [
        HEADER,
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        "/-!",
        f"# Zero-import linear-time `an` / `Rtab` certificate for `{spec.label}`",
        "-/",
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"/-- First `{M_an + 1}` Fourier coefficients `a₀, …, a_{M_an}` of `f_{tag}`. -/",
        f"def an{tag} : List Int := {common.fmt_list_int(an)}",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem an{tag}_len : an{tag}.length = {M_an + 1} := by decide +kernel",
        "",
        f"def Rtab{tag} : List Int :=",
        f"  linCombNatT {M_an + 1} [{pair_items}]",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem Rtab{tag}_eq : eqTruncT {M_an + 1} Rtab{tag} (scaleT {2 * d_scale} {M_an + 1} an{tag}) = true := by",
        "  decide +kernel",
        "",
        f"end TauTrack.Level{N}",
        "",
    ]
    p_an_raw = out_dir / f"Newform{tag}_An_Raw.lean"
    _write(p_an_raw, "\n".join(alines))

    # 5c. Thin Newform{tag}.lean (ZERO decide +kernel!)
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Theta{N}",
        f"import TauTrack.Level{N}.Newform{tag}_Blk_Raw",
        f"import TauTrack.Level{N}.Newform{tag}_An_Raw",
        "import TauTrack.PrimeLevel.BrandtFricke",
        "",
        "/-!",
        f"# Weight-2 newform for `{spec.label}` via `BrandtPlaneEigen {N}` and `BrandtFricke`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open Matrix ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries TauCeti TauCeti.ModularForm",
        "open TauTrack.Siegel TauTrack.BSDLadder.Newform389 TauTrack.PrimeLevel",
        "open TauTrack.BSDLadder.X0ThirtySeven (zN)",
        "open scoped MatrixGroups ModularForm",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"private theorem fact_prime_{N}_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_{N}_{tag}",
        "",
    ]

    for k in supp:
        gi = gmap[k]
        r2_val = r2_genus[k]
        lines.extend([
            f"private theorem r2_{tag}_{k} : (g{N}_{gi}.lattice.representationNumber 2 : ℤ) = {r2_val} := by",
            f"  have h := agree{N}_{gi} 1 (by decide)",
            f"  rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ, zN] at h",
            f"  have hs : sh{N}_{gi}.getD 1 0 = {r2_val} := by decide",
            f"  rw [hs] at h; simpa using h",
        ])
    lines.extend([
        "",
        f"private theorem sum_r2_{tag} :",
        f"    ∑ k : Fin {r_genus}, vFn{tag} k * (({genusLat_nm} k).lattice.representationNumber 2 : ℤ) = 2 * {d_scale} := by",
        f"  have h : ∀ k : Fin {r_genus}, vFn{tag} k * (({genusLat_nm} k).lattice.representationNumber 2 : ℤ) =",
        f"      vFn{tag} k * ({'[' + ', '.join(str(x) for x in r2_genus) + ']'} : List ℤ).getD k.val 0 := by",
        "    intro k; fin_cases k",
    ])
    for k in range(r_genus):
        if k in supp:
            gi = gmap[k]
            lines.append(f"    · change vFn{tag} ⟨{k}, _⟩ * (g{N}_{gi}.lattice.representationNumber 2 : ℤ) = _; rw [r2_{tag}_{k}]; decide")
        else:
            lines.append(f"    · have hv : vFn{tag} ⟨{k}, by decide⟩ = 0 := by decide")
            lines.append(f"      change vFn{tag} ⟨{k}, by decide⟩ * _ = vFn{tag} ⟨{k}, by decide⟩ * _")
            lines.append("      rw [hv, zero_mul, zero_mul]")
    lines.extend([
        "  simp_rw [h]",
        "  decide",
        "",
        "noncomputable section",
        "",
        f"/-- **`BrandtPlaneEigen {N}` for `{spec.label}`** (`r = {r_genus}`, `S = {S}`, `d = {d_scale}`). -/",
        f"def brandt{tag} : BrandtPlaneEigen {N} where",
        f"  prime := prime_{N}",
        f"  r := {r_genus}",
        "  hr := by decide",
        f"  L := {genusLat_nm}",
        f"  v := vFn{tag}",
        f"  sum_v := sum_v_{tag}",
        f"  d := {d_scale}",
        "  hd := by norm_num",
        f"  sum_r2 := sum_r2_{tag}",
        f"  S := {S}",
        "  sturm := by decide",
        "  S_le := by decide",
        "  two_lt := by decide",
        f"  lam := lam{tag}",
        f"  blk := blk{tag}",
        "  hblk := by",
        "    intro p hp hS i hi hvi",
        f"    have hGs : (fun j ↦ if hj : j < {r_genus} then ({genusLat_nm} ⟨j, hj⟩).G else 0) = {Gs_nm} := funext {genusLat_nm}_G",
        "    rw [hGs]",
        f"    have hi_eq : ({genusLat_nm} ⟨i, hi⟩).G = {Gs_nm} i := by",
        f"      have := {genusLat_nm}_G i; simpa [hi] using this",
        "    rw [hi_eq]",
        f"    exact hblk_raw_{tag} p hp hS i hi hvi",
        "  hcomb := by",
        "    intro p hp hS",
        f"    exact checkComb_of_checkCombFastP {r_genus} vList{tag} (lam{tag} p) _ (hcomb_raw_{tag} p hp hS)",
        "",
        f"/-- Weight-2 cusp form `f_{tag}` on `Γ₀({N})`. -/",
        f"abbrev cusp{tag} : CuspForm ((Gamma0 {N}).map (mapGL ℝ)) 2 := brandt{tag}.cusp",
        "",
        f"/-- `HeckeEigenCut {N}` for `f_{tag}`. -/",
        f"def cut{tag} : HeckeEigenCut {N} := brandt{tag}.toHeckeEigenCut",
        "",
        f"theorem cut{tag}_f : cut{tag}.f = cusp{tag} := rfl",
        "",
        f"private theorem hv_dual_{tag} (k : Fin {r_genus}) : brandt{tag}.v ({dualIdx_nm} k) = brandt{tag}.v k := by",
        f"  change vFn{tag} ({dualIdx_nm} k) = vFn{tag} k",
        "  fin_cases k <;> decide",
        "",
        f"/-- **`a_{N}(f_{tag}) = 1`** via `BrandtFricke.coeff_level_eq_one_of_dual` (zero `q^{N}` shell counting!). -/",
        f"theorem coeff_cusp{tag}_level : (qExpansion 1 cusp{tag}).coeff {N} = 1 :=",
        f"  brandt{tag}.coeff_level_eq_one_of_dual {dualIdx_nm} {dualIdx_nm}_inv hv_dual_{tag} {dualU_nm} {dualU_nm}_det {dualU_nm}_isom",
        "",
        f"/-- **`2 d ∣ R({N})`** via `BrandtFricke.two_mul_d_dvd_R_of_dual`. -/",
        f"theorem two_mul_d_dvd_R{tag} : 2 * brandt{tag}.d ∣ brandt{tag}.R {N} :=",
        f"  brandt{tag}.two_mul_d_dvd_R_of_dual {dualIdx_nm} {dualIdx_nm}_inv hv_dual_{tag} {dualU_nm} {dualU_nm}_det {dualU_nm}_isom",
        "",
        f"/-- Integral power series `φ = 2 · f_{tag} ∈ ℤ⟦X⟧`. -/",
        f"def phiInt{tag} : ℤ⟦X⟧ := brandt{tag}.phiInt",
        "",
        f"theorem coeff_phiInt{tag}_eq (m : ℕ) :",
        f"    ((PowerSeries.coeff m phiInt{tag} : ℤ) : ℂ) = 2 * (qExpansion 1 cusp{tag}).coeff m :=",
        f"  brandt{tag}.coeff_phiInt_eq two_mul_d_dvd_R{tag} m",
        "",
        "end",
        "",
        f"theorem R{tag}_eq_an (m : ℕ) (hm : m ≤ {M_an}) :",
        f"    brandt{tag}.R m = {2 * d_scale} * an{tag}.getD m 0 := by",
        f"  have htab : ({' + '.join(f'({_fmt_int_paren(v[k])}) * (sh{N}_{gmap[k]}.getD m 0 : ℤ)' for k in supp)}) = {2 * d_scale} * an{tag}.getD m 0 := by",
        f"    have hlt : m < {M_an + 1} := by omega",
        f"    have h1 := TauTrack.HeegnerDenom.PolyTruncPure.eqTruncT_sound {M_an + 1} _ _ Rtab{tag}_eq m hlt",
        f"    simp only [Rtab{tag},",
        f"      TauTrack.PrimeLevel.PolyTruncExtraPure.getZ_linCombNatT_cons _ _ _ _ m hlt,",
        f"      TauTrack.PrimeLevel.PolyTruncExtraPure.getZ_linCombNatT_nil, add_zero,",
        f"      TauTrack.HeegnerDenom.PolyTruncPure.getZ_scaleT _ _ _ m hlt] at h1",
        f"    simp only [TauTrack.HeegnerDenom.PolyTruncPure.getZ] at h1",
        "    linarith",
        f"  have hR : brandt{tag}.R m = {' + '.join(f'({_fmt_int_paren(v[k])}) * (sh{N}_{gmap[k]}.getD m 0 : ℤ)' for k in supp)} := by",
        f"    rw [BrandtPlaneEigen.R]",
        f"    change ∑ k ∈ Finset.range {r_genus}, brandt{tag}.vv k * (rep (brandt{tag}.Gs k) (2 * m) : ℤ) = _",
        f"    have hterm : ∀ k ∈ Finset.range {r_genus}, brandt{tag}.vv k * (rep (brandt{tag}.Gs k) (2 * m) : ℤ) =",
        f"        if k ∈ ({'{' + ', '.join(str(k) for k in supp) + '}'} : Finset ℕ) then",
        f"          brandt{tag}.vv k * (rep (brandt{tag}.Gs k) (2 * m) : ℤ) else 0 := by",
        "      intro k hk",
        "      split_ifs with hmem",
        "      · rfl",
        "      · have hlt : k < " + str(r_genus) + " := Finset.mem_range.mp hk",
        "        exfalso; interval_cases k <;> simp at hmem" if len(supp) == r_genus else (
            f"        have hv0 : brandt{tag}.vv k = 0 := by\n"
            f"          simp only [BrandtPlaneEigen.vv, hlt, ↓reduceDIte, brandt{tag}, vFn{tag}]\n"
            "          interval_cases k <;> first | (exfalso; simp at hmem) | decide\n"
            "        rw [hv0, zero_mul]"
        ),
        "    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]",
        f"    have hfilt : (Finset.range {r_genus}).filter (fun k ↦ k ∈ ({'{' + ', '.join(str(k) for k in supp) + '}'} : Finset ℕ)) = {'{' + ', '.join(str(k) for k in supp) + '}'} := by decide",
        "    rw [hfilt]",
        "    repeat rw [Finset.sum_insert (by decide)]",
        "    rw [Finset.sum_singleton]",
    ])
    for k in supp:
        gi = gmap[k]
        lines.extend([
            f"    have hr{k} : (rep (brandt{tag}.Gs {k}) (2 * m) : ℤ) = (sh{N}_{gi}.getD m 0 : ℤ) := by",
            f"      have hrep := EvenQuatGram.representationNumber_eq_rep g{N}_{gi} (2 * m)",
            f"      have hag := agree{N}_{gi} m (by omega)",
            f"      rw [TauTrack.BSDLadder.Kronecker.coeff_thetaZ] at hag",
            f"      have hG : brandt{tag}.Gs {k} = g{N}_{gi}.G := by simp [BrandtPlaneEigen.Gs, brandt{tag}, {genusLat_nm}]",
            f"      rw [hG, ← hrep]; simpa [zN] using hag",
            f"    have hv{k} : brandt{tag}.vv {k} = {_fmt_int_paren(v[k])} := by simp [BrandtPlaneEigen.vv, brandt{tag}, vFn{tag}, vList{tag}]",
        ])
    rws_all = ", ".join([f"hr{k}, hv{k}" for k in supp])
    lines.extend([
        f"    rw [{rws_all}]",
        "    ring",
        "  rw [hR, htab]",
        "",
        f"theorem qExpansion_cusp{tag}_coeff_eq (m : ℕ) (hm : m ≤ {M_an}) :",
        f"    (qExpansion 1 cusp{tag}).coeff m = (an{tag}.getD m 0 : ℂ) := by",
        f"  rw [BrandtPlaneEigen.qExpansion_cusp_coeff, R{tag}_eq_an m hm]",
        f"  have hd : (brandt{tag}.d : ℂ) = ({d_scale} : ℂ) := by simp [brandt{tag}]",
        "  rw [hd]; push_cast; ring",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])

    p_nf = out_dir / f"Newform{tag}.lean"
    _write(p_nf, "\n".join(lines))
    return [p_blk_raw, p_an_raw, p_nf]


# ---------------------------------------------------------------------------
# 6. PolyTruncPure helpers for X0, Bezout, BaseCert
# ---------------------------------------------------------------------------

def _gen_tcert_ref(g: Tuple, N: int, M_target: int) -> str:
    if g[0] == "th":
        return f"(tcert_mono tcert_th{N}_{g[1]} (by omega))"
    if g[0] == "e4":
        return f"(tcert_mono tcert_e4_{N} (by omega))"
    if g[0] == "e4N":
        return f"(tcert_mono tcert_e4N_{N} (by omega))"
    if g[0] == "e6":
        return f"(tcert_mono tcert_e6_{N} (by omega))"
    if g[0] == "e6N":
        return f"(tcert_mono tcert_e6N_{N} (by omega))"
    raise ValueError(g)


def _gen_z_expr(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"thetaZ g{N}_{g[1]}"
    if g[0] == "e4":
        return "e4Z"
    if g[0] == "e4N":
        return f"e4NZ {N}"
    if g[0] == "e6":
        return "e6Z"
    if g[0] == "e6N":
        return f"e6NZ {N}"
    raise ValueError(g)


def _gen_mf_expr(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"g{N}_{g[1]}.thetaForm"
    if g[0] == "e4":
        return f"e4Form {N}"
    if g[0] == "e4N":
        return f"e4NForm {N}"
    if g[0] == "e6":
        return f"e6Form {N}"
    if g[0] == "e6N":
        return f"e6NForm {N}"
    raise ValueError(g)


def _gen_fd_expr(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"thFD_{N}_{g[1]}"
    if g[0] == "e4":
        return f"(FrickeDualMF.E4 {N})"
    if g[0] == "e4N":
        return f"(FrickeDualMF.E4N {N})"
    if g[0] == "e6":
        return f"(FrickeDualMF.E6 {N})"
    if g[0] == "e6N":
        return f"(FrickeDualMF.E6N {N})"
    raise ValueError(g)


def _gen_tab_expr(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"(ofNatList sh{N}_{g[1]})"
    if g[0] == "e4":
        return f"e4Tab{N}"
    if g[0] == "e4N":
        return f"e4NTab{N}"
    if g[0] == "e6":
        return f"e6Tab{N}"
    if g[0] == "e6N":
        return f"e6NTab{N}"
    raise ValueError(g)


def _mon_z(tg: Tuple, N: int) -> str:
    tup = _norm_tag(tg)
    acc = _gen_z_expr(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}) * {_gen_z_expr(g, N)}"
    return acc


def _mon_mf(tg: Tuple, N: int) -> str:
    tup = _norm_tag(tg)
    if len(tup) == 1:
        return _gen_mf_expr(tup[0], N)
    acc = _gen_mf_expr(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul ({_gen_mf_expr(g, N)})"
    return f"ModularForm.mcast (by norm_num) ({acc})"


def _mon_fd(tg: Tuple, N: int) -> str:
    tup = _norm_tag(tg)
    if len(tup) == 1:
        return _gen_fd_expr(tup[0], N)
    acc = _gen_fd_expr(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul ({_gen_fd_expr(g, N)})"
    return f"FrickeDualMF.mcast (by norm_num) ({acc})"


def _mon_tab(tg: Tuple, N: int, K: int) -> str:
    tup = _norm_tag(tg)
    acc = _gen_tab_expr(tup[0], N)
    for g in tup[1:]:
        acc = f"mulT {K} ({acc}) {_gen_tab_expr(g, N)}"
    return acc


def _mon_tcert(tg: Tuple, N: int, M_target: int) -> str:
    tup = _norm_tag(tg)
    acc = _gen_tcert_ref(tup[0], N, M_target)
    for g in tup[1:]:
        acc = f"({acc}).mul {_gen_tcert_ref(g, N, M_target)}"
    return acc


def kron_mul_params(K: int, ser_a: Sequence[int], ser_b: Sequence[int]) -> Tuple[int, int, int]:
    """Compute `(halfNat, ba, bb)` for `checkMulKron_sound` on `ser_a[:K] * ser_b[:K]`."""
    ba = max((abs(int(x)) for x in ser_a[:K]), default=0)
    bb = max((abs(int(x)) for x in ser_b[:K]), default=0)
    prod_bound = K * ba * bb
    bits = max(1, (prod_bound + 1).bit_length())
    half_nat = 1 << bits
    assert prod_bound < half_nat
    return half_nat, ba, bb


def kron_mul_proof(K: int, ser_a: Sequence[int], ser_b: Sequence[int]) -> str:
    """Return a Lean proof term for `eqTruncT K (mulT K a b) c = true` via `checkMulKron_sound`."""
    half_nat, ba, bb = kron_mul_params(K, ser_a, ser_b)
    return f"checkMulKron_sound (halfNat := {half_nat}) (ba := {ba}) (bb := {bb}) (by decide +kernel)"


def emit_mon_kron_lines(
    def_name: str,
    thm_name: str,
    K: int,
    factor_exprs: Sequence[str],
    factor_sers: Sequence[Sequence[int]],
    final_ser: Sequence[int],
    mon_expr: str,
) -> List[str]:
    """Emit `def_name` and `thm_name : eqTruncT K (mon_expr) def_name = true` via `checkMulKron_sound`."""
    assert len(factor_exprs) >= 2 and len(factor_exprs) == len(factor_sers)
    out: List[str] = []
    if len(factor_exprs) == 2:
        out.append(f"def {def_name} : List Int := {common.fmt_list_int(final_ser)}")
        out.append("set_option maxRecDepth 200000 in")
        out.append(
            f"theorem {thm_name} : eqTruncT {K} ({mon_expr}) {def_name} = true :="
        )
        out.append(f"  {kron_mul_proof(K, factor_sers[0], factor_sers[1])}")
        return out
    # Multi-factor monomial: step-chain left-associated mulT using eqTruncT_mulT_left!
    acc_ser = list(factor_sers[0][:K])
    acc_expr = factor_exprs[0]
    prev_thm = None
    for j in range(1, len(factor_exprs)):
        nxt_ser = list(factor_sers[j][:K])
        prod_ser = common.mul_ser(acc_ser, nxt_ser, K - 1)
        is_last = j == len(factor_exprs) - 1
        cur_def = def_name if is_last else f"{def_name}_s{j}"
        cur_thm = thm_name if is_last else f"{thm_name}_s{j}"
        prf_step = kron_mul_proof(K, acc_ser, nxt_ser)
        if is_last:
            assert prod_ser == list(final_ser[:K])
            out.append(f"def {cur_def} : List Int := {common.fmt_list_int(final_ser)}")
            out.append("set_option maxRecDepth 200000 in")
            out.append(
                f"theorem {cur_thm} : eqTruncT {K} ({mon_expr}) {cur_def} = true :="
            )
            out.append(f"  eqTruncT_mulT_left {prev_thm} ({prf_step})")
        else:
            out.append(f"private def {cur_def} : List Int := {common.fmt_list_int(prod_ser)}")
            out.append("set_option maxRecDepth 200000 in")
            if prev_thm is None:
                out.append(
                    f"private theorem {cur_thm} : eqTruncT {K} (mulT {K} ({acc_expr}) {factor_exprs[j]}) {cur_def} = true :="
                )
                out.append(f"  {prf_step}")
            else:
                out.append(
                    f"private theorem {cur_thm} : eqTruncT {K} (mulT {K} ({acc_expr}) {factor_exprs[j]}) {cur_def} = true :="
                )
                out.append(f"  eqTruncT_mulT_left {prev_thm} ({prf_step})")
        acc_expr = f"mulT {K} ({acc_expr}) {factor_exprs[j]}"
        acc_ser = prod_ser
        prev_thm = cur_thm
    return out


# ---------------------------------------------------------------------------
# 7. X0{tag}_Raw.lean & X0{tag}.lean (100% PolyTruncPure)
# ---------------------------------------------------------------------------

def emit_x0(
    out_dir: Path,
    level_data: Dict,
    spec: reg.T018Spec,
    mod_data: Dict,
) -> List[Path]:
    N = spec.N
    tag = spec.tag
    is_sqrt = mod_data["is_sqrt"]
    kD = spec.kD
    kA = 2 * kD if is_sqrt else kD
    M_x0 = max(mod_data["M_x0"], mod_data["M_cm14"], mod_data.get("M_cm20", 0))
    K = M_x0 + 1
    eig = level_data["spec_eigens"][tag]
    bk = eig.get("base_key")
    gmap = eig["genus_map"]
    r_use = len(gmap)
    genusLat_nm = f"genusLat{N}" if bk is None else f"genusLat{N}_{bk}"
    v = eig["v"]
    d_scale = eig["d"]
    supp = eig["supp"]
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    b4_2 = 2 * b4

    D_tags = mod_data["D_tags"]
    cD = mod_data["cD"]
    A_tags = mod_data["A_tags"]
    cA = mod_data["cA"]
    D_ser = mod_data["D_ser"][:K]
    A_ser = mod_data["A_ser"][:K]
    if len(mod_data["h_ser"]) >= K:
        hD_ser = mod_data["h_ser"][:K]
    else:
        thA = [m * A_ser[m] for m in range(K)]
        thD = [m * D_ser[m] for m in range(K)]
        p1 = common.mul_ser(D_ser, thA, M_x0)
        p2 = common.mul_ser(A_ser, thD, M_x0)
        fac = 2 if is_sqrt else 1
        hD_ser = [p1[m] - fac * p2[m] for m in range(K)]
    phi_scaled_ser = [2 * d_scale * mod_data["an"][m] for m in range(K)]

    d_nz = [(c, i) for i, c in enumerate(cD) if c != 0]
    a_nz = [(c, i) for i, c in enumerate(cA) if c != 0]

    # Collect unique monomials used in D or A
    uniq_mons: List[Tuple] = []
    mon_idx: Dict[Tuple, int] = {}
    for _, i in d_nz:
        tg = _norm_tag(D_tags[i])
        if tg not in mon_idx:
            mon_idx[tg] = len(uniq_mons)
            uniq_mons.append(tg)
    for _, i in a_nz:
        tg = _norm_tag(A_tags[i])
        if tg not in mon_idx:
            mon_idx[tg] = len(uniq_mons)
            uniq_mons.append(tg)

    # Which theta tables / e4 / e6 are needed in X0{tag}_Raw?
    used_th: Set[int] = {gmap[k] for k in supp}
    uses_e4 = False
    uses_e6 = False
    for tg in uniq_mons:
        for g in tg:
            if g[0] == "th":
                used_th.add(g[1])
            elif g[0] in ("e4", "e4N"):
                uses_e4 = True
            elif g[0] in ("e6", "e6N"):
                uses_e6 = True

    # Build exact generator series up to M_x0 for Python precomputation of chunked literals
    gen_ser_py: Dict[Tuple, List[int]] = {}
    for k in used_th:
        gen_ser_py[("th", k)] = [1] + [2 * int(x) for x in common.pari.qfrep(common.pari_mat(level_data["grams"][k]), M_x0, 1)]
    if uses_e4:
        e4_s = common.e4_series(M_x0)
        gen_ser_py[("e4",)] = e4_s
        gen_ser_py[("e4N",)] = common.expand_ser(e4_s, N, M_x0)
    if uses_e6:
        e6_s = common.e6_series(M_x0)
        gen_ser_py[("e6",)] = e6_s
        gen_ser_py[("e6N",)] = common.expand_ser(e6_s, N, M_x0)

    def _eval_mon_py(tg: Tuple) -> List[int]:
        acc = gen_ser_py[tg[0]][:K]
        for g in tg[1:]:
            acc = common.mul_ser(acc, gen_ser_py[g][:K], M_x0)
        return acc

    mon_sers = [_eval_mon_py(tg) for tg in uniq_mons]

    # Split monomial checks into light Raw files (<= 30 multi-factor monomials per file!)
    # and sum checks into chunks of <= 25 terms per file!
    written: List[Path] = []
    raw_imports: List[str] = []

    # 1) X0{tag}_Base_Raw.lean: generator tables truncated to K, plus D/A/phi/hD/final check!
    # Actually put monomial definitions & eqTruncT checks in X0{tag}_Mon{c}_Raw.lean (chunks of 35)
    MON_CHUNK = 35
    mon_chunks = [list(range(i, min(len(uniq_mons), i + MON_CHUNK))) for i in range(0, len(uniq_mons), MON_CHUNK)]
    for c_idx, idxs in enumerate(mon_chunks):
        mlines = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        ]
        # Import only the theta raw files & EtaCert_Raw referenced in this chunk
        chunk_th: Set[int] = set()
        chunk_eta = False
        for mi in idxs:
            for g in uniq_mons[mi]:
                if g[0] == "th":
                    chunk_th.add(g[1])
                else:
                    chunk_eta = True
        for k in sorted(chunk_th):
            mlines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
        if chunk_eta:
            mlines.append(f"import TauTrack.Level{N}.EtaCert{N}_Raw")
        mlines.extend([
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
            "",
            f"namespace TauTrack.Level{N}",
            "",
        ])
        for mi in idxs:
            tg = uniq_mons[mi]
            if len(tg) == 1:
                mlines.append(f"def x0Mon{tag}_{mi} : List Int := {_gen_tab_expr(tg[0], N)}")
            else:
                mlines.extend(
                    emit_mon_kron_lines(
                        f"x0Mon{tag}_{mi}",
                        f"x0Mon{tag}_{mi}_ok",
                        K,
                        [_gen_tab_expr(g, N) for g in tg],
                        [gen_ser_py[g][:K] for g in tg],
                        mon_sers[mi],
                        _mon_tab(tg, N, K),
                    )
                )
            mlines.append("")
        mlines.extend([f"end TauTrack.Level{N}", ""])
        pm = out_dir / f"X0{tag}_Mon{c_idx}_Raw.lean"
        _write(pm, "\n".join(mlines))
        written.append(pm)
        raw_imports.append(f"TauTrack.Level{N}.X0{tag}_Mon{c_idx}_Raw")

    # 2) X0{tag}_Raw.lean: chunked sums for D, A, phiScaled, hD, and final Weierstrass identity!
    rlines = [
        HEADER,
        "import TauTrack.HeegnerDenom.PolyTruncPure",
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
    ]
    for gi in sorted({gmap[k] for k in supp}):
        rlines.append(f"import TauTrack.Level{N}.Theta{N}_{gi}_Raw")
    for imp in raw_imports:
        rlines.append(f"import {imp}")
    rlines.extend([
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure",
        "open TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
    ])

    def _emit_sum_raw(prefix: str, pairs: List[Tuple[int, int]], tags_ref: Sequence[Tuple], total_ser: List[int]) -> List[Tuple[str, List[Tuple[int, int]]]]:
        """Emit chunked `addScaleT` sums (<= 25 terms per chunk) and final sum check."""
        CHUNK = 25
        chunks_info: List[Tuple[str, List[Tuple[int, int]]]] = []
        chunk_sers: List[List[int]] = []
        for ci in range(0, len(pairs), CHUNK):
            sub = pairs[ci : ci + CHUNK]
            # Exact sum of this chunk
            cser = [0] * K
            for c, bi in sub:
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                ms = mon_sers[mi]
                for m in range(K):
                    cser[m] += c * ms[m]
            cname = f"{prefix}_ch{ci // CHUNK}"
            chunks_info.append((cname, sub))
            chunk_sers.append(cser)
            # Expression: fold addScaleT over sub!
            expr = "[]"
            for c, bi in reversed(sub):
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                expr = f"addScaleT {_fmt_int_paren(c)} {K} x0Mon{tag}_{mi} ({expr})"
            rlines.append(f"def {cname} : List Int := {common.fmt_list_int(cser)}")
            rlines.append("set_option maxRecDepth 200000 in")
            rlines.append(f"theorem {cname}_ok : eqTruncT {K} ({expr}) {cname} = true := by decide +kernel")
            rlines.append("")

        assert [sum(cs[m] for cs in chunk_sers) for m in range(K)] == total_ser
        rlines.append(f"def {prefix}_tab : List Int := {common.fmt_list_int(total_ser)}")
        if len(chunks_info) == 1:
            rlines.append(f"theorem {prefix}_tab_ok : eqTruncT {K} {chunks_info[0][0]} {prefix}_tab = true := by decide +kernel")
        else:
            sum_expr = _fold_tree([ci[0] for ci in chunks_info], lambda a, b: f"addT {K} ({a}) ({b})")
            rlines.append("set_option maxRecDepth 200000 in")
            rlines.append(f"theorem {prefix}_tab_ok : eqTruncT {K} ({sum_expr}) {prefix}_tab = true := by decide +kernel")
        rlines.append("")
        return chunks_info

    D_chunks = _emit_sum_raw(f"D{tag}", d_nz, D_tags, D_ser)
    A_chunks = _emit_sum_raw(f"A{tag}", a_nz, A_tags, A_ser)

    # phiScaled = sum_{k in supp} v[k] * sh_k
    phi_expr = "[]"
    for k in reversed(supp):
        phi_expr = f"addScaleT {_fmt_int_paren(v[k])} {K} (ofNatList sh{N}_{gmap[k]}) ({phi_expr})"
    rlines.extend([
        f"def phiS{tag}_tab : List Int := {common.fmt_list_int(phi_scaled_ser)}",
        "set_option maxRecDepth 200000 in",
        f"theorem phiS{tag}_tab_ok : eqTruncT {K} ({phi_expr}) phiS{tag}_tab = true := by decide +kernel",
        "",
    ])

    # hD_tab (or h_tab for non-sqrt)
    thA_s = [m * A_ser[m] for m in range(K)]
    thD_s = [m * D_ser[m] for m in range(K)]
    p1_hD = common.mul_ser(D_ser, thA_s, M_x0)
    p2_hD = common.mul_ser(A_ser, thD_s, M_x0)
    rlines.extend([
        f"private def hD{tag}_p1 : List Int := {common.fmt_list_int(p1_hD)}",
        "set_option maxRecDepth 200000 in",
        f"private theorem hD{tag}_p1_ok : eqTruncT {K} (mulT {K} D{tag}_tab (thetaT {K} A{tag}_tab)) hD{tag}_p1 = true :=",
        f"  {kron_mul_proof(K, D_ser, thA_s)}",
        f"private def hD{tag}_p2 : List Int := {common.fmt_list_int(p2_hD)}",
        "set_option maxRecDepth 200000 in",
        f"private theorem hD{tag}_p2_ok : eqTruncT {K} (mulT {K} A{tag}_tab (thetaT {K} D{tag}_tab)) hD{tag}_p2 = true :=",
        f"  {kron_mul_proof(K, A_ser, thD_s)}",
        f"def hD{tag}_tab : List Int := {common.fmt_list_int(hD_ser)}",
        "set_option maxRecDepth 200000 in",
    ])
    if is_sqrt:
        # hD = D * theta(A) - 2 * A * theta(D)
        rlines.extend([
            f"theorem hD{tag}_tab_ok : eqTruncT {K} (subT {K} (mulT {K} D{tag}_tab (thetaT {K} A{tag}_tab)) "
            f"(scaleT 2 {K} (mulT {K} A{tag}_tab (thetaT {K} D{tag}_tab)))) hD{tag}_tab = true :=",
            f"  eqTruncT_subT_congr hD{tag}_p1_ok (eqTruncT_scaleT_congr hD{tag}_p2_ok (eqTruncT_refl {K} _)) (by decide +kernel)",
        ])
    else:
        # h = D * theta(A) - A * theta(D)  (where D = F, A = G)
        rlines.extend([
            f"theorem hD{tag}_tab_ok : eqTruncT {K} (subT {K} (mulT {K} D{tag}_tab (thetaT {K} A{tag}_tab)) "
            f"(mulT {K} A{tag}_tab (thetaT {K} D{tag}_tab))) hD{tag}_tab = true :=",
            f"  eqTruncT_subT_congr hD{tag}_p1_ok hD{tag}_p2_ok (by decide +kernel)",
        ])
    rlines.append("")

    # Final Weierstrass identity check (in reduced weight 6*kD+4 for sqrt, or 4*kD+4 for non-sqrt!)
    # Precompute intermediate squares/cubes as checkpoint literals for speed!
    D2_s = common.mul_ser(D_ser, D_ser, M_x0)
    A2_s = common.mul_ser(A_ser, A_ser, M_x0)
    phi2_s = common.mul_ser(phi_scaled_ser, phi_scaled_ser, M_x0)
    hD2_s = common.mul_ser(hD_ser, hD_ser, M_x0)

    if is_sqrt:
        # 4 * d^2 * hD^2 = phiS^2 * (4 A^3 + b2 A^2 D^2 + 2 b4 A D^4 + b6 D^6)
        D4_s = common.mul_ser(D2_s, D2_s, M_x0)
        D6_s = common.mul_ser(D4_s, D2_s, M_x0)
        A3_s = common.mul_ser(A2_s, A_ser, M_x0)
        t2_s = common.mul_ser(A2_s, D2_s, M_x0)
        t3_s = common.mul_ser(A_ser, D4_s, M_x0)
        inner_s = [4 * A3_s[m] + b2 * t2_s[m] + b4_2 * t3_s[m] + b6 * D6_s[m] for m in range(K)]
        rhs_s = common.mul_ser(phi2_s, inner_s, M_x0)
        assert [4 * d_scale * d_scale * hD2_s[m] for m in range(K)] == rhs_s
        rlines.extend([
            f"def D2_{tag}_tab : List Int := {common.fmt_list_int(D2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem D2_{tag}_ok : eqTruncT {K} (mulT {K} D{tag}_tab D{tag}_tab) D2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, D_ser, D_ser)}",
            "",
            f"def A2_{tag}_tab : List Int := {common.fmt_list_int(A2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem A2_{tag}_ok : eqTruncT {K} (mulT {K} A{tag}_tab A{tag}_tab) A2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, A_ser, A_ser)}",
            "",
            f"def D4_{tag}_tab : List Int := {common.fmt_list_int(D4_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem D4_{tag}_ok : eqTruncT {K} (mulT {K} D2_{tag}_tab D2_{tag}_tab) D4_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, D2_s, D2_s)}",
            "",
            f"private def inner{tag}_m1 : List Int := {common.fmt_list_int(A3_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m1_ok : eqTruncT {K} (mulT {K} A2_{tag}_tab A{tag}_tab) inner{tag}_m1 = true :=",
            f"  {kron_mul_proof(K, A2_s, A_ser)}",
            f"private def inner{tag}_m2 : List Int := {common.fmt_list_int(t2_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m2_ok : eqTruncT {K} (mulT {K} A2_{tag}_tab D2_{tag}_tab) inner{tag}_m2 = true :=",
            f"  {kron_mul_proof(K, A2_s, D2_s)}",
            f"private def inner{tag}_m3 : List Int := {common.fmt_list_int(t3_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m3_ok : eqTruncT {K} (mulT {K} A{tag}_tab D4_{tag}_tab) inner{tag}_m3 = true :=",
            f"  {kron_mul_proof(K, A_ser, D4_s)}",
            f"private def inner{tag}_m4 : List Int := {common.fmt_list_int(D6_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m4_ok : eqTruncT {K} (mulT {K} D4_{tag}_tab D2_{tag}_tab) inner{tag}_m4 = true :=",
            f"  {kron_mul_proof(K, D4_s, D2_s)}",
            f"def inner{tag}_tab : List Int := {common.fmt_list_int(inner_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem inner{tag}_ok : eqTruncT {K}",
            f"    (addT {K} (addT {K} (addT {K} (scaleT 4 {K} (mulT {K} A2_{tag}_tab A{tag}_tab))",
            f"      (scaleT {_fmt_int_paren(b2)} {K} (mulT {K} A2_{tag}_tab D2_{tag}_tab)))",
            f"      (scaleT {_fmt_int_paren(b4_2)} {K} (mulT {K} A{tag}_tab D4_{tag}_tab)))",
            f"      (scaleT {_fmt_int_paren(b6)} {K} (mulT {K} D4_{tag}_tab D2_{tag}_tab))) inner{tag}_tab = true :=",
            f"  eqTruncT_addT_congr",
            f"    (eqTruncT_addT_congr",
            f"      (eqTruncT_addT_congr",
            f"        (eqTruncT_scaleT_congr inner{tag}_m1_ok (eqTruncT_refl {K} _))",
            f"        (eqTruncT_scaleT_congr inner{tag}_m2_ok (eqTruncT_refl {K} _))",
            f"        (eqTruncT_refl {K} _))",
            f"      (eqTruncT_scaleT_congr inner{tag}_m3_ok (eqTruncT_refl {K} _))",
            f"      (eqTruncT_refl {K} _))",
            f"    (eqTruncT_scaleT_congr inner{tag}_m4_ok (eqTruncT_refl {K} _))",
            f"    (by decide +kernel)",
            "",
            f"def phi2_{tag}_tab : List Int := {common.fmt_list_int(phi2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem phi2_{tag}_ok : eqTruncT {K} (mulT {K} phiS{tag}_tab phiS{tag}_tab) phi2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, phi_scaled_ser, phi_scaled_ser)}",
            "",
            f"private def x0_lhs_{tag} : List Int := {common.fmt_list_int(hD2_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem x0_lhs_{tag}_ok : eqTruncT {K} (mulT {K} hD{tag}_tab hD{tag}_tab) x0_lhs_{tag} = true :=",
            f"  {kron_mul_proof(K, hD_ser, hD_ser)}",
            f"private def x0_rhs_{tag} : List Int := {common.fmt_list_int(rhs_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem x0_rhs_{tag}_ok : eqTruncT {K} (mulT {K} phi2_{tag}_tab inner{tag}_tab) x0_rhs_{tag} = true :=",
            f"  {kron_mul_proof(K, phi2_s, inner_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem x0_zero_{tag} : allZeroT {K}",
            f"    (subT {K} (scaleT {4 * d_scale * d_scale} {K} (mulT {K} hD{tag}_tab hD{tag}_tab))",
            f"      (mulT {K} phi2_{tag}_tab inner{tag}_tab)) = true :=",
            f"  allZeroT_of_eqTruncT_congr",
            f"    (eqTruncT_subT_congr (eqTruncT_scaleT_congr x0_lhs_{tag}_ok (eqTruncT_refl {K} _)) x0_rhs_{tag}_ok (eqTruncT_refl {K} _))",
            f"    (by decide +kernel)",
            "",
        ])
    else:
        # 4 * d^2 * h^2 = phiS^2 * D * (4 A^3 + b2 A^2 D + 2 b4 A D^2 + b6 D^3)
        D3_s = common.mul_ser(D2_s, D_ser, M_x0)
        A3_s = common.mul_ser(A2_s, A_ser, M_x0)
        t2_s = common.mul_ser(A2_s, D_ser, M_x0)
        t3_s = common.mul_ser(A_ser, D2_s, M_x0)
        inner_s = [4 * A3_s[m] + b2 * t2_s[m] + b4_2 * t3_s[m] + b6 * D3_s[m] for m in range(K)]
        Dinner_s = common.mul_ser(D_ser, inner_s, M_x0)
        rhs_s = common.mul_ser(phi2_s, Dinner_s, M_x0)
        assert [4 * d_scale * d_scale * hD2_s[m] for m in range(K)] == rhs_s
        rlines.extend([
            f"def D2_{tag}_tab : List Int := {common.fmt_list_int(D2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem D2_{tag}_ok : eqTruncT {K} (mulT {K} D{tag}_tab D{tag}_tab) D2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, D_ser, D_ser)}",
            "",
            f"def A2_{tag}_tab : List Int := {common.fmt_list_int(A2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem A2_{tag}_ok : eqTruncT {K} (mulT {K} A{tag}_tab A{tag}_tab) A2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, A_ser, A_ser)}",
            "",
            f"private def inner{tag}_m1 : List Int := {common.fmt_list_int(A3_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m1_ok : eqTruncT {K} (mulT {K} A2_{tag}_tab A{tag}_tab) inner{tag}_m1 = true :=",
            f"  {kron_mul_proof(K, A2_s, A_ser)}",
            f"private def inner{tag}_m2 : List Int := {common.fmt_list_int(t2_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m2_ok : eqTruncT {K} (mulT {K} A2_{tag}_tab D{tag}_tab) inner{tag}_m2 = true :=",
            f"  {kron_mul_proof(K, A2_s, D_ser)}",
            f"private def inner{tag}_m3 : List Int := {common.fmt_list_int(t3_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m3_ok : eqTruncT {K} (mulT {K} A{tag}_tab D2_{tag}_tab) inner{tag}_m3 = true :=",
            f"  {kron_mul_proof(K, A_ser, D2_s)}",
            f"private def inner{tag}_m4 : List Int := {common.fmt_list_int(D3_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem inner{tag}_m4_ok : eqTruncT {K} (mulT {K} D2_{tag}_tab D{tag}_tab) inner{tag}_m4 = true :=",
            f"  {kron_mul_proof(K, D2_s, D_ser)}",
            f"def inner{tag}_tab : List Int := {common.fmt_list_int(inner_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem inner{tag}_ok : eqTruncT {K}",
            f"    (addT {K} (addT {K} (addT {K} (scaleT 4 {K} (mulT {K} A2_{tag}_tab A{tag}_tab))",
            f"      (scaleT {_fmt_int_paren(b2)} {K} (mulT {K} A2_{tag}_tab D{tag}_tab)))",
            f"      (scaleT {_fmt_int_paren(b4_2)} {K} (mulT {K} A{tag}_tab D2_{tag}_tab)))",
            f"      (scaleT {_fmt_int_paren(b6)} {K} (mulT {K} D2_{tag}_tab D{tag}_tab))) inner{tag}_tab = true :=",
            f"  eqTruncT_addT_congr",
            f"    (eqTruncT_addT_congr",
            f"      (eqTruncT_addT_congr",
            f"        (eqTruncT_scaleT_congr inner{tag}_m1_ok (eqTruncT_refl {K} _))",
            f"        (eqTruncT_scaleT_congr inner{tag}_m2_ok (eqTruncT_refl {K} _))",
            f"        (eqTruncT_refl {K} _))",
            f"      (eqTruncT_scaleT_congr inner{tag}_m3_ok (eqTruncT_refl {K} _))",
            f"      (eqTruncT_refl {K} _))",
            f"    (eqTruncT_scaleT_congr inner{tag}_m4_ok (eqTruncT_refl {K} _))",
            f"    (by decide +kernel)",
            "",
            f"def phi2_{tag}_tab : List Int := {common.fmt_list_int(phi2_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem phi2_{tag}_ok : eqTruncT {K} (mulT {K} phiS{tag}_tab phiS{tag}_tab) phi2_{tag}_tab = true :=",
            f"  {kron_mul_proof(K, phi_scaled_ser, phi_scaled_ser)}",
            "",
            f"private def x0_lhs_{tag} : List Int := {common.fmt_list_int(hD2_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem x0_lhs_{tag}_ok : eqTruncT {K} (mulT {K} hD{tag}_tab hD{tag}_tab) x0_lhs_{tag} = true :=",
            f"  {kron_mul_proof(K, hD_ser, hD_ser)}",
            f"private def x0_di_{tag} : List Int := {common.fmt_list_int(Dinner_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem x0_di_{tag}_ok : eqTruncT {K} (mulT {K} D{tag}_tab inner{tag}_tab) x0_di_{tag} = true :=",
            f"  {kron_mul_proof(K, D_ser, inner_s)}",
            f"private def x0_rhs_{tag} : List Int := {common.fmt_list_int(rhs_s)}",
            "set_option maxRecDepth 200000 in",
            f"private theorem x0_rhs_{tag}_ok : eqTruncT {K} (mulT {K} phi2_{tag}_tab (mulT {K} D{tag}_tab inner{tag}_tab)) x0_rhs_{tag} = true :=",
            f"  eqTruncT_mulT_right x0_di_{tag}_ok ({kron_mul_proof(K, phi2_s, Dinner_s)})",
            "set_option maxRecDepth 200000 in",
            f"theorem x0_zero_{tag} : allZeroT {K}",
            f"    (subT {K} (scaleT {4 * d_scale * d_scale} {K} (mulT {K} hD{tag}_tab hD{tag}_tab))",
            f"      (mulT {K} phi2_{tag}_tab (mulT {K} D{tag}_tab inner{tag}_tab))) = true :=",
            f"  allZeroT_of_eqTruncT_congr",
            f"    (eqTruncT_subT_congr (eqTruncT_scaleT_congr x0_lhs_{tag}_ok (eqTruncT_refl {K} _)) x0_rhs_{tag}_ok (eqTruncT_refl {K} _))",
            f"    (by decide +kernel)",
            "",
        ])

    rlines.extend([f"end TauTrack.Level{N}", ""])
    pr = out_dir / f"X0{tag}_Raw.lean"
    _write(pr, "\n".join(rlines))
    written.append(pr)

    # 3) X0{tag}.lean: PowerSeries + ModularForm + FrickeDualMF + Sturm proof!
    tot_wt = (6 * kD + 4) if is_sqrt else (4 * kD + 4)
    xlines = [
        HEADER,
        f"import TauTrack.Level{N}.Newform{tag}",
        f"import TauTrack.Level{N}.EtaCert{N}",
        f"import TauTrack.Level{N}.X0{tag}_Raw",
        "import TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "import TauTrack.PrimeLevel.SqrtWeightInstance",
        "import TauTrack.BSDLadder.ThetaParam",
        "",
        "/-!",
        f"# `X₀({N})` modular parametrisation and weight-{tot_wt} Weierstrass identity for `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries",
        "open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker",
        "open TauTrack.BSDLadder.Newform389 (rep)",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
        "open TauTrack.HeegnerDenom.WeightTwelve TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "open scoped MatrixGroups ModularForm",
        "",
        "local notation \"𝒟\" => Derivative.normalizedDerivOfComplex",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"private theorem fact_prime_x0_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_x0_{tag}",
        "",
        f"private abbrev Γ0N_{tag} : Subgroup (GL (Fin 2) ℝ) := (Gamma0 {N}).map (mapGL ℝ)",
        "",
    ]

    def _mon_map_simp_args(tg: Tuple, is_fd: bool = True) -> str:
        args = []
        if len(tg) > 1:
            if is_fd:
                args.extend(["FrickeDualMF.mul", "FrickeDualMF.mcast"])
            args.extend(["ModularForm.qExpansion_mcast", "qExpansion_mul'", "map_mul"])
        kinds = {g[0] for g in tg}
        if "th" in kinds:
            args.append("map_thetaZ")
        if "e4" in kinds:
            args.append(f"map_e4Z {N}")
        if "e4N" in kinds:
            args.append(f"map_e4NZ {N}")
        if "e6" in kinds:
            args.append(f"map_e6Z {N}")
        if "e6N" in kinds:
            args.append(f"map_e6NZ {N}")
        return ", ".join(args)

    # Basis monomials (Z + MF + FD + map + TCert)
    for mi, tg in enumerate(uniq_mons):
        xlines.append(f"def x0MonZ{tag}_{mi} : ℤ⟦X⟧ := {_mon_z(tg, N)}")
        xlines.append(f"def x0MonFD{tag}_{mi} : FrickeDualMF {N} {sum(2 if g[0]=='th' else (4 if g[0] in ('e4','e4N') else 6) for g in tg)} := {_mon_fd(tg, N)}")
        xlines.append(f"private theorem map_x0MonZ{tag}_{mi} : PowerSeries.map (Int.castRingHom ℂ) x0MonZ{tag}_{mi} = qExpansion 1 x0MonFD{tag}_{mi}.form := by")
        xlines.append(f"  simp only [x0MonZ{tag}_{mi}, x0MonFD{tag}_{mi}, {_mon_map_simp_args(tg, True)}]")
        if any(g[0] == "th" for g in tg) or any(g[0] in ("e4", "e4N", "e6", "e6N") for g in tg):
            xlines.append("  rfl")
        xlines.append(f"private theorem tcert_x0Mon{tag}_{mi} : TCert {M_x0} x0MonZ{tag}_{mi} x0Mon{tag}_{mi} :=")
        if len(tg) == 1:
            xlines.append(f"  {_gen_tcert_ref(tg[0], N, M_x0)}")
        else:
            xlines.append(f"  ({_mon_tcert(tg, N, M_x0)}).congr x0Mon{tag}_{mi}_ok")
        xlines.append("")

    xlines.extend([
        "private lemma map_C_rat (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C ((n : ℚ) : ℂ) := by",
        "  rw [PowerSeries.map_C]; simp",
        "private lemma map_C_int (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C (n : ℂ) := by",
        "  rw [PowerSeries.map_C]; simp",
        "",
    ])

    # Helper to build chunked Z, FD, and TCert for D and A
    def _emit_form_x0(name: str, wt_f: int, chunks_info: List[Tuple[str, List[Tuple[int, int]]]], tags_ref: Sequence[Tuple]):
        ch_z_names = []
        ch_fd_names = []
        for idx_ch, (cname, sub) in enumerate(chunks_info):
            zn = f"{name}Z_ch{idx_ch}"
            fn = f"{name}FD_ch{idx_ch}"
            ch_z_names.append(zn)
            ch_fd_names.append(fn)
            z_expr = "0"
            fd_parts = []
            tc_expr = f"TCert.zero {M_x0}"
            used_mis = []
            for c, bi in reversed(sub):
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                used_mis.append(mi)
                z_expr = f"C {_fmt_int_paren(c)} * x0MonZ{tag}_{mi} + ({z_expr})"
                tc_expr = f"TCert.addScale {_fmt_int_paren(c)} tcert_x0Mon{tag}_{mi} ({tc_expr})"
            for c, bi in sub:
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                fd_parts.append(f"FrickeDualMF.smul (({_fmt_int_paren(c)} : ℤ) : ℚ) x0MonFD{tag}_{mi}")
            fd_expr = _fold_tree(fd_parts, lambda a, b: f"({a}).add ({b})")
            xlines.append(f"private def {zn} : ℤ⟦X⟧ := {z_expr}")
            xlines.append(f"private def {fn} : FrickeDualMF {N} {wt_f} := {fd_expr}")
            xlines.append(f"private theorem map_{zn} : PowerSeries.map (Int.castRingHom ℂ) {zn} = qExpansion 1 {fn}.form := by")
            sargs = [zn, fn, "FrickeDualMF.smul", "map_mul", "map_C_rat", "qExpansion_smulN", "add_zero"]
            if len(sub) > 1:
                sargs = [zn, fn, "FrickeDualMF.add", "FrickeDualMF.smul", "map_add", "map_mul", "map_C_rat", "qExpansion_addN", "qExpansion_smulN", "add_zero"]
            sargs.extend(f"map_x0MonZ{tag}_{mi}" for mi in sorted(set(used_mis)))
            xlines.append("  simp only [" + ", ".join(sargs) + "]")
            if len(sub) > 1:
                xlines.append("  abel")
            xlines.append(f"private theorem tcert_{zn} : TCert {M_x0} {zn} {cname} := ({tc_expr}).congr {cname}_ok")
            xlines.append("")

        full_z = _fold_tree(ch_z_names, lambda a, b: f"({a}) + ({b})")
        full_fd = _fold_tree(ch_fd_names, lambda a, b: f"({a}).add ({b})")
        full_tc = _fold_tree([f"tcert_{zn}" for zn in ch_z_names], lambda a, b: f"({a}).add ({b})")
        xlines.append(f"def {name}Z : ℤ⟦X⟧ := {full_z}")
        xlines.append(f"def {name}_fd : FrickeDualMF {N} {wt_f} := {full_fd}")
        xlines.append(f"abbrev {name}MF : ModularForm Γ0N_{tag} {wt_f} := {name}_fd.form")
        xlines.append(f"theorem map_{name}Z : PowerSeries.map (Int.castRingHom ℂ) {name}Z = qExpansion 1 {name}MF := by")
        xlines.append(f"  simp only [{name}Z, {name}MF, {name}_fd, FrickeDualMF.add, map_add, qExpansion_addN,")
        xlines.append("    " + ", ".join(f"map_{zn}" for zn in ch_z_names) + "]")
        xlines.append(f"theorem tcert_{name}Z : TCert {M_x0} {name}Z {name}_tab := ({full_tc}).congr {name}_tab_ok")
        xlines.append("")

    _emit_form_x0(f"D{tag}", kD, D_chunks, D_tags)
    _emit_form_x0(f"A{tag}", kA, A_chunks, A_tags)

    # Emit `D{tag}_dualZ` matching `qExpansion 1 D{tag}_fd.dual` (used by both Fricke Bezout and `FrickeDualMF.heckeProdPrime`!)
    if True:
        full_dual_idx = level_data["full_dual_idx"]

        def _gen_dual_z(g: Tuple) -> str:
            if g[0] == "th":
                return f"(C (-({N} : ℤ)) * thetaZ g{N}_{full_dual_idx[g[1]]})"
            if g[0] == "e4":
                return f"(C (({N} : ℤ) ^ 4) * e4NZ {N})"
            if g[0] == "e4N":
                return "e4Z"
            if g[0] == "e6":
                return f"(C (({N} : ℤ) ^ 6) * e6NZ {N})"
            if g[0] == "e6N":
                return "e6Z"
            raise ValueError(g)

        def _mon_dual_z(tg: Tuple) -> str:
            tup = _norm_tag(tg)
            acc = _gen_dual_z(tup[0])
            for g in tup[1:]:
                acc = f"({acc}) * {_gen_dual_z(g)}"
            return acc

        d_used_mis = sorted({mon_idx[_norm_tag(D_tags[bi])] for _, sub in D_chunks for _, bi in sub})
        d_all_kinds = {g[0] for mi in d_used_mis for g in uniq_mons[mi]}
        if "th" in d_all_kinds:
            xlines.append(f"private lemma map_C_negN_{tag} : PowerSeries.map (Int.castRingHom ℂ) (C (-({N} : ℤ))) = C (((-({N} : ℚ) : ℚ) : ℂ)) := by rw [PowerSeries.map_C]; simp")
        if "e4" in d_all_kinds:
            xlines.append(f"private lemma map_C_N4_{tag} : PowerSeries.map (Int.castRingHom ℂ) (C (({N} : ℤ) ^ 4)) = C (((({N} : ℚ) ^ 4 : ℚ) : ℂ)) := by rw [PowerSeries.map_C]; exact congrArg C (by norm_num)")
        if "e6" in d_all_kinds:
            xlines.append(f"private lemma map_C_N6_{tag} : PowerSeries.map (Int.castRingHom ℂ) (C (({N} : ℤ) ^ 6)) = C (((({N} : ℚ) ^ 6 : ℚ) : ℂ)) := by rw [PowerSeries.map_C]; exact congrArg C (by norm_num)")
        for mi in d_used_mis:
            tg = uniq_mons[mi]
            kinds = {g[0] for g in tg}
            dargs = [f"x0MonDualZ{tag}_{mi}", f"x0MonFD{tag}_{mi}"]
            if len(tg) > 1:
                dargs.extend(["FrickeDualMF.mul", "FrickeDualMF.mcast", "ModularForm.qExpansion_mcast", "qExpansion_mul'", "map_mul"])
            if "th" in kinds:
                for g in tg:
                    if g[0] == "th":
                        dargs.append(f"thFD_{N}_{g[1]}")
                dargs.extend(["FrickeDualMF.ofThetaIsom", "FrickeDualMF.ofIntQExp", "map_mul", f"map_C_negN_{tag}", "qExpansion_smulN", "map_thetaZ"])
            if "e4" in kinds:
                dargs.extend(["FrickeDualMF.E4", "map_mul", f"map_C_N4_{tag}", "qExpansion_smulN", f"map_e4NZ {N}"])
            if "e4N" in kinds:
                dargs.extend(["FrickeDualMF.E4N", f"map_e4Z {N}"])
            if "e6" in kinds:
                dargs.extend(["FrickeDualMF.E6", "map_mul", f"map_C_N6_{tag}", "qExpansion_smulN", f"map_e6NZ {N}"])
            if "e6N" in kinds:
                dargs.extend(["FrickeDualMF.E6N", f"map_e6Z {N}"])
            dargs_u = list(dict.fromkeys(dargs))
            xlines.append(f"private def x0MonDualZ{tag}_{mi} : ℤ⟦X⟧ := {_mon_dual_z(tg)}")
            xlines.append(f"private theorem map_x0MonDualZ{tag}_{mi} : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ{tag}_{mi} = qExpansion 1 x0MonFD{tag}_{mi}.dual := by")
            xlines.append(f"  simp only [{', '.join(dargs_u)}]")
            if len(tg) > 1 or "th" in kinds or "e4" in kinds or "e6" in kinds:
                xlines.append("  rfl")
        xlines.append("")

        d_ch_dual_names = []
        for idx_ch, (_, sub) in enumerate(D_chunks):
            dzn = f"D{tag}_dualZ_ch{idx_ch}"
            d_ch_dual_names.append(dzn)
            dz_expr = "0"
            sub_mis = []
            for c, bi in reversed(sub):
                mi = mon_idx[_norm_tag(D_tags[bi])]
                sub_mis.append(mi)
                dz_expr = f"C {_fmt_int_paren(c)} * x0MonDualZ{tag}_{mi} + ({dz_expr})"
            xlines.append(f"private def {dzn} : ℤ⟦X⟧ := {dz_expr}")
            xlines.append(f"private theorem map_{dzn} : PowerSeries.map (Int.castRingHom ℂ) {dzn} = qExpansion 1 D{tag}FD_ch{idx_ch}.dual := by")
            sargs = [dzn, f"D{tag}FD_ch{idx_ch}", "FrickeDualMF.smul", "map_mul", "map_C_rat", "qExpansion_smulN", "add_zero"]
            if len(sub) > 1:
                sargs = [dzn, f"D{tag}FD_ch{idx_ch}", "FrickeDualMF.add", "FrickeDualMF.smul", "map_add", "map_mul", "map_C_rat", "qExpansion_addN", "qExpansion_smulN", "add_zero"]
            sargs.extend(f"map_x0MonDualZ{tag}_{mi}" for mi in sorted(set(sub_mis)))
            xlines.append("  simp only [" + ", ".join(sargs) + "]")
            if len(sub) > 1:
                xlines.append("  abel")
            xlines.append("")
        full_dz = _fold_tree(d_ch_dual_names, lambda a, b: f"({a}) + ({b})")
        xlines.append(f"def D{tag}_dualZ : ℤ⟦X⟧ := {full_dz}")
        xlines.append(f"theorem map_D{tag}_dualZ : PowerSeries.map (Int.castRingHom ℂ) D{tag}_dualZ = qExpansion 1 D{tag}_fd.dual := by")
        xlines.append(f"  simp only [D{tag}_dualZ, D{tag}_fd, FrickeDualMF.add, map_add, qExpansion_addN,")
        xlines.append("    " + ", ".join(f"map_{dzn}" for dzn in d_ch_dual_names) + "]")
        xlines.append("")

    # phiScaledZ = PowerSeries.mk brandt.R, phiScaledMF = 2 * d * cusp
    phi_z_expr = "0"
    phi_tc_expr = f"TCert.zero {M_x0}"
    for k in reversed(supp):
        phi_z_expr = f"C {_fmt_int_paren(v[k])} * thetaZ g{N}_{gmap[k]} + ({phi_z_expr})"
        phi_tc_expr = f"TCert.addScale {_fmt_int_paren(v[k])} (tcert_mono tcert_th{N}_{gmap[k]} (by omega)) ({phi_tc_expr})"

    supp_set_str = "{" + ", ".join(str(k) for k in supp) + "}"
    xlines.extend([
        f"def phiS{tag}Z : ℤ⟦X⟧ := {phi_z_expr}",
        f"theorem tcert_phiS{tag}Z : TCert {M_x0} phiS{tag}Z phiS{tag}_tab := ({phi_tc_expr}).congr phiS{tag}_tab_ok",
        "",
        f"theorem phiS{tag}Z_eq_mk_R : phiS{tag}Z = PowerSeries.mk brandt{tag}.R := by",
        "  ext m",
        f"  rw [PowerSeries.coeff_mk, BrandtPlaneEigen.R]",
        f"  have hr_eq : brandt{tag}.r = {r_use} := rfl",
        "  rw [hr_eq]",
    ])
    if len(supp) == r_use:
        xlines.extend([
            f"  have hrange : Finset.range {r_use} = ({supp_set_str} : Finset ℕ) := by decide",
            "  rw [hrange]",
        ])
    else:
        xlines.extend([
            f"  have hterm : ∀ k ∈ Finset.range {r_use}, brandt{tag}.vv k * (rep (brandt{tag}.Gs k) (2 * m) : ℤ) =",
            f"      if k ∈ ({supp_set_str} : Finset ℕ) then",
            f"        brandt{tag}.vv k * (rep (brandt{tag}.Gs k) (2 * m) : ℤ) else 0 := by",
            "    intro k hk; split_ifs with hmem",
            "    · rfl",
            f"    · have hlt : k < {r_use} := Finset.mem_range.mp hk",
            f"      have hv0 : brandt{tag}.vv k = 0 := by",
            f"        simp only [BrandtPlaneEigen.vv, hlt, ↓reduceDIte, brandt{tag}, vFn{tag}]",
            "        interval_cases k <;> first | (simp at hmem) | decide",
            "      rw [hv0, zero_mul]",
            "  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]",
            f"  have hfilt : (Finset.range {r_use}).filter (fun k ↦ k ∈ ({supp_set_str} : Finset ℕ)) = {supp_set_str} := by decide",
            "  rw [hfilt]",
        ])
    xlines.extend([
        "  repeat rw [Finset.sum_insert (by decide)]",
        "  rw [Finset.sum_singleton]",
        "  simp only [phiS" + tag + "Z, map_add, map_zero, coeff_C_mul, coeff_thetaZ]",
    ])
    for k in supp:
        gi = gmap[k]
        xlines.append(
            f"  have hv{k} : brandt{tag}.vv {k} = {_fmt_int_paren(v[k])} := by simp [BrandtPlaneEigen.vv, brandt{tag}, vFn{tag}, vList{tag}]"
        )
        xlines.append(
            f"  have hr{k} : rep (brandt{tag}.Gs {k}) (2 * m) = g{N}_{gi}.lattice.representationNumber (2 * m) := by"
        )
        xlines.append(
            f"    have hG : brandt{tag}.Gs {k} = g{N}_{gi}.G := by simp [BrandtPlaneEigen.Gs, brandt{tag}, {genusLat_nm}]"
        )
        xlines.append(
            f"    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g{N}_{gi} (2 * m)]; push_cast; rfl"
        )
    xlines.extend([
        f"  rw [{', '.join(f'hv{k}, hr{k}' for k in supp)}]",
        "  ring",
        "",
        f"def phi{tag}MF : ModularForm Γ0N_{tag} 2 := (2 : ℂ) • CuspForm.toModularFormₗ cusp{tag}",
        "",
        f"theorem coe_phi{tag}MF (τ : ℍ) : phi{tag}MF τ = 2 * cusp{tag} τ := rfl",
        "",
        f"theorem map_phiInt{tag} : PowerSeries.map (Int.castRingHom ℂ) phiInt{tag} = qExpansion 1 phi{tag}MF := by",
        "  ext m",
        f"  rw [PowerSeries.coeff_map, eq_intCast, coeff_phiInt{tag}_eq m, phi{tag}MF, qExpansion_smulN,",
        "    PowerSeries.coeff_C_mul]",
        "  rfl",
        "",
        f"theorem map_phiS{tag}Z : PowerSeries.map (Int.castRingHom ℂ) phiS{tag}Z = qExpansion 1 ⇑(({d_scale} : ℂ) • phi{tag}MF) := by",
        f"  have h1 : PowerSeries.map (Int.castRingHom ℂ) (C brandt{tag}.d * brandt{tag}.phiInt) =",
        f"      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk brandt{tag}.R) := by",
        f"    rw [brandt{tag}.C_d_mul_phiInt two_mul_d_dvd_R{tag}]",
        f"  rw [phiS{tag}Z_eq_mk_R, ← h1, map_mul, PowerSeries.map_C, show brandt{tag}.phiInt = phiInt{tag} from rfl,",
        f"    map_phiInt{tag}, qExpansion_smulN]",
        f"  simp [brandt{tag}]",
        "",
    ])

    # hD (or h for non-sqrt) as an exact ModularForm via Serre derivatives (ZERO Sturm check!)
    khD = (3 * kD + 2) if is_sqrt else (2 * kD + 2)
    xlines.extend([
        "open TauTrack.BSDLadder.X0ThirtySeven (cartier_theta_eq)",
        "",
    ])
    if is_sqrt:
        xlines.extend([
            f"def hD{tag}Z : ℤ⟦X⟧ := D{tag}Z * Szpiro.Cartier.theta A{tag}Z - C 2 * (A{tag}Z * Szpiro.Cartier.theta D{tag}Z)",
            f"def hD{tag}MF : ModularForm (Γ {N}) {khD} :=",
            f"  ModularForm.mcast (by norm_num) (D{tag}MF.mul (Derivative.serreDerivativeMF {kA} A{tag}MF Γ_le)) -",
            f"    (2 : ℂ) • ModularForm.mcast (by norm_num) (A{tag}MF.mul (Derivative.serreDerivativeMF {kD} D{tag}MF Γ_le))",
            "",
            "open Derivative in",
            f"theorem coe_hD{tag}MF_fn : ⇑hD{tag}MF = ⇑D{tag}MF * D ⇑A{tag}MF - (2 : ℂ) • (⇑A{tag}MF * D ⇑D{tag}MF) := by",
            "  funext τ",
            f"  simp only [hD{tag}MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]",
            f"  change D{tag}MF τ * serreDerivative {kA} A{tag}MF τ - 2 * (A{tag}MF τ * serreDerivative {kD} D{tag}MF τ) = _",
            "  simp only [serreDerivative_apply]",
            "  ring",
            "",
            f"theorem coe_hD{tag}MF (τ : ℍ) : hD{tag}MF τ = D{tag}MF τ * 𝒟 (⇑A{tag}MF) τ - 2 * A{tag}MF τ * 𝒟 (⇑D{tag}MF) τ := by",
            f"  have h := congrFun coe_hD{tag}MF_fn τ",
            "  simpa only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using h",
            "",
            f"theorem qExpansion_hD{tag}MF : qExpansion 1 hD{tag}MF =",
            f"    qExpansion 1 D{tag}MF * TauTrack.theta (qExpansion 1 A{tag}MF) -",
            f"      (2 : ℂ) • (qExpansion 1 A{tag}MF * TauTrack.theta (qExpansion 1 D{tag}MF)) := by",
            f"  have hf := isQNice D{tag}MF",
            f"  have hg := isQNice A{tag}MF",
            f"  rw [coe_hD{tag}MF_fn, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt",
            "    ((hg.mul hf.deriv).analyticAt.const_smul 2), UpperHalfPlane.qExpansion_smul",
            "    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt hg.deriv.analyticAt,",
            "    UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt, qExpansion_D hg, qExpansion_D hf]",
            "",
            f"theorem map_hD{tag}Z : PowerSeries.map (Int.castRingHom ℂ) hD{tag}Z = qExpansion 1 hD{tag}MF := by",
            f"  rw [hD{tag}Z, map_sub, map_mul, map_mul, map_mul, map_C, Szpiro.Cartier.map_theta,",
            f"    Szpiro.Cartier.map_theta, map_D{tag}Z, map_A{tag}Z, qExpansion_hD{tag}MF,",
            "    cartier_theta_eq, cartier_theta_eq, smul_eq_C_mul]",
            "  simp",
            "",
            f"theorem tcert_hD{tag}Z : TCert {M_x0} hD{tag}Z hD{tag}_tab :=",
            f"  ((tcert_D{tag}Z.mul tcert_A{tag}Z.theta).sub ((tcert_A{tag}Z.mul tcert_D{tag}Z.theta).C_mul 2)).congr hD{tag}_tab_ok",
            "",
            f"def inner{tag}Z : ℤ⟦X⟧ :=",
            f"  4 * A{tag}Z ^ 3 + C {_fmt_int_paren(b2)} * A{tag}Z ^ 2 * D{tag}Z ^ 2 +",
            f"    C {_fmt_int_paren(b4_2)} * A{tag}Z * D{tag}Z ^ 4 + C {_fmt_int_paren(b6)} * D{tag}Z ^ 6",
            "",
            f"private theorem tcert_inner{tag}Z : TCert {M_x0} inner{tag}Z inner{tag}_tab := by",
            f"  have hD2 : TCert {M_x0} (D{tag}Z * D{tag}Z) D2_{tag}_tab := (tcert_D{tag}Z.mul tcert_D{tag}Z).congr D2_{tag}_ok",
            f"  have hA2 : TCert {M_x0} (A{tag}Z * A{tag}Z) A2_{tag}_tab := (tcert_A{tag}Z.mul tcert_A{tag}Z).congr A2_{tag}_ok",
            f"  have hD4 : TCert {M_x0} ((D{tag}Z * D{tag}Z) * (D{tag}Z * D{tag}Z)) D4_{tag}_tab := (hD2.mul hD2).congr D4_{tag}_ok",
            f"  have hsum := (((((hA2.mul tcert_A{tag}Z).C_mul 4).add ((hA2.mul hD2).C_mul {_fmt_int_paren(b2)})).add",
            f"    ((tcert_A{tag}Z.mul hD4).C_mul {_fmt_int_paren(b4_2)})).add ((hD4.mul hD2).C_mul {_fmt_int_paren(b6)})).congr inner{tag}_ok",
            "  have heq : C 4 * (A" + tag + "Z * A" + tag + "Z * A" + tag + "Z) + C " + _fmt_int_paren(b2) + " * (A" + tag + "Z * A" + tag + "Z * (D" + tag + "Z * D" + tag + "Z)) +",
            "      C " + _fmt_int_paren(b4_2) + " * (A" + tag + "Z * ((D" + tag + "Z * D" + tag + "Z) * (D" + tag + "Z * D" + tag + "Z))) +",
            "      C " + _fmt_int_paren(b6) + " * (((D" + tag + "Z * D" + tag + "Z) * (D" + tag + "Z * D" + tag + "Z)) * (D" + tag + "Z * D" + tag + "Z)) = inner" + tag + "Z := by",
            f"    rw [inner{tag}Z]; simp only [map_ofNat]; ring",
            "  rwa [heq] at hsum",
            "",
            f"private theorem coeffs{tag} : ∀ n ≤ {M_x0},",
            f"    coeff n (C {4 * d_scale * d_scale} * hD{tag}Z ^ 2) = coeff n (phiS{tag}Z ^ 2 * inner{tag}Z) := by",
            "  intro n hn",
            f"  have hP2 : TCert {M_x0} (phiS{tag}Z * phiS{tag}Z) phi2_{tag}_tab := (tcert_phiS{tag}Z.mul tcert_phiS{tag}Z).congr phi2_{tag}_ok",
            f"  have hS := (((tcert_hD{tag}Z.mul tcert_hD{tag}Z).C_mul {4 * d_scale * d_scale}).sub (hP2.mul tcert_inner{tag}Z)).coeff_eq_zero x0_zero_{tag} n hn",
            "  have h1 : C " + str(4 * d_scale * d_scale) + " * (hD" + tag + "Z * hD" + tag + "Z) - phiS" + tag + "Z * phiS" + tag + "Z * inner" + tag + "Z =",
            f"      C {4 * d_scale * d_scale} * hD{tag}Z ^ 2 - phiS{tag}Z ^ 2 * inner{tag}Z := by ring",
            "  rw [h1, map_sub, sub_eq_zero] at hS",
            "  exact hS",
            "",
            f"def F{tag}MF : ModularForm (Γ {N}) {2 * kD} := ModularForm.mcast (by norm_num) (D{tag}MF.mul D{tag}MF)",
            f"def h{tag}MF : ModularForm (Γ {N}) {2 * (2 * kD) + 2} := ModularForm.mcast (by norm_num) (D{tag}MF.mul hD{tag}MF)",
            f"def F{tag}Z : ℤ⟦X⟧ := D{tag}Z ^ 2",
            f"def h{tag}Z : ℤ⟦X⟧ := D{tag}Z * hD{tag}Z",
            "",
            f"theorem coe_F{tag}MF (τ : ℍ) : F{tag}MF τ = D{tag}MF τ ^ 2 := by change D{tag}MF τ * D{tag}MF τ = _; ring",
            f"theorem coe_h{tag}MF_mul (τ : ℍ) : h{tag}MF τ = D{tag}MF τ * hD{tag}MF τ := rfl",
            f"theorem coe_h{tag}MF : (⇑h{tag}MF : ℍ → ℂ) = fun τ ↦ F{tag}MF τ * 𝒟 (⇑A{tag}MF) τ - A{tag}MF τ * 𝒟 (⇑F{tag}MF) τ := by",
            "  funext τ",
            f"  rw [coe_h{tag}MF_mul, coe_hD{tag}MF, coe_F{tag}MF]",
            f"  have hsq : 𝒟 (⇑F{tag}MF) τ = 2 * D{tag}MF τ * 𝒟 (⇑D{tag}MF) τ :=",
            f"    normalizedDerivOfComplex_sq D{tag}MF τ",
            "  rw [hsq]; ring",
            "",
            f"theorem map_F{tag}Z : PowerSeries.map (Int.castRingHom ℂ) F{tag}Z = qExpansion 1 F{tag}MF := by",
            f"  rw [F{tag}Z, F{tag}MF, ModularForm.qExpansion_mcast, qExpansion_mul', ← map_D{tag}Z, sq, map_mul]",
            "",
            f"theorem map_h{tag}Z : PowerSeries.map (Int.castRingHom ℂ) h{tag}Z = qExpansion 1 h{tag}MF := by",
            f"  rw [h{tag}Z, h{tag}MF, ModularForm.qExpansion_mcast, qExpansion_mul', ← map_D{tag}Z, ← map_hD{tag}Z, map_mul]",
            "",
            f"def i{tag}MF : ModularForm (Γ {N}) {6 * kD} :=",
            f"  (4 : ℂ) • ModularForm.mcast (by norm_num) (A{tag}MF.mul (A{tag}MF.mul A{tag}MF)) +",
            f"    (({_fmt_int_paren(b2)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) ((A{tag}MF.mul A{tag}MF).mul F{tag}MF) +",
            f"    (({_fmt_int_paren(b4_2)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (A{tag}MF.mul (F{tag}MF.mul F{tag}MF)) +",
            f"    (({_fmt_int_paren(b6)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (F{tag}MF.mul (F{tag}MF.mul F{tag}MF))",
            "",
            f"def lhs{tot_wt}_{tag} : ModularForm (Γ {N}) {tot_wt} :=",
            f"  ({4 * d_scale * d_scale} : ℂ) • ModularForm.mcast (by norm_num) (hD{tag}MF.mul hD{tag}MF)",
            "",
            f"def rhs{tot_wt}_{tag} : ModularForm (Γ {N}) {tot_wt} :=",
            f"  ModularForm.mcast (by norm_num) (((({d_scale} : ℂ) • phi{tag}MF).mul (({d_scale} : ℂ) • phi{tag}MF)).mul i{tag}MF)",
            "",
            f"private theorem qExpansion_lhs_{tag} : qExpansion 1 lhs{tot_wt}_{tag} = PowerSeries.map (Int.castRingHom ℂ) (C {4 * d_scale * d_scale} * hD{tag}Z ^ 2) := by",
            f"  rw [qExpansion_eq_qExpansionAt, lhs{tot_wt}_{tag}, map_smul, ← qExpansion_eq_qExpansionAt,",
            f"    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_C, map_hD{tag}Z, smul_eq_C_mul]",
            "  simp only [eq_intCast, Int.cast_ofNat]; ring",
            "",
            f"private theorem qExpansion_i_{tag} : qExpansion 1 i{tag}MF = PowerSeries.map (Int.castRingHom ℂ) inner{tag}Z := by",
            f"  rw [qExpansion_eq_qExpansionAt, i{tag}MF]",
            "  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, ModularForm.qExpansion_mcast,",
            f"    qExpansion_mul', smul_eq_C_mul, ← map_A{tag}Z, ← map_F{tag}Z, F{tag}Z]",
            "  have h4 : PowerSeries.map (Int.castRingHom ℂ) (4 : ℤ⟦X⟧) = C (4 : ℂ) := by rw [map_ofNat]; exact (map_ofNat C 4).symm",
            f"  simp only [inner{tag}Z, map_add, map_mul, map_pow, map_C_int, h4]",
            "  ring",
            "",
            f"private theorem qExpansion_rhs_{tag} : qExpansion 1 rhs{tot_wt}_{tag} = PowerSeries.map (Int.castRingHom ℂ) (phiS{tag}Z ^ 2 * inner{tag}Z) := by",
            f"  rw [rhs{tot_wt}_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',",
            f"    qExpansion_i_{tag}, ← map_phiS{tag}Z, map_mul, map_pow]",
            "  ring",
            "",
            f"/-- **Weight-{tot_wt} reduced Weierstrass identity in `M_{tot_wt}(Γ₀({N}))`**. -/",
            f"theorem sturm{tot_wt}_{tag} : lhs{tot_wt}_{tag} = rhs{tot_wt}_{tag} := by",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_x0} := le_trans (by simpa using hi) (by norm_num)",
            f"  rw [hw, qExpansion_lhs_{tag}, qExpansion_rhs_{tag}, coeff_map, coeff_map, coeffs{tag} i hiM]",
            "",
            f"theorem rel_scaled_{tag} :",
            f"    4 * (C brandt{tag}.d) ^ 2 * (F{tag}Z * Szpiro.Cartier.theta A{tag}Z - A{tag}Z * Szpiro.Cartier.theta F{tag}Z) ^ 2 =",
            f"      phiS{tag}Z ^ 2 * (F{tag}Z * (4 * A{tag}Z ^ 3 + C {_fmt_int_paren(b2)} * A{tag}Z ^ 2 * F{tag}Z +",
            f"        C {_fmt_int_paren(b4_2)} * A{tag}Z * F{tag}Z ^ 2 + C {_fmt_int_paren(b6)} * F{tag}Z ^ 3)) := by",
            f"  have hred : C {4 * d_scale * d_scale} * hD{tag}Z ^ 2 = phiS{tag}Z ^ 2 * inner{tag}Z := by",
            "    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective",
            f"    rw [← qExpansion_lhs_{tag}, ← qExpansion_rhs_{tag}, sturm{tot_wt}_{tag}]",
            f"  have hthF : Szpiro.Cartier.theta F{tag}Z = C 2 * D{tag}Z * Szpiro.Cartier.theta D{tag}Z := by",
            f"    rw [F{tag}Z, sq, Szpiro.Cartier.theta_mul]; simp only [map_ofNat]; ring",
            f"  have hh : F{tag}Z * Szpiro.Cartier.theta A{tag}Z - A{tag}Z * Szpiro.Cartier.theta F{tag}Z = D{tag}Z * hD{tag}Z := by",
            f"    rw [hthF, F{tag}Z, hD{tag}Z]; ring",
            f"  have hd : brandt{tag}.d = {d_scale} := rfl",
            f"  rw [hh, hd, F{tag}Z]",
            f"  have hc : (4 : ℤ⟦X⟧) * (C ({d_scale} : ℤ)) ^ 2 = C ({4 * d_scale * d_scale} : ℤ) := by",
            "    rw [← map_pow, show (4 : ℤ⟦X⟧) = C 4 from rfl, ← map_mul]; norm_num",
            f"  have hi : inner{tag}Z = 4 * A{tag}Z ^ 3 + C {_fmt_int_paren(b2)} * A{tag}Z ^ 2 * D{tag}Z ^ 2 +",
            f"      C {_fmt_int_paren(b4_2)} * A{tag}Z * (D{tag}Z ^ 2) ^ 2 + C {_fmt_int_paren(b6)} * (D{tag}Z ^ 2) ^ 3 := by",
            f"    rw [inner{tag}Z]; ring",
            "  linear_combination D" + tag + "Z ^ 2 * hred + (D" + tag + "Z ^ 2 * hD" + tag + "Z ^ 2) * hc - (phiS" + tag + "Z ^ 2 * D" + tag + "Z ^ 2) * hi",
            "",
        ])
    else:
        xlines.extend([
            f"def hD{tag}Z : ℤ⟦X⟧ := D{tag}Z * Szpiro.Cartier.theta A{tag}Z - A{tag}Z * Szpiro.Cartier.theta D{tag}Z",
            f"abbrev F{tag}Z : ℤ⟦X⟧ := D{tag}Z",
            f"abbrev h{tag}Z : ℤ⟦X⟧ := hD{tag}Z",
            f"abbrev F{tag}MF : ModularForm (Γ {N}) {kD} := D{tag}MF",
            f"def hD{tag}MF : ModularForm (Γ {N}) {khD} :=",
            f"  ModularForm.mcast (by norm_num) (D{tag}MF.mul (Derivative.serreDerivativeMF {kD} A{tag}MF Γ_le)) -",
            f"    ModularForm.mcast (by norm_num) (A{tag}MF.mul (Derivative.serreDerivativeMF {kD} D{tag}MF Γ_le))",
            f"abbrev h{tag}MF : ModularForm (Γ {N}) {khD} := hD{tag}MF",
            "",
            "open Derivative in",
            f"theorem coe_h{tag}MF : ⇑h{tag}MF = ⇑D{tag}MF * D ⇑A{tag}MF - ⇑A{tag}MF * D ⇑D{tag}MF := by",
            "  funext τ",
            f"  simp only [h{tag}MF, hD{tag}MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]",
            f"  change D{tag}MF τ * serreDerivative {kD} A{tag}MF τ - A{tag}MF τ * serreDerivative {kD} D{tag}MF τ = _",
            "  simp only [serreDerivative_apply]; ring",
            "",
            f"theorem qExpansion_h{tag}MF : qExpansion 1 h{tag}MF =",
            f"    qExpansion 1 D{tag}MF * TauTrack.theta (qExpansion 1 A{tag}MF) -",
            f"      qExpansion 1 A{tag}MF * TauTrack.theta (qExpansion 1 D{tag}MF) := by",
            f"  have hf := isQNice D{tag}MF",
            f"  have hg := isQNice A{tag}MF",
            f"  rw [coe_h{tag}MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt",
            "    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt hg.deriv.analyticAt,",
            "    UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt, qExpansion_D hg, qExpansion_D hf]",
            "",
            f"theorem map_h{tag}Z : PowerSeries.map (Int.castRingHom ℂ) h{tag}Z = qExpansion 1 h{tag}MF := by",
            f"  rw [h{tag}Z, hD{tag}Z, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,",
            f"    map_D{tag}Z, map_A{tag}Z, qExpansion_h{tag}MF, cartier_theta_eq, cartier_theta_eq]",
            "",
            f"theorem tcert_hD{tag}Z : TCert {M_x0} hD{tag}Z hD{tag}_tab :=",
            f"  ((tcert_D{tag}Z.mul tcert_A{tag}Z.theta).sub (tcert_A{tag}Z.mul tcert_D{tag}Z.theta)).congr hD{tag}_tab_ok",
            "",
            f"def inner{tag}Z : ℤ⟦X⟧ :=",
            f"  4 * A{tag}Z ^ 3 + C {_fmt_int_paren(b2)} * A{tag}Z ^ 2 * D{tag}Z +",
            f"    C {_fmt_int_paren(b4_2)} * A{tag}Z * D{tag}Z ^ 2 + C {_fmt_int_paren(b6)} * D{tag}Z ^ 3",
            "",
            f"private theorem tcert_inner{tag}Z : TCert {M_x0} inner{tag}Z inner{tag}_tab := by",
            f"  have hD2 : TCert {M_x0} (D{tag}Z * D{tag}Z) D2_{tag}_tab := (tcert_D{tag}Z.mul tcert_D{tag}Z).congr D2_{tag}_ok",
            f"  have hA2 : TCert {M_x0} (A{tag}Z * A{tag}Z) A2_{tag}_tab := (tcert_A{tag}Z.mul tcert_A{tag}Z).congr A2_{tag}_ok",
            f"  have hsum := (((((hA2.mul tcert_A{tag}Z).C_mul 4).add ((hA2.mul tcert_D{tag}Z).C_mul {_fmt_int_paren(b2)})).add",
            f"    ((tcert_A{tag}Z.mul hD2).C_mul {_fmt_int_paren(b4_2)})).add ((hD2.mul tcert_D{tag}Z).C_mul {_fmt_int_paren(b6)})).congr inner{tag}_ok",
            "  have heq : C 4 * (A" + tag + "Z * A" + tag + "Z * A" + tag + "Z) + C " + _fmt_int_paren(b2) + " * (A" + tag + "Z * A" + tag + "Z * D" + tag + "Z) +",
            "      C " + _fmt_int_paren(b4_2) + " * (A" + tag + "Z * (D" + tag + "Z * D" + tag + "Z)) +",
            "      C " + _fmt_int_paren(b6) + " * (D" + tag + "Z * D" + tag + "Z * D" + tag + "Z) = inner" + tag + "Z := by",
            f"    rw [inner{tag}Z]; simp only [map_ofNat]; ring",
            "  rwa [heq] at hsum",
            "",
            f"private theorem coeffs{tag} : ∀ n ≤ {M_x0},",
            f"    coeff n (C {4 * d_scale * d_scale} * h{tag}Z ^ 2) = coeff n (phiS{tag}Z ^ 2 * (D{tag}Z * inner{tag}Z)) := by",
            "  intro n hn",
            f"  have hP2 : TCert {M_x0} (phiS{tag}Z * phiS{tag}Z) phi2_{tag}_tab := (tcert_phiS{tag}Z.mul tcert_phiS{tag}Z).congr phi2_{tag}_ok",
            f"  have hS := (((tcert_hD{tag}Z.mul tcert_hD{tag}Z).C_mul {4 * d_scale * d_scale}).sub (hP2.mul (tcert_D{tag}Z.mul tcert_inner{tag}Z))).coeff_eq_zero x0_zero_{tag} n hn",
            "  have h1 : C " + str(4 * d_scale * d_scale) + " * (hD" + tag + "Z * hD" + tag + "Z) - phiS" + tag + "Z * phiS" + tag + "Z * (D" + tag + "Z * inner" + tag + "Z) =",
            f"      C {4 * d_scale * d_scale} * h{tag}Z ^ 2 - phiS{tag}Z ^ 2 * (D{tag}Z * inner{tag}Z) := by ring",
            "  rw [h1, map_sub, sub_eq_zero] at hS",
            "  exact hS",
            "",
            f"def i{tag}MF : ModularForm (Γ {N}) {3 * kD} :=",
            f"  (4 : ℂ) • ModularForm.mcast (by norm_num) (A{tag}MF.mul (A{tag}MF.mul A{tag}MF)) +",
            f"    (({_fmt_int_paren(b2)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) ((A{tag}MF.mul A{tag}MF).mul D{tag}MF) +",
            f"    (({_fmt_int_paren(b4_2)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (A{tag}MF.mul (D{tag}MF.mul D{tag}MF)) +",
            f"    (({_fmt_int_paren(b6)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (D{tag}MF.mul (D{tag}MF.mul D{tag}MF))",
            "",
            f"def lhs{tot_wt}_{tag} : ModularForm (Γ {N}) {tot_wt} :=",
            f"  ({4 * d_scale * d_scale} : ℂ) • ModularForm.mcast (by norm_num) (h{tag}MF.mul h{tag}MF)",
            "",
            f"def rhs{tot_wt}_{tag} : ModularForm (Γ {N}) {tot_wt} :=",
            f"  ModularForm.mcast (by norm_num) (((({d_scale} : ℂ) • phi{tag}MF).mul (({d_scale} : ℂ) • phi{tag}MF)).mul (D{tag}MF.mul i{tag}MF))",
            "",
            f"private theorem qExpansion_lhs_{tag} : qExpansion 1 lhs{tot_wt}_{tag} = PowerSeries.map (Int.castRingHom ℂ) (C {4 * d_scale * d_scale} * h{tag}Z ^ 2) := by",
            f"  rw [qExpansion_eq_qExpansionAt, lhs{tot_wt}_{tag}, map_smul, ← qExpansion_eq_qExpansionAt,",
            f"    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_C, map_h{tag}Z, smul_eq_C_mul]",
            "  simp only [eq_intCast, Int.cast_ofNat]; ring",
            "",
            f"private theorem qExpansion_i_{tag} : qExpansion 1 i{tag}MF = PowerSeries.map (Int.castRingHom ℂ) inner{tag}Z := by",
            f"  rw [qExpansion_eq_qExpansionAt, i{tag}MF]",
            "  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, ModularForm.qExpansion_mcast,",
            f"    qExpansion_mul', smul_eq_C_mul, ← map_A{tag}Z, ← map_D{tag}Z]",
            "  have h4 : PowerSeries.map (Int.castRingHom ℂ) (4 : ℤ⟦X⟧) = C (4 : ℂ) := by rw [map_ofNat]; exact (map_ofNat C 4).symm",
            f"  simp only [inner{tag}Z, map_add, map_mul, map_pow, map_C_int, h4]",
            "  ring",
            "",
            f"private theorem qExpansion_rhs_{tag} : qExpansion 1 rhs{tot_wt}_{tag} = PowerSeries.map (Int.castRingHom ℂ) (phiS{tag}Z ^ 2 * (D{tag}Z * inner{tag}Z)) := by",
            f"  rw [rhs{tot_wt}_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul', qExpansion_mul',",
            f"    qExpansion_i_{tag}, ← map_phiS{tag}Z, ← map_D{tag}Z, map_mul, map_mul, map_pow]",
            "  ring",
            "",
            f"/-- **Weight-{tot_wt} Weierstrass identity in `M_{tot_wt}(Γ₀({N}))`**. -/",
            f"theorem sturm{tot_wt}_{tag} : lhs{tot_wt}_{tag} = rhs{tot_wt}_{tag} := by",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_x0} := le_trans (by simpa using hi) (by norm_num)",
            f"  rw [hw, qExpansion_lhs_{tag}, qExpansion_rhs_{tag}, coeff_map, coeff_map, coeffs{tag} i hiM]",
            "",
            f"theorem rel_scaled_{tag} :",
            f"    4 * (C brandt{tag}.d) ^ 2 * (F{tag}Z * Szpiro.Cartier.theta A{tag}Z - A{tag}Z * Szpiro.Cartier.theta F{tag}Z) ^ 2 =",
            f"      phiS{tag}Z ^ 2 * (F{tag}Z * (4 * A{tag}Z ^ 3 + C {_fmt_int_paren(b2)} * A{tag}Z ^ 2 * F{tag}Z +",
            f"        C {_fmt_int_paren(b4_2)} * A{tag}Z * F{tag}Z ^ 2 + C {_fmt_int_paren(b6)} * F{tag}Z ^ 3)) := by",
            f"  have hred : C {4 * d_scale * d_scale} * h{tag}Z ^ 2 = phiS{tag}Z ^ 2 * (D{tag}Z * inner{tag}Z) := by",
            "    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective",
            f"    rw [← qExpansion_lhs_{tag}, ← qExpansion_rhs_{tag}, sturm{tot_wt}_{tag}]",
            f"  have hd : brandt{tag}.d = {d_scale} := rfl",
            f"  rw [hd]",
            f"  have hc : (4 : ℤ⟦X⟧) * (C ({d_scale} : ℤ)) ^ 2 = C ({4 * d_scale * d_scale} : ℤ) := by",
            "    rw [← map_pow, show (4 : ℤ⟦X⟧) = C 4 from rfl, ← map_mul]; norm_num",
            "  change (4 : ℤ⟦X⟧) * (C (" + str(d_scale) + " : ℤ)) ^ 2 * h" + tag + "Z ^ 2 = phiS" + tag + "Z ^ 2 * (D" + tag + "Z * inner" + tag + "Z)",
            "  rw [hc]; exact hred",
            "",
        ])

    # Low coefficients (F[0]=0, F[1]=0, F[2]=lead_c, A[0]=lead_c, hD[1 or 2] != 0) from tcert!
    lead_c = mod_data["lead_c"]
    h_nz_idx = 1 if is_sqrt else 2
    h_nz_val = hD_ser[h_nz_idx]
    assert h_nz_val != 0
    if is_sqrt:
        d1_val = D_ser[1]
        assert D_ser[0] == 0 and d1_val != 0 and d1_val * d1_val == lead_c and A_ser[0] == lead_c
        xlines.extend([
            f"theorem coeff_D{tag}_zero : coeff 0 D{tag}Z = 0 := by rw [tcert_D{tag}Z 0 (by omega)]; decide",
            f"theorem coeff_D{tag}_one : coeff 1 D{tag}Z = {_fmt_int_paren(d1_val)} := by rw [tcert_D{tag}Z 1 (by omega)]; decide",
            f"theorem coeff_F{tag}_zero : coeff 0 F{tag}Z = 0 := by rw [F{tag}Z, sq, coeff_mul, Finset.Nat.antidiagonal_zero]; simp [coeff_D{tag}_zero]",
            f"theorem coeff_F{tag}_one : coeff 1 F{tag}Z = 0 := by rw [F{tag}Z, sq, coeff_mul]; simp [Finset.Nat.antidiagonal_succ, coeff_D{tag}_zero]",
            f"theorem coeff_F{tag}_two : coeff 2 F{tag}Z = {lead_c} := by",
            f"  rw [F{tag}Z, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i D{tag}Z * coeff j D{tag}Z)]",
            f"  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff_D{tag}_zero, coeff_D{tag}_one]; norm_num",
            f"theorem coeff_A{tag}_zero : coeff 0 A{tag}Z = {lead_c} := by rw [tcert_A{tag}Z 0 (by omega)]; decide",
            f"theorem coeff_hD{tag}_one : coeff 1 hD{tag}Z = {_fmt_int_paren(h_nz_val)} := by rw [tcert_hD{tag}Z 1 (by omega)]; decide",
            f"theorem coeff_h{tag}_two : coeff 2 h{tag}Z = {_fmt_int_paren(d1_val * h_nz_val)} := by",
            f"  rw [h{tag}Z, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i D{tag}Z * coeff j hD{tag}Z)]",
            f"  have hh0 : coeff 0 hD{tag}Z = 0 := by rw [tcert_hD{tag}Z 0 (by omega)]; decide",
            f"  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff_D{tag}_zero, coeff_D{tag}_one, hh0, coeff_hD{tag}_one]; norm_num",
            "",
        ])
    else:
        xlines.extend([
            f"theorem coeff_F{tag}_zero : coeff 0 F{tag}Z = 0 := by rw [tcert_D{tag}Z 0 (by omega)]; decide",
            f"theorem coeff_F{tag}_one : coeff 1 F{tag}Z = 0 := by rw [tcert_D{tag}Z 1 (by omega)]; decide",
            f"theorem coeff_F{tag}_two : coeff 2 F{tag}Z = {lead_c} := by rw [tcert_D{tag}Z 2 (by omega)]; decide",
            f"theorem coeff_A{tag}_zero : coeff 0 A{tag}Z = {lead_c} := by rw [tcert_A{tag}Z 0 (by omega)]; decide",
            f"theorem coeff_h{tag}_two : coeff 2 h{tag}Z = {_fmt_int_paren(h_nz_val)} := by rw [tcert_hD{tag}Z 2 (by omega)]; decide",
            "",
        ])

    xlines.extend(["end", "", f"end TauTrack.Level{N}", ""])
    px = out_dir / f"X0{tag}.lean"
    _write(px, "\n".join(xlines))
    written.append(px)
    return written


# ---------------------------------------------------------------------------
# 8. Modularity{tag}.lean (`PrimeLevelModularityInput` + `O(p)` Legendre trace)
# ---------------------------------------------------------------------------

def emit_modularity_lean(
    out_dir: Path,
    spec: reg.T018Spec,
    mod_data: Dict,
    br_data: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    a1, a2, a3, a4, a6 = spec.work_ainvs
    inv = common.curve_invariants(spec.work_ainvs)
    disc = inv["disc"]
    disc_exp = spec.disc_exp
    assert abs(disc) == N ** disc_exp
    lead_c = mod_data["lead_c"]
    bad_ps = sorted(p for p in common.factorint(lead_c).keys() if p != N)
    if 2 not in bad_ps:
        bad_ps = [2] + bad_ps
    x0_n, y0_n, m1_n, m2_n = br_data["node"]
    is_ns = spec.ns_k is not None

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{tag}",
    ]
    if is_ns:
        lines.append("import TauTrack.NeumannSetzer.Family")
    lines.extend([
        "",
        "/-!",
        f"# Modularity of `{spec.label}` (`{list(spec.work_ainvs)}`) via `PrimeLevelModularityInput`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open WeierstrassCurve ModularForm PowerSeries TauCeti TauCeti.ModularForm HeckeRing.GL2",
        "open TauTrack.PrimeLevel TauTrack.BSDLadder.PrimeLevel TauTrack.Manin.LevelN",
    ])
    if is_ns:
        lines.append("open TauTrack.NeumannSetzer")
    lines.extend([
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"private theorem fact_prime_mod_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_mod_{tag}",
        "",
    ])
    if is_ns:
        lines.extend([
            f"abbrev curve{tag} : WeierstrassCurve ℤ := nsCurve1 ({spec.ns_k})",
            f"noncomputable abbrev E{tag}Q : WeierstrassCurve ℚ := nsE1 ({spec.ns_k})",
            f"theorem hN_ns_{tag} : ({N} : ℤ) = (4 * ({spec.ns_k} : ℤ) + 1) ^ 2 + 64 := by norm_num",
            f"theorem Δ_curve{tag} : curve{tag}.Δ = {disc} := by rw [Δ_nsCurve1 hN_ns_{tag}]; norm_num",
            f"instance isElliptic_E{tag}Q : E{tag}Q.IsElliptic := isElliptic_nsE1 ({spec.ns_k})",
            "",
        ])
    else:
        lines.extend([
            f"abbrev curve{tag} : WeierstrassCurve ℤ := ⟨{a1}, {a2}, {a3}, {a4}, {a6}⟩",
            f"abbrev E{tag}Q : WeierstrassCurve ℚ := curve{tag}.baseChange ℚ",
            f"theorem Δ_curve{tag} : curve{tag}.Δ = {disc} := by",
            "  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num",
            f"instance isElliptic_E{tag}Q : E{tag}Q.IsElliptic := by",
            f"  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve{tag}]; exact IsUnit.mk0 _ (by norm_num)",
            "",
        ])

    # Split multiplicative reduction at N -> frobeniusTrace = 1
    lines.extend([
        f"theorem frobeniusTrace_curve{tag}_level : (curve{tag}.map (Int.castRingHom (ZMod {N}))).frobeniusTrace = 1 :=",
        f"  trace_level_of_split_node curve{tag} {x0_n} {y0_n} {m1_n} {m2_n}",
        "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
        "",
    ])

    # Bad prime Frobenius traces: p = 2 by card, odd p by O(p) frobeniusTrace_eq_of_legendre!
    for p in bad_ps:
        ap = mod_data["an"][p]
        lines.append(f"private theorem fact_p_{tag}_{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p_{tag}_{p}")
        if p == 2:
            lines.extend([
                f"theorem frobeniusTrace_curve{tag}_2 : (curve{tag}.map (Int.castRingHom (ZMod 2))).frobeniusTrace = {ap} :=",
                f"  frobeniusTrace_eq_of_card curve{tag} 2 {_fmt_int_paren(ap)} (by decide +kernel)",
            ])
        else:
            lines.extend([
                f"theorem frobeniusTrace_curve{tag}_{p} : (curve{tag}.map (Int.castRingHom (ZMod {p}))).frobeniusTrace = {ap} :=",
                f"  frobeniusTrace_eq_of_legendre curve{tag} {p} (by norm_num) {_fmt_int_paren(ap)} (by",
                f"    change legendreTraceZMod ({inv['b2']}) ({inv['b4']}) ({inv['b6']}) {p} = {ap}; decide +kernel)",
            ])
        lines.append("")

    # Helper lemma listing prime divisors of lead_c (excluding N!)
    bad_set_str = "{" + ", ".join(str(p) for p in bad_ps) + "}"
    fac_c = sorted(common.factorint(lead_c).items())
    hN_name = "hN" if any(pf == N for pf, _ in fac_c) else "_hN"
    lines.extend([
        f"private theorem prime_dvd_lead_{tag} {{p : ℕ}} (hp : p.Prime) ({hN_name} : p ≠ {N}) (hd : (p : ℤ) ∣ {lead_c}) :",
        f"    p ∈ ({bad_set_str} : Finset ℕ) := by",
        f"  have hnat : p ∣ {lead_c} := Int.natCast_dvd_natCast.mp hd",
    ])
    # Clean prime-factorization membership proof via Nat.Prime.dvd_mul (right-associated)!
    if not fac_c:
        lines.append("  exact absurd (Nat.eq_one_of_dvd_one hnat) hp.ne_one")
    else:
        def _fmt_pf(pf: int, ef: int) -> str:
            return f"{pf} ^ {ef}" if ef > 1 else f"{pf}"
        prod_str = _fmt_pf(fac_c[-1][0], fac_c[-1][1])
        for pf, ef in reversed(fac_c[:-1]):
            prod_str = f"{_fmt_pf(pf, ef)} * ({prod_str})"
        lines.extend([
            f"  rw [show ({lead_c} : ℕ) = {prod_str} by norm_num] at hnat",
        ])
        if len(fac_c) == 1:
            pf, ef = fac_c[0]
            if ef > 1:
                lines.append("  have h1 := hp.dvd_of_dvd_pow hnat")
            else:
                lines.append("  have h1 := hnat")
            lines.append(f"  have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {pf})).mp h1")
            if pf == N:
                lines.append("  exact absurd heq hN")
            else:
                lines.append("  simp [heq]")
        else:
            lines.append("  have hcases : " + " ∨ ".join(f"p = {pf}" for pf, _ in fac_c) + " := by")
            lines.append(f"    have h0 : p ∣ {prod_str} := hnat")
            for idx_f, (pf, ef) in enumerate(fac_c[:-1]):
                lines.append(f"    rcases hp.dvd_mul.mp h{idx_f} with hL | h{idx_f + 1}")
                if ef > 1:
                    lines.append(f"    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {pf})).mp (hp.dvd_of_dvd_pow hL))")
                else:
                    lines.append(f"    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {pf})).mp hL)")
                if idx_f < len(fac_c) - 2:
                    lines.append("    right")
            pf_last, ef_last = fac_c[-1]
            last_var = f"h{len(fac_c) - 1}"
            if ef_last > 1:
                lines.append(f"    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {pf_last})).mp (hp.dvd_of_dvd_pow {last_var}))")
            else:
                lines.append(f"    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {pf_last})).mp {last_var})")
            lines.append("  rcases hcases with " + " | ".join("rfl" for _ in fac_c))
            for pf, _ in fac_c:
                if pf == N:
                    lines.append("  · exact absurd rfl hN")
                else:
                    lines.append("  · simp")
    lines.append("")

    # Instantiate PrimeLevelModularityInput!
    lines.extend([
        "noncomputable section",
        "",
        f"def modInput{tag} : PrimeLevelModularityInput {N} curve{tag} where",
        f"  cut := cut{tag}",
        f"  disc_exp := {disc_exp}",
        "  disc_exp_pos := by norm_num",
        "  disc_exp_lt := by norm_num",
        f"  Δ_natAbs := by rw [Δ_curve{tag}]; norm_num",
        f"  φ := phiInt{tag}",
        f"  F := F{tag}Z",
        f"  G := A{tag}Z",
        f"  lead_c := {lead_c}",
        f"  coeff_φ_eq := coeff_phiInt{tag}_eq",
        f"  coeff_F_0 := coeff_F{tag}_zero",
        f"  coeff_F_1 := coeff_F{tag}_one",
        f"  coeff_F_2 := coeff_F{tag}_two",
        f"  coeff_G_0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_A{tag}_zero",
        "  rel := by",
        f"    refine brandt{tag}.rel_of_scaled_rel (W := curve{tag}) two_mul_d_dvd_R{tag} phiS{tag}Z_eq_mk_R ?_",
        f"    have hb2 : curve{tag}.b₂ = {inv['b2']} := by norm_num [WeierstrassCurve.b₂]",
        f"    have hb4 : 2 * curve{tag}.b₄ = {2 * inv['b4']} := by norm_num [WeierstrassCurve.b₄]",
        f"    have hb6 : curve{tag}.b₆ = {inv['b6']} := by norm_num [WeierstrassCurve.b₆]",
        "    rw [hb2, hb4, hb6]",
        f"    exact rel_scaled_{tag}",
        f"  trace_level := frobeniusTrace_curve{tag}_level",
        f"  coeff_level := coeff_cusp{tag}_level",
        "  trace_bad := by",
        "    intro p hp hbad hN",
        f"    have hmem : p ∈ ({bad_set_str} : Finset ℕ) := by",
        "      rcases hbad with rfl | hd",
        "      · simp",
        f"      · exact prime_dvd_lead_{tag} hp.out hN hd",
        "    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem",
        "    rcases hmem with " + " | ".join("rfl" for _ in bad_ps),
    ])
    for p in bad_ps:
        ap = mod_data["an"][p]
        lines.extend([
            f"    · rw [frobeniusTrace_curve{tag}_{p}, cut{tag}_f, qExpansion_cusp{tag}_coeff_eq {p} (by norm_num)]",
            f"      have ha : an{tag}.getD {p} 0 = {ap} := by decide",
            "      rw [ha]",
        ])
    lines.extend([
        "",
        f"theorem modularity_E{tag}Q (n : ℕ) : (E{tag}Q.LFunction n : ℂ) = (qExpansion 1 cusp{tag}).coeff n :=",
        f"  modInput{tag}.modularity n",
        "",
        f"theorem traces{tag} (p : ℕ) [Fact p.Prime] :",
        f"    ((curve{tag}.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 cusp{tag}).coeff p :=",
        f"  modInput{tag}.traces p",
        "",
        f"theorem heckeT_cusp{tag}_prime {{ℓ : ℕ}} [NeZero ℓ] (hℓ : ℓ.Prime) :",
        f"    heckeTCuspNat (N := {N}) 2 ℓ (res cusp{tag}) =",
        f"      ((qExpansion 1 cusp{tag}).coeff ℓ) • res cusp{tag} := by",
        f"  simpa only [cut{tag}_f] using cut{tag}.heckeT_prime hℓ",
        "",
        f"theorem frickeEigen_cusp{tag} : TauTrack.EichlerFricke.FrickeEigen cusp{tag} (-1) :=",
        f"  modInput{tag}.frickeEigen_neg",
        "",
        "end",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])

    pm = out_dir / f"Modularity{tag}.lean"
    _write(pm, "\n".join(lines))
    return pm


# ---------------------------------------------------------------------------
# 9. Bridge{tag}.lean (`PeriodBridge`, `FrickeRelation`, `L{tag}_re_bounds`, `RealPeriodBounds`)
# ---------------------------------------------------------------------------

def emit_bridge(
    out_dir: Path,
    level_data: Dict,
    spec: reg.T018Spec,
    mod_data: Dict,
    br_data: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    is_sqrt = mod_data["is_sqrt"]
    is_ns = spec.ns_k is not None
    inv = common.curve_invariants(spec.work_ainvs)
    disc_sign = br_data["disc_sign"]
    Lcert = br_data["L_cert"]
    Pcert = br_data["per_lo"]
    Pcert_hi = br_data["per_hi"]
    eig = level_data["spec_eigens"][tag]
    gmap = eig["genus_map"]
    v = eig["v"]
    d_scale = eig["d"]
    supp = eig["supp"]
    tot_wt = (6 * spec.kD + 4) if is_sqrt else (4 * spec.kD + 4)

    # Choose Manin primes (mp1, mp2) so gcd(1 + mp1 - a_{mp1}, 1 + mp2 - a_{mp2}) = manin_target (2 for NS, 1 else)!
    manin_target = 2 if is_ns else 1
    an = mod_data["an"]
    manin_cands = [p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37) if p != N]
    manin_pair = None
    for p1 in manin_cands:
        c1 = 1 + p1 - an[p1]
        if c1 == manin_target:
            manin_pair = (p1, p1, 1, 0)
            break
    if manin_pair is None:
        for i1, p1 in enumerate(manin_cands):
            c1 = 1 + p1 - an[p1]
            for p2 in manin_cands[i1 + 1 :]:
                c2 = 1 + p2 - an[p2]
                g, u_m, v_m = common.egcd(c1, c2)
                if g == manin_target:
                    manin_pair = (p1, p2, u_m, v_m)
                    break
            if manin_pair is not None:
                break
    assert manin_pair is not None, f"No Manin prime pair found for {spec.label}"
    mp1, mp2, u_m, v_m = manin_pair
    ap1, ap2 = an[mp1], an[mp2]

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Modularity{tag}",
        "import TauTrack.HeegnerDenom.PrimeLevelBridge",
        "import TauTrack.PrimeLevel.RealPeriodBounds",
        "",
        "/-!",
        f"# Period bridge, `FrickeRelation`, and `L(f_{tag}, 1)` evaluation for `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open WeierstrassCurve PowerSeries ModularForm TauCeti",
        "open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke",
        "open TauTrack.Siegel TauTrack.PrimeLevel TauTrack.HeegnerBridge.Instances",
    ]
    if is_ns:
        lines.append("open TauTrack.NeumannSetzer")
    lines.extend([
        "open scoped MatrixGroups PeriodPair",
        "",
        "local notation \"𝒟\" => Derivative.normalizedDerivOfComplex",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"private theorem fact_prime_br_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_br_{tag}",
        "",
        "/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/",
        "",
    ])
    if is_sqrt:
        lines.extend([
            f"theorem qExpansion_D{tag}MF_ne_zero : qExpansion 1 D{tag}MF ≠ 0 := by",
            "  intro h0; have h := congrArg (PowerSeries.coeff 1) h0",
            f"  rw [← map_D{tag}Z, PowerSeries.coeff_map, coeff_D{tag}_one, map_zero] at h; norm_num at h",
            "",
            f"theorem qExpansion_hD{tag}MF_ne_zero : qExpansion 1 hD{tag}MF ≠ 0 := by",
            "  intro h0; have h := congrArg (PowerSeries.coeff 1) h0",
            f"  rw [← map_hD{tag}Z, PowerSeries.coeff_map, coeff_hD{tag}_one, map_zero] at h; norm_num at h",
            "",
        ])
    map_F_name = f"map_F{tag}Z" if is_sqrt else f"map_D{tag}Z"
    lines.extend([
        f"theorem qExpansion_F{tag}MF_ne_zero : qExpansion 1 F{tag}MF ≠ 0 := by",
        "  intro h0; have h := congrArg (PowerSeries.coeff 2) h0",
        f"  rw [← {map_F_name}, PowerSeries.coeff_map, coeff_F{tag}_two, map_zero] at h; norm_num at h",
        "",
        f"theorem qExpansion_phi{tag}MF_ne_zero : qExpansion 1 phi{tag}MF ≠ 0 := by",
        "  intro h0; have h := congrArg (PowerSeries.coeff 1) h0",
        f"  rw [← map_phiInt{tag}, PowerSeries.coeff_map, eq_intCast, map_zero] at h",
        f"  have ha1 : an{tag}.getD 1 0 = 1 := by decide",
        f"  rw [coeff_phiInt{tag}_eq, qExpansion_cusp{tag}_coeff_eq 1 (by norm_num), ha1] at h; norm_num at h",
        "",
        f"theorem qExpansion_h{tag}MF_ne_zero : qExpansion 1 h{tag}MF ≠ 0 := by",
        "  intro h0; have h := congrArg (PowerSeries.coeff 2) h0",
        f"  rw [← map_h{tag}Z, PowerSeries.coeff_map, coeff_h{tag}_two, map_zero] at h; norm_num at h",
        "",
        f"theorem coeff_zero_F{tag}MF : (qExpansion 1 F{tag}MF).coeff 0 = 0 := by",
        f"  rw [← {map_F_name}, PowerSeries.coeff_map, coeff_F{tag}_zero]; simp",
        "",
        f"theorem coeff_zero_A{tag}MF_ne_zero : (qExpansion 1 A{tag}MF).coeff 0 ≠ 0 := by",
        f"  rw [← map_A{tag}Z, PowerSeries.coeff_map, coeff_A{tag}_zero]; norm_num",
        "",
        f"theorem hweq_{tag} (τ : ℍ) :",
        f"    4 * h{tag}MF τ ^ 2 = phi{tag}MF τ ^ 2 * (F{tag}MF τ * (4 * A{tag}MF τ ^ 3 +",
        f"      (E{tag}Q.b₂ : ℂ) * A{tag}MF τ ^ 2 * F{tag}MF τ + 2 * (E{tag}Q.b₄ : ℂ) * A{tag}MF τ * F{tag}MF τ ^ 2 +",
        f"      (E{tag}Q.b₆ : ℂ) * F{tag}MF τ ^ 3)) := by",
        f"  have h := congrFun (congrArg DFunLike.coe sturm{tot_wt}_{tag}) τ",
        f"  have hb2 : (E{tag}Q.b₂ : ℂ) = ({_fmt_int_paren(inv['b2'])} : ℂ) := by norm_num [WeierstrassCurve.b₂]",
        f"  have hb4 : (E{tag}Q.b₄ : ℂ) = ({_fmt_int_paren(inv['b4'])} : ℂ) := by norm_num [WeierstrassCurve.b₄]",
        f"  have hb6 : (E{tag}Q.b₆ : ℂ) = ({_fmt_int_paren(inv['b6'])} : ℂ) := by norm_num [WeierstrassCurve.b₆]",
        "  rw [hb2, hb4, hb6]",
    ])
    if is_sqrt:
        lines.extend([
            f"  change ({4 * d_scale * d_scale} : ℂ) * (hD{tag}MF τ * hD{tag}MF τ) =",
            f"    ((({d_scale} : ℂ) * phi{tag}MF τ) * (({d_scale} : ℂ) * phi{tag}MF τ)) * (",
            f"      4 * (A{tag}MF τ * (A{tag}MF τ * A{tag}MF τ)) + ({_fmt_int_paren(inv['b2'])} : ℂ) * ((A{tag}MF τ * A{tag}MF τ) * F{tag}MF τ) +",
            f"      ({_fmt_int_paren(2 * inv['b4'])} : ℂ) * (A{tag}MF τ * (F{tag}MF τ * F{tag}MF τ)) +",
            f"      ({_fmt_int_paren(inv['b6'])} : ℂ) * (F{tag}MF τ * (F{tag}MF τ * F{tag}MF τ))) at h",
            f"  rw [coe_h{tag}MF_mul]",
            f"  have hF : F{tag}MF τ = D{tag}MF τ ^ 2 := coe_F{tag}MF τ",
            f"  have hd2 : ({d_scale * d_scale} : ℂ) ≠ 0 := by norm_num",
            "  apply mul_left_cancel₀ hd2",
            "  linear_combination (D" + tag + "MF τ ^ 2) * h + (phi" + tag + "MF τ ^ 2 * ({d2} : ℂ) * (4 * A" + tag + "MF τ ^ 3 + ({b2} : ℂ) * A" + tag + "MF τ ^ 2 * F" + tag + "MF τ + 2 * ({b4} : ℂ) * A" + tag + "MF τ * F" + tag + "MF τ ^ 2 + ({b6} : ℂ) * F" + tag + "MF τ ^ 3)) * hF".replace("{d2}", str(d_scale * d_scale)).replace("{b2}", _fmt_int_paren(inv['b2'])).replace("{b4}", _fmt_int_paren(inv['b4'])).replace("{b6}", _fmt_int_paren(inv['b6'])),
        ])
        # Even simpler: `rw [hF] at h ⊢; apply mul_left_cancel₀ hd2; linear_combination (D τ ^ 2) * h`!
        lines[-1] = "  rw [hF] at h ⊢; linear_combination (D" + tag + "MF τ ^ 2) * h"
    else:
        lines.extend([
            f"  change ({4 * d_scale * d_scale} : ℂ) * (h{tag}MF τ * h{tag}MF τ) =",
            f"    ((({d_scale} : ℂ) * phi{tag}MF τ) * (({d_scale} : ℂ) * phi{tag}MF τ)) * (F{tag}MF τ * (",
            f"      4 * (A{tag}MF τ * (A{tag}MF τ * A{tag}MF τ)) + ({_fmt_int_paren(inv['b2'])} : ℂ) * ((A{tag}MF τ * A{tag}MF τ) * F{tag}MF τ) +",
            f"      ({_fmt_int_paren(2 * inv['b4'])} : ℂ) * (A{tag}MF τ * (F{tag}MF τ * F{tag}MF τ)) +",
            f"      ({_fmt_int_paren(inv['b6'])} : ℂ) * (F{tag}MF τ * (F{tag}MF τ * F{tag}MF τ)))) at h",
            f"  have hd2 : ({d_scale * d_scale} : ℂ) ≠ 0 := by norm_num",
            "  apply mul_left_cancel₀ hd2",
            "  linear_combination h",
        ])

    lines.extend([
        "",
        f"theorem hφ_eq_{tag} : (⇑phi{tag}MF : ℍ → ℂ) = fun τ ↦ 2 * cusp{tag} τ := funext coe_phi{tag}MF",
        "",
        f"theorem hh_eq_{tag} : (⇑h{tag}MF : ℍ → ℂ) = fun τ ↦ F{tag}MF τ * 𝒟 (⇑A{tag}MF) τ - A{tag}MF τ * 𝒟 (⇑F{tag}MF) τ :=",
        f"  coe_h{tag}MF",
        "",
        f"def bridge{tag} : PeriodBridge {N} E{tag}Q :=",
        f"  periodBridge_of_weight_eq E{tag}Q cusp{tag} modularity_E{tag}Q F{tag}MF A{tag}MF phi{tag}MF h{tag}MF",
        f"    hφ_eq_{tag} hh_eq_{tag} qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
        f"    qExpansion_h{tag}MF_ne_zero hweq_{tag}",
        "",
        f"@[simp] theorem bridge{tag}_f : bridge{tag}.f = cusp{tag} := rfl",
        "",
        "/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/",
        "",
        f"private def cR{tag} (m : ℕ) : ℝ := ((PowerSeries.coeff m phiInt{tag} : ℤ) : ℝ) / 2",
        "",
        f"private theorem coeff_cusp{tag}_eq_cR (m : ℕ) : (qExpansion 1 cusp{tag}).coeff m = (cR{tag} m : ℂ) := by",
        f"  have h := coeff_phiInt{tag}_eq m; rw [cR{tag}]; push_cast; linear_combination -h / 2",
        "",
        f"private theorem cR{tag}_eq_tab (m : ℕ) (hm : m < {Lcert['M']}) : cR{tag} m = (an{tag}.getD m 0 : ℝ) := by",
        f"  have h := coeff_cusp{tag}_eq_cR m; rw [qExpansion_cusp{tag}_coeff_eq m (by omega)] at h; exact_mod_cast h.symm",
        "",
        f"private theorem abs_cR{tag}_le (m : ℕ) : |cR{tag} m| ≤ ({_fmt_rat_arg(Lcert['C_abs'])} : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by",
    ])
    for k in supp:
        gi = gmap[k]
        lines.append(
            f"  have h{k} := EvenQuatGram.rep_le_four_m_add_one g{N}_{gi} "
            "(by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m"
        )
        lines.append(f"  have h{k}_0 : (0 : ℝ) ≤ g{N}_{gi}.lattice.representationNumber (2 * m) := by positivity")
    lines.extend([
        f"  have hdef : cR{tag} m = ({' + '.join(f'({_fmt_int_paren(v[k])} : ℝ) * (g{N}_{gmap[k]}.lattice.representationNumber (2 * m) : ℝ)' for k in supp)}) / {2 * d_scale} := by",
        f"    have h1 := congrArg (PowerSeries.coeff m) (brandt{tag}.C_d_mul_phiInt two_mul_d_dvd_R{tag})",
        f"    rw [← phiS{tag}Z_eq_mk_R, PowerSeries.coeff_C_mul] at h1",
        f"    have h1' : brandt{tag}.d * PowerSeries.coeff m phiInt{tag} = PowerSeries.coeff m phiS{tag}Z := h1",
        f"    have h2 : ((brandt{tag}.d : ℤ) : ℝ) * ((PowerSeries.coeff m phiInt{tag} : ℤ) : ℝ) = ((PowerSeries.coeff m phiS{tag}Z : ℤ) : ℝ) := by exact_mod_cast h1'",
        f"    have h3 : (PowerSeries.coeff m phiS{tag}Z : ℤ) = {' + '.join(f'({_fmt_int_paren(v[k])}) * (g{N}_{gmap[k]}.lattice.representationNumber (2 * m) : ℤ)' for k in supp)} := by",
        f"      rw [phiS{tag}Z]; simp only [map_add, map_zero, coeff_C_mul, TauTrack.BSDLadder.Kronecker.coeff_thetaZ]; ring",
        f"    have hd : ((brandt{tag}.d : ℤ) : ℝ) = ({d_scale} : ℝ) := by simp [brandt{tag}]",
        f"    rw [cR{tag}]; rw [h3] at h2; rw [hd] at h2; push_cast at h2; linarith",
        "  rw [hdef, abs_le]; constructor <;> linarith",
        "",
        f"private theorem q{tag}_bounds :",
        f"    ({_fmt_rat_arg(Lcert['qlo'])} : ℝ) ≤ Real.exp (-(2 * π * (1 / √({N} : ℝ)))) ∧",
        f"    Real.exp (-(2 * π * (1 / √({N} : ℝ)))) ≤ ({_fmt_rat_arg(Lcert['qhi'])} : ℝ) := by",
        f"  have hs0 : 0 < √({N} : ℝ) := Real.sqrt_pos.mpr (by norm_num)",
        f"  have hs1 : ({_fmt_rat_arg(Lcert['s_lo'])} : ℝ) < √({N} : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num",
        f"  have hs2 : √({N} : ℝ) < ({_fmt_rat_arg(Lcert['s_hi'])} : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num",
        "  have hpi1 := Real.pi_gt_d4",
        "  have hpi2 := Real.pi_lt_d4",
        f"  have ha : 2 * π * (1 / √({N} : ℝ)) = 2 * π / √({N} : ℝ) := by ring",
        "  constructor",
        f"  · have harg : 2 * π / √({N} : ℝ) ≤ ({_fmt_rat_arg(Lcert['x_hi'])} : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith",
        f"    have hb := Real.exp_bound' (x := ({_fmt_rat_arg(Lcert['x_hi'])} : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)",
        "    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb",
        f"    have hle : Real.exp (2 * π / √({N} : ℝ)) ≤ (({_fmt_rat_arg(Lcert['qlo'])} : ℝ))⁻¹ := by",
        "      have h1 := Real.exp_le_exp.mpr harg; linarith",
        f"    rw [ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hle",
        f"  · have harg : ({_fmt_rat_arg(Lcert['x_lo'])} : ℝ) ≤ 2 * π / √({N} : ℝ) := by rw [le_div_iff₀ hs0]; nlinarith",
        f"    have hs := Real.sum_le_exp_of_nonneg (x := ({_fmt_rat_arg(Lcert['x_lo'])} : ℝ)) (by norm_num) 5",
        "    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs",
        f"    have hge : (({_fmt_rat_arg(Lcert['qhi'])} : ℝ))⁻¹ ≤ Real.exp (2 * π / √({N} : ℝ)) := by",
        "      have h1 := Real.exp_le_exp.mpr harg; linarith",
        f"    rw [ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; exact hge",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem frickeSumLo_{tag}_gt :",
        f"    ({_fmt_rat_arg(Lcert['L_lo_rat'])} : ℚ) < 2 * (frickeSumLo an{tag} {Lcert['M']} {_fmt_rat_arg(Lcert['qlo'])} {_fmt_rat_arg(Lcert['qhi'])} - {_fmt_rat_arg(Lcert['err_tail'])}) := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem frickeSumHi_{tag}_lt :",
        f"    2 * (frickeSumHi an{tag} {Lcert['M']} {_fmt_rat_arg(Lcert['qlo'])} {_fmt_rat_arg(Lcert['qhi'])} + {_fmt_rat_arg(Lcert['err_tail'])}) < {_fmt_rat_arg(Lcert['L_hi_rat'])} := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem tail_le_{tag} :",
        f"    ({_fmt_rat_arg(Lcert['C_abs'])} : ℚ) * 1200000 * ((6 / 5 : ℚ) * {_fmt_rat_arg(Lcert['qhi'])}) ^ {Lcert['M']} /",
        f"      (1 - (6 / 5 : ℚ) * {_fmt_rat_arg(Lcert['qhi'])}) ≤ {_fmt_rat_arg(Lcert['err_tail'])} := by",
        "  decide +kernel",
        "",
        f"theorem L{tag}_re_bounds :",
        f"    ({_fmt_rat_arg(Lcert['L_lo_rat'])} : ℝ) < (ModularForm.L two_pos cusp{tag} 1).re ∧",
        f"    (ModularForm.L two_pos cusp{tag} 1).re < ({_fmt_rat_arg(Lcert['L_hi_rat'])} : ℝ) := by",
        f"  have h := L_re_bounds_of_fricke_table cusp{tag} frickeEigen_cusp{tag} cR{tag} coeff_cusp{tag}_eq_cR",
        f"    an{tag} {Lcert['M']} (by norm_num) cR{tag}_eq_tab (by norm_num) abs_cR{tag}_le",
        f"    (qlo := {_fmt_rat_arg(Lcert['qlo'])}) (qhi := {_fmt_rat_arg(Lcert['qhi'])}) (by norm_num)",
        f"    (by push_cast; exact q{tag}_bounds.1) (by push_cast; exact q{tag}_bounds.2)",
        f"    (by push_cast; norm_num) (err_tail := {_fmt_rat_arg(Lcert['err_tail'])}) (by",
        f"      have ht := Rat.cast_le (K := ℝ).mpr tail_le_{tag}; push_cast at ht ⊢; exact ht)",
        f"  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_{tag}_gt",
        f"  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_{tag}_lt",
        "  push_cast at hlo hhi",
        "  exact ⟨by linarith, by linarith⟩",
        "",
        f"theorem L{tag}_re_pos : 0 < (ModularForm.L two_pos cusp{tag} 1).re := lt_trans (by norm_num) L{tag}_re_bounds.1",
        "",
        "/-! ## 3. Real period bounds -/",
        "",
        f"theorem isGlobalMinimal_E{tag}Q : E{tag}Q.IsGlobalMinimal ℤ :=",
    ])
    if is_ns:
        lines.append(f"  isGlobalMinimal_nsE1 hN_ns_{tag}")
    else:
        lines.extend([
            f"  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve{tag}",
            f"    (by rw [Δ_curve{tag}, Int.isCoprime_iff_gcd_eq_one]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; decide)",
        ])

    # Lower bound on minimalRealPeriod (`two_bounds` for Δ < 0 or Δ > 0, or `boxes_neg` for near-double-root Δ < 0!)
    g2_p, g3_p = Pcert["g2"], Pcert["g3"]
    B_p = Pcert["B"]
    mult_lo = 8 if disc_sign > 0 else 4
    disc_proof = (
        f"by change 0 < (curve{tag}.map (algebraMap ℤ ℚ)).Δ; rw [map_Δ, Δ_curve{tag}]; norm_num"
        if disc_sign > 0
        else f"by change (curve{tag}.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve{tag}]; norm_num"
    )
    if Pcert.get("mode") == "boxes_neg":
        xm_p = Pcert["xm"]
        lin_p = Pcert["lin"]
        rem_p = Pcert["rem"]
        boxes = Pcert["boxes"]
        box_strs = [f"({_fmt_rat_arg(a_b)}, {_fmt_rat_arg(b_b)}, {_fmt_rat_arg(r_b)})" for a_b, b_b, r_b in boxes]
        lines.extend([
            "",
            f"theorem minimalRealPeriod_E{tag}Q_ge : ({_fmt_rat_arg(B_p)} : ℝ) ≤ E{tag}Q.minimalRealPeriod := by",
            f"  refine minimalRealPeriod_ge_of_boxes_neg E{tag}Q isGlobalMinimal_E{tag}Q ({disc_proof})",
            f"    (g₂ := {_fmt_rat_arg(g2_p)}) (g₃ := {_fmt_rat_arg(g3_p)})",
            f"    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])",
            f"    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])",
            f"    (e_hi := 0) (B := {_fmt_rat_arg(B_p)})",
            f"    [{', '.join(box_strs)}]",
            "    ?_ ?_ ?_ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)",
            "  · intro X hX",
            f"    have hid : 32 * ({_fmt_rat_arg(xm_p)} : ℝ) * (4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)}) =",
            f"        128 * ({_fmt_rat_arg(xm_p)} : ℝ) * X * (X - {_fmt_rat_arg(xm_p)}) ^ 2 +",
            f"        (16 * ({_fmt_rat_arg(xm_p)} : ℝ) * (X - {_fmt_rat_arg(xm_p)}) + {_fmt_rat_arg(lin_p)}) ^ 2 + {_fmt_rat_arg(rem_p)} := by ring",
            f"    nlinarith [sq_nonneg (X - ({_fmt_rat_arg(xm_p)} : ℝ)), sq_nonneg (16 * ({_fmt_rat_arg(xm_p)} : ℝ) * (X - {_fmt_rat_arg(xm_p)}) + {_fmt_rat_arg(lin_p)})]",
            "  · intro t ht",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht",
            "    rcases ht with " + " | ".join("rfl" for _ in boxes),
        ])
        for _ in boxes:
            lines.append("    · norm_num")
        lines.extend([
            "  · simp only [List.pairwise_cons, List.forall_mem_cons, List.forall_mem_nil, List.Pairwise.nil, and_true]",
            "    norm_num",
        ])
    elif Pcert.get("mode") == "boxes_pos":
        ehi_p = Pcert["e_hi"]
        dP_hi = 12 * ehi_p * ehi_p - g2_p
        P_hi = 4 * ehi_p ** 3 - g2_p * ehi_p - g3_p
        boxes = Pcert["boxes"]
        box_strs = [f"({_fmt_rat_arg(a_b)}, {_fmt_rat_arg(b_b)}, {_fmt_rat_arg(r_b)})" for a_b, b_b, r_b in boxes]
        lines.extend([
            "",
            f"theorem minimalRealPeriod_E{tag}Q_ge : ({_fmt_rat_arg(B_p)} : ℝ) ≤ E{tag}Q.minimalRealPeriod := by",
            f"  refine minimalRealPeriod_ge_of_boxes_pos E{tag}Q isGlobalMinimal_E{tag}Q ({disc_proof})",
            f"    (g₂ := {_fmt_rat_arg(g2_p)}) (g₃ := {_fmt_rat_arg(g3_p)})",
            f"    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])",
            f"    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])",
            f"    (e_hi := {_fmt_rat_arg(ehi_p)}) (B := {_fmt_rat_arg(B_p)})",
            f"    [{', '.join(box_strs)}]",
            "    ?_ ?_ ?_ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)",
            "  · intro X hX",
            f"    set t : ℝ := X - {_fmt_rat_arg(ehi_p)}",
            "    have ht : 0 ≤ t := sub_nonneg.mpr hX",
            f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
            f"        4 * t ^ 3 + {_fmt_rat_arg(12 * ehi_p)} * t ^ 2 + {_fmt_rat_arg(dP_hi)} * t + {_fmt_rat_arg(P_hi)} := by simp only [t]; ring",
            "    rw [hid]; nlinarith [sq_nonneg t]",
            "  · intro t ht",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht",
            "    rcases ht with " + " | ".join("rfl" for _ in boxes),
        ])
        for _ in boxes:
            lines.append("    · norm_num")
        lines.extend([
            "  · simp only [List.pairwise_cons, List.forall_mem_cons, List.forall_mem_nil, List.Pairwise.nil, and_true]",
            "    norm_num",
        ])
    else:
        pc3, pc2, pc1, pc0 = Pcert["p_coeffs"]
        c3, c2, c1_c, c0 = Pcert["c_coeffs"]
        a1_p, a2_p, s_p = Pcert["a1"], Pcert["a2"], Pcert["s"]
        M1_p, M2_p, B1_p, B2_p = Pcert["M1"], Pcert["M2"], Pcert["B1"], Pcert["B2"]
        lo_thm = "minimalRealPeriod_ge_of_two_bounds_pos" if disc_sign > 0 else "minimalRealPeriod_ge_of_two_bounds"
        lines.extend([
            "",
            f"theorem minimalRealPeriod_E{tag}Q_ge : ({_fmt_rat_arg(B_p)} : ℝ) ≤ E{tag}Q.minimalRealPeriod := by",
            f"  refine {lo_thm} E{tag}Q isGlobalMinimal_E{tag}Q ({disc_proof})",
            f"    (g₂ := {_fmt_rat_arg(g2_p)}) (g₃ := {_fmt_rat_arg(g3_p)})",
            f"    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])",
            f"    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])",
            f"    (a₁ := {_fmt_rat_arg(a1_p)}) (a₂ := {_fmt_rat_arg(a2_p)}) (s := {_fmt_rat_arg(s_p)})",
            f"    (M₁ := {_fmt_rat_arg(M1_p)}) (M₂ := {_fmt_rat_arg(M2_p)}) (B := {_fmt_rat_arg(B_p)})",
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_",
            "  · intro X hX",
            f"    set t : ℝ := X - {_fmt_rat_arg(a1_p)}",
            "    have ht : 0 < t := sub_pos.mpr hX",
        ])
        if pc2 >= 0 and pc1 >= 0:
            lines.extend([
                f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
                f"        4 * t ^ 3 + {_fmt_rat_arg(pc2)} * t ^ 2 + {_fmt_rat_arg(pc1)} * t + {_fmt_rat_arg(pc0)} := by simp only [t]; ring",
                "    rw [hid]; nlinarith [sq_nonneg t]",
            ])
        else:
            shift_q = pc2 / 8
            rem_q = pc1 - (pc2 * pc2) / 16
            assert rem_q > 0
            lines.extend([
                f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
                f"        t * (4 * (t + {_fmt_rat_arg(shift_q)}) ^ 2 + {_fmt_rat_arg(rem_q)}) + {_fmt_rat_arg(pc0)} := by simp only [t]; ring",
                f"    rw [hid]; nlinarith [sq_nonneg (t + {_fmt_rat_arg(shift_q)})]",
            ])
        if a1_p == a2_p:
            lines.append("  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)")
        else:
            d_len = a2_p - a1_p
            f0 = M1_p - pc1
            fd = M1_p - (4 * d_len * d_len + 12 * a1_p * d_len + pc1)
            lines.extend([
                "  · intro X hX",
                f"    set t : ℝ := X - {_fmt_rat_arg(a1_p)}",
                f"    set u : ℝ := {_fmt_rat_arg(a2_p)} - X",
                "    have ht : 0 < t := sub_pos.mpr hX.1",
                "    have hu : 0 < u := sub_pos.mpr hX.2",
                f"    have hid : {_fmt_rat_arg(M1_p)} * t - (4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)}) =",
                f"        t * ({_fmt_rat_arg(f0 / d_len)} * u + {_fmt_rat_arg(fd / d_len)} * t + 4 * t * u) := by simp only [t, u]; ring",
                f"    have hnn : 0 ≤ t * ({_fmt_rat_arg(f0 / d_len)} * u + {_fmt_rat_arg(fd / d_len)} * t + 4 * t * u) := by positivity",
                "    linarith",
            ])
        lines.extend([
            "  · intro X hX",
            f"    set u : ℝ := X - {_fmt_rat_arg(a2_p)}",
            "    have hu : 0 < u := sub_pos.mpr hX",
            f"    have hid : {_fmt_rat_arg(M2_p)} * (X - {_fmt_rat_arg(s_p)}) ^ 3 - (4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)}) =",
            f"        {_fmt_rat_arg(c3)} * u ^ 3 + {_fmt_rat_arg(c2)} * u ^ 2 + {_fmt_rat_arg(c1_c)} * u + {_fmt_rat_arg(c0)} := by simp only [u]; ring",
            f"    have hnn : 0 ≤ {_fmt_rat_arg(c3)} * u ^ 3 + {_fmt_rat_arg(c2)} * u ^ 2 + {_fmt_rat_arg(c1_c)} * u + {_fmt_rat_arg(c0)} := by positivity",
            "    linarith",
            f"  · have h2 : ({_fmt_rat_arg(B2_p)} : ℝ) ≤ {mult_lo} / √({_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)})) := by",
            "      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]",
            f"      have hsq : (({_fmt_rat_arg(B2_p)} : ℝ) * √({_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)}))) ^ 2 ≤ {mult_lo} ^ 2 := by",
            "        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num",
            f"      nlinarith [Real.sqrt_nonneg ({_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)}))]",
        ])
        if a1_p == a2_p:
            lines.append(f"    have h1 : (0 : ℝ) ≤ {mult_lo} * √({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)}) / √({_fmt_rat_arg(M1_p)}) := by positivity")
            lines.append("    linarith")
        else:
            lines.extend([
                f"    have h1 : ({_fmt_rat_arg(B1_p)} : ℝ) ≤ {mult_lo} * √({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)}) / √({_fmt_rat_arg(M1_p)}) := by",
                "      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]",
                f"      have hsq : (({_fmt_rat_arg(B1_p)} : ℝ) * √({_fmt_rat_arg(M1_p)})) ^ 2 ≤ ({mult_lo} * √({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)})) ^ 2 := by",
                "        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num",
                f"      nlinarith [Real.sqrt_nonneg ({_fmt_rat_arg(M1_p)} : ℝ), Real.sqrt_nonneg (({_fmt_rat_arg(a2_p)} : ℝ) - {_fmt_rat_arg(a1_p)})]",
                "    linarith",
            ])

    # Upper bound on minimalRealPeriod (whenever Δ > 0 or sha_card > 1!)
    if Pcert_hi is not None:
        e_lo, e_hi = Pcert_hi["e_lo"], Pcert_hi["e_hi"]
        a_u, m1_u, m2_u = Pcert_hi["a"], Pcert_hi["m1"], Pcert_hi["m2"]
        B1_u, B2_u, B_u = Pcert_hi["B1"], Pcert_hi["B2"], Pcert_hi["B"]
        hi_thm = "minimalRealPeriod_le_of_shift_bounds_pos" if disc_sign > 0 else "minimalRealPeriod_le_of_shift_bounds_neg"
        dP_hi = 12 * e_hi * e_hi - g2_p
        P_hi = 4 * e_hi ** 3 - g2_p * e_hi - g3_p
        lines.extend([
            "",
            f"theorem minimalRealPeriod_E{tag}Q_le : E{tag}Q.minimalRealPeriod ≤ ({_fmt_rat_arg(B_u)} : ℝ) := by",
            f"  refine {hi_thm} E{tag}Q isGlobalMinimal_E{tag}Q ({disc_proof})",
            f"    (g₂ := {_fmt_rat_arg(g2_p)}) (g₃ := {_fmt_rat_arg(g3_p)})",
            f"    (by rw [periodPair_g₂]; norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])",
            f"    (by rw [periodPair_g₃]; norm_num [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆])",
            f"    (e_lo := {_fmt_rat_arg(e_lo)}) (e_hi := {_fmt_rat_arg(e_hi)}) (a := {_fmt_rat_arg(a_u)})",
            f"    (m₁ := {_fmt_rat_arg(m1_u)}) (m₂ := {_fmt_rat_arg(m2_u)}) (B := {_fmt_rat_arg(B_u)})",
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_",
            "  · intro X hX",
            f"    set t : ℝ := X - {_fmt_rat_arg(e_hi)}",
            "    have ht : 0 ≤ t := sub_nonneg.mpr hX",
            f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
            f"        4 * t ^ 3 + {_fmt_rat_arg(12 * e_hi)} * t ^ 2 + {_fmt_rat_arg(dP_hi)} * t + {_fmt_rat_arg(P_hi)} := by simp only [t]; ring",
            "    rw [hid]",
            "    nlinarith [sq_nonneg t]" if e_hi >= 0 else f"    nlinarith [sq_nonneg (2 * t + {_fmt_rat_arg(3 * e_hi)})]",
            "  · intro e he u hu",
            "    have he1 : (" + _fmt_rat_arg(e_lo) + " : ℝ) ≤ e := he.1",
            "    have he2 : e ≤ (" + _fmt_rat_arg(e_hi) + " : ℝ) := he.2",
            "    have hu1 : (0 : ℝ) < u := hu.1",
            "    have hu2 : u ≤ (" + _fmt_rat_arg(a_u) + " : ℝ) := hu.2",
            f"    nlinarith [sq_nonneg (2 * u + 3 * e), sq_nonneg (e - {_fmt_rat_arg(e_lo)}), sq_nonneg (e - {_fmt_rat_arg(e_hi)})]",
            "  · intro e he u hu",
            "    have he1 : (" + _fmt_rat_arg(e_lo) + " : ℝ) ≤ e := he.1",
            "    have he2 : e ≤ (" + _fmt_rat_arg(e_hi) + " : ℝ) := he.2",
            "    have hu1 : (" + _fmt_rat_arg(a_u) + " : ℝ) < u := hu",
            f"    nlinarith [sq_nonneg (e - {_fmt_rat_arg(e_lo)}), sq_nonneg (e - {_fmt_rat_arg(e_hi)}), sq_nonneg (u - {_fmt_rat_arg(a_u)})]",
            f"  · have h1 : {mult_lo} * √({_fmt_rat_arg(a_u)}) / √({_fmt_rat_arg(m1_u)}) ≤ ({_fmt_rat_arg(B1_u)} : ℝ) := by",
            "      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]",
            f"      have hsq : ({mult_lo} * √({_fmt_rat_arg(a_u)})) ^ 2 ≤ (({_fmt_rat_arg(B1_u)} : ℝ) * √({_fmt_rat_arg(m1_u)})) ^ 2 := by",
            "        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num",
            f"      nlinarith [Real.sqrt_nonneg ({_fmt_rat_arg(a_u)} : ℝ), Real.sqrt_nonneg ({_fmt_rat_arg(m1_u)} : ℝ)]",
            f"    have h2 : {mult_lo} / √({_fmt_rat_arg(m2_u)} * {_fmt_rat_arg(a_u)}) ≤ ({_fmt_rat_arg(B2_u)} : ℝ) := by",
            "      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]",
            f"      have hsq : ({mult_lo} : ℝ) ^ 2 ≤ (({_fmt_rat_arg(B2_u)} : ℝ) * √({_fmt_rat_arg(m2_u)} * {_fmt_rat_arg(a_u)})) ^ 2 := by",
            "        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num",
            f"      nlinarith [Real.sqrt_nonneg ({_fmt_rat_arg(m2_u)} * {_fmt_rat_arg(a_u)} : ℝ)]",
            "    linarith",
        ])

    # Section 4: Manin + FrickeRelation
    lines.extend([
        "",
        "/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/",
        "",
        f"private theorem manin_{tag}_mem : ({manin_target} : ℂ) * ModularForm.L two_pos bridge{tag}.f 1 ∈ (E{tag}Q.baseChange ℂ).periodLattice := by",
        f"  have h1 := manin_mul_L_mem_periodLattice bridge{tag} (p := {mp1}) (by norm_num) (by norm_num) ({ap1}) (by",
        f"    have hT := heckeT_cusp{tag}_prime (ℓ := {mp1}) (by norm_num)",
        f"    have ha : an{tag}.getD {mp1} 0 = {ap1} := by decide",
        f"    rw [qExpansion_cusp{tag}_coeff_eq {mp1} (by norm_num), ha] at hT; exact_mod_cast hT)",
    ])
    if mp2 != mp1:
        lines.extend([
            f"  have h2 := manin_mul_L_mem_periodLattice bridge{tag} (p := {mp2}) (by norm_num) (by norm_num) ({ap2}) (by",
            f"    have hT := heckeT_cusp{tag}_prime (ℓ := {mp2}) (by norm_num)",
            f"    have ha : an{tag}.getD {mp2} 0 = {ap2} := by decide",
            f"    rw [qExpansion_cusp{tag}_coeff_eq {mp2} (by norm_num), ha] at hT; exact_mod_cast hT)",
            f"  have hcomb := Submodule.add_mem _ (Submodule.smul_mem _ ({u_m} : ℤ) h1) (Submodule.smul_mem _ ({v_m} : ℤ) h2)",
            "  simp only [zsmul_eq_mul] at hcomb",
            "  convert hcomb using 1; push_cast; ring",
        ])
    else:
        lines.append("  simpa using h1")
    lines.append("")

    if is_ns:
        x0_t = Fraction(-(1 + 4 * spec.ns_k), 4)
        y0_t = Fraction(1 + 4 * spec.ns_k, 8)
        lines.extend([
            f"theorem L{tag}_re_lt_minimalRealPeriod :",
            f"    (ModularForm.L two_pos cusp{tag} 1).re < E{tag}Q.minimalRealPeriod := by",
            f"  linarith [L{tag}_re_bounds.2, minimalRealPeriod_E{tag}Q_ge]",
            "",
            f"theorem L{tag}_re_lt_three_halves :",
            f"    (2 : ℝ) * (ModularForm.L two_pos cusp{tag} 1).re < (3 : ℝ) * E{tag}Q.minimalRealPeriod := by",
            f"  linarith [L{tag}_re_bounds.1, L{tag}_re_lt_minimalRealPeriod]",
            "",
            f"theorem nonsingular_T0_{tag} : E{tag}Q.toAffine.Nonsingular {_fmt_rat_arg(x0_t)} {_fmt_rat_arg(y0_t)} := by",
            "  rw [Affine.nonsingular_iff, Affine.equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; norm_num",
            "",
            f"def fricke{tag} : bridge{tag}.FrickeRelation (-1) :=",
            f"  frickeRelation_of_two_torsion bridge{tag} frickeEigen_cusp{tag} isGlobalMinimal_E{tag}Q",
            f"    ({disc_proof}) manin_{tag}_mem L{tag}_re_pos L{tag}_re_lt_minimalRealPeriod",
            f"    nonsingular_T0_{tag} (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)",
            "    fun X hX ↦ by",
            f"      have hb2 : (E{tag}Q.b₂ : ℝ) = {_fmt_int_paren(inv['b2'])} := by norm_num [WeierstrassCurve.b₂]",
            f"      have hb4 : (E{tag}Q.b₄ : ℝ) = {_fmt_int_paren(inv['b4'])} := by norm_num [WeierstrassCurve.b₄]",
            f"      have hb6 : (E{tag}Q.b₆ : ℝ) = {_fmt_int_paren(inv['b6'])} := by norm_num [WeierstrassCurve.b₆]",
            "      rw [hb2, hb4, hb6] at hX",
            f"      have hfac : (4 * X + ({inv['b2']} : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX",
            "      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]",
            "      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'",
            "      linarith",
            "",
            f"theorem fricke{tag}_T₀_ne_zero : fricke{tag}.T₀ ≠ 0 := Affine.Point.some_ne_zero _",
            "",
        ])
    else:
        lines.extend([
            f"def fricke{tag} : bridge{tag}.FrickeRelation (-1) :=",
            f"  frickeRelation_of_trivial_torsion bridge{tag} frickeEigen_cusp{tag} (by simpa using manin_{tag}_mem)",
            "",
            f"theorem fricke{tag}_T₀ : fricke{tag}.T₀ = 0 := rfl",
            "",
        ])
        if spec.sha_card == 1 and disc_sign < 0:
            lines.extend([
                f"theorem L{tag}_re_lt_two_minimalRealPeriod :",
                f"    (ModularForm.L two_pos cusp{tag} 1).re < 2 * E{tag}Q.minimalRealPeriod := by",
                f"  linarith [L{tag}_re_bounds.2, minimalRealPeriod_E{tag}Q_ge]",
                "",
            ])
        elif spec.sha_card == 1 and disc_sign > 0:
            lines.extend([
                f"theorem L{tag}_eq_minimalRealPeriod :",
                f"    ModularForm.L two_pos cusp{tag} 1 = (E{tag}Q.minimalRealPeriod : ℂ) := by",
                f"  have hord : addOrderOf fricke{tag}.T₀ = 1 := by rw [fricke{tag}_T₀, addOrderOf_zero]",
                f"  have h := fricke{tag}.two_mul_mul_L_one_eq_of_bounds isGlobalMinimal_E{tag}Q ({disc_proof})",
                "    (a := 1) (b := 3) (k₀ := 2)",
                f"    (by rw [hord]; push_cast; linarith [L{tag}_re_bounds.1, minimalRealPeriod_E{tag}Q_le])",
                f"    (by rw [hord]; push_cast; linarith [L{tag}_re_bounds.2, minimalRealPeriod_E{tag}Q_ge])",
                "    (fun k _ hlo hhi ↦ by",
                "      have h1 : (1 : ℤ) < k := by exact_mod_cast hlo",
                "      have h2 : k < (3 : ℤ) := by exact_mod_cast hhi",
                "      omega)",
                f"  rw [hord, bridge{tag}_f] at h; push_cast at h",
                f"  rw [fricke{tag}.L_one_eq_re]; congr 1; linarith",
                "",
            ])
        elif spec.sha_card == 4 and disc_sign < 0:
            lines.extend([
                f"theorem L{tag}_eq_four_minimalRealPeriod :",
                f"    ModularForm.L two_pos cusp{tag} 1 = ((4 * E{tag}Q.minimalRealPeriod : ℝ) : ℂ) := by",
                f"  obtain ⟨k, _, hk⟩ := fricke{tag}.exists_int_mul_L_one_eq_mul_minimalRealPeriod isGlobalMinimal_E{tag}Q ({disc_proof})",
                f"  rw [fricke{tag}_T₀, addOrderOf_zero, bridge{tag}_f] at hk; push_cast at hk",
                f"  have hΩ := E{tag}Q.minimalRealPeriod_pos",
                f"  have hlo : (3 : ℝ) * E{tag}Q.minimalRealPeriod < (k : ℝ) * E{tag}Q.minimalRealPeriod := by",
                f"    linarith [L{tag}_re_bounds.1, minimalRealPeriod_E{tag}Q_le]",
                f"  have hhi : (k : ℝ) * E{tag}Q.minimalRealPeriod < (5 : ℝ) * E{tag}Q.minimalRealPeriod := by",
                f"    linarith [L{tag}_re_bounds.2, minimalRealPeriod_E{tag}Q_ge]",
                "  have hk1 : (3 : ℤ) < k := by exact_mod_cast lt_of_mul_lt_mul_right hlo hΩ.le",
                "  have hk2 : k < (5 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hhi hΩ.le",
                "  have hk4 : k = 4 := by omega",
                f"  rw [fricke{tag}.L_one_eq_re]; congr 1; rw [hk4] at hk; push_cast at hk; linarith",
                "",
            ])

    lines.extend(["end", "", f"end TauTrack.Level{N}", ""])
    pb = out_dir / f"Bridge{tag}.lean"
    _write(pb, "\n".join(lines))
    return pb


def emit_all_level_modularity(
    out_dir: Path,
    level_data: Dict,
    specs: Sequence[reg.T018Spec],
    mod_by_tag: Dict[str, Dict],
    br_by_tag: Dict[str, Dict],
    only_specs: Optional[Sequence[reg.T018Spec]] = None,
) -> List[Path]:
    """Emit all shared level-N modularity files and per-class Newform/X0/Modularity/Bridge files."""
    N = level_data["N"]
    plan = compute_truncation_plan(level_data, specs, mod_by_tag, br_by_tag)
    written: List[Path] = []
    written.extend(emit_lattices(out_dir, level_data))
    blk_paths, chunks_by_base = emit_blocks(out_dir, level_data)
    written.extend(blk_paths)
    written.extend(emit_theta_files(out_dir, level_data, plan))
    written.extend(emit_eta_cert(out_dir, N, plan))
    target_specs = specs if only_specs is None else only_specs
    for sp in target_specs:
        md = mod_by_tag[sp.tag]
        br = br_by_tag[sp.tag]
        written.extend(emit_newform(out_dir, level_data, sp, md, plan, chunks_by_base))
        written.extend(emit_x0(out_dir, level_data, sp, md))
        written.append(emit_modularity_lean(out_dir, sp, md, br))
        written.append(emit_bridge(out_dir, level_data, sp, md, br))
    return written


