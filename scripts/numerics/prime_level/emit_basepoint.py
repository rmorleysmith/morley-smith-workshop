"""Emit weight-14 CM base-point Lean modules:
  - BaseCert<N>_Raw.lean  (zero-import BoxSlicePure Kronecker check for all 8 wt-14 identities)
  - BaseCert<N>.lean      (Sturm lift to M_14 + CmIdealFourteen.eval_of_cm_ideal_fourteen)
  - BasePoint<N>.lean     (HeegnerPrime, tau1, hlat_top/bot, hconj, yK, heckeBaseOne<N>)
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import common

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


def _cmul_lean(expr: str, c: int) -> str:
    if c >= 0:
        return f"(cert_cmul_pos ({expr}) {c} (Int.natCast_nonneg {c}))"
    return f"(cert_cmul_neg ({expr}) {-c} (Int.natCast_nonneg {-c}))"


def _fold_tree(parts: Sequence[str], combine) -> str:
    """Balanced binary tree fold (depth ceil(log2 n)) to avoid Lean maxRecDepth on 100+ term sums."""
    assert len(parts) > 0
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    return combine(_fold_tree(parts[:mid], combine), _fold_tree(parts[mid:], combine))


def _fmt_int_paren(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def _fmt_rat_arg(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def _pack_ip(B: int, xs: Sequence[int]) -> int:
    acc = 0
    for x in reversed(xs):
        acc = x + B * acc
    return acc


def _pack_dp(B: int, xs: Sequence[int]) -> int:
    acc = 0
    for i in range(len(xs) - 1, -1, -1):
        acc = i * xs[i] + B * acc
    return acc


def _pack_zp(B: int, xs: Sequence[int]) -> int:
    acc = 0
    for x in reversed(xs):
        acc = x + B * acc
    return acc


def _pack_zabs(xs: Sequence[int]) -> int:
    return sum(abs(x) for x in xs)


def _mul_mod(M: int, a: int, b: int) -> int:
    return (a * b) % M


def _pow_mod(M: int, a: int, e: int) -> int:
    res = 1
    for _ in range(e):
        res = (res * a) % M
    return res


def _gen_expr_raw(g: Tuple, N: int, kind: str) -> str:
    if g[0] == "th":
        return f"{'Ec' if kind == 'e' else 'Mc'}_{N} {g[1]}"
    if g[0] == "e4":
        return f"{'Ee4c' if kind == 'e' else 'Me4c'}_{N}"
    if g[0] == "e4N":
        return f"{'Ee4Nc' if kind == 'e' else 'Me4Nc'}_{N}"
    if g[0] == "e6":
        return f"{'Ee6c' if kind == 'e' else 'Me6c'}_{N}"
    if g[0] == "e6N":
        return f"{'Ee6Nc' if kind == 'e' else 'Me6Nc'}_{N}"
    raise ValueError(g)


def _monomial_raw(tup: Tuple, N: int, kind: str) -> str:
    # Handle single generator ("th", i) vs tuple of generators!
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_expr_raw(tup[0], N, kind)
    for g in tup[1:]:
        nxt = _gen_expr_raw(g, N, kind)
        if kind == "e":
            acc = f"mulModP MMc_{N} ({acc}) ({nxt})"
        else:
            acc = f"({acc}) * ({nxt})"
    return acc


def _gen_z(g: Tuple, N: int) -> str:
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


def _gen_cert(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"(cert_thC_{N} (k := {g[1]}) (by decide))"
    if g[0] == "e4":
        return f"cert_e4C_{N}"
    if g[0] == "e4N":
        return f"cert_e4NC_{N}"
    if g[0] == "e6":
        return f"cert_e6C_{N}"
    if g[0] == "e6N":
        return f"cert_e6NC_{N}"
    raise ValueError(g)


def _gen_mf(g: Tuple, N: int) -> str:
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


def _monomial_z(tup: Tuple, N: int) -> str:
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_z(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}) * {_gen_z(g, N)}"
    return acc


def _monomial_cert(tup: Tuple, N: int) -> str:
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_cert(tup[0], N)
    for g in tup[1:]:
        acc = f"cert_mul_modP ({acc}) {_gen_cert(g, N)}"
    return acc


def _monomial_mf(tup: Tuple, N: int, target_wt: int) -> str:
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_mf(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul ({_gen_mf(g, N)})"
    if len(tup) == 1:
        return acc
    return f"ModularForm.mcast (by norm_num) ({acc})"


def _add_t(a: Sequence[int], b: Sequence[int], K: int) -> List[int]:
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(K)]


def _sub_t(a: Sequence[int], b: Sequence[int], K: int) -> List[int]:
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(K)]


def _scale_t(c: int, a: Sequence[int], K: int) -> List[int]:
    return [c * (a[i] if i < len(a) else 0) for i in range(K)]


def _mul_t(a: Sequence[int], b: Sequence[int], K: int) -> List[int]:
    out = [0] * K
    la, lb = min(len(a), K), min(len(b), K)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, K - i)
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def _pow_t(a: Sequence[int], e: int, K: int) -> List[int]:
    res = [1] + [0] * (K - 1) if K > 0 else []
    for _ in range(e):
        res = _mul_t(res, a, K)
    return res


def _shift_t(a: Sequence[int], d: int, K: int) -> List[int]:
    if K <= d:
        return [0] * K
    return [0] * d + [a[i] if i < len(a) else 0 for i in range(K - d)]


def _gen_tabC_val(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"thC_val_{N}_{g[1]}"
    if g[0] == "e4":
        return f"e4C_val_{N}"
    if g[0] == "e4N":
        return f"e4NC_val_{N}"
    if g[0] == "e6":
        return f"e6C_val_{N}"
    if g[0] == "e6N":
        return f"e6NC_val_{N}"
    raise ValueError(g)


def _monomial_tabC(tup: Tuple, N: int, K: int) -> str:
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_tabC_val(tup[0], N)
    for g in tup[1:]:
        acc = f"mulT {K} ({acc}) {_gen_tabC_val(g, N)}"
    return acc


def _gen_tcertC(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"tcert_thC_{N}_{g[1]}"
    if g[0] == "e4":
        return f"tcert_e4C_{N}"
    if g[0] == "e4N":
        return f"tcert_e4NC_{N}"
    if g[0] == "e6":
        return f"tcert_e6C_{N}"
    if g[0] == "e6N":
        return f"tcert_e6NC_{N}"
    raise ValueError(g)


def _monomial_tcertC(tup: Tuple, N: int) -> str:
    if isinstance(tup[0], str):
        tup = (tup,)
    acc = _gen_tcertC(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul {_gen_tcertC(g, N)}"
    return acc


def _emit_base_cert_polytrunc(
    out_dir: Path,
    data: Dict,
    fg: Dict,
    cm: Dict,
    cm14: Dict,
    act10: List[int],
    act8: List[int],
    act2: List[int],
    f_nz: List[Tuple[int, int]],
    g_nz: List[Tuple[int, int]],
    active_fg: List[int],
    th_c: List[List[int]],
    e4_c: List[int],
    e4N_c: List[int],
    e6_c: List[int],
    e6N_c: List[int],
    pent_c: List[int],
    de4_c: List[int],
    de4N_c: List[int],
) -> List[Path]:
    """Emit per-target split `PolyTruncPure`/`PolyTruncBridge` weight-14 CM certificates.

    Emits:
      - BaseCert<N>_Mon_Raw.lean  (shared literals & monomial defs)
      - BaseCert<N>_{F,G,phi,H}_Raw.lean  (per-target factored `allZeroT` kernel checks)
      - BaseCert<N>_Mon.lean      (shared `TCert`s & `qExpansion` maps)
      - BaseCert<N>_{F,G,phi,H}.lean  (per-target Sturm & `cm_eval_<N>_<k>`)
      - BaseCert<N>.lean          (umbrella importing all 4 targets)
    """
    spec = data["spec"]
    N = data["N"]
    M_cm = data["M_cm"]
    K_cm = M_cm + 1
    wt = fg["wt"]
    d_K, t_K, j0 = cm["d_K"], cm["t_K"], cm["j0"]
    p40, p41 = cm["pi4"]
    p60, p61 = cm["pi6"]
    dp41 = d_K * p41
    dp61 = d_K * p61
    p4_im = p40 + t_K * p41
    p6_im = p60 + t_K * p61
    b10_tags = cm14["b10_tags"]
    b8_tags = cm14["b8_tags"]
    b2_tags = cm14["b2_tags"]
    decomps = cm14["decomps"]
    nf_terms = data["nf_terms"]
    t_names = ["F", "G", "phi", "H"]
    uses_de4 = (wt == 4) and any(fg["basis_tags"][bi][0] == "e4" for bi in active_fg)
    uses_de4N = (wt == 4) and any(fg["basis_tags"][bi][0] == "e4N" for bi in active_fg)

    # Collect used lattices and differentiated lattices
    used_cm_lats = set()
    diff_cm_lats = set()
    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            used_cm_lats.add(tag[1])
            diff_cm_lats.add(tag[1])
        elif tag[0] == "pair":
            used_cm_lats.add(tag[1])
            used_cm_lats.add(tag[2])
            diff_cm_lats.add(tag[1])
            diff_cm_lats.add(tag[2])
    for idx, _ in nf_terms:
        used_cm_lats.add(idx)
    for act_list, tags in [(act10, b10_tags), (act8, b8_tags), (act2, b2_tags)]:
        for i in act_list:
            tup = tags[i]
            gtup = (tup,) if isinstance(tup[0], str) else tup
            for g in gtup:
                if g[0] == "th":
                    used_cm_lats.add(g[1])

    # Compute all truncated power series in Python & verify all 8 identities!
    dth_c = {k: [i * th_c[k][i] for i in range(K_cm)] for k in sorted(diff_cm_lats)}
    e4_2_c = _mul_t(e4_c, e4_c, K_cm)
    e4_3_c = _mul_t(e4_2_c, e4_c, K_cm)
    e4e6_c = _mul_t(e4_c, e6_c, K_cm)
    e42e6_c = _mul_t(e4_2_c, e6_c, K_cm)
    p2_c = _mul_t(pent_c, pent_c, K_cm)
    p4_c = _mul_t(p2_c, p2_c, K_cm)
    p8_c = _mul_t(p4_c, p4_c, K_cm)
    p12_c = _mul_t(p8_c, p4_c, K_cm)
    p24_c = _mul_t(p12_c, p12_c, K_cm)
    del_c = _shift_t(p24_c, 1, K_cm)
    zdel_c = _sub_t(e4_3_c, _scale_t(j0, del_c, K_cm), K_cm)

    e4_sub_p40_c = _sub_t(e4_c, _scale_t(p40, e4N_c, K_cm), K_cm)
    dp41_e4N_c = _scale_t(dp41, e4N_c, K_cm)
    e6_sub_p60_c = _sub_t(e6_c, _scale_t(p60, e6N_c, K_cm), K_cm)
    dp61_e6N_c = _scale_t(dp61, e6N_c, K_cm)
    e4_sub_p4im_c = _sub_t(e4_c, _scale_t(p4_im, e4N_c, K_cm), K_cm)
    p41_e4N_c = _scale_t(p41, e4N_c, K_cm)
    e6_sub_p6im_c = _sub_t(e6_c, _scale_t(p6_im, e6N_c, K_cm), K_cm)
    p61_e6N_c = _scale_t(p61, e6N_c, K_cm)

    fg_b_c: Dict[int, List[int]] = {}
    dfg_b_c: Dict[int, List[int]] = {}
    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            fg_b_c[bi] = th_c[tag[1]]
            dfg_b_c[bi] = dth_c[tag[1]]
        elif tag[0] == "e4":
            fg_b_c[bi] = e4_c
            dfg_b_c[bi] = de4_c
        elif tag[0] == "e4N":
            fg_b_c[bi] = e4N_c
            dfg_b_c[bi] = de4N_c
        else:
            i, j = tag[1], tag[2]
            fg_b_c[bi] = _mul_t(th_c[i], th_c[j], K_cm)
            dfg_b_c[bi] = _add_t(_mul_t(dth_c[i], th_c[j], K_cm), _mul_t(th_c[i], dth_c[j], K_cm), K_cm)

    def _lin_fg(pairs, tbl) -> List[int]:
        acc = [0] * K_cm
        for c, bi in pairs:
            acc = _add_t(acc, _scale_t(c, tbl[bi], K_cm), K_cm)
        return acc

    F_c = _lin_fg(f_nz, fg_b_c)
    G_c = _lin_fg(g_nz, fg_b_c)
    dF_c = _lin_fg(f_nz, dfg_b_c)
    dG_c = _lin_fg(g_nz, dfg_b_c)
    Phi_c = [0] * K_cm
    for idx, c in nf_terms:
        Phi_c = _add_t(Phi_c, _scale_t(c, th_c[idx], K_cm), K_cm)
    H_c = _sub_t(_mul_t(F_c, dG_c, K_cm), _mul_t(G_c, dF_c, K_cm), K_cm)
    targ_c = {
        "F": _mul_t(F_c, e4e6_c if wt == 4 else e4_3_c, K_cm),
        "G": _mul_t(G_c, e4e6_c if wt == 4 else e4_3_c, K_cm),
        "phi": _mul_t(Phi_c, e4_3_c, K_cm),
        "H": _mul_t(H_c, e4_c if wt == 4 else e4_2_c, K_cm),
    }

    def _t_gen_c(g: Tuple) -> List[int]:
        if g[0] == "th":
            return th_c[g[1]]
        if g[0] == "e4":
            return e4_c
        if g[0] == "e4N":
            return e4N_c
        if g[0] == "e6":
            return e6_c
        if g[0] == "e6N":
            return e6N_c
        raise ValueError(g)

    def _t_mon_c(tup: Tuple) -> List[int]:
        if isinstance(tup[0], str):
            tup = (tup,)
        res = _t_gen_c(tup[0])
        for g in tup[1:]:
            res = _mul_t(res, _t_gen_c(g), K_cm)
        return res

    mon10_c = {i: _t_mon_c(b10_tags[i]) for i in act10}
    mon8_c = {i: _t_mon_c(b8_tags[i]) for i in act8}
    mon2_c = {i: _t_mon_c(b2_tags[i]) for i in act2}

    def _comb_mon_c(pairs, tbl) -> List[int]:
        acc = [0] * K_cm
        for i, v in pairs:
            acc = _add_t(acc, _scale_t(v, tbl[i], K_cm), K_cm)
        return acc

    for k in t_names:
        d = decomps[k]
        a10 = _comb_mon_c(d["A10"], mon10_c)
        a11 = _comb_mon_c(d["A11"], mon10_c)
        a20 = _comb_mon_c(d["A20"], mon8_c)
        a21 = _comb_mon_c(d["A21"], mon8_c)
        a30 = _comb_mon_c(d["A30"], mon2_c)
        a31 = _comb_mon_c(d["A31"], mon2_c)
        re_v = _sub_t(
            _scale_t(d["D"], targ_c[k], K_cm),
            _add_t(
                _add_t(
                    _add_t(
                        _scale_t(d["c0"], e42e6_c, K_cm),
                        _sub_t(_mul_t(a10, e4_sub_p40_c, K_cm), _mul_t(a11, dp41_e4N_c, K_cm), K_cm),
                        K_cm,
                    ),
                    _sub_t(_mul_t(a20, e6_sub_p60_c, K_cm), _mul_t(a21, dp61_e6N_c, K_cm), K_cm),
                    K_cm,
                ),
                _mul_t(a30, zdel_c, K_cm),
                K_cm,
            ),
            K_cm,
        )
        im_v = _add_t(
            _add_t(
                _add_t(
                    _scale_t(d["c1"], e42e6_c, K_cm),
                    _sub_t(_mul_t(a11, e4_sub_p4im_c, K_cm), _mul_t(a10, p41_e4N_c, K_cm), K_cm),
                    K_cm,
                ),
                _sub_t(_mul_t(a21, e6_sub_p6im_c, K_cm), _mul_t(a20, p61_e6N_c, K_cm), K_cm),
                K_cm,
            ),
            _mul_t(a31, zdel_c, K_cm),
            K_cm,
        )
        assert all(x == 0 for x in re_v), f"PolyTrunc CM Re check FAILED for N={N} {k}"
        assert all(x == 0 for x in im_v), f"PolyTrunc CM Im check FAILED for N={N} {k}"

    written: List[Path] = []

    # --- 1. Emit BaseCert<N>_Mon_Raw.lean ---
    mrlines = [
        HEADER,
        "import TauTrack.HeegnerDenom.PolyTruncPure",
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        "",
        "/-!",
        f"# Shared zero-import `PolyTruncPure` tables for weight-14 CM ideal of `{spec.label}` (Sturm {M_cm})",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure",
        "",
        f"def shC_{N} (k : Nat) : List Nat := (sh{N} k).take {K_cm}",
        "",
    ]
    for k in sorted(used_cm_lats):
        mrlines.append(f"def thC_val_{N}_{k} : List Int := {common.fmt_list_int(th_c[k])}")
        mrlines.append(f"theorem thC_{N}_{k}_eq : eqTruncT {K_cm} (ofNatList (shC_{N} {k})) thC_val_{N}_{k} = true := by decide +kernel")
    for k in sorted(diff_cm_lats):
        mrlines.append(f"def dthC_val_{N}_{k} : List Int := {common.fmt_list_int(dth_c[k])}")
        mrlines.append(f"theorem dthC_{N}_{k}_eq : eqTruncT {K_cm} (thetaT {K_cm} thC_val_{N}_{k}) dthC_val_{N}_{k} = true := by decide +kernel")
    mrlines.append("")
    base_tabs = [
        ("e4C", e4_c, f"e4Tab{N}"),
        ("e4NC", e4N_c, f"e4NTab{N}"),
        ("e6C", e6_c, f"e6Tab{N}"),
        ("e6NC", e6N_c, f"e6NTab{N}"),
        ("pentC", pent_c, f"pentTab{N}"),
    ]
    if uses_de4:
        base_tabs.append(("de4C", de4_c, f"de4Tab{N}"))
    if uses_de4N:
        base_tabs.append(("de4NC", de4N_c, f"de4NTab{N}"))
    for nm, arr, tab in base_tabs:
        mrlines.append(f"def {nm}_val_{N} : List Int := {common.fmt_list_int(arr)}")
        mrlines.append(f"theorem {nm}_{N}_eq : eqTruncT {K_cm} ({tab}.take {K_cm}) {nm}_val_{N} = true := by decide +kernel")

    mrlines.extend([
        "",
        f"def tabE4_2C_val_{N} : List Int := {common.fmt_list_int(e4_2_c)}",
        f"theorem tabE4_2C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} e4C_val_{N} e4C_val_{N}) tabE4_2C_val_{N} = true := by decide +kernel",
        f"def tabE4_3C_val_{N} : List Int := {common.fmt_list_int(e4_3_c)}",
        f"theorem tabE4_3C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabE4_2C_val_{N} e4C_val_{N}) tabE4_3C_val_{N} = true := by decide +kernel",
        f"def tabE4E6C_val_{N} : List Int := {common.fmt_list_int(e4e6_c)}",
        f"theorem tabE4E6C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} e4C_val_{N} e6C_val_{N}) tabE4E6C_val_{N} = true := by decide +kernel",
        f"def tabE42E6C_val_{N} : List Int := {common.fmt_list_int(e42e6_c)}",
        f"theorem tabE42E6C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabE4_2C_val_{N} e6C_val_{N}) tabE42E6C_val_{N} = true := by decide +kernel",
        f"def tabP2C_val_{N} : List Int := {common.fmt_list_int(p2_c)}",
        f"theorem tabP2C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} pentC_val_{N} pentC_val_{N}) tabP2C_val_{N} = true := by decide +kernel",
        f"def tabP4C_val_{N} : List Int := {common.fmt_list_int(p4_c)}",
        f"theorem tabP4C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabP2C_val_{N} tabP2C_val_{N}) tabP4C_val_{N} = true := by decide +kernel",
        f"def tabP8C_val_{N} : List Int := {common.fmt_list_int(p8_c)}",
        f"theorem tabP8C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabP4C_val_{N} tabP4C_val_{N}) tabP8C_val_{N} = true := by decide +kernel",
        f"def tabP12C_val_{N} : List Int := {common.fmt_list_int(p12_c)}",
        f"theorem tabP12C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabP8C_val_{N} tabP4C_val_{N}) tabP12C_val_{N} = true := by decide +kernel",
        f"def tabP24C_val_{N} : List Int := {common.fmt_list_int(p24_c)}",
        f"theorem tabP24C_{N}_eq : eqTruncT {K_cm} (mulT {K_cm} tabP12C_val_{N} tabP12C_val_{N}) tabP24C_val_{N} = true := by decide +kernel",
        f"def tabDelC_val_{N} : List Int := {common.fmt_list_int(del_c)}",
        f"theorem tabDelC_{N}_eq : eqTruncT {K_cm} (shiftT {K_cm} 1 tabP24C_val_{N}) tabDelC_val_{N} = true := by decide +kernel",
        f"def tabZDelC_val_{N} : List Int := {common.fmt_list_int(zdel_c)}",
        f"theorem tabZDelC_{N}_eq : eqTruncT {K_cm} (subT {K_cm} tabE4_3C_val_{N} (scaleT ({j0}) {K_cm} tabDelC_val_{N})) tabZDelC_val_{N} = true := by decide +kernel",
        "",
        "-- Pre-factored right-operand concrete tables so each A_{ij} is evaluated ONCE",
        f"def tabE4SubP40_{N} : List Int := {common.fmt_list_int(e4_sub_p40_c)}",
        f"theorem tabE4SubP40_{N}_eq : eqTruncT {K_cm} (subT {K_cm} e4C_val_{N} (scaleT ({p40}) {K_cm} e4NC_val_{N})) tabE4SubP40_{N} = true := by decide +kernel",
        f"def tabDp41E4N_{N} : List Int := {common.fmt_list_int(dp41_e4N_c)}",
        f"theorem tabDp41E4N_{N}_eq : eqTruncT {K_cm} (scaleT ({dp41}) {K_cm} e4NC_val_{N}) tabDp41E4N_{N} = true := by decide +kernel",
        f"def tabE6SubP60_{N} : List Int := {common.fmt_list_int(e6_sub_p60_c)}",
        f"theorem tabE6SubP60_{N}_eq : eqTruncT {K_cm} (subT {K_cm} e6C_val_{N} (scaleT ({p60}) {K_cm} e6NC_val_{N})) tabE6SubP60_{N} = true := by decide +kernel",
        f"def tabDp61E6N_{N} : List Int := {common.fmt_list_int(dp61_e6N_c)}",
        f"theorem tabDp61E6N_{N}_eq : eqTruncT {K_cm} (scaleT ({dp61}) {K_cm} e6NC_val_{N}) tabDp61E6N_{N} = true := by decide +kernel",
        f"def tabE4SubP4im_{N} : List Int := {common.fmt_list_int(e4_sub_p4im_c)}",
        f"theorem tabE4SubP4im_{N}_eq : eqTruncT {K_cm} (subT {K_cm} e4C_val_{N} (scaleT ({p4_im}) {K_cm} e4NC_val_{N})) tabE4SubP4im_{N} = true := by decide +kernel",
        f"def tabP41E4N_{N} : List Int := {common.fmt_list_int(p41_e4N_c)}",
        f"theorem tabP41E4N_{N}_eq : eqTruncT {K_cm} (scaleT ({p41}) {K_cm} e4NC_val_{N}) tabP41E4N_{N} = true := by decide +kernel",
        f"def tabE6SubP6im_{N} : List Int := {common.fmt_list_int(e6_sub_p6im_c)}",
        f"theorem tabE6SubP6im_{N}_eq : eqTruncT {K_cm} (subT {K_cm} e6C_val_{N} (scaleT ({p6_im}) {K_cm} e6NC_val_{N})) tabE6SubP6im_{N} = true := by decide +kernel",
        f"def tabP61E6N_{N} : List Int := {common.fmt_list_int(p61_e6N_c)}",
        f"theorem tabP61E6N_{N}_eq : eqTruncT {K_cm} (scaleT ({p61}) {K_cm} e6NC_val_{N}) tabP61E6N_{N} = true := by decide +kernel",
        "",
    ])

    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            i = tag[1]
            mrlines.append(f"def tabFgC_{N}_{bi} : List Int := thC_val_{N}_{i}")
            mrlines.append(f"def tabDFgC_{N}_{bi} : List Int := dthC_val_{N}_{i}")
        elif tag[0] == "e4":
            mrlines.append(f"def tabFgC_{N}_{bi} : List Int := e4C_val_{N}")
            mrlines.append(f"def tabDFgC_{N}_{bi} : List Int := de4C_val_{N}")
        elif tag[0] == "e4N":
            mrlines.append(f"def tabFgC_{N}_{bi} : List Int := e4NC_val_{N}")
            mrlines.append(f"def tabDFgC_{N}_{bi} : List Int := de4NC_val_{N}")
        else:
            i, j = tag[1], tag[2]
            mrlines.append(f"def tabFgC_{N}_{bi} : List Int := {common.fmt_list_int(fg_b_c[bi])}")
            mrlines.append(f"theorem tabFgC_{N}_{bi}_eq : eqTruncT {K_cm} (mulT {K_cm} thC_val_{N}_{i} thC_val_{N}_{j}) tabFgC_{N}_{bi} = true := by decide +kernel")
            mrlines.append(f"def tabDFgC_{N}_{bi} : List Int := {common.fmt_list_int(dfg_b_c[bi])}")
            mrlines.append(f"theorem tabDFgC_{N}_{bi}_eq : eqTruncT {K_cm} (addT {K_cm} (mulT {K_cm} dthC_val_{N}_{i} thC_val_{N}_{j}) (mulT {K_cm} thC_val_{N}_{i} dthC_val_{N}_{j})) tabDFgC_{N}_{bi} = true := by decide +kernel")

    def _fold_addT_cm(ps: Sequence[str]) -> str:
        acc = ps[0]
        for p in ps[1:]:
            acc = f"addT {K_cm} ({acc}) ({p})"
        return acc

    mrlines.extend([
        "",
        f"def tabFc_expr_{N} : List Int := {_fold_addT_cm([f'scaleT ({c}) {K_cm} tabFgC_{N}_{bi}' for c, bi in f_nz])}",
        f"def tabFc_val_{N} : List Int := {common.fmt_list_int(F_c)}",
        f"theorem tabFc_{N}_eq : eqTruncT {K_cm} tabFc_expr_{N} tabFc_val_{N} = true := by decide +kernel",
        f"def tabGc_expr_{N} : List Int := {_fold_addT_cm([f'scaleT ({c}) {K_cm} tabFgC_{N}_{bi}' for c, bi in g_nz])}",
        f"def tabGc_val_{N} : List Int := {common.fmt_list_int(G_c)}",
        f"theorem tabGc_{N}_eq : eqTruncT {K_cm} tabGc_expr_{N} tabGc_val_{N} = true := by decide +kernel",
        f"def tabDFc_expr_{N} : List Int := {_fold_addT_cm([f'scaleT ({c}) {K_cm} tabDFgC_{N}_{bi}' for c, bi in f_nz])}",
        f"def tabDFc_val_{N} : List Int := {common.fmt_list_int(dF_c)}",
        f"theorem tabDFc_{N}_eq : eqTruncT {K_cm} tabDFc_expr_{N} tabDFc_val_{N} = true := by decide +kernel",
        f"def tabDGc_expr_{N} : List Int := {_fold_addT_cm([f'scaleT ({c}) {K_cm} tabDFgC_{N}_{bi}' for c, bi in g_nz])}",
        f"def tabDGc_val_{N} : List Int := {common.fmt_list_int(dG_c)}",
        f"theorem tabDGc_{N}_eq : eqTruncT {K_cm} tabDGc_expr_{N} tabDGc_val_{N} = true := by decide +kernel",
        f"def tabPhic_expr_{N} : List Int := {_fold_addT_cm([f'scaleT ({c}) {K_cm} thC_val_{N}_{idx}' for idx, c in nf_terms])}",
        f"def tabPhic_val_{N} : List Int := {common.fmt_list_int(Phi_c)}",
        f"theorem tabPhic_{N}_eq : eqTruncT {K_cm} tabPhic_expr_{N} tabPhic_val_{N} = true := by decide +kernel",
        f"def tabHc_val_{N} : List Int := {common.fmt_list_int(H_c)}",
        f"theorem tabHc_{N}_eq : eqTruncT {K_cm} (subT {K_cm} (mulT {K_cm} tabFc_val_{N} tabDGc_val_{N}) (mulT {K_cm} tabGc_val_{N} tabDFc_val_{N})) tabHc_val_{N} = true := by decide +kernel",
        "",
    ])
    targ_mul_rhs = {
        "F": (f"tabFc_val_{N}", f"tabE4E6C_val_{N}" if wt == 4 else f"tabE4_3C_val_{N}"),
        "G": (f"tabGc_val_{N}", f"tabE4E6C_val_{N}" if wt == 4 else f"tabE4_3C_val_{N}"),
        "phi": (f"tabPhic_val_{N}", f"tabE4_3C_val_{N}"),
        "H": (f"tabHc_val_{N}", f"e4C_val_{N}" if wt == 4 else f"tabE4_2C_val_{N}"),
    }
    for k in t_names:
        lhs_t, rhs_t = targ_mul_rhs[k]
        mrlines.append(f"def tabTarg_{N}_{k}_val : List Int := {common.fmt_list_int(targ_c[k])}")
        mrlines.append(f"theorem tabTarg_{N}_{k}_eq : eqTruncT {K_cm} (mulT {K_cm} {lhs_t} {rhs_t}) tabTarg_{N}_{k}_val = true := by decide +kernel")
    mrlines.extend(["", f"end TauTrack.Level{N}", ""])
    p_base_raw = out_dir / f"BaseCert{N}_Base_Raw.lean"
    _write(p_base_raw, "\n".join(mrlines))
    written.append(p_base_raw)

    # --- 1b. Emit chunked monomial checkpoint files BaseCert<N>_{M10,M8}_<c>_Raw.lean ---
    chunk_sz = 40
    mon_raw_imports: List[str] = [f"TauTrack.Level{N}.BaseCert{N}_Base_Raw"]
    for wpref, act_list, tags, mon_tbl in [
        ("M10", act10, b10_tags, mon10_c),
        ("M8", act8, b8_tags, mon8_c),
    ]:
        chunks = [act_list[pos : pos + chunk_sz] for pos in range(0, len(act_list), chunk_sz)]
        for ci, idxs in enumerate(chunks):
            cl = [
                HEADER,
                f"import TauTrack.Level{N}.BaseCert{N}_Base_Raw",
                "",
                "/-!",
                f"# Zero-import `PolyTruncPure` {wpref} monomials (chunk {ci}) for `{spec.label}`",
                "-/",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.PolyTruncPure",
                "",
            ]
            for i in idxs:
                cl.append(f"def tab{wpref}_expr_{N}_{i} : List Int := {_monomial_tabC(tags[i], N, K_cm)}")
                cl.append(f"def tab{wpref}_{N}_{i} : List Int := {common.fmt_list_int(mon_tbl[i])}")
                cl.append(f"theorem tab{wpref}_{N}_{i}_eq : eqTruncT {K_cm} tab{wpref}_expr_{N}_{i} tab{wpref}_{N}_{i} = true := by decide +kernel")
            cl.extend(["", f"end TauTrack.Level{N}", ""])
            p_mc = out_dir / f"BaseCert{N}_{wpref}_{ci}_Raw.lean"
            _write(p_mc, "\n".join(cl))
            written.append(p_mc)
            mon_raw_imports.append(f"TauTrack.Level{N}.BaseCert{N}_{wpref}_{ci}_Raw")

    # --- 1c. Emit umbrella BaseCert<N>_Mon_Raw.lean (imports Base + M10/M8 chunks + M2 aliases) ---
    u_mon_raw = [
        HEADER,
        *[f"import {imp}" for imp in mon_raw_imports],
        "",
        "/-!",
        f"# Shared zero-import `PolyTruncPure` monomial tables for `{spec.label}` (Sturm {M_cm})",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure",
        "",
    ]
    for i in act2:
        u_mon_raw.append(f"def tabM2_{N}_{i} : List Int := {_monomial_tabC(b2_tags[i], N, K_cm)}")
    u_mon_raw.extend(["", f"end TauTrack.Level{N}", ""])
    p_mon_raw = out_dir / f"BaseCert{N}_Mon_Raw.lean"
    _write(p_mon_raw, "\n".join(u_mon_raw))
    written.append(p_mon_raw)

    # --- 2. Emit BaseCert<N>_{F,G,phi,H}_Raw.lean ---
    def _tree_a_tab(pairs, wpref: str) -> str:
        if not pairs:
            return "[]"
        parts = [f"scaleT ({v}) {K_cm} tab{wpref}_{N}_{i}" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"addT {K_cm} ({a}) ({b})")

    for k in t_names:
        d = decomps[k]
        krlines = [
            HEADER,
            f"import TauTrack.Level{N}.BaseCert{N}_Mon_Raw",
            "",
            "/-!",
            f"# Zero-import `PolyTruncPure` weight-14 CM check for `{spec.label}` target `{k}` (Sturm {M_cm})",
            "-/",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "",
        ]
        for fld, wpref, mon_tbl in [
            ("A10", "M10", mon10_c),
            ("A11", "M10", mon10_c),
            ("A20", "M8", mon8_c),
            ("A21", "M8", mon8_c),
        ]:
            if d[fld]:
                val = _comb_mon_c(d[fld], mon_tbl)
                krlines.append(f"def tab{fld}_expr_{N}_{k} : List Int := {_tree_a_tab(d[fld], wpref)}")
                krlines.append(f"def tab{fld}_{N}_{k} : List Int := {common.fmt_list_int(val)}")
                krlines.append("set_option maxRecDepth 200000 in")
                krlines.append(
                    f"theorem tab{fld}_{N}_{k}_eq : eqTruncT {K_cm} tab{fld}_expr_{N}_{k} tab{fld}_{N}_{k} = true := by decide +kernel"
                )
            else:
                krlines.append(f"def tab{fld}_{N}_{k} : List Int := []")
        for fld, wpref in [("A30", "M2"), ("A31", "M2")]:
            krlines.append(f"def tab{fld}_{N}_{k} : List Int := {_tree_a_tab(d[fld], wpref)}")
        krlines.extend([
            "",
            f"def tabRe_{N}_{k} : List Int :=",
            f"  subT {K_cm} (scaleT ({d['D']}) {K_cm} tabTarg_{N}_{k}_val)",
            f"    (addT {K_cm} (addT {K_cm} (addT {K_cm}",
            f"      (scaleT ({d['c0']}) {K_cm} tabE42E6C_val_{N})",
            f"      (subT {K_cm} (mulT {K_cm} tabA10_{N}_{k} tabE4SubP40_{N}) (mulT {K_cm} tabA11_{N}_{k} tabDp41E4N_{N})))",
            f"      (subT {K_cm} (mulT {K_cm} tabA20_{N}_{k} tabE6SubP60_{N}) (mulT {K_cm} tabA21_{N}_{k} tabDp61E6N_{N})))",
            f"      (mulT {K_cm} tabA30_{N}_{k} tabZDelC_val_{N}))",
            "",
            f"def tabIm_{N}_{k} : List Int :=",
            f"  addT {K_cm} (addT {K_cm} (addT {K_cm}",
            f"    (scaleT ({d['c1']}) {K_cm} tabE42E6C_val_{N})",
            f"    (subT {K_cm} (mulT {K_cm} tabA11_{N}_{k} tabE4SubP4im_{N}) (mulT {K_cm} tabA10_{N}_{k} tabP41E4N_{N})))",
            f"    (subT {K_cm} (mulT {K_cm} tabA21_{N}_{k} tabE6SubP6im_{N}) (mulT {K_cm} tabA20_{N}_{k} tabP61E6N_{N})))",
            f"    (mulT {K_cm} tabA31_{N}_{k} tabZDelC_val_{N})",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem re_{N}_{k}_zero : allZeroT {K_cm} tabRe_{N}_{k} = true := by decide +kernel",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem im_{N}_{k}_zero : allZeroT {K_cm} tabIm_{N}_{k} = true := by decide +kernel",
            "",
            f"end TauTrack.Level{N}",
            "",
        ])
        pk_raw = out_dir / f"BaseCert{N}_{k}_Raw.lean"
        _write(pk_raw, "\n".join(krlines))
        written.append(pk_raw)

    # --- 3. Emit BaseCert<N>_Mon.lean ---
    mlines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{N}",
        f"import TauTrack.Level{N}.EtaCert{N}",
        f"import TauTrack.Level{N}.BaseCert{N}_Mon_Raw",
        "import TauTrack.HeegnerDenom.PolyTruncBridge",
        "import TauTrack.HeegnerDenom.CmIdealFourteen",
        "",
        "/-!",
        f"# Shared `TCert` certificates and `q`-expansion maps for weight-14 CM ideal of `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open PowerSeries",
        "open scoped MatrixGroups",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam",
        "open TauTrack.BSDLadder.X0ThirtySeven (zN zT)",
        "open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
        "open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.CmIdealFourteen",
        "open TauTrack.HeegnerBridge.Instances",
        "",
        f"private theorem fact_prime_{N}_cm_mon : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_{N}_cm_mon",
        "",
        f"private theorem agree_thC_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    AgreeTo {M_cm} (thetaZ (lat{N} k)) (zN (shC_{N} k)) := fun n hn ↦ by",
        f"  have htake (l : List ℕ) : zN (l.take {K_cm}) n = zN l n := by",
        f"    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {K_cm})]",
        f"  simpa [shC_{N}, htake] using agree{N}_sturm k hk n (by omega)",
        "",
    ]
    for k in sorted(used_cm_lats):
        mlines.append(
            f"theorem tcert_thC_{N}_{k} : TCert {M_cm} (thetaZ g{N}_{k}) thC_val_{N}_{k} := "
            f"(TCert.of_agreeTo_zN (agree_thC_{N} (k := {k}) (by decide))).congr thC_{N}_{k}_eq"
        )
    for k in sorted(diff_cm_lats):
        mlines.append(
            f"theorem tcert_dthC_{N}_{k} : TCert {M_cm} (Szpiro.Cartier.theta (thetaZ g{N}_{k})) dthC_val_{N}_{k} := "
            f"(tcert_thC_{N}_{k}.theta).congr dthC_{N}_{k}_eq"
        )
    mlines.append("")

    base_certs = [
        ("e4", "e4Z", f"agreeZ_e4_{N}", f"e4Tab{N}"),
        ("e4N", f"e4NZ {N}", f"agreeZ_e4N_{N}", f"e4NTab{N}"),
        ("e6", "e6Z", f"agreeZ_e6_{N}", f"e6Tab{N}"),
        ("e6N", f"e6NZ {N}", f"agreeZ_e6N_{N}", f"e6NTab{N}"),
        ("pent", "PowerSeries.pentagonalSeries ℤ", f"agreeZ_pent{N}", f"pentTab{N}"),
    ]
    if uses_de4:
        base_certs.append(("de4", "Szpiro.Cartier.theta e4Z", f"agreeZ_de4_{N}", f"de4Tab{N}"))
    if uses_de4N:
        base_certs.append(("de4N", f"Szpiro.Cartier.theta (e4NZ {N})", f"agreeZ_de4N_{N}", f"de4NTab{N}"))
    for nm, ser, agree_thm, tab in base_certs:
        mlines.extend([
            f"theorem tcert_{nm}C_{N} : TCert {M_cm} ({ser}) {nm}C_val_{N} :=",
            f"  (TCert.of_agreeTo_zT (fun n hn ↦ by",
            f"    have htake : zT ({tab}.take {K_cm}) n = zT {tab} n := by",
            f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {K_cm})]",
            f"    simpa [htake] using {agree_thm} n (by omega))).congr {nm}C_{N}_eq",
        ])

    mlines.extend([
        "",
        f"def E4_2Z_{N} : ℤ⟦X⟧ := e4Z * e4Z",
        f"def E4_3Z_{N} : ℤ⟦X⟧ := E4_2Z_{N} * e4Z",
        f"def E4E6Z_{N} : ℤ⟦X⟧ := e4Z * e6Z",
        f"def E42E6Z_{N} : ℤ⟦X⟧ := E4_2Z_{N} * e6Z",
        f"def ZDelZ_{N} : ℤ⟦X⟧ := E4_3Z_{N} - C {_fmt_int_paren(j0)} * deltaZ",
        "",
        f"def E4_2MF_{N} : ModularForm (Γ {N}) 8 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e4Form {N}))",
        f"def E4_3MF_{N} : ModularForm (Γ {N}) 12 := ModularForm.mcast (by norm_num) (E4_2MF_{N}.mul (e4Form {N}))",
        f"def E4E6MF_{N} : ModularForm (Γ {N}) 10 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e6Form {N}))",
        f"def E42E6MF_{N} : ModularForm (Γ {N}) 14 := ModularForm.mcast (by norm_num) (E4_2MF_{N}.mul (e6Form {N}))",
        f"def ZDelMF_{N} : ModularForm (Γ {N}) 12 := E4_3MF_{N} - ({_fmt_int_paren(j0)} : ℂ) • deltaFormN {N}",
        "",
        f"theorem tcert_E4_2C_{N} : TCert {M_cm} E4_2Z_{N} tabE4_2C_val_{N} := (tcert_e4C_{N}.mul tcert_e4C_{N}).congr tabE4_2C_{N}_eq",
        f"theorem tcert_E4_3C_{N} : TCert {M_cm} E4_3Z_{N} tabE4_3C_val_{N} := (tcert_E4_2C_{N}.mul tcert_e4C_{N}).congr tabE4_3C_{N}_eq",
        f"theorem tcert_E4E6C_{N} : TCert {M_cm} E4E6Z_{N} tabE4E6C_val_{N} := (tcert_e4C_{N}.mul tcert_e6C_{N}).congr tabE4E6C_{N}_eq",
        f"theorem tcert_E42E6C_{N} : TCert {M_cm} E42E6Z_{N} tabE42E6C_val_{N} := (tcert_E4_2C_{N}.mul tcert_e6C_{N}).congr tabE42E6C_{N}_eq",
        f"theorem tcert_DelC_{N} : TCert {M_cm} deltaZ tabDelC_val_{N} := by",
        f"  have hp2 : TCert {M_cm} (PowerSeries.pentagonalSeries ℤ ^ 2) tabP2C_val_{N} := by",
        f"    rw [sq]; exact (tcert_pentC_{N}.mul tcert_pentC_{N}).congr tabP2C_{N}_eq",
        f"  have hp4 : TCert {M_cm} (PowerSeries.pentagonalSeries ℤ ^ 4) tabP4C_val_{N} := by",
        f"    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact (hp2.mul hp2).congr tabP4C_{N}_eq",
        f"  have hp8 : TCert {M_cm} (PowerSeries.pentagonalSeries ℤ ^ 8) tabP8C_val_{N} := by",
        f"    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact (hp4.mul hp4).congr tabP8C_{N}_eq",
        f"  have hp12 : TCert {M_cm} (PowerSeries.pentagonalSeries ℤ ^ 12) tabP12C_val_{N} := by",
        f"    rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add]; exact (hp8.mul hp4).congr tabP12C_{N}_eq",
        f"  have hp24 : TCert {M_cm} (PowerSeries.pentagonalSeries ℤ ^ 24) tabP24C_val_{N} := by",
        f"    rw [show (24 : ℕ) = 12 + 12 by rfl, pow_add]; exact (hp12.mul hp12).congr tabP24C_{N}_eq",
        "  have hdel : deltaZ = PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 := by simp [deltaZ]",
        f"  rw [hdel]; exact (hp24.X_pow_mul).congr tabDelC_{N}_eq",
        f"theorem tcert_ZDelC_{N} : TCert {M_cm} ZDelZ_{N} tabZDelC_val_{N} :=",
        f"  (tcert_E4_3C_{N}.sub (TCert.C_mul ({j0}) tcert_DelC_{N})).congr tabZDelC_{N}_eq",
        "",
        f"theorem tcert_E4SubP40_{N} : TCert {M_cm} (e4Z - C ({p40}) * e4NZ {N}) tabE4SubP40_{N} :=",
        f"  (tcert_e4C_{N}.sub (TCert.C_mul ({p40}) tcert_e4NC_{N})).congr tabE4SubP40_{N}_eq",
        f"theorem tcert_Dp41E4N_{N} : TCert {M_cm} (C ({dp41}) * e4NZ {N}) tabDp41E4N_{N} :=",
        f"  (TCert.C_mul ({dp41}) tcert_e4NC_{N}).congr tabDp41E4N_{N}_eq",
        f"theorem tcert_E6SubP60_{N} : TCert {M_cm} (e6Z - C ({p60}) * e6NZ {N}) tabE6SubP60_{N} :=",
        f"  (tcert_e6C_{N}.sub (TCert.C_mul ({p60}) tcert_e6NC_{N})).congr tabE6SubP60_{N}_eq",
        f"theorem tcert_Dp61E6N_{N} : TCert {M_cm} (C ({dp61}) * e6NZ {N}) tabDp61E6N_{N} :=",
        f"  (TCert.C_mul ({dp61}) tcert_e6NC_{N}).congr tabDp61E6N_{N}_eq",
        f"theorem tcert_E4SubP4im_{N} : TCert {M_cm} (e4Z - C ({p4_im}) * e4NZ {N}) tabE4SubP4im_{N} :=",
        f"  (tcert_e4C_{N}.sub (TCert.C_mul ({p4_im}) tcert_e4NC_{N})).congr tabE4SubP4im_{N}_eq",
        f"theorem tcert_P41E4N_{N} : TCert {M_cm} (C ({p41}) * e4NZ {N}) tabP41E4N_{N} :=",
        f"  (TCert.C_mul ({p41}) tcert_e4NC_{N}).congr tabP41E4N_{N}_eq",
        f"theorem tcert_E6SubP6im_{N} : TCert {M_cm} (e6Z - C ({p6_im}) * e6NZ {N}) tabE6SubP6im_{N} :=",
        f"  (tcert_e6C_{N}.sub (TCert.C_mul ({p6_im}) tcert_e6NC_{N})).congr tabE6SubP6im_{N}_eq",
        f"theorem tcert_P61E6N_{N} : TCert {M_cm} (C ({p61}) * e6NZ {N}) tabP61E6N_{N} :=",
        f"  (TCert.C_mul ({p61}) tcert_e6NC_{N}).congr tabP61E6N_{N}_eq",
        "",
        f"theorem map_E4_2Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4_2Z_{N} = qExpansion 1 E4_2MF_{N} := by",
        f"  rw [E4_2Z_{N}, map_mul, map_e4Z {N}, E4_2MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"theorem map_E4_3Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4_3Z_{N} = qExpansion 1 E4_3MF_{N} := by",
        f"  rw [E4_3Z_{N}, map_mul, map_E4_2Z_{N}, map_e4Z {N}, E4_3MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"theorem map_E4E6Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4E6Z_{N} = qExpansion 1 E4E6MF_{N} := by",
        f"  rw [E4E6Z_{N}, map_mul, map_e4Z {N}, map_e6Z {N}, E4E6MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"theorem map_E42E6Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E42E6Z_{N} = qExpansion 1 E42E6MF_{N} := by",
        f"  rw [E42E6Z_{N}, map_mul, map_E4_2Z_{N}, map_e6Z {N}, E42E6MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"theorem qExp_mf_add_{N} {{w : ℤ}} (A B : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(A + B)) = qExpansion 1 (⇑A) + qExpansion 1 (⇑B) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_add hA hB",
        "",
        f"theorem qExp_mf_sub_{N} {{w : ℤ}} (A B : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(A - B)) = qExpansion 1 (⇑A) - qExpansion 1 (⇑B) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_sub hA hB",
        "",
        f"theorem qExp_mf_smul_{N} {{w : ℤ}} (c : ℂ) (A : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(c • A)) = c • qExpansion 1 (⇑A) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_smul hA c",
        "",
        f"theorem qExp_mf_zero_{N} {{w : ℤ}} :",
        f"    qExpansion 1 (⇑(0 : ModularForm (Γ {N}) w)) = 0 := by",
        f"  rw [qExpansion_eq_qExpansionAt (0 : ModularForm (Γ {N}) w), map_zero]",
        "",
        f"theorem map_ZDelZ_{N} : PowerSeries.map (Int.castRingHom ℂ) ZDelZ_{N} = qExpansion 1 ZDelMF_{N} := by",
        f"  rw [ZDelZ_{N}, ZDelMF_{N}, qExp_mf_sub_{N}, qExp_mf_smul_{N}, map_sub, map_mul, map_C, map_E4_3Z_{N}, map_deltaZ {N}, smul_eq_C_mul]",
        "  simp only [eq_intCast, Int.cast_ofNat]" if j0 >= 0 else "  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]",
        "",
    ])

    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            i = tag[1]
            mlines.append(f"private theorem tcert_fgC_{N}_{bi} : TCert {M_cm} bZ_{N}_{bi} tabFgC_{N}_{bi} := tcert_thC_{N}_{i}")
            mlines.append(f"private theorem tcert_dfgC_{N}_{bi} : TCert {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) tabDFgC_{N}_{bi} := tcert_dthC_{N}_{i}")
        elif tag[0] == "e4":
            mlines.append(f"private theorem tcert_fgC_{N}_{bi} : TCert {M_cm} bZ_{N}_{bi} tabFgC_{N}_{bi} := tcert_e4C_{N}")
            mlines.append(f"private theorem tcert_dfgC_{N}_{bi} : TCert {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) tabDFgC_{N}_{bi} := tcert_de4C_{N}")
        elif tag[0] == "e4N":
            mlines.append(f"private theorem tcert_fgC_{N}_{bi} : TCert {M_cm} bZ_{N}_{bi} tabFgC_{N}_{bi} := tcert_e4NC_{N}")
            mlines.append(f"private theorem tcert_dfgC_{N}_{bi} : TCert {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) tabDFgC_{N}_{bi} := tcert_de4NC_{N}")
        else:
            i, j = tag[1], tag[2]
            mlines.append(f"private theorem tcert_fgC_{N}_{bi} : TCert {M_cm} bZ_{N}_{bi} tabFgC_{N}_{bi} := (tcert_thC_{N}_{i}.mul tcert_thC_{N}_{j}).congr tabFgC_{N}_{bi}_eq")
            mlines.append(f"private theorem tcert_dfgC_{N}_{bi} : TCert {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) tabDFgC_{N}_{bi} := by")
            mlines.append(f"  rw [bZ_{N}_{bi}, Szpiro.Cartier.theta_mul]")
            mlines.append(f"  exact ((tcert_dthC_{N}_{i}.mul tcert_thC_{N}_{j}).add (tcert_thC_{N}_{i}.mul tcert_dthC_{N}_{j})).congr tabDFgC_{N}_{bi}_eq")

    def _tcert_fg_sum(pairs, cpref: str) -> str:
        parts = [f"(TCert.C_mul ({c}) {cpref}_{N}_{bi})" for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return acc

    def _tcert_nf_sum() -> str:
        parts = [f"(TCert.C_mul ({c}) tcert_thC_{N}_{idx})" for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return acc

    mlines.extend([
        f"theorem tcert_Fc_{N} : TCert {M_cm} F{N} tabFc_val_{N} := ({_tcert_fg_sum(f_nz, 'tcert_fgC')}).congr tabFc_{N}_eq",
        f"theorem tcert_Gc_{N} : TCert {M_cm} G{N} tabGc_val_{N} := ({_tcert_fg_sum(g_nz, 'tcert_fgC')}).congr tabGc_{N}_eq",
        f"theorem tcert_dFc_{N} : TCert {M_cm} (Szpiro.Cartier.theta F{N}) tabDFc_val_{N} := by",
        f"  rw [F{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"  exact ({_tcert_fg_sum(f_nz, 'tcert_dfgC')}).congr tabDFc_{N}_eq",
        f"theorem tcert_dGc_{N} : TCert {M_cm} (Szpiro.Cartier.theta G{N}) tabDGc_val_{N} := by",
        f"  rw [G{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"  exact ({_tcert_fg_sum(g_nz, 'tcert_dfgC')}).congr tabDGc_{N}_eq",
        f"theorem tcert_Phic_{N} : TCert {M_cm} phi{N} tabPhic_val_{N} := ({_tcert_nf_sum()}).congr tabPhic_{N}_eq",
        f"theorem tcert_Hc_{N} : TCert {M_cm} h{N} tabHc_val_{N} := ((tcert_Fc_{N}.mul tcert_dGc_{N}).sub (tcert_Gc_{N}.mul tcert_dFc_{N})).congr tabHc_{N}_eq",
        "",
    ])

    if wt == 4:
        targ_spec = {
            "F": (f"F{N} * E4E6Z_{N}", f"ModularForm.mcast (by norm_num) (F{N}MF.mul E4E6MF_{N})", f"(tcert_Fc_{N}.mul tcert_E4E6C_{N}).congr tabTarg_{N}_F_eq", f"map_F{N}", f"map_E4E6Z_{N}"),
            "G": (f"G{N} * E4E6Z_{N}", f"ModularForm.mcast (by norm_num) (G{N}MF.mul E4E6MF_{N})", f"(tcert_Gc_{N}.mul tcert_E4E6C_{N}).congr tabTarg_{N}_G_eq", f"map_G{N}", f"map_E4E6Z_{N}"),
            "phi": (f"phi{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (phi{N}MF.mul E4_3MF_{N})", f"(tcert_Phic_{N}.mul tcert_E4_3C_{N}).congr tabTarg_{N}_phi_eq", f"map_phi{N}", f"map_E4_3Z_{N}"),
            "H": (f"h{N} * e4Z", f"ModularForm.mcast (by norm_num) (h{N}MF.mul (e4Form {N}))", f"(tcert_Hc_{N}.mul tcert_e4C_{N}).congr tabTarg_{N}_H_eq", f"map_h{N}", f"map_e4Z {N}"),
        }
    else:
        targ_spec = {
            "F": (f"F{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (F{N}MF.mul E4_3MF_{N})", f"(tcert_Fc_{N}.mul tcert_E4_3C_{N}).congr tabTarg_{N}_F_eq", f"map_F{N}", f"map_E4_3Z_{N}"),
            "G": (f"G{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (G{N}MF.mul E4_3MF_{N})", f"(tcert_Gc_{N}.mul tcert_E4_3C_{N}).congr tabTarg_{N}_G_eq", f"map_G{N}", f"map_E4_3Z_{N}"),
            "phi": (f"phi{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (phi{N}MF.mul E4_3MF_{N})", f"(tcert_Phic_{N}.mul tcert_E4_3C_{N}).congr tabTarg_{N}_phi_eq", f"map_phi{N}", f"map_E4_3Z_{N}"),
            "H": (f"h{N} * E4_2Z_{N}", f"ModularForm.mcast (by norm_num) (h{N}MF.mul E4_2MF_{N})", f"(tcert_Hc_{N}.mul tcert_E4_2C_{N}).congr tabTarg_{N}_H_eq", f"map_h{N}", f"map_E4_2Z_{N}"),
        }
    for k in t_names:
        tz, tmf, tcert, m1, m2 = targ_spec[k]
        mlines.append(f"def targZ_{N}_{k} : ℤ⟦X⟧ := {tz}")
        mlines.append(f"def targMF_{N}_{k} : ModularForm (Γ {N}) 14 := {tmf}")
        mlines.append(f"theorem tcert_targ_{N}_{k} : TCert {M_cm} targZ_{N}_{k} tabTarg_{N}_{k}_val := {tcert}")
        mlines.append(f"theorem map_targ_{N}_{k} : PowerSeries.map (Int.castRingHom ℂ) targZ_{N}_{k} = qExpansion 1 targMF_{N}_{k} := by")
        mlines.append(f"  rw [targZ_{N}_{k}, map_mul, {m1}, {m2}, targMF_{N}_{k}, ModularForm.qExpansion_mcast, qExpansion_mul']")
    mlines.append("")

    for wpref, w_int, act_list, tags in [
        ("M10", 10, act10, b10_tags),
        ("M8", 8, act8, b8_tags),
        ("M2", 2, act2, b2_tags),
    ]:
        for i in act_list:
            tup = tags[i]
            mlines.append(f"def {wpref}Z_{N}_{i} : ℤ⟦X⟧ := {_monomial_z(tup, N)}")
            mlines.append(f"def {wpref}MF_{N}_{i} : ModularForm (Γ {N}) {w_int} := {_monomial_mf(tup, N, w_int)}")
            mlines.append(
                f"theorem tcert_{wpref}_{N}_{i} : TCert {M_cm} {wpref}Z_{N}_{i} tab{wpref}_{N}_{i} := "
                + (f"({_monomial_tcertC(tup, N)}).congr tab{wpref}_{N}_{i}_eq" if wpref in ("M10", "M8") else _monomial_tcertC(tup, N))
            )
            mlines.append(f"theorem map_{wpref}_{N}_{i} : PowerSeries.map (Int.castRingHom ℂ) {wpref}Z_{N}_{i} = qExpansion 1 {wpref}MF_{N}_{i} := by")
            mlines.append(f"  rw [{wpref}Z_{N}_{i}, {wpref}MF_{N}_{i}]")
            gtup = (tup,) if isinstance(tup[0], str) else tup
            mlems = []
            if len(gtup) > 1:
                mlems.extend(["map_mul", "ModularForm.qExpansion_mcast", "qExpansion_mul'"])
            tkinds = {g[0] for g in gtup}
            if "th" in tkinds:
                mlems.append("map_thetaZ")
            if "e4" in tkinds:
                mlems.append(f"map_e4Z {N}")
            if "e4N" in tkinds:
                mlems.append(f"map_e4NZ {N}")
            if "e6" in tkinds:
                mlems.append(f"map_e6Z {N}")
            if "e6N" in tkinds:
                mlems.append(f"map_e6NZ {N}")
            mlines.append(f"  simp only [{', '.join(mlems)}]")
    mlines.extend(["", f"end TauTrack.Level{N}", ""])
    p_mon = out_dir / f"BaseCert{N}_Mon.lean"
    _write(p_mon, "\n".join(mlines))
    written.append(p_mon)

    # --- 4. Emit BaseCert<N>_{F,G,phi,H}.lean ---
    def _a_z_expr(pairs, wpref: str) -> str:
        if not pairs:
            return "0"
        parts = [f"C {_fmt_int_paren(v)} * {wpref}Z_{N}_{i}" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"({a} + {b})")

    def _a_mf_expr(pairs, wpref: str) -> str:
        if not pairs:
            return "0"
        parts = [f"({_fmt_int_paren(v)} : ℂ) • {wpref}MF_{N}_{i}" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"({a} + {b})")

    def _a_tcert_expr(pairs, wpref: str) -> str:
        if not pairs:
            return f"TCert.zero {M_cm}"
        parts = [f"(TCert.C_mul ({v}) tcert_{wpref}_{N}_{i})" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"(({a}).add ({b}))")

    eval_specs = (
        {
            "F": (f"F{N}MF τ₁", "val * ModularForm.E₄ τ₁"),
            "G": (f"G{N}MF τ₁", "val * ModularForm.E₄ τ₁"),
            "phi": (f"phi{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            "H": (f"h{N}MF τ₁", "val * (ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁)"),
        }
        if wt == 4
        else {
            "F": (f"F{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            "G": (f"G{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            "phi": (f"phi{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            "H": (f"h{N}MF τ₁", "val * ModularForm.E₆ τ₁"),
        }
    )

    for k in t_names:
        d = decomps[k]
        klines = [
            HEADER,
            f"import TauTrack.Level{N}.BaseCert{N}_Mon",
            f"import TauTrack.Level{N}.BaseCert{N}_{k}_Raw",
            "",
            "/-!",
            f"# Weight-14 CM evaluation of `{k}` for `{spec.label}` (Sturm {M_cm})",
            "-/",
            "",
            "open UpperHalfPlane hiding I",
            "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup",
            "open PowerSeries",
            "open scoped MatrixGroups",
            "",
            "noncomputable section",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam",
            "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
            "open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.CmIdealFourteen",
            "open TauTrack.HeegnerBridge.Instances",
            "",
            f"private theorem fact_prime_{N}_cm_{k} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
            f"attribute [local instance] fact_prime_{N}_cm_{k}",
            "",
        ]
        for fld, wpref, w_int in [("A10", "M10", 10), ("A11", "M10", 10), ("A20", "M8", 8), ("A21", "M8", 8), ("A30", "M2", 2), ("A31", "M2", 2)]:
            klines.append(f"private def {fld}Z_{N}_{k} : ℤ⟦X⟧ := {_a_z_expr(d[fld], wpref)}")
            klines.append(f"private def {fld}MF_{N}_{k} : ModularForm (Γ {N}) {w_int} := {_a_mf_expr(d[fld], wpref)}")
            tcert_rhs = _a_tcert_expr(d[fld], wpref)
            if fld in ("A10", "A11", "A20", "A21") and d[fld]:
                tcert_rhs = f"({tcert_rhs}).congr tab{fld}_{N}_{k}_eq"
            klines.append(f"private theorem tcert_{fld}_{N}_{k} : TCert {M_cm} {fld}Z_{N}_{k} tab{fld}_{N}_{k} := {tcert_rhs}")
            map_rws = ", ".join(f"map_{wpref}_{N}_{i}" for i, _ in d[fld])
            klines.append(f"private theorem map_{fld}_{N}_{k} : PowerSeries.map (Int.castRingHom ℂ) {fld}Z_{N}_{k} = qExpansion 1 {fld}MF_{N}_{k} := by")
            if d[fld]:
                klines.append(f"  rw [{fld}Z_{N}_{k}, {fld}MF_{N}_{k}]")
                alems = [f"qExp_mf_smul_{N}", "map_mul", "map_C", "smul_eq_C_mul"]
                if len(d[fld]) > 1:
                    alems = [f"qExp_mf_add_{N}", "map_add"] + alems
                klines.append(f"  simp only [{', '.join(alems)}, {map_rws}]")
                has_neg_fld = any(v < 0 for _, v in d[fld])
                cast_lems = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if has_neg_fld else "eq_intCast, Int.cast_ofNat"
                klines.append(f"  simp only [{cast_lems}]")
            else:
                klines.append(f"  rw [{fld}Z_{N}_{k}, {fld}MF_{N}_{k}, map_zero, qExp_mf_zero_{N}]")

        re_has_neg = any(v < 0 for v in (d["c0"], p40, dp41, p60, dp61))
        im_has_neg = any(v < 0 for v in (d["c1"], p41, p4_im, p61, p6_im))
        re_cast = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if re_has_neg else "eq_intCast, Int.cast_ofNat"
        im_cast = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if im_has_neg else "eq_intCast, Int.cast_ofNat"
        klines.extend([
            "",
            f"private def rhsReMF_{N}_{k} : ModularForm (Γ {N}) 14 :=",
            f"  (({_fmt_int_paren(d['c0'])} : ℂ) • E42E6MF_{N} +",
            f"    (ModularForm.mcast (by norm_num) (A10MF_{N}_{k}.mul (e4Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p40)} : ℂ) • A10MF_{N}_{k} + ({_fmt_int_paren(dp41)} : ℂ) • A11MF_{N}_{k}).mul (e4NForm {N})))) +",
            f"    (ModularForm.mcast (by norm_num) (A20MF_{N}_{k}.mul (e6Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p60)} : ℂ) • A20MF_{N}_{k} + ({_fmt_int_paren(dp61)} : ℂ) • A21MF_{N}_{k}).mul (e6NForm {N}))) +",
            f"    ModularForm.mcast (by norm_num) (A30MF_{N}_{k}.mul ZDelMF_{N})",
            f"private def rhsImMF_{N}_{k} : ModularForm (Γ {N}) 14 :=",
            f"  (({_fmt_int_paren(d['c1'])} : ℂ) • E42E6MF_{N} +",
            f"    (ModularForm.mcast (by norm_num) (A11MF_{N}_{k}.mul (e4Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p41)} : ℂ) • A10MF_{N}_{k} + ({_fmt_int_paren(p4_im)} : ℂ) • A11MF_{N}_{k}).mul (e4NForm {N})))) +",
            f"    (ModularForm.mcast (by norm_num) (A21MF_{N}_{k}.mul (e6Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p61)} : ℂ) • A20MF_{N}_{k} + ({_fmt_int_paren(p6_im)} : ℂ) • A21MF_{N}_{k}).mul (e6NForm {N}))) +",
            f"    ModularForm.mcast (by norm_num) (A31MF_{N}_{k}.mul ZDelMF_{N})",
            "",
            f"private theorem sturm_re_{N}_{k} : ({_fmt_int_paren(d['D'])} : ℂ) • targMF_{N}_{k} = rhsReMF_{N}_{k} := by",
            f"  have hcert :=",
            f"    (TCert.C_mul ({d['D']}) tcert_targ_{N}_{k}).sub",
            f"      ((((TCert.C_mul ({d['c0']}) tcert_E42E6C_{N}).add",
            f"        ((tcert_A10_{N}_{k}.mul tcert_E4SubP40_{N}).sub (tcert_A11_{N}_{k}.mul tcert_Dp41E4N_{N}))).add",
            f"        ((tcert_A20_{N}_{k}.mul tcert_E6SubP60_{N}).sub (tcert_A21_{N}_{k}.mul tcert_Dp61E6N_{N}))).add",
            f"        (tcert_A30_{N}_{k}.mul tcert_ZDelC_{N}))",
            f"  have hring :",
            f"      C {_fmt_int_paren(d['D'])} * targZ_{N}_{k} - (((C {_fmt_int_paren(d['c0'])} * E42E6Z_{N} +",
            f"        (A10Z_{N}_{k} * (e4Z - C ({p40}) * e4NZ {N}) - A11Z_{N}_{k} * (C ({dp41}) * e4NZ {N}))) +",
            f"        (A20Z_{N}_{k} * (e6Z - C ({p60}) * e6NZ {N}) - A21Z_{N}_{k} * (C ({dp61}) * e6NZ {N}))) +",
            f"        A30Z_{N}_{k} * ZDelZ_{N}) =",
            f"      C {_fmt_int_paren(d['D'])} * targZ_{N}_{k} - (((C {_fmt_int_paren(d['c0'])} * E42E6Z_{N} +",
            f"        (A10Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p40)} * A10Z_{N}_{k} + C {_fmt_int_paren(dp41)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A20Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p60)} * A20Z_{N}_{k} + C {_fmt_int_paren(dp61)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A30Z_{N}_{k} * ZDelZ_{N}) := by ring",
            f"  have hL : qExpansion 1 (⇑(({_fmt_int_paren(d['D'])} : ℂ) • targMF_{N}_{k})) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (C {_fmt_int_paren(d['D'])} * targZ_{N}_{k}) := by",
            f"    rw [qExp_mf_smul_{N}, ← map_targ_{N}_{k}, smul_eq_C_mul, map_mul, map_C]",
            "    simp only [eq_intCast, Int.cast_ofNat]",
            f"  have hR : qExpansion 1 (⇑rhsReMF_{N}_{k}) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (((C {_fmt_int_paren(d['c0'])} * E42E6Z_{N} +",
            f"        (A10Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p40)} * A10Z_{N}_{k} + C {_fmt_int_paren(dp41)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A20Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p60)} * A20Z_{N}_{k} + C {_fmt_int_paren(dp61)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A30Z_{N}_{k} * ZDelZ_{N}) := by",
            f"    rw [rhsReMF_{N}_{k}]",
            f"    simp only [qExp_mf_add_{N}, qExp_mf_sub_{N}, qExp_mf_smul_{N}, ModularForm.qExpansion_mcast, qExpansion_mul',",
            f"      ← map_E42E6Z_{N}, ← map_A10_{N}_{k}, ← map_A11_{N}_{k}, ← map_A20_{N}_{k}, ← map_A21_{N}_{k},",
            f"      ← map_A30_{N}_{k}, ← map_e4Z {N}, ← map_e4NZ {N}, ← map_e6Z {N}, ← map_e6NZ {N}, ← map_ZDelZ_{N},",
            "      smul_eq_C_mul, map_add, map_sub, map_mul, map_C]",
            f"    simp only [{re_cast}]",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_cm} := by simpa using hi",
            "  rw [hw, hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map]",
            f"  have h0 := hcert.coeff_eq_zero re_{N}_{k}_zero i hiM",
            "  rw [hring, map_sub, sub_eq_zero] at h0",
            "  exact congrArg (Int.castRingHom ℂ) h0",
            "",
            f"private theorem sturm_im_{N}_{k} : (0 : ModularForm (Γ {N}) 14) = rhsImMF_{N}_{k} := by",
            f"  have hcert :=",
            f"    (((TCert.C_mul ({d['c1']}) tcert_E42E6C_{N}).add",
            f"      ((tcert_A11_{N}_{k}.mul tcert_E4SubP4im_{N}).sub (tcert_A10_{N}_{k}.mul tcert_P41E4N_{N}))).add",
            f"      ((tcert_A21_{N}_{k}.mul tcert_E6SubP6im_{N}).sub (tcert_A20_{N}_{k}.mul tcert_P61E6N_{N}))).add",
            f"      (tcert_A31_{N}_{k}.mul tcert_ZDelC_{N})",
            f"  have hring :",
            f"      (((C {_fmt_int_paren(d['c1'])} * E42E6Z_{N} +",
            f"        (A11Z_{N}_{k} * (e4Z - C ({p4_im}) * e4NZ {N}) - A10Z_{N}_{k} * (C ({p41}) * e4NZ {N}))) +",
            f"        (A21Z_{N}_{k} * (e6Z - C ({p6_im}) * e6NZ {N}) - A20Z_{N}_{k} * (C ({p61}) * e6NZ {N}))) +",
            f"        A31Z_{N}_{k} * ZDelZ_{N}) =",
            f"      (((C {_fmt_int_paren(d['c1'])} * E42E6Z_{N} +",
            f"        (A11Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p41)} * A10Z_{N}_{k} + C {_fmt_int_paren(p4_im)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A21Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p61)} * A20Z_{N}_{k} + C {_fmt_int_paren(p6_im)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A31Z_{N}_{k} * ZDelZ_{N}) := by ring",
            f"  have hR : qExpansion 1 (⇑rhsImMF_{N}_{k}) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (((C {_fmt_int_paren(d['c1'])} * E42E6Z_{N} +",
            f"        (A11Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p41)} * A10Z_{N}_{k} + C {_fmt_int_paren(p4_im)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A21Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p61)} * A20Z_{N}_{k} + C {_fmt_int_paren(p6_im)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A31Z_{N}_{k} * ZDelZ_{N}) := by",
            f"    rw [rhsImMF_{N}_{k}]",
            f"    simp only [qExp_mf_add_{N}, qExp_mf_sub_{N}, qExp_mf_smul_{N}, ModularForm.qExpansion_mcast, qExpansion_mul',",
            f"      ← map_E42E6Z_{N}, ← map_A10_{N}_{k}, ← map_A11_{N}_{k}, ← map_A20_{N}_{k}, ← map_A21_{N}_{k},",
            f"      ← map_A31_{N}_{k}, ← map_e4Z {N}, ← map_e4NZ {N}, ← map_e6Z {N}, ← map_e6NZ {N}, ← map_ZDelZ_{N},",
            "      smul_eq_C_mul, map_add, map_sub, map_mul, map_C]",
            f"    simp only [{im_cast}]",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_cm} := by simpa using hi",
            f"  rw [hw, qExp_mf_zero_{N}, hR, map_zero, PowerSeries.coeff_map]",
            f"  have h0 := hcert.coeff_eq_zero im_{N}_{k}_zero i hiM",
            "  rw [hring] at h0",
            "  rw [h0, map_zero]",
            "",
            f"theorem eval_{N}_{k} {{τ₀ τ₁ : ℍ}} {{γ₁ γ_N : SL(2, ℤ)}}",
            f"    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL {N} • τ₁ = γ_N • τ₀)",
            f"    {{πC ωC : ℂ}} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)",
            f"    (hπ4 : πC ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ωC)",
            f"    (hπ6 : πC ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ωC)",
            f"    (hω_sq : ωC ^ 2 = ({_fmt_int_paren(d_K)} : ℂ) + ({_fmt_int_paren(t_K)} : ℂ) * ωC)",
            f"    (hj : j τ₁ = ({_fmt_int_paren(j0)} : ℂ)) :",
            f"    targMF_{N}_{k} τ₁ = (((({_fmt_int_paren(d['c0'])} : ℂ) + ({_fmt_int_paren(d['c1'])} : ℂ) * ωC) / ({_fmt_int_paren(d['D'])} : ℂ)) * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁)) := by",
            f"  have hre := congrFun (congrArg DFunLike.coe sturm_re_{N}_{k}) τ₁",
            f"  have him := congrFun (congrArg DFunLike.coe sturm_im_{N}_{k}) τ₁",
            f"  refine eval_of_cm_ideal_fourteen h1 hN (by norm_num : ({_fmt_int_paren(d['D'])} : ℂ) ≠ 0) hπ hπ4 hπ6 hω_sq hj",
            f"    (A₁₀ := A10MF_{N}_{k} τ₁) (A₁₁ := A11MF_{N}_{k} τ₁)",
            f"    (A₂₀ := A20MF_{N}_{k} τ₁) (A₂₁ := A21MF_{N}_{k} τ₁)",
            f"    (A₃₀ := A30MF_{N}_{k} τ₁) (A₃₁ := A31MF_{N}_{k} τ₁) ?_ ?_",
            "  · convert hre using 1",
            f"    simp only [rhsReMF_{N}_{k}, E42E6MF_{N}, E4_2MF_{N}, ZDelMF_{N}, E4_3MF_{N},",
            "      FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul,",
            "      ModularForm.mcast_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,",
            "      smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply]",
            "    ring",
            "  · convert him using 1",
            f"    simp only [rhsImMF_{N}_{k}, E42E6MF_{N}, E4_2MF_{N}, ZDelMF_{N}, E4_3MF_{N},",
            "      FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul,",
            "      ModularForm.mcast_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,",
            "      smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply]",
            "    ring",
            "",
        ])
        fn_name, rhs_fmt = eval_specs[k]
        val_str = f"((({_fmt_int_paren(d['c0'])} : ℂ) + ({_fmt_int_paren(d['c1'])} : ℂ) * ωC) / ({_fmt_int_paren(d['D'])} : ℂ))"
        rhs_s = rhs_fmt.replace("val", val_str)
        klines.extend([
            f"theorem cm_eval_{N}_{k} {{τ₀ τ₁ : ℍ}} {{γ₁ γ_N : SL(2, ℤ)}}",
            f"    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL {N} • τ₁ = γ_N • τ₀)",
            f"    {{πC ωC : ℂ}} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)",
            f"    (hπ4 : πC ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ωC)",
            f"    (hπ6 : πC ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ωC)",
            f"    (hω_sq : ωC ^ 2 = ({_fmt_int_paren(d_K)} : ℂ) + ({_fmt_int_paren(t_K)} : ℂ) * ωC)",
            f"    (hj : j τ₁ = ({_fmt_int_paren(j0)} : ℂ)) :",
            f"    {fn_name} = {rhs_s} := by",
            f"  have h := eval_{N}_{k} h1 hN hπ hπ4 hπ6 hω_sq hj",
            f"  have hE4 : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj (by norm_num)",
        ])
        if wt == 4 and k in ("F", "G"):
            klines.extend([
                f"  have hE6 : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj (by norm_num)",
                f"  simp only [targMF_{N}_{k}, E4E6MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at h",
                "  apply mul_right_cancel₀ (mul_ne_zero hE4 hE6); linear_combination h",
            ])
        elif wt == 4 and k == "H":
            klines.extend([
                f"  simp only [targMF_{N}_{k}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ hE4; linear_combination h",
            ])
        elif wt == 2 and k == "H":
            klines.extend([
                f"  simp only [targMF_{N}_{k}, E4_2MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination h",
            ])
        else:
            klines.extend([
                f"  simp only [targMF_{N}_{k}, E4_3MF_{N}, E4_2MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination h",
            ])
        klines.extend(["", f"end TauTrack.Level{N}", ""])
        pk = out_dir / f"BaseCert{N}_{k}.lean"
        _write(pk, "\n".join(klines))
        written.append(pk)

    # --- 5. Emit umbrella BaseCert<N>.lean ---
    ulines = [
        HEADER,
        f"import TauTrack.Level{N}.BaseCert{N}_F",
        f"import TauTrack.Level{N}.BaseCert{N}_G",
        f"import TauTrack.Level{N}.BaseCert{N}_phi",
        f"import TauTrack.Level{N}.BaseCert{N}_H",
        "",
        "/-!",
        f"# Weight-14 CM ideal evaluations of `F, G, φ, h` for `{spec.label}` (Sturm {M_cm})",
        "-/",
        "",
    ]
    pc = out_dir / f"BaseCert{N}.lean"
    _write(pc, "\n".join(ulines))
    written.append(pc)
    return written


def emit_base_cert(out_dir: Path, data: Dict, fg: Dict, cm: Dict, cm14: Dict) -> List[Path]:
    spec = data["spec"]
    N = data["N"]
    M_cm = data["M_cm"]
    wt = fg["wt"]
    d_K, t_K, j0 = cm["d_K"], cm["t_K"], cm["j0"]
    p40, p41 = cm["pi4"]
    p60, p61 = cm["pi6"]
    b10_tags = cm14["b10_tags"]
    b8_tags = cm14["b8_tags"]
    b2_tags = cm14["b2_tags"]
    decomps = cm14["decomps"]
    t_names = ["F", "G", "phi", "H"]

    # Collect active basis indices across all 4 targets
    act10 = sorted({i for k in t_names for fld in ("A10", "A11") for i, _ in decomps[k][fld]})
    act8 = sorted({i for k in t_names for fld in ("A20", "A21") for i, _ in decomps[k][fld]})
    act2 = sorted({i for k in t_names for fld in ("A30", "A31") for i, _ in decomps[k][fld]})

    f_nz = [(fg["cF"][bi], bi) for bi in range(len(fg["basis_tags"])) if fg["cF"][bi] != 0]
    g_nz = [(fg["cG"][bi], bi) for bi in range(len(fg["basis_tags"])) if fg["cG"][bi] != 0]
    active_fg = sorted({bi for _, bi in f_nz} | {bi for _, bi in g_nz})
    nf_terms = data["nf_terms"]

    # Compute exact m_max across all 8 equations to pick BBc = 2^bits!
    th_c = [data["thetas"][k][: M_cm + 1] for k in range(data["nlat"])]
    Mn = [sum(th_c[k]) for k in range(data["nlat"])]
    DMn = [sum(i * v for i, v in enumerate(th_c[k])) for k in range(data["nlat"])]
    e4_c = common.e4_series(M_cm)
    e4N_c = common.expand_ser(e4_c, N, M_cm)
    e6_c = common.e6_series(M_cm)
    e6N_c = common.expand_ser(e6_c, N, M_cm)
    pent_c = common.pent_series(M_cm)
    de4_c = [i * v for i, v in enumerate(e4_c)]
    de4N_c = [i * v for i, v in enumerate(e4N_c)]

    mE4, mE4N = _pack_zabs(e4_c), _pack_zabs(e4N_c)
    mE6, mE6N = _pack_zabs(e6_c), _pack_zabs(e6N_c)
    mP = _pack_zabs(pent_c)
    dmE4, dmE4N = _pack_zabs(de4_c), _pack_zabs(de4N_c)
    mDel = 1 * (mP ** 24)
    mE4_2 = mE4 * mE4
    mE4_3 = mE4_2 * mE4
    mE4E6 = mE4 * mE6
    mE42E6 = mE4_2 * mE6
    mZDel = mE4_3 + abs(j0) * mDel

    def m_gen(g: Tuple) -> int:
        if g[0] == "th":
            return Mn[g[1]]
        if g[0] == "e4":
            return mE4
        if g[0] == "e4N":
            return mE4N
        if g[0] == "e6":
            return mE6
        if g[0] == "e6N":
            return mE6N
        raise ValueError(g)

    def m_mon(tup: Tuple) -> int:
        if isinstance(tup[0], str):
            tup = (tup,)
        res = 1
        for g in tup:
            res *= m_gen(g)
        return res

    def m_fg_b(bi: int) -> int:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            return Mn[tag[1]]
        if tag[0] == "e4":
            return mE4
        if tag[0] == "e4N":
            return mE4N
        return Mn[tag[1]] * Mn[tag[2]]

    def dm_fg_b(bi: int) -> int:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            return DMn[tag[1]]
        if tag[0] == "e4":
            return dmE4
        if tag[0] == "e4N":
            return dmE4N
        return DMn[tag[1]] * Mn[tag[2]] + Mn[tag[1]] * DMn[tag[2]]

    mF = sum(abs(c) * m_fg_b(bi) for c, bi in f_nz)
    mG = sum(abs(c) * m_fg_b(bi) for c, bi in g_nz)
    dmF = sum(abs(c) * dm_fg_b(bi) for c, bi in f_nz)
    dmG = sum(abs(c) * dm_fg_b(bi) for c, bi in g_nz)
    mPhi = sum(abs(c) * Mn[idx] for idx, c in nf_terms)
    mH = mF * dmG + mG * dmF

    m_targ = {
        "F": mF * (mE4E6 if wt == 4 else mE4_3),
        "G": mG * (mE4E6 if wt == 4 else mE4_3),
        "phi": mPhi * mE4_3,
        "H": mH * (mE4 if wt == 4 else mE4_2),
    }

    def m_comb(pairs, tags) -> int:
        return sum(abs(v) * m_mon(tags[i]) for i, v in pairs)

    m_max = 0
    for k in t_names:
        d = decomps[k]
        mA10 = m_comb(d["A10"], b10_tags)
        mA11 = m_comb(d["A11"], b10_tags)
        mA20 = m_comb(d["A20"], b8_tags)
        mA21 = m_comb(d["A21"], b8_tags)
        mA30 = m_comb(d["A30"], b2_tags)
        mA31 = m_comb(d["A31"], b2_tags)
        m_re = (
            abs(d["D"]) * m_targ[k]
            + abs(d["c0"]) * mE42E6
            + (mA10 * mE4 + (abs(p40) * mA10 + abs(d_K * p41) * mA11) * mE4N)
            + (mA20 * mE6 + (abs(p60) * mA20 + abs(d_K * p61) * mA21) * mE6N)
            + mA30 * mZDel
        )
        m_im = (
            abs(d["c1"]) * mE42E6
            + (mA11 * mE4 + (abs(p41) * mA10 + abs(p40 + t_K * p41) * mA11) * mE4N)
            + (mA21 * mE6 + (abs(p61) * mA20 + abs(p60 + t_K * p61) * mA21) * mE6N)
            + mA31 * mZDel
        )
        m_max = max(m_max, m_re, m_im)

    if m_max.bit_length() > 1200:
        return _emit_base_cert_polytrunc(
            out_dir, data, fg, cm, cm14, act10, act8, act2, f_nz, g_nz, active_fg,
            th_c, e4_c, e4N_c, e6_c, e6N_c, pent_c, de4_c, de4N_c,
        )

    bits = ((m_max.bit_length() + 16 + 63) // 64) * 64
    BB = 1 << bits
    MM = BB ** (M_cm + 1)
    assert m_max < BB

    # --- Emit BaseCert<N>_Raw.lean ---
    uses_de4 = (wt == 4) and any(fg["basis_tags"][bi][0] == "e4" for bi in active_fg)
    uses_de4N = (wt == 4) and any(fg["basis_tags"][bi][0] == "e4N" for bi in active_fg)

    rlines = [
        HEADER,
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        "",
        "/-!",
        f"# Zero-import weight-14 CM-ideal Kronecker certificates for `{spec.label}` (Sturm {M_cm})",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.HeegnerDenom.BoxSlicePure",
        "",
        f"def BBc_{N} : Int := 2 ^ {bits}",
        f"def MMc_{N} : Int := BBc_{N} ^ {M_cm + 1}",
        "",
        f"def shC_{N} (k : Nat) : List Nat := (sh{N} k).take {M_cm + 1}",
        f"def e4C_{N} : List Int := e4Tab{N}.take {M_cm + 1}",
        f"def e4NC_{N} : List Int := e4NTab{N}.take {M_cm + 1}",
        f"def e6C_{N} : List Int := e6Tab{N}.take {M_cm + 1}",
        f"def e6NC_{N} : List Int := e6NTab{N}.take {M_cm + 1}",
        f"def pentC_{N} : List Int := pentTab{N}.take {M_cm + 1}",
    ]
    if uses_de4:
        rlines.append(f"def de4C_{N} : List Int := de4Tab{N}.take {M_cm + 1}")
    if uses_de4N:
        rlines.append(f"def de4NC_{N} : List Int := de4NTab{N}.take {M_cm + 1}")
    rlines.extend([
        "",
        "set_option maxRecDepth 100000 in",
        f"theorem length_shC_{N} : ∀ k < {data['nlat']}, (shC_{N} k).length = {M_cm + 1} := by decide +kernel",
        f"theorem length_e4C_{N} : e4C_{N}.length = {M_cm + 1} := by decide +kernel",
        f"theorem length_e4NC_{N} : e4NC_{N}.length = {M_cm + 1} := by decide +kernel",
        f"theorem length_e6C_{N} : e6C_{N}.length = {M_cm + 1} := by decide +kernel",
        f"theorem length_e6NC_{N} : e6NC_{N}.length = {M_cm + 1} := by decide +kernel",
        f"theorem length_pentC_{N} : pentC_{N}.length = {M_cm + 1} := by decide +kernel",
    ])
    if uses_de4:
        rlines.append(f"theorem length_de4C_{N} : de4C_{N}.length = {M_cm + 1} := by decide +kernel")
    if uses_de4N:
        rlines.append(f"theorem length_de4NC_{N} : de4NC_{N}.length = {M_cm + 1} := by decide +kernel")
    rlines.extend([
        "",
        f"def Ec_{N} (k : Nat) : Int := packIP BBc_{N} (shC_{N} k)",
        f"def Mc_{N} (k : Nat) : Int := packIP 1 (shC_{N} k)",
        f"def DEc_{N} (k : Nat) : Int := packDP BBc_{N} 0 (shC_{N} k)",
        f"def DMc_{N} (k : Nat) : Int := packDP 1 0 (shC_{N} k)",
        f"def Ee4c_{N} : Int := packZP BBc_{N} e4C_{N}",
        f"def Me4c_{N} : Int := packZAbsP e4C_{N}",
        f"def Ee4Nc_{N} : Int := packZP BBc_{N} e4NC_{N}",
        f"def Me4Nc_{N} : Int := packZAbsP e4NC_{N}",
        f"def Ee6c_{N} : Int := packZP BBc_{N} e6C_{N}",
        f"def Me6c_{N} : Int := packZAbsP e6C_{N}",
        f"def Ee6Nc_{N} : Int := packZP BBc_{N} e6NC_{N}",
        f"def Me6Nc_{N} : Int := packZAbsP e6NC_{N}",
        f"def Epentc_{N} : Int := packZP BBc_{N} pentC_{N}",
        f"def Mpentc_{N} : Int := packZAbsP pentC_{N}",
    ])
    if uses_de4:
        rlines.append(f"def DEe4c_{N} : Int := packZP BBc_{N} de4C_{N}")
        rlines.append(f"def DMe4c_{N} : Int := packZAbsP de4C_{N}")
    if uses_de4N:
        rlines.append(f"def DEe4Nc_{N} : Int := packZP BBc_{N} de4NC_{N}")
        rlines.append(f"def DMe4Nc_{N} : Int := packZAbsP de4NC_{N}")

    rlines.extend([
        "",
        f"def eE4_2c_{N} : Int := mulModP MMc_{N} Ee4c_{N} Ee4c_{N}",
        f"def mE4_2c_{N} : Int := Me4c_{N} * Me4c_{N}",
        f"def eE4_3c_{N} : Int := mulModP MMc_{N} eE4_2c_{N} Ee4c_{N}",
        f"def mE4_3c_{N} : Int := mE4_2c_{N} * Me4c_{N}",
        f"def eE4E6c_{N} : Int := mulModP MMc_{N} Ee4c_{N} Ee6c_{N}",
        f"def mE4E6c_{N} : Int := Me4c_{N} * Me6c_{N}",
        f"def eE42E6c_{N} : Int := mulModP MMc_{N} eE4_2c_{N} Ee6c_{N}",
        f"def mE42E6c_{N} : Int := mE4_2c_{N} * Me6c_{N}",
        f"def eDelc_{N} : Int := mulModP MMc_{N} (powModP MMc_{N} BBc_{N} 1) (powModP MMc_{N} Epentc_{N} 24)",
        f"def mDelc_{N} : Int := 1 * Mpentc_{N} ^ 24",
        f"def eZDelc_{N} : Int := (eE4_3c_{N} - {_fmt_int_paren(j0)} * eDelc_{N}) % MMc_{N}",
        f"def mZDelc_{N} : Int := mE4_3c_{N} + {abs(j0)} * mDelc_{N}",
        "",
    ])

    # Active F, G basis elements and derivatives at M_cm
    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            i = tag[1]
            rlines.append(f"def eFgC_{N}_{bi} : Int := Ec_{N} {i}")
            rlines.append(f"def mFgC_{N}_{bi} : Int := Mc_{N} {i}")
            rlines.append(f"def deFgC_{N}_{bi} : Int := DEc_{N} {i}")
            rlines.append(f"def dmFgC_{N}_{bi} : Int := DMc_{N} {i}")
        elif tag[0] == "e4":
            rlines.append(f"def eFgC_{N}_{bi} : Int := Ee4c_{N}")
            rlines.append(f"def mFgC_{N}_{bi} : Int := Me4c_{N}")
            rlines.append(f"def deFgC_{N}_{bi} : Int := DEe4c_{N}")
            rlines.append(f"def dmFgC_{N}_{bi} : Int := DMe4c_{N}")
        elif tag[0] == "e4N":
            rlines.append(f"def eFgC_{N}_{bi} : Int := Ee4Nc_{N}")
            rlines.append(f"def mFgC_{N}_{bi} : Int := Me4Nc_{N}")
            rlines.append(f"def deFgC_{N}_{bi} : Int := DEe4Nc_{N}")
            rlines.append(f"def dmFgC_{N}_{bi} : Int := DMe4Nc_{N}")
        else:
            i, j = tag[1], tag[2]
            rlines.append(f"def eFgC_{N}_{bi} : Int := mulModP MMc_{N} (Ec_{N} {i}) (Ec_{N} {j})")
            rlines.append(f"def mFgC_{N}_{bi} : Int := Mc_{N} {i} * Mc_{N} {j}")
            rlines.append(f"def deFgC_{N}_{bi} : Int := mulModP MMc_{N} (DEc_{N} {i}) (Ec_{N} {j}) + mulModP MMc_{N} (Ec_{N} {i}) (DEc_{N} {j})")
            rlines.append(f"def dmFgC_{N}_{bi} : Int := DMc_{N} {i} * Mc_{N} {j} + Mc_{N} {i} * DMc_{N} {j}")
    rlines.append("")

    def _sum_fg(pairs, pref: str, use_abs: bool) -> str:
        if use_abs:
            parts = [f"{abs(c)} * {pref}_{N}_{bi}" for c, bi in pairs]
        else:
            parts = [f"{_fmt_int_paren(c)} * {pref}_{N}_{bi}" for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    def _sum_nf_c(use_abs: bool) -> str:
        if use_abs:
            parts = [f"{abs(c)} * Mc_{N} {idx}" for idx, c in nf_terms]
        else:
            parts = [f"{_fmt_int_paren(c)} * Ec_{N} {idx}" for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    rlines.extend([
        f"def eFc_{N} : Int := ({_sum_fg(f_nz, 'eFgC', False)}) % MMc_{N}",
        f"def mFc_{N} : Int := {_sum_fg(f_nz, 'mFgC', True)}",
        f"def eGc_{N} : Int := ({_sum_fg(g_nz, 'eFgC', False)}) % MMc_{N}",
        f"def mGc_{N} : Int := {_sum_fg(g_nz, 'mFgC', True)}",
        f"def deFc_{N} : Int := ({_sum_fg(f_nz, 'deFgC', False)}) % MMc_{N}",
        f"def dmFc_{N} : Int := {_sum_fg(f_nz, 'dmFgC', True)}",
        f"def deGc_{N} : Int := ({_sum_fg(g_nz, 'deFgC', False)}) % MMc_{N}",
        f"def dmGc_{N} : Int := {_sum_fg(g_nz, 'dmFgC', True)}",
        f"def ePhic_{N} : Int := ({_sum_nf_c(False)}) % MMc_{N}",
        f"def mPhic_{N} : Int := {_sum_nf_c(True)}",
        f"def eHc_{N} : Int := (mulModP MMc_{N} eFc_{N} deGc_{N} - mulModP MMc_{N} eGc_{N} deFc_{N}) % MMc_{N}",
        f"def mHc_{N} : Int := mFc_{N} * dmGc_{N} + mGc_{N} * dmFc_{N}",
        "",
    ])

    # Targets M_F, M_G, M_phi, M_H (all weight 14!)
    if wt == 4:
        targ_raw = {
            "F": (f"mulModP MMc_{N} eFc_{N} eE4E6c_{N}", f"mFc_{N} * mE4E6c_{N}"),
            "G": (f"mulModP MMc_{N} eGc_{N} eE4E6c_{N}", f"mGc_{N} * mE4E6c_{N}"),
            "phi": (f"mulModP MMc_{N} ePhic_{N} eE4_3c_{N}", f"mPhic_{N} * mE4_3c_{N}"),
            "H": (f"mulModP MMc_{N} eHc_{N} Ee4c_{N}", f"mHc_{N} * Me4c_{N}"),
        }
    else:
        targ_raw = {
            "F": (f"mulModP MMc_{N} eFc_{N} eE4_3c_{N}", f"mFc_{N} * mE4_3c_{N}"),
            "G": (f"mulModP MMc_{N} eGc_{N} eE4_3c_{N}", f"mGc_{N} * mE4_3c_{N}"),
            "phi": (f"mulModP MMc_{N} ePhic_{N} eE4_3c_{N}", f"mPhic_{N} * mE4_3c_{N}"),
            "H": (f"mulModP MMc_{N} eHc_{N} eE4_2c_{N}", f"mHc_{N} * mE4_2c_{N}"),
        }
    for k in t_names:
        rlines.append(f"def eTarg_{N}_{k} : Int := {targ_raw[k][0]}")
        rlines.append(f"def mTarg_{N}_{k} : Int := {targ_raw[k][1]}")
    rlines.append("")

    # Monomials of M10, M8, M2 (only active ones!)
    for i in act10:
        rlines.append(f"def eM10_{N}_{i} : Int := {_monomial_raw(b10_tags[i], N, 'e')}")
        rlines.append(f"def mM10_{N}_{i} : Int := {_monomial_raw(b10_tags[i], N, 'm')}")
    for i in act8:
        rlines.append(f"def eM8_{N}_{i} : Int := {_monomial_raw(b8_tags[i], N, 'e')}")
        rlines.append(f"def mM8_{N}_{i} : Int := {_monomial_raw(b8_tags[i], N, 'm')}")
    for i in act2:
        rlines.append(f"def eM2_{N}_{i} : Int := {_monomial_raw(b2_tags[i], N, 'e')}")
        rlines.append(f"def mM2_{N}_{i} : Int := {_monomial_raw(b2_tags[i], N, 'm')}")
    rlines.append("")

    def _sum_a_raw(pairs, wpref: str, use_abs: bool) -> str:
        if not pairs:
            return "0"
        if use_abs:
            parts = [f"{abs(v)} * m{wpref}_{N}_{i}" for i, v in pairs]
        else:
            parts = [f"{_fmt_int_paren(v)} * e{wpref}_{N}_{i}" for i, v in pairs]
        acc = _fold_tree(parts, lambda a, b: f"({a} + {b})")
        return acc if use_abs else f"({acc}) % MMc_{N}"

    # Emit A10, A11, A20, A21, A30, A31 and re/im residuals for each target k!
    for k in t_names:
        d = decomps[k]
        for fld, wpref in [("A10", "M10"), ("A11", "M10"), ("A20", "M8"), ("A21", "M8"), ("A30", "M2"), ("A31", "M2")]:
            rlines.append(f"def e{fld}_{N}_{k} : Int := {_sum_a_raw(d[fld], wpref, False)}")
            rlines.append(f"def m{fld}_{N}_{k} : Int := {_sum_a_raw(d[fld], wpref, True)}")
        dp41 = d_K * p41
        dp61 = d_K * p61
        p4_im = p40 + t_K * p41
        p6_im = p60 + t_K * p61
        # Exact expression matching Cert composition:
        # eRe = D * eTarg - (c0 * eE42E6 + (eA10*Ee4 - (p40*eA10 + dp41*eA11)*Ee4N) + (eA20*Ee6 - (p60*eA20 + dp61*eA21)*Ee6N) + eA30*eZDel)
        rlines.extend([
            f"def eRe_{N}_{k} : Int :=",
            f"  {_fmt_int_paren(d['D'])} * eTarg_{N}_{k} - (",
            f"    ({_fmt_int_paren(d['c0'])} * eE42E6c_{N} +",
            f"      (mulModP MMc_{N} eA10_{N}_{k} Ee4c_{N} - mulModP MMc_{N} (({_fmt_int_paren(p40)} * eA10_{N}_{k} + {_fmt_int_paren(dp41)} * eA11_{N}_{k}) % MMc_{N}) Ee4Nc_{N})) +",
            f"      (mulModP MMc_{N} eA20_{N}_{k} Ee6c_{N} - mulModP MMc_{N} (({_fmt_int_paren(p60)} * eA20_{N}_{k} + {_fmt_int_paren(dp61)} * eA21_{N}_{k}) % MMc_{N}) Ee6Nc_{N}) +",
            f"      mulModP MMc_{N} eA30_{N}_{k} eZDelc_{N})",
            f"def mRe_{N}_{k} : Int :=",
            f"  {abs(d['D'])} * mTarg_{N}_{k} + (",
            f"    ({abs(d['c0'])} * mE42E6c_{N} +",
            f"      (mA10_{N}_{k} * Me4c_{N} + ({abs(p40)} * mA10_{N}_{k} + {abs(dp41)} * mA11_{N}_{k}) * Me4Nc_{N})) +",
            f"      (mA20_{N}_{k} * Me6c_{N} + ({abs(p60)} * mA20_{N}_{k} + {abs(dp61)} * mA21_{N}_{k}) * Me6Nc_{N}) +",
            f"      mA30_{N}_{k} * mZDelc_{N})",
            f"def eIm_{N}_{k} : Int :=",
            f"  ({_fmt_int_paren(d['c1'])} * eE42E6c_{N} +",
            f"    (mulModP MMc_{N} eA11_{N}_{k} Ee4c_{N} - mulModP MMc_{N} (({_fmt_int_paren(p41)} * eA10_{N}_{k} + {_fmt_int_paren(p4_im)} * eA11_{N}_{k}) % MMc_{N}) Ee4Nc_{N})) +",
            f"    (mulModP MMc_{N} eA21_{N}_{k} Ee6c_{N} - mulModP MMc_{N} (({_fmt_int_paren(p61)} * eA20_{N}_{k} + {_fmt_int_paren(p6_im)} * eA21_{N}_{k}) % MMc_{N}) Ee6Nc_{N}) +",
            f"    mulModP MMc_{N} eA31_{N}_{k} eZDelc_{N}",
            f"def mIm_{N}_{k} : Int :=",
            f"  ({abs(d['c1'])} * mE42E6c_{N} +",
            f"    (mA11_{N}_{k} * Me4c_{N} + ({abs(p41)} * mA10_{N}_{k} + {abs(p4_im)} * mA11_{N}_{k}) * Me4Nc_{N})) +",
            f"    (mA21_{N}_{k} * Me6c_{N} + ({abs(p61)} * mA20_{N}_{k} + {abs(p6_im)} * mA21_{N}_{k}) * Me6Nc_{N}) +",
            f"    mA31_{N}_{k} * mZDelc_{N}",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem eRe_{N}_{k}_mod : eRe_{N}_{k} % MMc_{N} = 0 := by decide +kernel",
            "set_option maxRecDepth 200000 in",
            f"theorem mRe_{N}_{k}_lt : mRe_{N}_{k} < BBc_{N} := by decide +kernel",
            "set_option maxRecDepth 200000 in",
            f"theorem eIm_{N}_{k}_mod : eIm_{N}_{k} % MMc_{N} = 0 := by decide +kernel",
            "set_option maxRecDepth 200000 in",
            f"theorem mIm_{N}_{k}_lt : mIm_{N}_{k} < BBc_{N} := by decide +kernel",
            "",
        ])

    rlines.extend([f"end TauTrack.Level{N}", ""])
    pr = out_dir / f"BaseCert{N}_Raw.lean"
    _write(pr, "\n".join(rlines))

    # --- Emit BaseCert<N>.lean ---
    clines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{N}",
        f"import TauTrack.Level{N}.EtaCert{N}",
        f"import TauTrack.Level{N}.BaseCert{N}_Raw",
        "import TauTrack.HeegnerDenom.CmIdealFourteen",
        "",
        "/-!",
        f"# Weight-14 CM ideal evaluations of `F, G, φ, h` for `{spec.label}` (Sturm {M_cm})",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open PowerSeries",
        "open scoped MatrixGroups",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam",
        "open TauTrack.BSDLadder.X0ThirtySeven (zN zT)",
        "open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)",
        "open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge",
        "open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.CmIdealFourteen",
        "open TauTrack.HeegnerBridge.Instances",
        "",
        f"private theorem fact_prime_{N}_cm : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_{N}_cm",
        "",
        f"private theorem agree_thC_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    AgreeTo {M_cm} (thetaZ (lat{N} k)) (zN (shC_{N} k)) := fun n hn ↦ by",
        f"  have htake (l : List ℕ) : zN (l.take {M_cm + 1}) n = zN l n := by",
        f"    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_cm + 1})]",
        f"  simpa [shC_{N}, htake] using agree{N}_sturm k hk n (by omega)",
        "",
        f"private theorem cert_thC_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    Cert BBc_{N} {M_cm} (thetaZ (lat{N} k)) (Ec_{N} k) (Mc_{N} k) :=",
        f"  cert_of_agree_pure BBc_{N} (agree_thC_{N} hk) (length_shC_{N} k hk)",
        "",
        f"private theorem cert_dthC_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta (thetaZ (lat{N} k))) (DEc_{N} k) (DMc_{N} k) :=",
        f"  cert_theta_of_agree_pure BBc_{N} (agree_thC_{N} hk) (length_shC_{N} k hk)",
        "",
    ]

    for nm, tab, ser, agree_thm in [
        ("e4", f"e4C_{N}", "e4Z", f"agreeZ_e4_{N}"),
        ("e4N", f"e4NC_{N}", f"e4NZ {N}", f"agreeZ_e4N_{N}"),
        ("e6", f"e6C_{N}", "e6Z", f"agreeZ_e6_{N}"),
        ("e6N", f"e6NC_{N}", f"e6NZ {N}", f"agreeZ_e6N_{N}"),
        ("pent", f"pentC_{N}", "PowerSeries.pentagonalSeries ℤ", f"agreeZ_pent{N}"),
    ]:
        e_nm = f"E{nm}c_{N}"
        m_nm = f"M{nm}c_{N}"
        clines.extend([
            f"private theorem cert_{nm}C_{N} : Cert BBc_{N} {M_cm} ({ser}) {e_nm} {m_nm} :=",
            f"  cert_of_agree_zT_pure BBc_{N} (fun n hn ↦ by",
            f"    have htake : zT ({nm}Tab{N}.take {M_cm + 1}) n = zT {nm}Tab{N} n := by",
            f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_cm + 1})]",
            f"    simpa [{tab}, htake] using {agree_thm} n (by omega)) length_{tab}",
            "",
        ])
    if uses_de4:
        clines.extend([
            f"private theorem cert_de4C_{N} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta e4Z) DEe4c_{N} DMe4c_{N} :=",
            f"  cert_of_agree_zT_pure BBc_{N} (fun n hn ↦ by",
            f"    have htake : zT (de4Tab{N}.take {M_cm + 1}) n = zT de4Tab{N} n := by",
            f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_cm + 1})]",
            f"    simpa [de4C_{N}, htake] using agreeZ_de4_{N} n (by omega)) length_de4C_{N}",
            "",
        ])
    if uses_de4N:
        clines.extend([
            f"private theorem cert_de4NC_{N} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta (e4NZ {N})) DEe4Nc_{N} DMe4Nc_{N} :=",
            f"  cert_of_agree_zT_pure BBc_{N} (fun n hn ↦ by",
            f"    have htake : zT (de4NTab{N}.take {M_cm + 1}) n = zT de4NTab{N} n := by",
            f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_cm + 1})]",
            f"    simpa [de4NC_{N}, htake] using agreeZ_de4N_{N} n (by omega)) length_de4NC_{N}",
            "",
        ])

    # Shared E4^2, E4^3, E4*E6, E4^2*E6, ZDel defs & certs
    clines.extend([
        f"private def E4_2Z_{N} : ℤ⟦X⟧ := e4Z * e4Z",
        f"private def E4_3Z_{N} : ℤ⟦X⟧ := E4_2Z_{N} * e4Z",
        f"private def E4E6Z_{N} : ℤ⟦X⟧ := e4Z * e6Z",
        f"private def E42E6Z_{N} : ℤ⟦X⟧ := E4_2Z_{N} * e6Z",
        f"private def ZDelZ_{N} : ℤ⟦X⟧ := E4_3Z_{N} - C {_fmt_int_paren(j0)} * deltaZ",
        "",
        f"private def E4_2MF_{N} : ModularForm (Γ {N}) 8 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e4Form {N}))",
        f"private def E4_3MF_{N} : ModularForm (Γ {N}) 12 := ModularForm.mcast (by norm_num) (E4_2MF_{N}.mul (e4Form {N}))",
        f"private def E4E6MF_{N} : ModularForm (Γ {N}) 10 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e6Form {N}))",
        f"private def E42E6MF_{N} : ModularForm (Γ {N}) 14 := ModularForm.mcast (by norm_num) (E4_2MF_{N}.mul (e6Form {N}))",
        f"private def ZDelMF_{N} : ModularForm (Γ {N}) 12 := E4_3MF_{N} - ({_fmt_int_paren(j0)} : ℂ) • deltaFormN {N}",
        "",
        "private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}",
        "    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :",
        "    Cert B M (C c * f) (c * e) (c * m) := by",
        "  simpa only [abs_of_nonneg hc] using h.C_mul c",
        "",
        "private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}",
        "    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :",
        "    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by",
        "  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)",
        "",
        f"private theorem cert_E4_2C_{N} : Cert BBc_{N} {M_cm} E4_2Z_{N} eE4_2c_{N} mE4_2c_{N} := cert_mul_modP cert_e4C_{N} cert_e4C_{N}",
        f"private theorem cert_E4_3C_{N} : Cert BBc_{N} {M_cm} E4_3Z_{N} eE4_3c_{N} mE4_3c_{N} := cert_mul_modP cert_E4_2C_{N} cert_e4C_{N}",
        f"private theorem cert_E4E6C_{N} : Cert BBc_{N} {M_cm} E4E6Z_{N} eE4E6c_{N} mE4E6c_{N} := cert_mul_modP cert_e4C_{N} cert_e6C_{N}",
        f"private theorem cert_E42E6C_{N} : Cert BBc_{N} {M_cm} E42E6Z_{N} eE42E6c_{N} mE42E6c_{N} := cert_mul_modP cert_E4_2C_{N} cert_e6C_{N}",
        f"private theorem cert_ZDelC_{N} : Cert BBc_{N} {M_cm} ZDelZ_{N} eZDelc_{N} mZDelc_{N} :=",
        f"  cert_mod_eq (cert_E4_3C_{N}.sub {_cmul_lean(f'cert_deltaZ_pure cert_pentC_{N}', j0)})",
        "",
        f"private theorem map_E4_2Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4_2Z_{N} = qExpansion 1 E4_2MF_{N} := by",
        f"  rw [E4_2Z_{N}, map_mul, map_e4Z {N}, E4_2MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"private theorem map_E4_3Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4_3Z_{N} = qExpansion 1 E4_3MF_{N} := by",
        f"  rw [E4_3Z_{N}, map_mul, map_E4_2Z_{N}, map_e4Z {N}, E4_3MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"private theorem map_E4E6Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E4E6Z_{N} = qExpansion 1 E4E6MF_{N} := by",
        f"  rw [E4E6Z_{N}, map_mul, map_e4Z {N}, map_e6Z {N}, E4E6MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"private theorem map_E42E6Z_{N} : PowerSeries.map (Int.castRingHom ℂ) E42E6Z_{N} = qExpansion 1 E42E6MF_{N} := by",
        f"  rw [E42E6Z_{N}, map_mul, map_E4_2Z_{N}, map_e6Z {N}, E42E6MF_{N}, ModularForm.qExpansion_mcast, qExpansion_mul']",
        f"private theorem qExp_mf_add {{w : ℤ}} (A B : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(A + B)) = qExpansion 1 (⇑A) + qExpansion 1 (⇑B) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_add hA hB",
        "",
        f"private theorem qExp_mf_sub {{w : ℤ}} (A B : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(A - B)) = qExpansion 1 (⇑A) - qExpansion 1 (⇑B) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_sub hA hB",
        "",
        f"private theorem qExp_mf_smul {{w : ℤ}} (c : ℂ) (A : ModularForm (Γ {N}) w) :",
        "    qExpansion 1 (⇑(c • A)) = c • qExpansion 1 (⇑A) := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_smul hA c",
        "",
        f"private theorem qExp_mf_zero {{w : ℤ}} :",
        f"    qExpansion 1 (⇑(0 : ModularForm (Γ {N}) w)) = 0 := by",
        f"  rw [qExpansion_eq_qExpansionAt (0 : ModularForm (Γ {N}) w), map_zero]",
        "",
        f"private theorem map_ZDelZ_{N} : PowerSeries.map (Int.castRingHom ℂ) ZDelZ_{N} = qExpansion 1 ZDelMF_{N} := by",
        f"  rw [ZDelZ_{N}, ZDelMF_{N}, qExp_mf_sub, qExp_mf_smul, map_sub, map_mul, map_C, map_E4_3Z_{N}, map_deltaZ {N}, smul_eq_C_mul]",
        "  simp only [eq_intCast, Int.cast_ofNat]" if j0 >= 0 else "  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]",
        "",
    ])

    # Certs for F, G, phi, H and targets at M_cm!
    for bi in active_fg:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            i = tag[1]
            clines.append(f"private theorem cert_fgC_{N}_{bi} : Cert BBc_{N} {M_cm} bZ_{N}_{bi} eFgC_{N}_{bi} mFgC_{N}_{bi} := cert_thC_{N} (k := {i}) (by decide)")
            clines.append(f"private theorem cert_dfgC_{N}_{bi} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) deFgC_{N}_{bi} dmFgC_{N}_{bi} := cert_dthC_{N} (k := {i}) (by decide)")
        elif tag[0] == "e4":
            clines.append(f"private theorem cert_fgC_{N}_{bi} : Cert BBc_{N} {M_cm} bZ_{N}_{bi} eFgC_{N}_{bi} mFgC_{N}_{bi} := cert_e4C_{N}")
            clines.append(f"private theorem cert_dfgC_{N}_{bi} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) deFgC_{N}_{bi} dmFgC_{N}_{bi} := cert_de4C_{N}")
        elif tag[0] == "e4N":
            clines.append(f"private theorem cert_fgC_{N}_{bi} : Cert BBc_{N} {M_cm} bZ_{N}_{bi} eFgC_{N}_{bi} mFgC_{N}_{bi} := cert_e4NC_{N}")
            clines.append(f"private theorem cert_dfgC_{N}_{bi} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) deFgC_{N}_{bi} dmFgC_{N}_{bi} := cert_de4NC_{N}")
        else:
            i, j = tag[1], tag[2]
            clines.append(f"private theorem cert_fgC_{N}_{bi} : Cert BBc_{N} {M_cm} bZ_{N}_{bi} eFgC_{N}_{bi} mFgC_{N}_{bi} := cert_mul_modP (cert_thC_{N} (k := {i}) (by decide)) (cert_thC_{N} (k := {j}) (by decide))")
            clines.append(f"private theorem cert_dfgC_{N}_{bi} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta bZ_{N}_{bi}) deFgC_{N}_{bi} dmFgC_{N}_{bi} := by")
            clines.append(f"  rw [bZ_{N}_{bi}, Szpiro.Cartier.theta_mul]")
            clines.append(f"  exact (cert_mul_modP (cert_dthC_{N} (k := {i}) (by decide)) (cert_thC_{N} (k := {j}) (by decide))).add (cert_mul_modP (cert_thC_{N} (k := {i}) (by decide)) (cert_dthC_{N} (k := {j}) (by decide)))")

    def _cert_fg_sum(pairs, cpref: str) -> str:
        parts = [_cmul_lean(f"{cpref}_{N}_{bi}", c) for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return f"cert_mod_eq ({acc})"

    def _cert_nf_c() -> str:
        parts = [_cmul_lean(f"cert_thC_{N} (k := {idx}) (by decide)", c) for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return f"cert_mod_eq ({acc})"

    clines.extend([
        f"private theorem cert_Fc_{N} : Cert BBc_{N} {M_cm} F{N} eFc_{N} mFc_{N} := {_cert_fg_sum(f_nz, 'cert_fgC')}",
        f"private theorem cert_Gc_{N} : Cert BBc_{N} {M_cm} G{N} eGc_{N} mGc_{N} := {_cert_fg_sum(g_nz, 'cert_fgC')}",
        f"private theorem cert_dFc_{N} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta F{N}) deFc_{N} dmFc_{N} := by",
        f"  rw [F{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"  exact {_cert_fg_sum(f_nz, 'cert_dfgC')}",
        f"private theorem cert_dGc_{N} : Cert BBc_{N} {M_cm} (Szpiro.Cartier.theta G{N}) deGc_{N} dmGc_{N} := by",
        f"  rw [G{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"  exact {_cert_fg_sum(g_nz, 'cert_dfgC')}",
        f"private theorem cert_Phic_{N} : Cert BBc_{N} {M_cm} phi{N} ePhic_{N} mPhic_{N} := {_cert_nf_c()}",
        f"private theorem cert_Hc_{N} : Cert BBc_{N} {M_cm} h{N} eHc_{N} mHc_{N} := cert_mod_eq ((cert_mul_modP cert_Fc_{N} cert_dGc_{N}).sub (cert_mul_modP cert_Gc_{N} cert_dFc_{N}))",
        "",
    ])

    # Targets Z and MF + maps + certs
    if wt == 4:
        targ_spec = {
            "F": (f"F{N} * E4E6Z_{N}", f"ModularForm.mcast (by norm_num) (F{N}MF.mul E4E6MF_{N})", f"cert_mul_modP cert_Fc_{N} cert_E4E6C_{N}", f"map_F{N}", f"map_E4E6Z_{N}"),
            "G": (f"G{N} * E4E6Z_{N}", f"ModularForm.mcast (by norm_num) (G{N}MF.mul E4E6MF_{N})", f"cert_mul_modP cert_Gc_{N} cert_E4E6C_{N}", f"map_G{N}", f"map_E4E6Z_{N}"),
            "phi": (f"phi{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (phi{N}MF.mul E4_3MF_{N})", f"cert_mul_modP cert_Phic_{N} cert_E4_3C_{N}", f"map_phi{N}", f"map_E4_3Z_{N}"),
            "H": (f"h{N} * e4Z", f"ModularForm.mcast (by norm_num) (h{N}MF.mul (e4Form {N}))", f"cert_mul_modP cert_Hc_{N} cert_e4C_{N}", f"map_h{N}", f"map_e4Z {N}"),
        }
    else:
        targ_spec = {
            "F": (f"F{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (F{N}MF.mul E4_3MF_{N})", f"cert_mul_modP cert_Fc_{N} cert_E4_3C_{N}", f"map_F{N}", f"map_E4_3Z_{N}"),
            "G": (f"G{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (G{N}MF.mul E4_3MF_{N})", f"cert_mul_modP cert_Gc_{N} cert_E4_3C_{N}", f"map_G{N}", f"map_E4_3Z_{N}"),
            "phi": (f"phi{N} * E4_3Z_{N}", f"ModularForm.mcast (by norm_num) (phi{N}MF.mul E4_3MF_{N})", f"cert_mul_modP cert_Phic_{N} cert_E4_3C_{N}", f"map_phi{N}", f"map_E4_3Z_{N}"),
            "H": (f"h{N} * E4_2Z_{N}", f"ModularForm.mcast (by norm_num) (h{N}MF.mul E4_2MF_{N})", f"cert_mul_modP cert_Hc_{N} cert_E4_2C_{N}", f"map_h{N}", f"map_E4_2Z_{N}"),
        }
    for k in t_names:
        tz, tmf, tcert, m1, m2 = targ_spec[k]
        clines.append(f"private def targZ_{N}_{k} : ℤ⟦X⟧ := {tz}")
        clines.append(f"private def targMF_{N}_{k} : ModularForm (Γ {N}) 14 := {tmf}")
        clines.append(f"private theorem cert_targ_{N}_{k} : Cert BBc_{N} {M_cm} targZ_{N}_{k} eTarg_{N}_{k} mTarg_{N}_{k} := {tcert}")
        clines.append(f"private theorem map_targ_{N}_{k} : PowerSeries.map (Int.castRingHom ℂ) targZ_{N}_{k} = qExpansion 1 targMF_{N}_{k} := by")
        clines.append(f"  rw [targZ_{N}_{k}, map_mul, {m1}, {m2}, targMF_{N}_{k}, ModularForm.qExpansion_mcast, qExpansion_mul']")
    clines.append("")

    # Basis monomials M10, M8, M2 (Z, MF, map, Cert)
    for wpref, w_int, act_list, tags in [
        ("M10", 10, act10, b10_tags),
        ("M8", 8, act8, b8_tags),
        ("M2", 2, act2, b2_tags),
    ]:
        for i in act_list:
            tup = tags[i]
            clines.append(f"private def {wpref}Z_{N}_{i} : ℤ⟦X⟧ := {_monomial_z(tup, N)}")
            clines.append(f"private def {wpref}MF_{N}_{i} : ModularForm (Γ {N}) {w_int} := {_monomial_mf(tup, N, w_int)}")
            clines.append(f"private theorem cert_{wpref}_{N}_{i} : Cert BBc_{N} {M_cm} {wpref}Z_{N}_{i} e{wpref}_{N}_{i} m{wpref}_{N}_{i} := {_monomial_cert(tup, N)}")
            clines.append(f"private theorem map_{wpref}_{N}_{i} : PowerSeries.map (Int.castRingHom ℂ) {wpref}Z_{N}_{i} = qExpansion 1 {wpref}MF_{N}_{i} := by")
            clines.append(f"  rw [{wpref}Z_{N}_{i}, {wpref}MF_{N}_{i}]")
            gtup = (tup,) if isinstance(tup[0], str) else tup
            mlems = []
            if len(gtup) > 1:
                mlems.extend(["map_mul", "ModularForm.qExpansion_mcast", "qExpansion_mul'"])
            tkinds = {g[0] for g in gtup}
            if "th" in tkinds:
                mlems.append("map_thetaZ")
            if "e4" in tkinds:
                mlems.append(f"map_e4Z {N}")
            if "e4N" in tkinds:
                mlems.append(f"map_e4NZ {N}")
            if "e6" in tkinds:
                mlems.append(f"map_e6Z {N}")
            if "e6N" in tkinds:
                mlems.append(f"map_e6NZ {N}")
            clines.append(f"  simp only [{', '.join(mlems)}]")
    clines.append("")

    # Helper lemma for zero certificate
    clines.extend([
        f"private theorem cert_zero_cm : Cert BBc_{N} {M_cm} (0 : ℤ⟦X⟧) 0 0 := by",
        "  constructor <;> simp [ev, nu]",
        "",
    ])

    def _a_z_expr(pairs, wpref: str) -> str:
        if not pairs:
            return "0"
        parts = [f"C {_fmt_int_paren(v)} * {wpref}Z_{N}_{i}" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"({a} + {b})")

    def _a_mf_expr(pairs, wpref: str) -> str:
        if not pairs:
            return "0"
        parts = [f"({_fmt_int_paren(v)} : ℂ) • {wpref}MF_{N}_{i}" for i, v in pairs]
        return _fold_tree(parts, lambda a, b: f"({a} + {b})")

    def _a_cert_expr(pairs, wpref: str) -> str:
        if not pairs:
            return "cert_zero_cm"
        parts = [_cmul_lean(f"cert_{wpref}_{N}_{i}", v) for i, v in pairs]
        return f"cert_mod_eq ({_fold_tree(parts, lambda a, b: f'(({a}).add ({b}))')})"

    dp41 = d_K * p41
    dp61 = d_K * p61
    p4_im = p40 + t_K * p41
    p6_im = p60 + t_K * p61

    # Emit Sturm + evaluation theorem for each of the 4 targets!
    for k in t_names:
        d = decomps[k]
        for fld, wpref, w_int in [("A10", "M10", 10), ("A11", "M10", 10), ("A20", "M8", 8), ("A21", "M8", 8), ("A30", "M2", 2), ("A31", "M2", 2)]:
            clines.append(f"private def {fld}Z_{N}_{k} : ℤ⟦X⟧ := {_a_z_expr(d[fld], wpref)}")
            clines.append(f"private def {fld}MF_{N}_{k} : ModularForm (Γ {N}) {w_int} := {_a_mf_expr(d[fld], wpref)}")
            clines.append(f"private theorem cert_{fld}_{N}_{k} : Cert BBc_{N} {M_cm} {fld}Z_{N}_{k} e{fld}_{N}_{k} m{fld}_{N}_{k} := {_a_cert_expr(d[fld], wpref)}")
            map_rws = ", ".join(f"map_{wpref}_{N}_{i}" for i, _ in d[fld])
            clines.append(f"private theorem map_{fld}_{N}_{k} : PowerSeries.map (Int.castRingHom ℂ) {fld}Z_{N}_{k} = qExpansion 1 {fld}MF_{N}_{k} := by")
            if d[fld]:
                clines.append(f"  rw [{fld}Z_{N}_{k}, {fld}MF_{N}_{k}]")
                alems = ["qExp_mf_smul", "map_mul", "map_C", "smul_eq_C_mul"]
                if len(d[fld]) > 1:
                    alems = ["qExp_mf_add", "map_add"] + alems
                clines.append(f"  simp only [{', '.join(alems)}, {map_rws}]")
                has_neg_fld = any(v < 0 for _, v in d[fld])
                cast_lems = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if has_neg_fld else "eq_intCast, Int.cast_ofNat"
                clines.append(f"  simp only [{cast_lems}]")
            else:
                clines.append(f"  rw [{fld}Z_{N}_{k}, {fld}MF_{N}_{k}, map_zero, qExp_mf_zero]")

        # Define rhsReMF, rhsImMF and prove sturm_re / sturm_im!
        re_has_neg = any(v < 0 for v in (d["c0"], p40, dp41, p60, dp61))
        im_has_neg = any(v < 0 for v in (d["c1"], p41, p4_im, p61, p6_im))
        re_cast = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if re_has_neg else "eq_intCast, Int.cast_ofNat"
        im_cast = "eq_intCast, Int.cast_neg, Int.cast_ofNat" if im_has_neg else "eq_intCast, Int.cast_ofNat"
        clines.extend([
            f"private def rhsReMF_{N}_{k} : ModularForm (Γ {N}) 14 :=",
            f"  (({_fmt_int_paren(d['c0'])} : ℂ) • E42E6MF_{N} +",
            f"    (ModularForm.mcast (by norm_num) (A10MF_{N}_{k}.mul (e4Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p40)} : ℂ) • A10MF_{N}_{k} + ({_fmt_int_paren(dp41)} : ℂ) • A11MF_{N}_{k}).mul (e4NForm {N})))) +",
            f"    (ModularForm.mcast (by norm_num) (A20MF_{N}_{k}.mul (e6Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p60)} : ℂ) • A20MF_{N}_{k} + ({_fmt_int_paren(dp61)} : ℂ) • A21MF_{N}_{k}).mul (e6NForm {N}))) +",
            f"    ModularForm.mcast (by norm_num) (A30MF_{N}_{k}.mul ZDelMF_{N})",
            f"private def rhsImMF_{N}_{k} : ModularForm (Γ {N}) 14 :=",
            f"  (({_fmt_int_paren(d['c1'])} : ℂ) • E42E6MF_{N} +",
            f"    (ModularForm.mcast (by norm_num) (A11MF_{N}_{k}.mul (e4Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p41)} : ℂ) • A10MF_{N}_{k} + ({_fmt_int_paren(p4_im)} : ℂ) • A11MF_{N}_{k}).mul (e4NForm {N})))) +",
            f"    (ModularForm.mcast (by norm_num) (A21MF_{N}_{k}.mul (e6Form {N})) -",
            f"      ModularForm.mcast (by norm_num) ((({_fmt_int_paren(p61)} : ℂ) • A20MF_{N}_{k} + ({_fmt_int_paren(p6_im)} : ℂ) • A21MF_{N}_{k}).mul (e6NForm {N}))) +",
            f"    ModularForm.mcast (by norm_num) (A31MF_{N}_{k}.mul ZDelMF_{N})",
            "",
            f"private theorem sturm_re_{N}_{k} : ({_fmt_int_paren(d['D'])} : ℂ) • targMF_{N}_{k} = rhsReMF_{N}_{k} := by",
            f"  have hcert := {_cmul_lean(f'cert_targ_{N}_{k}', d['D'])}.sub",
            f"    (((({_cmul_lean(f'cert_E42E6C_{N}', d['c0'])}).add",
            f"      ((cert_mul_modP cert_A10_{N}_{k} cert_e4C_{N}).sub (cert_mul_modP (cert_mod_eq (({_cmul_lean(f'cert_A10_{N}_{k}', p40)}).add {_cmul_lean(f'cert_A11_{N}_{k}', dp41)})) cert_e4NC_{N}))).add",
            f"      ((cert_mul_modP cert_A20_{N}_{k} cert_e6C_{N}).sub (cert_mul_modP (cert_mod_eq (({_cmul_lean(f'cert_A20_{N}_{k}', p60)}).add {_cmul_lean(f'cert_A21_{N}_{k}', dp61)})) cert_e6NC_{N}))).add",
            f"      (cert_mul_modP cert_A30_{N}_{k} cert_ZDelC_{N}))",
            f"  have hL : qExpansion 1 (⇑(({_fmt_int_paren(d['D'])} : ℂ) • targMF_{N}_{k})) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (C {_fmt_int_paren(d['D'])} * targZ_{N}_{k}) := by",
            f"    rw [qExp_mf_smul, ← map_targ_{N}_{k}, smul_eq_C_mul, map_mul, map_C]",
            "    simp only [eq_intCast, Int.cast_ofNat]",
            f"  have hR : qExpansion 1 (⇑rhsReMF_{N}_{k}) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (((C {_fmt_int_paren(d['c0'])} * E42E6Z_{N} +",
            f"        (A10Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p40)} * A10Z_{N}_{k} + C {_fmt_int_paren(dp41)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A20Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p60)} * A20Z_{N}_{k} + C {_fmt_int_paren(dp61)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A30Z_{N}_{k} * ZDelZ_{N}) := by",
            f"    rw [rhsReMF_{N}_{k}]",
            f"    simp only [qExp_mf_add, qExp_mf_sub, qExp_mf_smul, ModularForm.qExpansion_mcast, qExpansion_mul',",
            f"      ← map_E42E6Z_{N}, ← map_A10_{N}_{k}, ← map_A11_{N}_{k}, ← map_A20_{N}_{k}, ← map_A21_{N}_{k},",
            f"      ← map_A30_{N}_{k}, ← map_e4Z {N}, ← map_e4NZ {N}, ← map_e6Z {N}, ← map_e6NZ {N}, ← map_ZDelZ_{N},",
            "      smul_eq_C_mul, map_add, map_sub, map_mul, map_C]",
            f"    simp only [{re_cast}]",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_cm} := by simpa using hi",
            "  rw [hw, hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map]",
            f"  have h0 := hcert.coeff_eq_zero eRe_{N}_{k}_mod mRe_{N}_{k}_lt i hiM",
            "  rw [map_sub, sub_eq_zero] at h0",
            "  exact congrArg (Int.castRingHom ℂ) h0",
            "",
            f"private theorem sturm_im_{N}_{k} : (0 : ModularForm (Γ {N}) 14) = rhsImMF_{N}_{k} := by",
            f"  have hcert :=",
            f"    (((({_cmul_lean(f'cert_E42E6C_{N}', d['c1'])}).add",
            f"      ((cert_mul_modP cert_A11_{N}_{k} cert_e4C_{N}).sub (cert_mul_modP (cert_mod_eq (({_cmul_lean(f'cert_A10_{N}_{k}', p41)}).add {_cmul_lean(f'cert_A11_{N}_{k}', p4_im)})) cert_e4NC_{N}))).add",
            f"      ((cert_mul_modP cert_A21_{N}_{k} cert_e6C_{N}).sub (cert_mul_modP (cert_mod_eq (({_cmul_lean(f'cert_A20_{N}_{k}', p61)}).add {_cmul_lean(f'cert_A21_{N}_{k}', p6_im)})) cert_e6NC_{N}))).add",
            f"      (cert_mul_modP cert_A31_{N}_{k} cert_ZDelC_{N}))",
            f"  have hR : qExpansion 1 (⇑rhsImMF_{N}_{k}) =",
            f"      PowerSeries.map (Int.castRingHom ℂ) (((C {_fmt_int_paren(d['c1'])} * E42E6Z_{N} +",
            f"        (A11Z_{N}_{k} * e4Z - (C {_fmt_int_paren(p41)} * A10Z_{N}_{k} + C {_fmt_int_paren(p4_im)} * A11Z_{N}_{k}) * e4NZ {N})) +",
            f"        (A21Z_{N}_{k} * e6Z - (C {_fmt_int_paren(p61)} * A20Z_{N}_{k} + C {_fmt_int_paren(p6_im)} * A21Z_{N}_{k}) * e6NZ {N})) +",
            f"        A31Z_{N}_{k} * ZDelZ_{N}) := by",
            f"    rw [rhsImMF_{N}_{k}]",
            f"    simp only [qExp_mf_add, qExp_mf_sub, qExp_mf_smul, ModularForm.qExpansion_mcast, qExpansion_mul',",
            f"      ← map_E42E6Z_{N}, ← map_A10_{N}_{k}, ← map_A11_{N}_{k}, ← map_A20_{N}_{k}, ← map_A21_{N}_{k},",
            f"      ← map_A31_{N}_{k}, ← map_e4Z {N}, ← map_e4NZ {N}, ← map_e6Z {N}, ← map_e6NZ {N}, ← map_ZDelZ_{N},",
            "      smul_eq_C_mul, map_add, map_sub, map_mul, map_C]",
            f"    simp only [{im_cast}]",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_cm} := by simpa using hi",
            "  rw [hw, qExp_mf_zero, hR, map_zero, PowerSeries.coeff_map]",
            f"  have h0 := hcert.coeff_eq_zero eIm_{N}_{k}_mod mIm_{N}_{k}_lt i hiM",
            "  rw [h0, map_zero]",
            "",
            f"/-- Weight-14 CM evaluation of `{k}` at any `τ₁` satisfying the CM relations. -/",
            f"theorem eval_{N}_{k} {{τ₀ τ₁ : ℍ}} {{γ₁ γ_N : SL(2, ℤ)}}",
            f"    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL {N} • τ₁ = γ_N • τ₀)",
            f"    {{πC ωC : ℂ}} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)",
            f"    (hπ4 : πC ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ωC)",
            f"    (hπ6 : πC ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ωC)",
            f"    (hω_sq : ωC ^ 2 = ({_fmt_int_paren(d_K)} : ℂ) + ({_fmt_int_paren(t_K)} : ℂ) * ωC)",
            f"    (hj : j τ₁ = ({_fmt_int_paren(j0)} : ℂ)) :",
            f"    targMF_{N}_{k} τ₁ = (((({_fmt_int_paren(d['c0'])} : ℂ) + ({_fmt_int_paren(d['c1'])} : ℂ) * ωC) / ({_fmt_int_paren(d['D'])} : ℂ)) * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁)) := by",
            f"  have hre := congrFun (congrArg DFunLike.coe sturm_re_{N}_{k}) τ₁",
            f"  have him := congrFun (congrArg DFunLike.coe sturm_im_{N}_{k}) τ₁",
            f"  refine eval_of_cm_ideal_fourteen h1 hN (by norm_num : ({_fmt_int_paren(d['D'])} : ℂ) ≠ 0) hπ hπ4 hπ6 hω_sq hj",
            f"    (A₁₀ := A10MF_{N}_{k} τ₁) (A₁₁ := A11MF_{N}_{k} τ₁)",
            f"    (A₂₀ := A20MF_{N}_{k} τ₁) (A₂₁ := A21MF_{N}_{k} τ₁)",
            f"    (A₃₀ := A30MF_{N}_{k} τ₁) (A₃₁ := A31MF_{N}_{k} τ₁) ?_ ?_",
            "  · convert hre using 1",
            f"    simp only [rhsReMF_{N}_{k}, E42E6MF_{N}, E4_2MF_{N}, ZDelMF_{N}, E4_3MF_{N},",
            "      FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul,",
            "      ModularForm.mcast_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,",
            "      smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply]",
            "    ring",
            "  · convert him using 1",
            f"    simp only [rhsImMF_{N}_{k}, E42E6MF_{N}, E4_2MF_{N}, ZDelMF_{N}, E4_3MF_{N},",
            "      FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul,",
            "      ModularForm.mcast_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,",
            "      smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply]",
            "    ring",
            "",
        ])

    # Export clean reduced evaluation theorems for F, G, phi, h!
    for k, fn_name, rhs_fmt in (
        [
            ("F", f"F{N}MF τ₁", "val * ModularForm.E₄ τ₁"),
            ("G", f"G{N}MF τ₁", "val * ModularForm.E₄ τ₁"),
            ("phi", f"phi{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            ("H", f"h{N}MF τ₁", "val * (ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁)"),
        ]
        if wt == 4
        else [
            ("F", f"F{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            ("G", f"G{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            ("phi", f"phi{N}MF τ₁ * ModularForm.E₄ τ₁", "val * ModularForm.E₆ τ₁"),
            ("H", f"h{N}MF τ₁", "val * ModularForm.E₆ τ₁"),
        ]
    ):
        d = decomps[k]
        val_str = f"((({_fmt_int_paren(d['c0'])} : ℂ) + ({_fmt_int_paren(d['c1'])} : ℂ) * ωC) / ({_fmt_int_paren(d['D'])} : ℂ))"
        rhs_s = rhs_fmt.replace("val", val_str)
        clines.extend([
            f"theorem cm_eval_{N}_{k} {{τ₀ τ₁ : ℍ}} {{γ₁ γ_N : SL(2, ℤ)}}",
            f"    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL {N} • τ₁ = γ_N • τ₀)",
            f"    {{πC ωC : ℂ}} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)",
            f"    (hπ4 : πC ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ωC)",
            f"    (hπ6 : πC ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ωC)",
            f"    (hω_sq : ωC ^ 2 = ({_fmt_int_paren(d_K)} : ℂ) + ({_fmt_int_paren(t_K)} : ℂ) * ωC)",
            f"    (hj : j τ₁ = ({_fmt_int_paren(j0)} : ℂ)) :",
            f"    {fn_name} = {rhs_s} := by",
            f"  have h := eval_{N}_{k} h1 hN hπ hπ4 hπ6 hω_sq hj",
            f"  have hE4 : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj (by norm_num)",
        ])
        if wt == 4 and k in ("F", "G"):
            clines.extend([
                f"  have hE6 : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj (by norm_num)",
                f"  simp only [targMF_{N}_{k}, E4E6MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at h",
                "  apply mul_right_cancel₀ (mul_ne_zero hE4 hE6); linear_combination h",
            ])
        elif wt == 4 and k == "H":
            clines.extend([
                f"  simp only [targMF_{N}_{k}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ hE4; linear_combination h",
            ])
        elif wt == 2 and k == "H":
            clines.extend([
                f"  simp only [targMF_{N}_{k}, E4_2MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination h",
            ])
        else:
            clines.extend([
                f"  simp only [targMF_{N}_{k}, E4_3MF_{N}, E4_2MF_{N}, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, e4Form_apply] at h",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination h",
            ])
        clines.append("")

    clines.extend([f"end TauTrack.Level{N}", ""])
    pc = out_dir / f"BaseCert{N}.lean"
    _write(pc, "\n".join(clines))
    return [pr, pc]


def emit_basepoint(out_dir: Path, data: Dict, fg: Dict, cm: Dict, cm14: Dict) -> Path:
    spec = data["spec"]
    N = data["N"]
    wt = fg["wt"]
    is_k2 = spec.cm_field == "Kneg2"
    K = "Kneg2" if is_k2 else "Kneg7"
    finrank_K = "finrank_Kneg2" if is_k2 else "finrank_Kneg7"
    hdiscr_K = "hdiscr_Kneg2" if is_k2 else "hdiscr_Kneg7'"
    hCl_K = "hCl_Kneg2" if is_k2 else "hCl_Kneg7'"
    iota_K = "ιKneg2" if is_k2 else "ιKneg7"
    iota_mk = "ιKneg2_mk" if is_k2 else "ιKneg7_mk"
    tau0_name = "tau0Neg2" if is_k2 else "tau0"
    coe_tau0 = "coe_tau0Neg2" if is_k2 else "coe_tau0"
    j_tau0 = "j_tau0Neg2_eq" if is_k2 else "j_tau0_eq"
    sC = "s2C" if is_k2 else "s7"
    sC_sq = "s2C_sq" if is_k2 else "s7_sq"
    d_K, t_K, j0 = cm["d_K"], cm["t_K"], cm["j0"]
    pa, pb = cm["pi"]
    p40, p41 = cm["pi4"]
    p60, p61 = cm["pi6"]
    b_cm = cm["b_cm"]
    u_g, v_g = cm["gamma1"][0]
    gN_01 = cm["gamma_N"][0][1]
    pj, qj = cm["gamma_J"][0]
    rj_N, sj = cm["gamma_J"][1]
    xK = cm14["xK"]
    yK = cm14["yK"]
    vals_K = cm14["vals_K"]

    def _fmt_K(pair: Tuple[Fraction, Fraction]) -> str:
        return f"(⟨{_fmt_rat_arg(pair[0])}, {_fmt_rat_arg(pair[1])}⟩ : {K})"

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Instance{N}",
        f"import TauTrack.Level{N}.BaseCert{N}",
        "import TauTrack.HeegnerDenom.SingularModuli",
        "import TauTrack.HeegnerBridge.Instances.SplitNeg2" if is_k2 else "import TauTrack.HeegnerDenom.SplitNeg7",
        "",
        "/-!",
        f"# Conductor-1 CM base point `yK{N}` and `heckeBaseOne{N}` for `{spec.label}` over `{K}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve",
        "open CongruenceSubgroup ModularForm",
        "open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder",
        "open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)",
        "open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances",
        "open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve TauTrack.HeegnerDenom.WeightTwelveInstance",
        "open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.HeegnerDenom.CmIdealFourteen",
        "open TauTrack.Kolyvagin TauTrack.PeriodBridge",
        "open scoped MatrixGroups PeriodPair Real NumberField",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"attribute [local instance] TauTrack.Index11.fact_{'neg2' if is_k2 else 'neg7'}",
        f"attribute [local instance] TauTrack.Kolyvagin.isGalois_{K} TauTrack.Kolyvagin.isTotallyComplex_{K}",
        "",
        "/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/",
        "",
    ]

    if is_k2:
        hb = b_cm // 2
        lines.extend([
            f"def H{N} : HeegnerPrime Kneg2 {N} :=",
            f"  heegnerPrime_Kneg2_of_split prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
            f"theorem H{N}_mul : H{N}.𝔫 * H{N}.𝔫' = Ideal.span {{({N} : 𝓞 Kneg2)}} :=",
            f"  heegnerPrime_Kneg2_mul prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
            f"theorem H{N}_ne : H{N}.𝔫 ≠ H{N}.𝔫' :=",
            f"  heegnerPrime_Kneg2_ne prime_{N} (by norm_num) ({pa}) ({pb}) (by norm_num) (by norm_num)",
            "",
            f"def tau{N} : ℍ :=",
            f"  ⟨(-{hb} + s2C) / {N}, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩",
            f"@[simp] theorem coe_tau{N} : (tau{N} : ℂ) = (-{hb} + s2C) / {N} := rfl",
            "",
            f"theorem hlat_top_{N} :",
            f"    ((scaleGL {N} • tau{N}).periodPair.lattice : Set ℂ) =",
            "      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by",
            "  ext z; constructor",
            "  · intro hz",
            "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
            f"    refine ⟨(⟨((n - {hb} * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),",
            f"      ⟨⟨⟨((n - {hb} * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩",
            "    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{N}]",
            "    push_cast; ring",
            "  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩",
            "    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y",
            f"    refine PeriodPair.mem_lattice.mpr ⟨b, a + {hb} * b, ?_⟩",
            "    change _ = ιKneg2 (y : Kneg2); rw [hab]",
            "    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{N}]",
            "    push_cast; ring",
            "",
            f"theorem hlat_bot_{N} :",
            f"    (((Units.mk0 ({N} : ℂ) (by norm_num)) • tau{N}.periodPair).lattice : Set ℂ) =",
            f"      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H{N}.𝔫' : Set (𝓞 Kneg2))) := by",
            "  ext z; constructor",
            "  · intro hz",
            "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
            f"    let c : 𝓞 Kneg2 := ⟨⟨((({pa}) * n + ({v_g}) * m : ℤ) : ℚ), ((({pb}) * n + ({u_g}) * m : ℤ) : ℚ)⟩,",
            "      isIntegral_mk_int_Kneg2 _ _⟩",
            f"    refine ⟨(intKneg2 ({pa}) ({-pb}) * c : 𝓞 Kneg2),",
            f"      ⟨intKneg2 ({pa}) ({-pb}) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩",
            f"    have hpc : ((intKneg2 ({pa}) ({-pb}) * c : 𝓞 Kneg2) : Kneg2) =",
            f"        ⟨(({N} * n - {hb} * m : ℤ) : ℚ), (m : ℚ)⟩ := by",
            f"      change (⟨({pa} : ℚ), ({-pb} : ℚ)⟩ : Kneg2) * ⟨((({pa}) * n + ({v_g}) * m : ℤ) : ℚ), ((({pb}) * n + ({u_g}) * m : ℤ) : ℚ)⟩ = _",
            "      ext",
            f"      · change ({pa} : ℚ) * (({pa}) * n + ({v_g}) * m : ℤ) + (-2) * ({-pb} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) = ({N} * n - {hb} * m : ℤ)",
            "        push_cast; ring",
            f"      · change ({pa} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) + ({-pb} : ℚ) * (({pa}) * n + ({v_g}) * m : ℤ) + 0 * ({-pb} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) = (m : ℤ)",
            "        push_cast; ring",
            f"    change ιKneg2 ((intKneg2 ({pa}) ({-pb}) * c : 𝓞 Kneg2) : Kneg2) = _",
            "    rw [hpc]",
            "    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{N}]",
            "    push_cast; ring",
            "  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩",
            "    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy",
            "    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c",
            f"    refine PeriodPair.mem_lattice.mpr ⟨({pa}) * b - ({pb}) * a, ({u_g}) * a - ({v_g}) * b, ?_⟩",
            f"    have hpc : ((intKneg2 ({pa}) ({-pb}) * c : 𝓞 Kneg2) : Kneg2) =",
            f"        ⟨((({pa}) * a + ({2 * pb}) * b : ℤ) : ℚ), ((({pa}) * b - ({pb}) * a : ℤ) : ℚ)⟩ := by",
            f"      change (⟨({pa} : ℚ), ({-pb} : ℚ)⟩ : Kneg2) * (c : Kneg2) = _; rw [hab]; ext",
            f"      · change ({pa} : ℚ) * a + (-2) * ({-pb} : ℚ) * b = (({pa}) * a + ({2 * pb}) * b : ℤ); push_cast; ring",
            f"      · change ({pa} : ℚ) * b + ({-pb} : ℚ) * a + 0 * ({-pb} : ℚ) * b = (({pa}) * b - ({pb}) * a : ℤ); push_cast; ring",
            f"    change _ = ιKneg2 ((intKneg2 ({pa}) ({-pb}) * c : 𝓞 Kneg2) : Kneg2)",
            "    rw [hpc]",
            "    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{N}]",
            "    push_cast; ring",
            "",
        ])
    else:
        shift = (b_cm + 1) // 2
        lines.extend([
            f"def H{N} : HeegnerPrime Kneg7 {N} :=",
            f"  heegnerPrime_Kneg7_of_split prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
            f"theorem H{N}_mul : H{N}.𝔫 * H{N}.𝔫' = Ideal.span {{({N} : 𝓞 Kneg7)}} :=",
            f"  heegnerPrime_Kneg7_mul prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
            f"theorem H{N}_ne : H{N}.𝔫 ≠ H{N}.𝔫' :=",
            f"  heegnerPrime_Kneg7_ne prime_{N} (by norm_num) ({pa}) ({pb}) (by norm_num) (by norm_num)",
            "",
            f"def tau{N} : ℍ :=",
            f"  ⟨(-{b_cm} + s7) / {2 * N}, by simp [s7, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩",
            f"@[simp] theorem coe_tau{N} : (tau{N} : ℂ) = (-{b_cm} + s7) / {2 * N} := rfl",
            "",
            f"theorem hlat_top_{N} :",
            f"    ((scaleGL {N} • tau{N}).periodPair.lattice : Set ℂ) =",
            "      ιKneg7 '' (Set.range (algebraMap (𝓞 Kneg7) Kneg7)) := by",
            "  ext z; constructor",
            "  · intro hz",
            "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
            f"    refine ⟨(⟨((-{shift} * m + n : ℤ) : ℚ), (m : ℚ)⟩ : Kneg7),",
            f"      ⟨⟨⟨((-{shift} * m + n : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg7 _ _⟩, rfl⟩, ?_⟩",
            "    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{N}]",
            "    push_cast; ring",
            "  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩",
            "    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 y",
            f"    refine PeriodPair.mem_lattice.mpr ⟨b, a + {shift} * b, ?_⟩",
            "    change _ = ιKneg7 (y : Kneg7); rw [hab]",
            "    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{N}]",
            "    push_cast; ring",
            "",
            f"theorem hlat_bot_{N} :",
            f"    (((Units.mk0 ({N} : ℂ) (by norm_num)) • tau{N}.periodPair).lattice : Set ℂ) =",
            f"      ιKneg7 '' (algebraMap (𝓞 Kneg7) Kneg7 '' (H{N}.𝔫' : Set (𝓞 Kneg7))) := by",
            "  ext z; constructor",
            "  · intro hz",
            "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
            f"    let c : 𝓞 Kneg7 := ⟨⟨((({pa}) * n + ({v_g}) * m : ℤ) : ℚ), ((({pb}) * n + ({u_g}) * m : ℤ) : ℚ)⟩,",
            "      isIntegral_mk_int_Kneg7 _ _⟩",
            f"    refine ⟨(intKneg7 ({pa + pb}) ({-pb}) * c : 𝓞 Kneg7),",
            f"      ⟨intKneg7 ({pa + pb}) ({-pb}) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩",
            f"    have hpc : ((intKneg7 ({pa + pb}) ({-pb}) * c : 𝓞 Kneg7) : Kneg7) =",
            f"        ⟨(({N} * n - {shift} * m : ℤ) : ℚ), (m : ℚ)⟩ := by",
            f"      change (⟨({pa + pb} : ℚ), ({-pb} : ℚ)⟩ : Kneg7) * ⟨((({pa}) * n + ({v_g}) * m : ℤ) : ℚ), ((({pb}) * n + ({u_g}) * m : ℤ) : ℚ)⟩ = _",
            "      ext",
            f"      · change ({pa + pb} : ℚ) * (({pa}) * n + ({v_g}) * m : ℤ) + (-2) * ({-pb} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) = ({N} * n - {shift} * m : ℤ)",
            "        push_cast; ring",
            f"      · change ({pa + pb} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) + ({-pb} : ℚ) * (({pa}) * n + ({v_g}) * m : ℤ) + 1 * ({-pb} : ℚ) * (({pb}) * n + ({u_g}) * m : ℤ) = (m : ℤ)",
            "        push_cast; ring",
            f"    change ιKneg7 ((intKneg7 ({pa + pb}) ({-pb}) * c : 𝓞 Kneg7) : Kneg7) = _",
            "    rw [hpc]",
            "    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{N}]",
            "    push_cast; ring",
            "  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩",
            "    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy",
            "    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 c",
            f"    refine PeriodPair.mem_lattice.mpr ⟨({pa}) * b - ({pb}) * a, ({u_g}) * a - ({v_g}) * b, ?_⟩",
            f"    have hpc : ((intKneg7 ({pa + pb}) ({-pb}) * c : 𝓞 Kneg7) : Kneg7) =",
            f"        ⟨((({pa + pb}) * a + ({2 * pb}) * b : ℤ) : ℚ), ((({pa}) * b - ({pb}) * a : ℤ) : ℚ)⟩ := by",
            f"      change (⟨({pa + pb} : ℚ), ({-pb} : ℚ)⟩ : Kneg7) * (c : Kneg7) = _; rw [hab]; ext",
            f"      · change ({pa + pb} : ℚ) * a + (-2) * ({-pb} : ℚ) * b = (({pa + pb}) * a + ({2 * pb}) * b : ℤ); push_cast; ring",
            f"      · change ({pa + pb} : ℚ) * b + ({-pb} : ℚ) * a + 1 * ({-pb} : ℚ) * b = (({pa}) * b - ({pb}) * a : ℤ); push_cast; ring",
            f"    change _ = ιKneg7 ((intKneg7 ({pa + pb}) ({-pb}) * c : 𝓞 Kneg7) : Kneg7)",
            "    rw [hpc]",
            "    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
            f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{N}]",
            "    push_cast; ring",
            "",
        ])

    # SL2(Z) matrices gamma1, gamma_N, gamma_J!
    ωC_str = "s2C" if is_k2 else "((1 + s7) / 2)"
    lines.extend([
        "/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/",
        "",
        f"private def gamma1_{N} : SL(2, ℤ) := ⟨!![{u_g}, {v_g}; {pb}, {pa}], by norm_num [Matrix.det_fin_two_of]⟩",
        f"private def gammaN_{N} : SL(2, ℤ) := ⟨!![1, {gN_01}; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩",
        f"private def gammaJ_{N} : SL(2, ℤ) := ⟨!![{pj}, {qj}; {rj_N}, {sj}], by norm_num [Matrix.det_fin_two_of]⟩",
        "",
        f"private theorem gammaJ_{N}_mem : gammaJ_{N} ∈ Gamma0 {N} := by",
        f"  rw [Gamma0_mem]; change (({rj_N} : ℤ) : ZMod {N}) = 0; decide",
        "",
        f"private theorem piC_{N}_ne_zero : (({pa} : ℂ) + ({pb} : ℂ) * {ωC_str}) ≠ 0 := by",
        "  intro h",
        f"  have him := congrArg Complex.im h",
        f"  simp [{sC}, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < {'2' if is_k2 else '7'})] at him",
        "  linarith" if not is_k2 else "",
    ])
    # Fix piC_ne_zero cleanly for both Kneg2 and Kneg7!
    lines = lines[:-4]
    if is_k2:
        lines.extend([
            "  intro h",
            "  have him := congrArg Complex.im h",
            "  simp [s2C] at him",
        ])
    else:
        lines.extend([
            "  intro h",
            "  have him := congrArg Complex.im h",
            "  simp [s7] at him",
        ])

    lines.extend([
        "",
        f"private theorem tau{N}_eq_smul : tau{N} = gamma1_{N} • {tau0_name} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_specialLinearGroup_apply, coe_tau{N}]",
        f"  simp only [gamma1_{N}, {coe_tau0}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast",
        f"  have hd : ({pb} : ℂ) * {ωC_str} + ({pa} : ℂ) ≠ 0 := by convert piC_{N}_ne_zero using 1; ring",
        "  rw [div_eq_div_iff (by norm_num) hd]",
        f"  have hsq : {sC} ^ 2 = {'-2' if is_k2 else '-7'} := {sC_sq}",
        "  linear_combination " + (f"({pb} : ℂ) * hsq" if is_k2 else f"((({pb} : ℂ) / 2)) * hsq"),
        "",
        f"private theorem scale{N}_smul_tau{N} : scaleGL {N} • tau{N} = gammaN_{N} • {tau0_name} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau{N}]",
        f"  simp only [gammaN_{N}, {coe_tau0}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast; ring",
        "",
        f"private theorem denom_gamma1_{N} :",
        f"    denom gamma1_{N} {tau0_name} = {iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) * denom gammaN_{N} {tau0_name} := by",
        f"  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, {coe_tau0}, {iota_mk}]",
        f"  simp only [gamma1_{N}, gammaN_{N}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]",
        "  push_cast; ring",
        "",
        f"private theorem j_tau{N} : j tau{N} = ({j0} : ℂ) := by",
        f"  rw [tau{N}_eq_smul, j_smul_SL2Z, {j_tau0}]",
        "",
        f"private theorem fricke_gammaJ_{N} : fricke {N} (gammaJ_{N} • tau{N}) = UpperHalfPlane.J • tau{N} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau{N}]",
        f"  simp only [gammaJ_{N}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast",
        f"  have hconj : starRingEnd ℂ {sC} = -{sC} := by",
        f"    simp [{sC}, Complex.conj_ofReal]",
        f"  have hnum_ne : ({pj} : ℂ) * ((-{hb if is_k2 else b_cm} + {sC}) / {N if is_k2 else 2 * N}) + ({qj} : ℂ) ≠ 0 := by",
        "    intro h0",
        "    have him := congrArg Complex.im h0",
        f"    simp [{sC}] at him",
        f"    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < {'2' if is_k2 else '7'})).ne' (by linarith)",
        f"  have hden_ne : ({rj_N} : ℂ) * ((-{hb if is_k2 else b_cm} + {sC}) / {N if is_k2 else 2 * N}) + ({sj} : ℂ) ≠ 0 := by",
        "    intro h0",
        "    have him := congrArg Complex.im h0",
        f"    simp [{sC}] at him",
        f"    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < {'2' if is_k2 else '7'})).ne' (by linarith)",
        "  rw [map_div₀, map_add, map_neg, map_ofNat, hconj]",
        "  field_simp [hnum_ne, hden_ne]",
        f"  have hsq : {sC} ^ 2 = {'-2' if is_k2 else '-7'} := {sC_sq}",
        "  have hring : ∀ z : ℂ, z ^ 2 = " + ("-2" if is_k2 else "-7") + " → _ := by",
    ])
    # Wait: compute the EXACT linear_combination multiplier for hsq in fricke_gammaJ!
    # Look at the cleared equation:
    # -((rj_N * tau1 + sj) * (N * (-conj(tau1))) + N * (pj * tau1 + qj)) = 0
    # After field_simp [hnum_ne, hden_ne], let's just prove the identity directly in terms of z = sC with z^2 = D_raw!
    # Even simpler: rewrite `sC ^ 2` with `linear_combination` OR `nlinarith`? No, complex numbers:
    # Just `have hlin : ... := by linear_combination ...`! Let's compute the exact coefficient of `hsq` cleanly:
    # Equation: -1 / (N * ((pj * tau1 + qj) / (rj_N * tau1 + sj))) = (hb + sC) / N  (Kneg2) or (b_cm + sC) / (2N) (Kneg7)
    # Cross-multiplied:
    #   For Kneg2: -(rj_N * ((-hb + z)/N) + sj) * N = N * (pj * ((-hb + z)/N) + qj) * (hb + z)
    #   Divide by N: -(rj_N/N * (-hb + z) + sj) = (pj/N * (-hb + z) + qj) * (hb + z)
    #   Multiply by N: -rj_N*(-hb + z) - N*sj = pj*(-hb + z)*(hb + z) + N*qj*(hb + z)
    #   Notice coefficient of z^2 on RHS is pj (times some rational denominator from field_simp)!
    # Better yet: write the exact step BEFORE field_simp so we control the exact polynomial!
    lines = lines[:-16]
    if is_k2:
        lines.extend([
            f"  have hden1 : ({N} : ℂ) * (({pj} : ℂ) * ((-{hb} + s2C) / {N}) + ({qj} : ℂ)) ≠ 0 := by",
            "    intro h0; have him := congrArg Complex.im h0; simp [s2C] at him",
            "  have hconj : starRingEnd ℂ ((-" + str(hb) + " + s2C) / " + str(N) + ") = (-" + str(hb) + " - s2C) / " + str(N) + " := by",
            "    simp [s2C, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring",
            "  rw [hconj]",
            f"  have hstep : (-1 : ℂ) / ({N} * ((({pj} : ℂ) * ((-{hb} + s2C) / {N}) + ({qj} : ℂ)) / (({rj_N} : ℂ) * ((-{hb} + s2C) / {N}) + ({sj} : ℂ)))) =",
            f"      -((-({hb} : ℂ) - s2C) / {N}) := by",
            "    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (" + str(N) + " : ℂ) ≠ 0)]",
            f"    linear_combination (-({pj} : ℂ)) * s2C_sq",
            "  simpa only [neg_div] using hstep",
        ])
    else:
        lines.extend([
            f"  have hden1 : ({N} : ℂ) * (({pj} : ℂ) * ((-{b_cm} + s7) / {2 * N}) + ({qj} : ℂ)) ≠ 0 := by",
            "    intro h0; have him := congrArg Complex.im h0; simp [s7] at him",
            f"  have hconj : starRingEnd ℂ ((-{b_cm} + s7) / {2 * N}) = (-{b_cm} - s7) / {2 * N} := by",
            "    simp [s7, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring",
            "  rw [hconj]",
            f"  have hstep : (-1 : ℂ) / ({N} * ((({pj} : ℂ) * ((-{b_cm} + s7) / {2 * N}) + ({qj} : ℂ)) / (({rj_N} : ℂ) * ((-{b_cm} + s7) / {2 * N}) + ({sj} : ℂ)))) =",
            f"      -((-({b_cm} : ℂ) - s7) / {2 * N}) := by",
            "    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : (" + str(2 * N) + " : ℂ) ≠ 0)]",
            f"    linear_combination (-({pj} : ℂ) / 2) * s7_sq",
            "  simpa only [neg_div] using hstep",
        ])

    # Section 3: yK and HeckeBaseOne!
    a1_w, _, a3_w, _, _ = spec.work_ainvs
    dy_re = 2 * yK[0] + a1_w * xK[0] + a3_w
    dy_proj = "re" if dy_re != 0 else "im"
    lines.extend([
        "",
        "/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/",
        "",
        f"theorem nonsingular_yK{N} : (E{N}Q⁄{K}).toAffine.Nonsingular {_fmt_K(xK)} {_fmt_K(yK)} := by",
        "  rw [Affine.nonsingular_iff, Affine.equation_iff]",
        "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
        "  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩",
        f"  intro h; have := congrArg QuadraticAlgebra.{dy_proj} h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this",
        "",
        f"def yK{N} : (E{N}Q⁄{K}).toAffine.Point := .some {_fmt_K(xK)} {_fmt_K(yK)} nonsingular_yK{N}",
        "",
        f"private theorem hω_sq_{N} : ({ωC_str}) ^ 2 = ({_fmt_int_paren(d_K)} : ℂ) + ({_fmt_int_paren(t_K)} : ℂ) * ({ωC_str}) := by",
        f"  linear_combination {'s2C_sq' if is_k2 else 's7_sq / 4'}",
        "",
        f"private theorem hπ4_{N} : ({iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K})) ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ({ωC_str}) := by",
        f"  have hK : (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) ^ 4 = ⟨({p40} : ℚ), ({p41} : ℚ)⟩ := by",
        "    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num",
        f"  rw [← map_pow, hK, {iota_mk}]; push_cast; ring",
        "",
        f"private theorem hπ6_{N} : ({iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K})) ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ({ωC_str}) := by",
        f"  have hK : (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) ^ 6 = ⟨({p60} : ℚ), ({p61} : ℚ)⟩ := by",
        "    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num",
        f"  rw [← map_pow, hK, {iota_mk}]; push_cast; ring",
        "",
    ])

    f0_s = _fmt_K(vals_K["F"])
    g0_s = _fmt_K(vals_K["G"])
    phi0_s = _fmt_K(vals_K["phi"])
    h0_s = _fmt_K(vals_K["H"])

    # Prove hf0, hg0, hphi0, hh0 in ιK form
    for k, target_fn, val_s, rhs_t in (
        [
            ("F", f"F{N}_fd.form tau{N}", f0_s, f"{iota_K} {f0_s} * ModularForm.E₄ tau{N}"),
            ("G", f"G{N}_fd.form tau{N}", g0_s, f"{iota_K} {g0_s} * ModularForm.E₄ tau{N}"),
            ("phi", f"phi{N}MF tau{N} * ModularForm.E₄ tau{N}", phi0_s, f"{iota_K} {phi0_s} * ModularForm.E₆ tau{N}"),
            ("H", f"h{N}MF tau{N}", h0_s, f"{iota_K} {h0_s} * (ModularForm.E₄ tau{N} * ModularForm.E₆ tau{N})"),
        ]
        if wt == 4
        else [
            ("F", f"F{N}_fd.form tau{N} * ModularForm.E₄ tau{N}", f0_s, f"{iota_K} {f0_s} * ModularForm.E₆ tau{N}"),
            ("G", f"G{N}_fd.form tau{N} * ModularForm.E₄ tau{N}", g0_s, f"{iota_K} {g0_s} * ModularForm.E₆ tau{N}"),
            ("phi", f"phi{N}MF tau{N} * ModularForm.E₄ tau{N}", phi0_s, f"{iota_K} {phi0_s} * ModularForm.E₆ tau{N}"),
            ("H", f"h{N}MF tau{N}", h0_s, f"{iota_K} {h0_s} * ModularForm.E₆ tau{N}"),
        ]
    ):
        rw_fd = f"rw [F{N}_fd_form]; " if k == "F" else (f"rw [G{N}_fd_form]; " if k == "G" else "")
        lines.extend([
            f"private theorem cm_{N}_{k} : {target_fn} = {rhs_t} := by",
            f"  {rw_fd}rw [cm_eval_{N}_{k} tau{N}_eq_smul scale{N}_smul_tau{N} denom_gamma1_{N} hπ4_{N} hπ6_{N} hω_sq_{N} j_tau{N}, {iota_mk}]",
            "  push_cast; ring",
            "",
        ])

    # Prove d(tau1) ≠ 0 and hconj!
    lines.extend([
        f"private theorem hd_tau{N}_ne_zero : denom{N}.d tau{N} ≠ 0 := by",
        f"  rw [denom{N}_d]",
        f"  have hE4 : ModularForm.E₄ tau{N} ≠ 0 := E4_ne_zero_of_j_eq j_tau{N} (by norm_num)"
        if wt == 4
        else f"  have hE6 : ModularForm.E₆ tau{N} ≠ 0 := E6_ne_zero_of_j_eq j_tau{N} (by norm_num)",
        f"  have hfK : {f0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num at this",
    ])
    # Check if re(f0) == 0 (in which case check im(f0))!
    if vals_K["F"][0] == 0:
        lines[-1] = f"  have hfK : {f0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.im h; norm_num at this"
    lines.append(f"  have hF_ne : F{N}_fd.form tau{N} ≠ 0 := by")
    if wt == 4:
        lines.append(f"    rw [cm_{N}_F]; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE4")
    else:
        lines.append(f"    intro h0; have h := cm_{N}_F; rw [h0, zero_mul] at h")
        lines.append(f"    exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE6 h.symm")
    lines.extend([
        f"  exact div_ne_zero (pow_ne_zero {6 if wt == 4 else 12} hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{N}))",
        "",
        f"private theorem hconj_tau{N} :",
        f"    conjPointC E{N}Q (denom{N}.base.param tau{N}) =",
        f"      (-1 : ℤ) • denom{N}.base.param tau{N} + ratPointC E{N}Q fricke{N}_fd.T₀ :=",
        f"  hconj_of_fricke_gammaJ denom{N} fricke{N}_fd hd_tau{N}_ne_zero gammaJ_{N} gammaJ_{N}_mem fricke_gammaJ_{N}",
        "",
    ])

    ctor = "heckeBaseOne_of_wt4_cm_eval" if wt == 4 else "heckeBaseOne_of_wt2_cm_eval"
    hf_ne_proj = "re" if vals_K["F"][0] != 0 else "im"
    hphi_ne_proj = "re" if vals_K["phi"][0] != 0 else "im"
    hpi_ne_proj = "re" if pa != 0 else "im"

    lines.extend([
        f"/-- **Conductor-1 CM `HeckeBaseOne` for `{spec.label}` over `{K}`**. -/",
        f"def heckeBaseOne{N} : HeckeBaseOne denom{N} fricke{N}_fd {K} {finrank_K} :=",
        f"  {ctor} (by norm_num : {N} ≠ 2) denom{N} fricke{N}_fd",
        f"    F{N}_fd.form G{N}_fd.form phi{N}MF h{N}MF denom{N}_d denom{N}_A",
        f"    (U_dom F{N}_fd.form phi{N}MF h{N}MF)",
        f"    (mem_closure_U_dom F{N}_fd.form phi{N}MF h{N}MF (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
        f"      qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero)",
        f"    (hU_lift_of_weight_eq (by norm_num : {N} ≠ 2) denom{N} cusp{N} denom{N}_base_f",
        f"      F{N}_fd.form G{N}_fd.form phi{N}MF h{N}MF denom{N}_d hφ_eq_{N}",
        f"      (by rw [F{N}_fd_form, G{N}_fd_form]; exact hh_eq_{N})",
        f"      (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
        f"      qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero",
        f"      (by rw [F{N}_fd_form]; exact coeff_zero_F{N}MF)",
        f"      (by rw [G{N}_fd_form]; exact coeff_zero_G{N}MF_ne_zero)",
        f"      (fun τ ↦ by rw [F{N}_fd_form, G{N}_fd_form]; exact hweq_{N} τ))",
        f"    {finrank_K} {hdiscr_K} {hCl_K} H{N} H{N}_mul H{N}_ne",
        f"    {iota_K} {tau0_name} tau{N} gamma1_{N} gammaN_{N} tau{N}_eq_smul scale{N}_smul_tau{N}",
        f"    (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) denom_gamma1_{N}",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hpi_ne_proj} h; norm_num at this)",
        f"    ({j0} : ℚ) j_tau{N} (by norm_num) (by norm_num)",
        f"    hlat_top_{N} hlat_bot_{N} hconj_tau{N}",
        f"    {f0_s} {g0_s} {phi0_s} {h0_s}",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hf_ne_proj} h; norm_num at this)",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hphi_ne_proj} h; norm_num at this)",
        f"    cm_{N}_F cm_{N}_G cm_{N}_phi cm_{N}_H",
        f"    {_fmt_K(xK)} {_fmt_K(yK)} nonsingular_yK{N}",
        "    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
        "    (by simp only [sq, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
        "",
        f"@[simp] theorem heckeBaseOne{N}_yK : heckeBaseOne{N}.yK = yK{N} := rfl",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    pbp = out_dir / f"BasePoint{N}.lean"
    _write(pbp, "\n".join(lines))
    return pbp


def emit_all_basepoint(out_dir: Path, data: Dict, fg: Dict, cm: Dict, cm14: Dict) -> List[Path]:
    paths: List[Path] = []
    paths.extend(emit_base_cert(out_dir, data, fg, cm, cm14))
    paths.append(emit_basepoint(out_dir, data, fg, cm, cm14))
    return paths
