"""Emit weight-12 Bezout and DenomBridge/Instance Lean modules:
  - Bezout<N>_Raw.lean  (zero-import BoxSlicePure Kronecker check)
  - Bezout<N>.lean      (FrickeDualMF + Sturm proof of weight-12 Bezout identity)
  - Instance<N>.lean    (one-call DenomBridge + FrickeBezout / HeckeBezout 2)
"""

from __future__ import annotations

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


def _fmt_mat4(M: Sequence[Sequence[int]]) -> str:
    rows = [", ".join(str(x) for x in row) for row in M]
    return "!![" + "; ".join(rows) + "]"


def _pack_ip(B: int, xs: Sequence[int]) -> int:
    acc = 0
    for x in reversed(xs):
        acc = x + B * acc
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


def _gen_tab_val(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"thB_val_{N}_{g[1]}"
    if g[0] == "e4":
        return f"e4B_val_{N}"
    if g[0] == "e4N":
        return f"e4NB_val_{N}"
    if g[0] == "e6":
        return f"e6B_val_{N}"
    if g[0] == "e6N":
        return f"e6NB_val_{N}"
    raise ValueError(g)


def _monomial_tab(tup: Tuple, N: int, K: int) -> str:
    acc = _gen_tab_val(tup[0], N)
    for g in tup[1:]:
        acc = f"mulT {K} ({acc}) {_gen_tab_val(g, N)}"
    return acc


def _gen_tcert(g: Tuple, N: int) -> str:
    if g[0] == "th":
        return f"tcert_thB_{N}_{g[1]}"
    if g[0] == "e4":
        return f"tcert_e4B_{N}"
    if g[0] == "e4N":
        return f"tcert_e4NB_{N}"
    if g[0] == "e6":
        return f"tcert_e6B_{N}"
    if g[0] == "e6N":
        return f"tcert_e6NB_{N}"
    raise ValueError(g)


def _monomial_tcert(tup: Tuple, N: int) -> str:
    acc = _gen_tcert(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul {_gen_tcert(g, N)}"
    return acc


def _gen_expr_raw(g: Tuple, N: int, kind: str) -> str:
    """Emit raw packed expression (kind='e' or 'm') for a generator tag."""
    if g[0] == "th":
        return f"{'Eb' if kind == 'e' else 'Mb'}_{N} {g[1]}"
    if g[0] == "e4":
        return f"{'Ee4b' if kind == 'e' else 'Me4b'}_{N}"
    if g[0] == "e4N":
        return f"{'Ee4Nb' if kind == 'e' else 'Me4Nb'}_{N}"
    if g[0] == "e6":
        return f"{'Ee6b' if kind == 'e' else 'Me6b'}_{N}"
    if g[0] == "e6N":
        return f"{'Ee6Nb' if kind == 'e' else 'Me6Nb'}_{N}"
    raise ValueError(g)


def _monomial_raw(tup: Tuple, N: int, kind: str) -> str:
    """Fold mulModP MMb (kind='e') or * (kind='m') left-to-right over generator tuple."""
    acc = _gen_expr_raw(tup[0], N, kind)
    for g in tup[1:]:
        nxt = _gen_expr_raw(g, N, kind)
        if kind == "e":
            acc = f"mulModP MMb_{N} ({acc}) ({nxt})"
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
        return f"(cert_thB_{N} (k := {g[1]}) (by decide))"
    if g[0] == "e4":
        return f"cert_e4B_{N}"
    if g[0] == "e4N":
        return f"cert_e4NB_{N}"
    if g[0] == "e6":
        return f"cert_e6B_{N}"
    if g[0] == "e6N":
        return f"cert_e6NB_{N}"
    raise ValueError(g)


def _gen_fd(g: Tuple, N: int) -> str:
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


def _gen_wt(g: Tuple) -> int:
    if g[0] == "th":
        return 2
    if g[0] in ("e4", "e4N"):
        return 4
    if g[0] in ("e6", "e6N"):
        return 6
    raise ValueError(g)


def _monomial_z(tup: Tuple, N: int) -> str:
    acc = _gen_z(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}) * {_gen_z(g, N)}"
    return acc


def _monomial_cert(tup: Tuple, N: int) -> str:
    acc = _gen_cert(tup[0], N)
    for g in tup[1:]:
        acc = f"cert_mul_modP ({acc}) {_gen_cert(g, N)}"
    return acc


def _monomial_fd_cast(tup: Tuple, N: int, target_wt: int) -> str:
    """Fold FrickeDualMF.mul left-to-right over tup; return expression of type FrickeDualMF N target_wt."""
    assert sum(_gen_wt(g) for g in tup) == target_wt
    acc = _gen_fd(tup[0], N)
    for g in tup[1:]:
        acc = f"({acc}).mul {_gen_fd(g, N)}"
    # The resulting weight type is a left-associated sum of 2, 4, 6 which is defeq to target_wt in Lean Nat!
    return acc


def emit_bezout(out_dir: Path, data: Dict, fg: Dict, bez: Dict) -> List[Path]:
    spec = data["spec"]
    N = data["N"]
    M_bez = data["M_bez"]
    wt = fg["wt"]
    is_fricke = spec.chart_kind == "wt4_fricke"
    D_bez = bez["D_bez"]
    U_tags = bez["U_tags"]
    V_tags = bez["V_tags"]
    cU = bez["cU"]
    cV = bez["cV"]
    dual_map = data["dual_map"]

    u_nz = [(cU[i], i) for i in range(len(U_tags)) if cU[i] != 0]
    v_nz = [(cV[j], j) for j in range(len(V_tags)) if cV[j] != 0]
    f_nz = [(fg["cF"][bi], bi) for bi in range(len(fg["basis_tags"])) if fg["cF"][bi] != 0]

    # Precompute exact mBez in Python to choose BBb = 2^bits!
    th_b = [data["thetas"][k][: M_bez + 1] for k in range(data["nlat"])]
    Mn = [sum(th_b[k]) for k in range(data["nlat"])]
    e4_b = common.e4_series(M_bez)
    e4N_b = common.expand_ser(e4_b, N, M_bez)
    e6_b = common.e6_series(M_bez)
    e6N_b = common.expand_ser(e6_b, N, M_bez)
    pent_b = common.pent_series(M_bez)
    pentN_b = common.expand_ser(pent_b, N, M_bez)

    mE4, mE4N = _pack_zabs(e4_b), _pack_zabs(e4N_b)
    mE6, mE6N = _pack_zabs(e6_b), _pack_zabs(e6N_b)
    mP, mPN = _pack_zabs(pent_b), _pack_zabs(pentN_b)
    mE0 = 1 * (mP ** 12 * mPN ** 12)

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
        res = 1
        for g in tup:
            res *= m_gen(g)
        return res

    mU = sum(abs(c) * m_mon(U_tags[i]) for c, i in u_nz)
    mV = sum(abs(c) * m_mon(V_tags[j]) for c, j in v_nz)

    if is_fricke:
        def m_fb(bi: int) -> int:
            tag = fg["basis_tags"][bi]
            if tag[0] == "e4":
                return mE4
            if tag[0] == "e4N":
                return mE4N
            return Mn[tag[1]] * Mn[tag[2]]

        def m_fd_b(bi: int) -> int:
            tag = fg["basis_tags"][bi]
            if tag[0] == "e4":
                return (N ** 4) * mE4N
            if tag[0] == "e4N":
                return mE4
            return (N ** 2) * (Mn[dual_map[tag[1]][0]] * Mn[dual_map[tag[2]][0]])

        mF = sum(abs(c) * m_fb(bi) for c, bi in f_nz)
        mPartner = sum(abs(c) * m_fd_b(bi) for c, bi in f_nz)
    else:
        F_full = fg["F_ser"]
        f_exp = common.expand_ser(F_full, 2, M_bez)
        f_ev = [F_full[2 * n] for n in range(M_bez + 1)]
        f_od = [F_full[2 * n + 1] for n in range(M_bez + 1)]
        mF = sum(abs(c) * Mn[fg["basis_tags"][bi][1]] for c, bi in f_nz)
        mFExp, mFEv, mFOd = _pack_zabs(f_exp), _pack_zabs(f_ev), _pack_zabs(f_od)
        mPartner = mFExp * (mFEv * mFEv + 1 * (mFOd * mFOd))

    mBez = mU * mF + mV * mPartner + abs(D_bez) * mE0
    use_polytrunc = mBez.bit_length() > 1024
    K_bez = M_bez + 1

    # Collect all lattice indices used in Bezout (needed by PolyTrunc literals)
    used_bez_lats = set()
    for _, bi in f_nz:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            used_bez_lats.add(tag[1])
        elif tag[0] == "pair":
            used_bez_lats.add(tag[1])
            used_bez_lats.add(tag[2])
            if is_fricke:
                used_bez_lats.add(dual_map[tag[1]][0])
                used_bez_lats.add(dual_map[tag[2]][0])
    for _, i in u_nz:
        for g in U_tags[i]:
            if g[0] == "th":
                used_bez_lats.add(g[1])
    for _, j in v_nz:
        for g in V_tags[j]:
            if g[0] == "th":
                used_bez_lats.add(g[1])

    if use_polytrunc:
        # Exact PolyTrunc (List Int) verification in Python — zero Kronecker bit explosion!
        def _t_gen(g: Tuple) -> List[int]:
            if g[0] == "th":
                return th_b[g[1]]
            if g[0] == "e4":
                return e4_b
            if g[0] == "e4N":
                return e4N_b
            if g[0] == "e6":
                return e6_b
            if g[0] == "e6N":
                return e6N_b
            raise ValueError(g)

        def _t_mon(tup: Tuple) -> List[int]:
            res = _t_gen(tup[0])
            for g in tup[1:]:
                res = _mul_t(res, _t_gen(g), K_bez)
            return res

        pentN12_b = _pow_t(pentN_b, 12, K_bez)
        e0_b = _shift_t(_mul_t(_pow_t(pent_b, 12, K_bez), pentN12_b, K_bez), (N + 1) // 2, K_bez)
        u_b = [0] * K_bez
        for c, i in u_nz:
            u_b = _add_t(u_b, _scale_t(c, _t_mon(U_tags[i]), K_bez), K_bez)
        v_b = [0] * K_bez
        for c, j in v_nz:
            v_b = _add_t(v_b, _scale_t(c, _t_mon(V_tags[j]), K_bez), K_bez)
        if is_fricke:
            f_b = [0] * K_bez
            part_b = [0] * K_bez
            for c, bi in f_nz:
                tag = fg["basis_tags"][bi]
                if tag[0] == "e4":
                    f_b = _add_t(f_b, _scale_t(c, e4_b, K_bez), K_bez)
                    part_b = _add_t(part_b, _scale_t(c * (N ** 4), e4N_b, K_bez), K_bez)
                elif tag[0] == "e4N":
                    f_b = _add_t(f_b, _scale_t(c, e4N_b, K_bez), K_bez)
                    part_b = _add_t(part_b, _scale_t(c, e4_b, K_bez), K_bez)
                else:
                    wi, wj = dual_map[tag[1]][0], dual_map[tag[2]][0]
                    f_b = _add_t(f_b, _scale_t(c, _mul_t(th_b[tag[1]], th_b[tag[2]], K_bez), K_bez), K_bez)
                    part_b = _add_t(part_b, _scale_t(c * (N ** 2), _mul_t(th_b[wi], th_b[wj], K_bez), K_bez), K_bez)
        else:
            f_b = [0] * K_bez
            for c, bi in f_nz:
                f_b = _add_t(f_b, _scale_t(c, th_b[fg["basis_tags"][bi][1]], K_bez), K_bez)
            part_b = _mul_t(f_exp, _sub_t(_mul_t(f_ev, f_ev, K_bez), _shift_t(_mul_t(f_od, f_od, K_bez), 1, K_bez), K_bez), K_bez)
        bez_b = _sub_t(_add_t(_mul_t(u_b, f_b, K_bez), _mul_t(v_b, part_b, K_bez), K_bez), _scale_t(D_bez, e0_b, K_bez), K_bez)
        assert all(x == 0 for x in bez_b), f"PolyTrunc Bezout check FAILED for N={N}!"

        u_idx_set = {i for _, i in u_nz}
        all_u_idxs = sorted(u_idx_set | {j for _, j in v_nz})
        v_pref = "Umon"
        u_mon_vals = {i: _t_mon(U_tags[i]) for i in all_u_idxs}

        # --- Emit PolyTrunc Bezout<N>_Base_Raw.lean ---
        extra_raw_paths: List[Path] = []
        bl_raw = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
            f"import TauTrack.Level{N}.EtaCert{N}_Raw",
            "",
            "/-!",
            f"# Zero-import base `PolyTruncPure` tables for Bézout of `{spec.label}` (Sturm {M_bez})",
            "-/",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "",
            f"def shB_{N} (k : Nat) : List Nat := (sh{N} k).take {K_bez}",
            "",
        ]
        for k in sorted(used_bez_lats):
            bl_raw.append(f"def thB_val_{N}_{k} : List Int := {common.fmt_list_int(th_b[k])}")
            bl_raw.append(f"theorem thB_{N}_{k}_eq : eqTruncT {K_bez} (ofNatList (shB_{N} {k})) thB_val_{N}_{k} = true := by decide +kernel")
        bl_raw.append("")
        for nm, arr, tab in [
            ("e4B", e4_b, f"e4Tab{N}"),
            ("e4NB", e4N_b, f"e4NTab{N}"),
            ("e6B", e6_b, f"e6Tab{N}"),
            ("e6NB", e6N_b, f"e6NTab{N}"),
            ("pentB", pent_b, f"pentTab{N}"),
            ("pentNB", pentN_b, f"pentNTab{N}"),
        ]:
            bl_raw.append(f"def {nm}_val_{N} : List Int := {common.fmt_list_int(arr)}")
            bl_raw.append(f"theorem {nm}_{N}_eq : eqTruncT {K_bez} ({tab}.take {K_bez}) {nm}_val_{N} = true := by decide +kernel")
        bl_raw.extend([
            "",
            f"def pentN12_val_{N} : List Int := {common.fmt_list_int(pentN12_b)}",
            f"theorem pentN12_{N}_eq : eqTruncT {K_bez} (powT {K_bez} pentNB_val_{N} 12) pentN12_val_{N} = true := by decide +kernel",
            f"def tabE0b_val_{N} : List Int := {common.fmt_list_int(e0_b)}",
            f"theorem tabE0b_{N}_eq : eqTruncT {K_bez} (shiftT {K_bez} {(N + 1) // 2} (mulT {K_bez} (powT {K_bez} pentB_val_{N} 12) pentN12_val_{N})) tabE0b_val_{N} = true := by decide +kernel",
            "",
        ])

        if is_fricke:
            # Checkpoint each unique theta pair appearing in F and Part so tabFb_eq / tabPartb_eq have 0 mulTs!
            pair_keys = sorted({
                p
                for _, bi in f_nz
                for tag in [fg["basis_tags"][bi]]
                if tag[0] == "pair"
                for p in [(tag[1], tag[2]), (dual_map[tag[1]][0], dual_map[tag[2]][0])]
            })
            for pi, pj in pair_keys:
                pval = _mul_t(th_b[pi], th_b[pj], K_bez)
                bl_raw.append(f"def tabPairB_{N}_{pi}_{pj} : List Int := {common.fmt_list_int(pval)}")
                bl_raw.append(f"theorem tabPairB_{N}_{pi}_{pj}_eq : eqTruncT {K_bez} (mulT {K_bez} thB_val_{N}_{pi} thB_val_{N}_{pj}) tabPairB_{N}_{pi}_{pj} = true := by decide +kernel")
            bl_raw.append("")
            tf_parts, tp_parts = [], []
            for c, bi in f_nz:
                tag = fg["basis_tags"][bi]
                if tag[0] == "e4":
                    tf_parts.append(f"scaleT ({c}) {K_bez} e4B_val_{N}")
                    tp_parts.append(f"scaleT ({c * (N ** 4)}) {K_bez} e4NB_val_{N}")
                elif tag[0] == "e4N":
                    tf_parts.append(f"scaleT ({c}) {K_bez} e4NB_val_{N}")
                    tp_parts.append(f"scaleT ({c}) {K_bez} e4B_val_{N}")
                else:
                    i, j = tag[1], tag[2]
                    wi, wj = dual_map[i][0], dual_map[j][0]
                    tf_parts.append(f"scaleT ({c}) {K_bez} tabPairB_{N}_{i}_{j}")
                    tp_parts.append(f"scaleT ({c * (N ** 2)}) {K_bez} tabPairB_{N}_{wi}_{wj}")

            def _fold_addT(ps: Sequence[str]) -> str:
                acc = ps[0]
                for p in ps[1:]:
                    acc = f"addT {K_bez} ({acc}) ({p})"
                return acc

            bl_raw.extend([
                f"def tabFb_expr_{N} : List Int := {_fold_addT(tf_parts)}",
                f"def tabFb_val_{N} : List Int := {common.fmt_list_int(f_b)}",
                f"theorem tabFb_{N}_eq : eqTruncT {K_bez} tabFb_expr_{N} tabFb_val_{N} = true := by decide +kernel",
                f"def tabPartb_expr_{N} : List Int := {_fold_addT(tp_parts)}",
                f"def tabPartb_val_{N} : List Int := {common.fmt_list_int(part_b)}",
                f"theorem tabPartb_{N}_eq : eqTruncT {K_bez} tabPartb_expr_{N} tabPartb_val_{N} = true := by decide +kernel",
                "",
                f"end TauTrack.Level{N}",
                "",
            ])
        else:
            raise NotImplementedError("PolyTrunc wt2_hecke2 Bezout not yet needed")

        p_base = out_dir / f"Bezout{N}_Base_Raw.lean"
        _write(p_base, "\n".join(bl_raw))
        extra_raw_paths.append(p_base)

        # --- Emit chunked Bezout<N>_Mon<c>_Raw.lean (concrete monomial literals, 1 theorem each!) ---
        chunk_sz = 40
        mon_chunks = [all_u_idxs[pos : pos + chunk_sz] for pos in range(0, len(all_u_idxs), chunk_sz)]
        for ci, idxs in enumerate(mon_chunks):
            ml_raw = [
                HEADER,
                f"import TauTrack.Level{N}.Bezout{N}_Base_Raw",
                "",
                "/-!",
                f"# Zero-import `PolyTruncPure` Bézout monomials (chunk {ci}) for `{spec.label}`",
                "-/",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.PolyTruncPure",
                "",
            ]
            for i in idxs:
                ml_raw.append(f"def tabUmon_expr_{N}_{i} : List Int := {_monomial_tab(U_tags[i], N, K_bez)}")
                ml_raw.append(f"def tabUmon_{N}_{i} : List Int := {common.fmt_list_int(u_mon_vals[i])}")
                ml_raw.append(f"theorem tabUmon_{N}_{i}_eq : eqTruncT {K_bez} tabUmon_expr_{N}_{i} tabUmon_{N}_{i} = true := by decide +kernel")
            ml_raw.extend(["", f"end TauTrack.Level{N}", ""])
            p_mc = out_dir / f"Bezout{N}_Mon{ci}_Raw.lean"
            _write(p_mc, "\n".join(ml_raw))
            extra_raw_paths.append(p_mc)

        # --- Emit final Bezout<N>_Raw.lean (zero mulTs inside tabUb/tabVb!) ---
        def _tree_addT(pairs, pref: str) -> str:
            parts = [f"scaleT ({c}) {K_bez} tab{pref}_{N}_{i}" for c, i in pairs]
            return _fold_tree(parts, lambda a, b: f"addT {K_bez} ({a}) ({b})")

        rlines = [
            HEADER,
            *[f"import TauTrack.Level{N}.Bezout{N}_Mon{ci}_Raw" for ci in range(len(mon_chunks))],
            "",
            "/-!",
            f"# Zero-import weight-12 Bézout `PolyTruncPure` check for `{spec.label}` (Sturm {M_bez})",
            "-/",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "",
            f"def tabUb_{N} : List Int := {_tree_addT(u_nz, 'Umon')}",
            f"def tabVb_{N} : List Int := {_tree_addT(v_nz, v_pref)}",
            f"def tabBez_{N} : List Int :=",
            f"  subT {K_bez} (addT {K_bez} (mulT {K_bez} tabUb_{N} tabFb_val_{N}) (mulT {K_bez} tabVb_{N} tabPartb_val_{N}))",
            f"    (scaleT ({D_bez}) {K_bez} tabE0b_val_{N})",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem bez_{N}_zero : allZeroT {K_bez} tabBez_{N} = true := by decide +kernel",
            "",
            f"end TauTrack.Level{N}",
            "",
        ]
        pr = out_dir / f"Bezout{N}_Raw.lean"
        _write(pr, "\n".join(rlines))
    else:
        bits = ((mBez.bit_length() + 16 + 63) // 64) * 64
        BB = 1 << bits
        MM = BB ** (M_bez + 1)
        assert mBez < BB

        # Verify exact Kronecker Bezout check mod MM in Python!
        E_th = [_pack_ip(BB, th_b[k]) for k in range(data["nlat"])]
        E_e4, E_e4N = _pack_zp(BB, e4_b), _pack_zp(BB, e4N_b)
        E_e6, E_e6N = _pack_zp(BB, e6_b), _pack_zp(BB, e6N_b)
        E_p, E_pN = _pack_zp(BB, pent_b), _pack_zp(BB, pentN_b)
        E_E0 = _mul_mod(
            MM,
            _pow_mod(MM, BB, (N + 1) // 2),
            _mul_mod(MM, _pow_mod(MM, E_p, 12), _pow_mod(MM, E_pN, 12)),
        )

        def e_gen(g: Tuple) -> int:
            if g[0] == "th":
                return E_th[g[1]]
            if g[0] == "e4":
                return E_e4
            if g[0] == "e4N":
                return E_e4N
            if g[0] == "e6":
                return E_e6
            if g[0] == "e6N":
                return E_e6N
            raise ValueError(g)

        def e_mon(tup: Tuple) -> int:
            res = e_gen(tup[0])
            for g in tup[1:]:
                res = _mul_mod(MM, res, e_gen(g))
            return res

        eU_v = sum(c * e_mon(U_tags[i]) for c, i in u_nz) % MM
        eV_v = sum(c * e_mon(V_tags[j]) for c, j in v_nz) % MM
        if is_fricke:
            eF_v = 0
            ePart_v = 0
            for c, bi in f_nz:
                tag = fg["basis_tags"][bi]
                if tag[0] == "e4":
                    eF_v += c * E_e4
                    ePart_v += c * (N ** 4) * E_e4N
                elif tag[0] == "e4N":
                    eF_v += c * E_e4N
                    ePart_v += c * E_e4
                else:
                    eF_v += c * _mul_mod(MM, E_th[tag[1]], E_th[tag[2]])
                    wi, wj = dual_map[tag[1]][0], dual_map[tag[2]][0]
                    ePart_v += c * (N ** 2) * _mul_mod(MM, E_th[wi], E_th[wj])
            eF_v %= MM
            ePart_v %= MM
        else:
            eF_v = sum(c * E_th[fg["basis_tags"][bi][1]] for c, bi in f_nz) % MM
            eFExp = _pack_zp(BB, f_exp)
            eFEv = _pack_zp(BB, f_ev)
            eFOd = _pack_zp(BB, f_od)
            ePart_v = _mul_mod(
                MM,
                eFExp,
                (_mul_mod(MM, eFEv, eFEv) - _mul_mod(MM, BB, _mul_mod(MM, eFOd, eFOd))) % MM,
            )
        eBez_v = (_mul_mod(MM, eU_v, eF_v) + _mul_mod(MM, eV_v, ePart_v) - D_bez * E_E0) % MM
        assert eBez_v == 0, f"Kronecker Bezout check FAILED for N={N}!"

        # --- Emit Bezout<N>_Raw.lean ---
        rlines = [
            HEADER,
            f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
            f"import TauTrack.Level{N}.EtaCert{N}_Raw",
            "",
            "/-!",
            f"# Zero-import weight-12 Bézout Kronecker certificate for `{spec.label}` (Sturm {M_bez})",
            "-/",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "open TauTrack.HeegnerDenom.BoxSlicePure",
            "",
            f"def BBb_{N} : Int := 2 ^ {bits}",
            f"def MMb_{N} : Int := BBb_{N} ^ {M_bez + 1}",
            "",
            f"def shB_{N} (k : Nat) : List Nat := (sh{N} k).take {M_bez + 1}",
            f"def e4B_{N} : List Int := e4Tab{N}.take {M_bez + 1}",
            f"def e4NB_{N} : List Int := e4NTab{N}.take {M_bez + 1}",
            f"def e6B_{N} : List Int := e6Tab{N}.take {M_bez + 1}",
            f"def e6NB_{N} : List Int := e6NTab{N}.take {M_bez + 1}",
            f"def pentB_{N} : List Int := pentTab{N}.take {M_bez + 1}",
            f"def pentNB_{N} : List Int := pentNTab{N}.take {M_bez + 1}",
            "",
            "set_option maxRecDepth 100000 in",
            f"theorem length_shB_{N} : ∀ k < {data['nlat']}, (shB_{N} k).length = {M_bez + 1} := by decide +kernel",
            f"theorem length_e4B_{N} : e4B_{N}.length = {M_bez + 1} := by decide +kernel",
            f"theorem length_e4NB_{N} : e4NB_{N}.length = {M_bez + 1} := by decide +kernel",
            f"theorem length_e6B_{N} : e6B_{N}.length = {M_bez + 1} := by decide +kernel",
            f"theorem length_e6NB_{N} : e6NB_{N}.length = {M_bez + 1} := by decide +kernel",
            f"theorem length_pentB_{N} : pentB_{N}.length = {M_bez + 1} := by decide +kernel",
            f"theorem length_pentNB_{N} : pentNB_{N}.length = {M_bez + 1} := by decide +kernel",
            "",
            f"def Eb_{N} (k : Nat) : Int := packIP BBb_{N} (shB_{N} k)",
            f"def Mb_{N} (k : Nat) : Int := packIP 1 (shB_{N} k)",
            f"def Ee4b_{N} : Int := packZP BBb_{N} e4B_{N}",
            f"def Me4b_{N} : Int := packZAbsP e4B_{N}",
            f"def Ee4Nb_{N} : Int := packZP BBb_{N} e4NB_{N}",
            f"def Me4Nb_{N} : Int := packZAbsP e4NB_{N}",
            f"def Ee6b_{N} : Int := packZP BBb_{N} e6B_{N}",
            f"def Me6b_{N} : Int := packZAbsP e6B_{N}",
            f"def Ee6Nb_{N} : Int := packZP BBb_{N} e6NB_{N}",
            f"def Me6Nb_{N} : Int := packZAbsP e6NB_{N}",
            f"def Epentb_{N} : Int := packZP BBb_{N} pentB_{N}",
            f"def Mpentb_{N} : Int := packZAbsP pentB_{N}",
            f"def EpentNb_{N} : Int := packZP BBb_{N} pentNB_{N}",
            f"def MpentNb_{N} : Int := packZAbsP pentNB_{N}",
            "",
            f"def eE0b_{N} : Int := mulModP MMb_{N} (powModP MMb_{N} BBb_{N} {(N + 1) // 2}) (mulModP MMb_{N} (powModP MMb_{N} Epentb_{N} 12) (powModP MMb_{N} EpentNb_{N} 12))",
            f"def mE0b_{N} : Int := 1 * (Mpentb_{N} ^ 12 * MpentNb_{N} ^ 12)",
            "",
        ]

        # Basis monomials for U (active) and V (active)
        for _, i in u_nz:
            rlines.append(f"def eUmon_{N}_{i} : Int := {_monomial_raw(U_tags[i], N, 'e')}")
            rlines.append(f"def mUmon_{N}_{i} : Int := {_monomial_raw(U_tags[i], N, 'm')}")
        rlines.append("")
        if is_fricke:
            # V_tags == U_tags; only emit indices not already emitted in u_nz!
            u_idx_set = {i for _, i in u_nz}
            for _, j in v_nz:
                if j not in u_idx_set:
                    rlines.append(f"def eUmon_{N}_{j} : Int := {_monomial_raw(V_tags[j], N, 'e')}")
                    rlines.append(f"def mUmon_{N}_{j} : Int := {_monomial_raw(V_tags[j], N, 'm')}")
            v_pref = "Umon"
        else:
            for _, j in v_nz:
                rlines.append(f"def eVmon_{N}_{j} : Int := {_monomial_raw(V_tags[j], N, 'e')}")
                rlines.append(f"def mVmon_{N}_{j} : Int := {_monomial_raw(V_tags[j], N, 'm')}")
            v_pref = "Vmon"
        rlines.append("")

        def _sum_raw_mon(pairs, pref: str, use_abs: bool) -> str:
            if use_abs:
                parts = [f"{abs(c)} * m{pref}_{N}_{i}" for c, i in pairs]
            else:
                parts = [f"{_fmt_int_paren(c)} * e{pref}_{N}_{i}" for c, i in pairs]
            return _fold_tree(parts, lambda a, b: f"({a} + {b})")

        rlines.append(f"def eUb_{N} : Int := ({_sum_raw_mon(u_nz, 'Umon', False)}) % MMb_{N}")
        rlines.append(f"def mUb_{N} : Int := {_sum_raw_mon(u_nz, 'Umon', True)}")
        rlines.append(f"def eVb_{N} : Int := ({_sum_raw_mon(v_nz, v_pref, False)}) % MMb_{N}")
        rlines.append(f"def mVb_{N} : Int := {_sum_raw_mon(v_nz, v_pref, True)}")
        rlines.append("")

        if is_fricke:
            # F and F_dual in Bezout<N>_Raw
            ef_parts, mf_parts, efd_parts, mfd_parts = [], [], [], []
            for c, bi in f_nz:
                tag = fg["basis_tags"][bi]
                if tag[0] == "e4":
                    ef_parts.append(f"{_fmt_int_paren(c)} * Ee4b_{N}")
                    mf_parts.append(f"{abs(c)} * Me4b_{N}")
                    efd_parts.append(f"{_fmt_int_paren(c * (N ** 4))} * Ee4Nb_{N}")
                    mfd_parts.append(f"{abs(c * (N ** 4))} * Me4Nb_{N}")
                elif tag[0] == "e4N":
                    ef_parts.append(f"{_fmt_int_paren(c)} * Ee4Nb_{N}")
                    mf_parts.append(f"{abs(c)} * Me4Nb_{N}")
                    efd_parts.append(f"{_fmt_int_paren(c)} * Ee4b_{N}")
                    mfd_parts.append(f"{abs(c)} * Me4b_{N}")
                else:
                    i, j = tag[1], tag[2]
                    wi, wj = dual_map[i][0], dual_map[j][0]
                    ef_parts.append(f"{_fmt_int_paren(c)} * mulModP MMb_{N} (Eb_{N} {i}) (Eb_{N} {j})")
                    mf_parts.append(f"{abs(c)} * (Mb_{N} {i} * Mb_{N} {j})")
                    efd_parts.append(f"{_fmt_int_paren(c * (N ** 2))} * mulModP MMb_{N} (Eb_{N} {wi}) (Eb_{N} {wj})")
                    mfd_parts.append(f"{abs(c * (N ** 2))} * (Mb_{N} {wi} * Mb_{N} {wj})")

            def _fold_add(ps):
                acc = ps[0]
                for p in ps[1:]:
                    acc = f"({acc}) + {p}"
                return acc

            rlines.extend([
                f"def eFb_{N} : Int := ({_fold_add(ef_parts)}) % MMb_{N}",
                f"def mFb_{N} : Int := {_fold_add(mf_parts)}",
                f"def ePartb_{N} : Int := ({_fold_add(efd_parts)}) % MMb_{N}",
                f"def mPartb_{N} : Int := {_fold_add(mfd_parts)}",
                "",
            ])
        else:
            ef_parts = [f"{_fmt_int_paren(c)} * Eb_{N} {fg['basis_tags'][bi][1]}" for c, bi in f_nz]
            mf_parts = [f"{abs(c)} * Mb_{N} {fg['basis_tags'][bi][1]}" for c, bi in f_nz]

            def _fold_add(ps):
                acc = ps[0]
                for p in ps[1:]:
                    acc = f"({acc}) + {p}"
                return acc

            rlines.extend([
                f"def eFb_{N} : Int := ({_fold_add(ef_parts)}) % MMb_{N}",
                f"def mFb_{N} : Int := {_fold_add(mf_parts)}",
                "",
                f"def fExpTab_{N} : List Int := {common.fmt_list_int(f_exp)}",
                f"def fEvTab_{N} : List Int := {common.fmt_list_int(f_ev)}",
                f"def fOdTab_{N} : List Int := {common.fmt_list_int(f_od)}",
                "",
                "set_option maxRecDepth 100000 in",
                f"theorem length_fExpTab_{N} : fExpTab_{N}.length = {M_bez + 1} := by decide +kernel",
                "set_option maxRecDepth 100000 in",
                f"theorem length_fEvTab_{N} : fEvTab_{N}.length = {M_bez + 1} := by decide +kernel",
                "set_option maxRecDepth 100000 in",
                f"theorem length_fOdTab_{N} : fOdTab_{N}.length = {M_bez + 1} := by decide +kernel",
                "",
                f"def eFExpb_{N} : Int := packZP BBb_{N} fExpTab_{N}",
                f"def mFExpb_{N} : Int := packZAbsP fExpTab_{N}",
                f"def eFEvb_{N} : Int := packZP BBb_{N} fEvTab_{N}",
                f"def mFEvb_{N} : Int := packZAbsP fEvTab_{N}",
                f"def eFOdb_{N} : Int := packZP BBb_{N} fOdTab_{N}",
                f"def mFOdb_{N} : Int := packZAbsP fOdTab_{N}",
                f"def ePartb_{N} : Int := mulModP MMb_{N} eFExpb_{N} ((mulModP MMb_{N} eFEvb_{N} eFEvb_{N} - mulModP MMb_{N} BBb_{N} (mulModP MMb_{N} eFOdb_{N} eFOdb_{N})) % MMb_{N})",
                f"def mPartb_{N} : Int := mFExpb_{N} * (mFEvb_{N} * mFEvb_{N} + 1 * (mFOdb_{N} * mFOdb_{N}))",
                "",
                "-- Linear-time O(M_bez) kernel verification of fExpTab, fEvTab, fOdTab (zero Mathlib imports!)",
                "private def scaleListB (c : Int) : List Nat → List Int",
                "  | [] => []",
                "  | x :: xs => (c * (x : Int)) :: scaleListB c xs",
                "",
                "private theorem scaleListB_length (c : Int) : ∀ xs : List Nat, (scaleListB c xs).length = xs.length",
                "  | [] => rfl",
                "  | _ :: xs => congrArg Nat.succ (scaleListB_length c xs)",
                "",
                "private theorem scaleListB_getD (c : Int) : ∀ (xs : List Nat) (m : Nat),",
                "    m < xs.length → (scaleListB c xs).getD m 0 = c * (xs.getD m 0 : Int)",
                "  | [], _, h => absurd h (Nat.not_lt_zero _)",
                "  | _ :: _, 0, _ => rfl",
                "  | _ :: xs, m + 1, h => scaleListB_getD c xs m (Nat.lt_of_succ_lt_succ h)",
                "",
                "private def addScaledB (c : Int) : List Nat → List Int → List Int",
                "  | x :: xs, a :: acc => (a + c * (x : Int)) :: addScaledB c xs acc",
                "  | _, _ => []",
                "",
                "private theorem addScaledB_length (c : Int) : ∀ (xs : List Nat) (acc : List Int),",
                "    xs.length = acc.length → (addScaledB c xs acc).length = acc.length",
                "  | [], [], _ => rfl",
                "  | _ :: xs, _ :: acc, h => congrArg Nat.succ (addScaledB_length c xs acc (Nat.succ.inj h))",
                "  | [], _ :: _, h => Nat.noConfusion h",
                "  | _ :: _, [], h => Nat.noConfusion h",
                "",
                "private theorem addScaledB_getD (c : Int) : ∀ (xs : List Nat) (acc : List Int) (m : Nat),",
                "    m < xs.length → m < acc.length →",
                "    (addScaledB c xs acc).getD m 0 = acc.getD m 0 + c * (xs.getD m 0 : Int)",
                "  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)",
                "  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)",
                "  | _ :: _, _ :: _, 0, _, _ => rfl",
                "  | _ :: xs, _ :: acc, m + 1, hx, ha =>",
                "      addScaledB_getD c xs acc m (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ ha)",
                "",
                "private def expand2B : List Int → List Int",
                "  | [] => []",
                "  | x :: xs => x :: 0 :: expand2B xs",
                "",
                "private theorem expand2B_getD : ∀ (xs : List Int) (n : Nat),",
                "    (expand2B xs).getD n 0 = if 2 ∣ n then xs.getD (n / 2) 0 else 0",
                "  | [], _ => by change (0 : Int) = if 2 ∣ _ then 0 else 0; split <;> rfl",
                "  | _ :: _, 0 => by simp [expand2B]",
                "  | _ :: _, 1 => by simp [expand2B]",
                "  | _ :: xs, k + 2 => by",
                "      change (expand2B xs).getD k 0 = if 2 ∣ (k + 2) then (_ :: xs).getD ((k + 2) / 2) 0 else 0",
                "      rw [expand2B_getD xs k]",
                "      have hdvd : (2 ∣ k + 2) ↔ (2 ∣ k) := by omega",
                "      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega",
                "      rw [hdiv]",
                "      change (if 2 ∣ k then xs.getD (k / 2) 0 else 0) = if 2 ∣ (k + 2) then xs.getD (k / 2) 0 else 0",
                "      simp only [hdvd]",
                "",
                "private def ev2B : List Int → List Int",
                "  | [] => []",
                "  | [x] => [x]",
                "  | x :: _ :: xs => x :: ev2B xs",
                "",
                "private theorem ev2B_getD : ∀ (xs : List Int) (n : Nat), (ev2B xs).getD n 0 = xs.getD (2 * n) 0",
                "  | [], _ => rfl",
                "  | [_], 0 => rfl",
                "  | [_], k + 1 => by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; rfl",
                "  | _ :: _ :: _, 0 => rfl",
                "  | _ :: _ :: xs, k + 1 => by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact ev2B_getD xs k",
                "",
                "private def od2B : List Int → List Int",
                "  | _ :: y :: xs => y :: od2B xs",
                "  | _ => []",
                "",
                "private theorem od2B_getD : ∀ (xs : List Int) (n : Nat), (od2B xs).getD n 0 = xs.getD (2 * n + 1) 0",
                "  | [], _ => rfl",
                "  | [_], _ => rfl",
                "  | _ :: _ :: _, 0 => rfl",
                "  | _ :: _ :: xs, k + 1 => by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]; exact od2B_getD xs k",
                "",
            ])
            f_len = 2 * M_bez + 2
            c0_f, bi0_f = f_nz[0]
            i0_f = fg["basis_tags"][bi0_f][1]
            rlines.append(f"private def shF_{N}_{i0_f} : List Nat := sh{N}_{i0_f}.take {f_len}")
            rlines.append(f"private theorem shF_{N}_{i0_f}_len : shF_{N}_{i0_f}.length = {f_len} := by decide +kernel")
            rlines.append(f"private def fAcc_{N}_0 : List Int := scaleListB ({c0_f}) shF_{N}_{i0_f}")
            rlines.append(f"private theorem fAcc_{N}_0_len : fAcc_{N}_0.length = {f_len} := by rw [fAcc_{N}_0, scaleListB_length, shF_{N}_{i0_f}_len]")
            f_sh_lhs = f"{_fmt_int_paren(c0_f)} * (sh{N}_{i0_f}.getD m 0 : Int)"
            for step_i, (c_f, bi_f) in enumerate(f_nz[1:], start=1):
                ik_f = fg["basis_tags"][bi_f][1]
                rlines.append(f"private def shF_{N}_{ik_f} : List Nat := sh{N}_{ik_f}.take {f_len}")
                rlines.append(f"private theorem shF_{N}_{ik_f}_len : shF_{N}_{ik_f}.length = {f_len} := by decide +kernel")
                rlines.append(f"private def fAcc_{N}_{step_i} : List Int := addScaledB ({c_f}) shF_{N}_{ik_f} fAcc_{N}_{step_i - 1}")
                rlines.append(
                    f"private theorem fAcc_{N}_{step_i}_len : fAcc_{N}_{step_i}.length = {f_len} := by "
                    f"rw [fAcc_{N}_{step_i}, addScaledB_length _ _ _ (by rw [shF_{N}_{ik_f}_len, fAcc_{N}_{step_i - 1}_len]), fAcc_{N}_{step_i - 1}_len]"
                )
                f_sh_lhs = f"({f_sh_lhs}) + {_fmt_int_paren(c_f)} * (sh{N}_{ik_f}.getD m 0 : Int)"
            last_fi = len(f_nz) - 1
            rlines.extend([
                f"private theorem fTab_{N}_getD (m : Nat) (hm : m ≤ {2 * M_bez + 1}) :",
                f"    fAcc_{N}_{last_fi}.getD m 0 = {f_sh_lhs} := by",
                "  have htake (l : List Nat) (h : m < " + str(f_len) + ") : (l.take " + str(f_len) + ").getD m 0 = l.getD m 0 := by",
                "    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]",
            ])
            rw_steps = []
            for step_i in range(last_fi, 0, -1):
                ik_f = fg["basis_tags"][f_nz[step_i][1]][1]
                rw_steps.append(
                    f"  rw [fAcc_{N}_{step_i}, addScaledB_getD _ _ _ m (by rw [shF_{N}_{ik_f}_len]; omega) (by rw [fAcc_{N}_{step_i - 1}_len]; omega), shF_{N}_{ik_f}, htake _ (by omega)]"
                )
            rw_steps.append(
                f"  rw [fAcc_{N}_0, scaleListB_getD _ _ m (by rw [shF_{N}_{i0_f}_len]; omega), shF_{N}_{i0_f}, htake _ (by omega)]"
            )
            rlines.extend(rw_steps)
            rlines.extend([
                "",
                "set_option maxRecDepth 200000 in",
                f"private theorem fExpTab_{N}_eq : (expand2B (fAcc_{N}_{last_fi}.take {M_bez // 2 + 1})).take {M_bez + 1} = fExpTab_{N} := by decide +kernel",
                "set_option maxRecDepth 200000 in",
                f"private theorem fEvTab_{N}_eq : ev2B fAcc_{N}_{last_fi} = fEvTab_{N} := by decide +kernel",
                "set_option maxRecDepth 200000 in",
                f"private theorem fOdTab_{N}_eq : od2B fAcc_{N}_{last_fi} = fOdTab_{N} := by decide +kernel",
                "",
                f"theorem fExpTab_{N}_ok : ∀ n ≤ {M_bez}, fExpTab_{N}.getD n 0 =",
                f"    if 2 ∣ n then let m := n / 2; {f_sh_lhs} else 0 := by",
                "  intro n hn",
                f"  rw [← fExpTab_{N}_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_bez + 1}),",
                "    ← List.getD_eq_getElem?_getD, expand2B_getD]",
                "  split",
                f"  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n / 2 < {M_bez // 2 + 1}),",
                f"      ← List.getD_eq_getElem?_getD, fTab_{N}_getD (n / 2) (by omega)]",
                "  · rfl",
                "",
                f"theorem fEvTab_{N}_ok : ∀ n ≤ {M_bez}, fEvTab_{N}.getD n 0 =",
                f"    let m := 2 * n; {f_sh_lhs} := by",
                "  intro n hn",
                f"  rw [← fEvTab_{N}_eq, ev2B_getD, fTab_{N}_getD (2 * n) (by omega)]",
                "",
                f"theorem fOdTab_{N}_ok : ∀ n ≤ {M_bez}, fOdTab_{N}.getD n 0 =",
                f"    let m := 2 * n + 1; {f_sh_lhs} := by",
                "  intro n hn",
                f"  rw [← fOdTab_{N}_eq, od2B_getD, fTab_{N}_getD (2 * n + 1) (by omega)]",
                "",
            ])

        rlines.extend([
            f"def eBez_{N} : Int := (mulModP MMb_{N} eUb_{N} eFb_{N} + mulModP MMb_{N} eVb_{N} ePartb_{N}) - {_fmt_int_paren(D_bez)} * eE0b_{N}",
            f"def mBez_{N} : Int := (mUb_{N} * mFb_{N} + mVb_{N} * mPartb_{N}) + {abs(D_bez)} * mE0b_{N}",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem eBez_{N}_mod : eBez_{N} % MMb_{N} = 0 := by decide +kernel",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem mBez_{N}_lt : mBez_{N} < BBb_{N} := by decide +kernel",
            "",
            f"end TauTrack.Level{N}",
            "",
        ])
        pr = out_dir / f"Bezout{N}_Raw.lean"
        _write(pr, "\n".join(rlines))

    # --- Emit Bezout<N>.lean ---
    blines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{N}",
        f"import TauTrack.Level{N}.EtaCert{N}",
        f"import TauTrack.Level{N}.Bezout{N}_Raw",
        "import TauTrack.HeegnerDenom.WeightTwelveChart",
    ]
    if use_polytrunc:
        blines.append("import TauTrack.HeegnerDenom.PolyTruncBridge")
    blines.extend([
        "",
        "/-!",
        f"# Weight-12 Bézout identity for `{spec.label}` (`{spec.chart_kind}`, Sturm bound {M_bez})",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup",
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
        "open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerBridge.Instances",
    ])
    if use_polytrunc:
        blines.append("open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge")
    blines.extend([
        "",
        f"private theorem fact_prime_{N}_bez : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_{N}_bez",
        "",
        "/-! ## 1. Unimodular Fricke dual lattice isometries and `FrickeDualMF` generators -/",
        "",
    ])

    # Collect which lattices k need thFD_{N}_{k}
    used_fd_lats = set()
    for _, bi in f_nz:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            used_fd_lats.add(tag[1])
        elif tag[0] == "pair":
            used_fd_lats.add(tag[1])
            used_fd_lats.add(tag[2])
    for bi in range(len(fg["basis_tags"])):
        if fg["cG"][bi] != 0:
            tag = fg["basis_tags"][bi]
            if tag[0] == "th":
                used_fd_lats.add(tag[1])
            elif tag[0] == "pair":
                used_fd_lats.add(tag[1])
                used_fd_lats.add(tag[2])
    for _, i in u_nz:
        for g in U_tags[i]:
            if g[0] == "th":
                used_fd_lats.add(g[1])
    for _, j in v_nz:
        for g in V_tags[j]:
            if g[0] == "th":
                used_fd_lats.add(g[1])
    # Also include duals of any lattice appearing in F (for dual_thetaForm_k!)
    if is_fricke:
        dual_lats_needed = set()
        for _, bi in f_nz:
            tag = fg["basis_tags"][bi]
            if tag[0] == "pair":
                dual_lats_needed.add(tag[1])
                dual_lats_needed.add(tag[2])
    else:
        dual_lats_needed = set()
        for _, bi in f_nz:
            tag = fg["basis_tags"][bi]
            if tag[0] == "th":
                dual_lats_needed.add(tag[1])

    for k in sorted(dual_lats_needed):
        m_idx, P = dual_map[k]
        blines.extend([
            f"theorem dual_thetaForm_{N}_{k} : g{N}_{k}.dual.thetaForm = g{N}_{m_idx}.thetaForm := by",
            f"  let P : Matrix (Fin 4) (Fin 4) ℤ := {_fmt_mat4(P)}",
            f"  have hdet : P.det = 1 ∨ P.det = -1 := by",
            "    have : P.det = 1 ∨ P.det = -1 := by simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]",
            "    exact this",
            f"  have hG : Pᵀ * g{N}_{m_idx}.G * P = g{N}_{k}.dual.G :=",
            f"    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide",
            f"  exact (EvenQuatGram.thetaForm_eq_of_isometry g{N}_{m_idx} g{N}_{k}.dual P hdet hG).symm",
            "",
        ])

    for k in sorted(used_fd_lats):
        blines.append(f"def thFD_{N}_{k} : FrickeDualMF {N} 2 := FrickeDualMF.thetaOfEvenQuat g{N}_{k}")
    blines.append("")

    # Build F<N>_fd and G<N>_fd
    def _fg_term_fd(bi: int) -> str:
        tag = fg["basis_tags"][bi]
        if tag[0] == "th":
            return f"thFD_{N}_{tag[1]}"
        if tag[0] == "e4":
            return f"(FrickeDualMF.E4 {N})"
        if tag[0] == "e4N":
            return f"(FrickeDualMF.E4N {N})"
        return f"(thFD_{N}_{tag[1]}.mul thFD_{N}_{tag[2]})"

    def _fd_sum(pairs, term_fn, balanced: bool = False) -> str:
        parts = [f"(FrickeDualMF.smul ({c} : ℚ) {term_fn(idx)})" for c, idx in pairs]
        if balanced:
            return _fold_tree(parts, lambda a, b: f"(({a}).add ({b}))")
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return acc

    def _fg_form_simp(pairs) -> str:
        lats = set()
        kinds = set()
        for _, bi in pairs:
            tag = fg["basis_tags"][bi]
            kinds.add(tag[0])
            if tag[0] == "th":
                lats.add(tag[1])
            elif tag[0] == "pair":
                lats.add(tag[1])
                lats.add(tag[2])
        lems = ["FrickeDualMF.add", "FrickeDualMF.smul"]
        if "pair" in kinds:
            lems.append("FrickeDualMF.mul")
        if "e4" in kinds:
            lems.append("FrickeDualMF.E4")
        if "e4N" in kinds:
            lems.append("FrickeDualMF.E4N")
        if lats:
            lems.append("FrickeDualMF.thetaOfEvenQuat")
            lems.extend(f"thFD_{N}_{k}" for k in sorted(lats))
        lems.extend(f"bMF_{N}_{bi}" for _, bi in pairs)
        lems.extend(["FunLike.coe_add", "FunLike.coe_smul"])
        if "pair" in kinds:
            lems.extend(["ModularForm.coe_mul", "ModularForm.mcast_apply"])
        lems.extend(["Pi.add_apply", "Pi.smul_apply"])
        if "pair" in kinds:
            lems.append("Pi.mul_apply")
        lems.append("smul_eq_mul")
        return ", ".join(lems)

    g_nz = [(fg["cG"][bi], bi) for bi in range(len(fg["basis_tags"])) if fg["cG"][bi] != 0]
    blines.extend([
        f"def F{N}_fd : FrickeDualMF {N} {wt} := {_fd_sum(f_nz, _fg_term_fd)}",
        f"def G{N}_fd : FrickeDualMF {N} {wt} := {_fd_sum(g_nz, _fg_term_fd)}",
        "",
        f"theorem F{N}_fd_form : F{N}_fd.form = F{N}MF := by",
        "  ext τ",
        f"  simp only [F{N}_fd, F{N}MF, {_fg_form_simp(f_nz)}]",
        "  push_cast; ring",
        "",
        f"theorem G{N}_fd_form : G{N}_fd.form = G{N}MF := by",
        "  ext τ",
        f"  simp only [G{N}_fd, G{N}MF, {_fg_form_simp(g_nz)}]",
        "  push_cast; ring",
        "",
    ])

    # Build U_int_fd, V_int_fd, and scaled U_fd, V_fd (balanced binary tree!)
    u_wt = 8 if is_fricke else 10
    v_wt = 8 if is_fricke else 6
    blines.append(f"def U{N}_int_fd : FrickeDualMF {N} {u_wt} := {_fd_sum(u_nz, lambda i: '(' + _monomial_fd_cast(U_tags[i], N, u_wt) + ')', balanced=True)}")
    blines.append(f"def V{N}_int_fd : FrickeDualMF {N} {v_wt} := {_fd_sum(v_nz, lambda j: '(' + _monomial_fd_cast(V_tags[j], N, v_wt) + ')', balanced=True)}")
    blines.append(f"def U{N}_fd : FrickeDualMF {N} {u_wt} := FrickeDualMF.smul (1 / ({D_bez} : ℚ)) U{N}_int_fd")
    if is_fricke:
        blines.append(f"def V{N}_fd : FrickeDualMF {N} {v_wt} := FrickeDualMF.smul (({N * N} : ℚ) / ({D_bez} : ℚ)) V{N}_int_fd")
    else:
        blines.append(f"def V{N}_fd : FrickeDualMF {N} {v_wt} := FrickeDualMF.smul (1 / ({D_bez} : ℚ)) V{N}_int_fd")
    blines.append("")

    # Build integer q-series UZ, VZ, PartZ and prove map_UZ, map_VZ, map_PartZ!
    def _z_comb_mon(pairs, tags) -> str:
        parts = [f"C {_fmt_int_paren(c)} * ({_monomial_z(tags[i], N)})" for c, i in pairs]
        return _fold_tree(parts, lambda a, b: f"({a} + {b})")

    blines.append(f"def U{N}Z : ℤ⟦X⟧ := {_z_comb_mon(u_nz, U_tags)}")
    blines.append(f"def V{N}Z : ℤ⟦X⟧ := {_z_comb_mon(v_nz, V_tags)}")
    if is_fricke:
        p_parts = []
        for c, bi in f_nz:
            tag = fg["basis_tags"][bi]
            if tag[0] == "e4":
                p_parts.append(f"C {_fmt_int_paren(c * (N ** 4))} * e4NZ {N}")
            elif tag[0] == "e4N":
                p_parts.append(f"C {_fmt_int_paren(c)} * e4Z")
            else:
                wi, wj = dual_map[tag[1]][0], dual_map[tag[2]][0]
                p_parts.append(f"C {_fmt_int_paren(c * (N ** 2))} * (thetaZ g{N}_{wi} * thetaZ g{N}_{wj})")
        acc_p = p_parts[0]
        for p in p_parts[1:]:
            acc_p = f"({acc_p}) + {p}"
        blines.append(f"def Part{N}Z : ℤ⟦X⟧ := {acc_p}")
        blines.append(f"def Part{N}MF : ModularForm (Γ0N {N}) 4 := F{N}_fd.dual")
    else:
        # For wt2_hecke2, we need F_fd.dual's integer q-series FZ' for FrickeDualMF.heckeProdTwo!
        fd_parts = []
        for c, bi in f_nz:
            i = fg["basis_tags"][bi][1]
            wi = dual_map[i][0]
            fd_parts.append(f"C {_fmt_int_paren(-N * c)} * thetaZ g{N}_{wi}")
        acc_fd = fd_parts[0]
        for p in fd_parts[1:]:
            acc_fd = f"({acc_fd}) + {p}"
        blines.append(f"def F{N}_dualZ : ℤ⟦X⟧ := {acc_fd}")
        btags = fg["basis_tags"]
        fd_form_sum = " + ".join(
            f"({_fmt_int_paren(-N * c)} : ℂ) • g{N}_{dual_map[btags[bi][1]][0]}.thetaForm"
            for c, bi in f_nz
        )
        th_fd_names = ", ".join(f"thFD_{N}_{btags[bi][1]}" for _, bi in f_nz)
        dual_th_names = ", ".join(f"dual_thetaForm_{N}_{btags[bi][1]}" for _, bi in f_nz)
        blines.extend([
            f"theorem map_F{N}_dualZ : PowerSeries.map (Int.castRingHom ℂ) F{N}_dualZ = qExpansion 1 F{N}_fd.dual := by",
            f"  have hform : F{N}_fd.dual = {fd_form_sum} := by",
            "    ext τ",
            f"    simp only [F{N}_fd, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.thetaOfEvenQuat,",
            f"      {th_fd_names},",
            f"      {dual_th_names},",
            "      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]",
            "    push_cast; ring",
            f"  rw [hform, F{N}_dualZ, qExpansion_eq_qExpansionAt]",
            "  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]",
            "  simp",
            "",
            f"def FT2_{N}_fd : FrickeDualMF {N} 6 :=",
            f"  FrickeDualMF.heckeProdTwo (by decide : Odd {N}) F{N}_fd F{N} F{N}_dualZ",
            f"    (by rw [F{N}_fd_form]; exact map_F{N}) map_F{N}_dualZ",
            "",
            f"def Part{N}Z : ℤ⟦X⟧ := heckeProdTwoZ F{N}",
            f"def Part{N}MF : ModularForm (Γ0N {N}) 6 := FT2_{N}_fd.form",
        ])
    blines.append("")

    # Helper lemmas for qExpansion of FrickeDualMF.add / smul / mul!
    blines.extend([
        f"private theorem qExp_fd_add {{k : ℕ}} (A B : FrickeDualMF {N} k) :",
        "    qExpansion 1 (A.add B).form = qExpansion 1 A.form + qExpansion 1 B.form := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hB := ModularFormClass.analyticAt_cuspFunction_zero B.form one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_add hA hB",
        "",
        f"private theorem qExp_fd_smul {{k : ℕ}} (c : ℚ) (A : FrickeDualMF {N} k) :",
        "    qExpansion 1 (FrickeDualMF.smul c A).form = (c : ℂ) • qExpansion 1 A.form := by",
        f"  have hA := ModularFormClass.analyticAt_cuspFunction_zero A.form one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_smul hA (c : ℂ)",
        "",
        f"private theorem qExp_thFD_{N} (c : EvenQuatGram {N}) :",
        "    qExpansion 1 (FrickeDualMF.thetaOfEvenQuat c).form = PowerSeries.map (Int.castRingHom ℂ) (thetaZ c) :=",
        "  (map_thetaZ c).symm",
        "",
        f"private theorem qExp_E4FD_{N} : qExpansion 1 (FrickeDualMF.E4 {N}).form = PowerSeries.map (Int.castRingHom ℂ) e4Z :=",
        f"  (map_e4Z {N}).symm",
        f"private theorem qExp_E4NFD_{N} : qExpansion 1 (FrickeDualMF.E4N {N}).form = PowerSeries.map (Int.castRingHom ℂ) (e4NZ {N}) :=",
        f"  (map_e4NZ {N}).symm",
        f"private theorem qExp_E6FD_{N} : qExpansion 1 (FrickeDualMF.E6 {N}).form = PowerSeries.map (Int.castRingHom ℂ) e6Z :=",
        f"  (map_e6Z {N}).symm",
        f"private theorem qExp_E6NFD_{N} : qExpansion 1 (FrickeDualMF.E6N {N}).form = PowerSeries.map (Int.castRingHom ℂ) (e6NZ {N}) :=",
        f"  (map_e6NZ {N}).symm",
        "",
    ])

    def _simp_lemmas_for(pairs, tags) -> str:
        lset = set()
        kinds = set()
        has_mul = False
        for _, idx in pairs:
            if len(tags[idx]) > 1:
                has_mul = True
            for g in tags[idx]:
                kinds.add(g[0])
                if g[0] == "th":
                    lset.add(g[1])
        lems = ["qExp_fd_add", "qExp_fd_smul"]
        if has_mul:
            lems.extend(["FrickeDualMF.mul", "ModularForm.qExpansion_mcast", "qExpansion_mul'"])
        for k in sorted(lset):
            lems.append(f"thFD_{N}_{k}")
        if "th" in kinds:
            lems.append(f"qExp_thFD_{N}")
        if "e4" in kinds:
            lems.append(f"qExp_E4FD_{N}")
        if "e4N" in kinds:
            lems.append(f"qExp_E4NFD_{N}")
        if "e6" in kinds:
            lems.append(f"qExp_E6FD_{N}")
        if "e6N" in kinds:
            lems.append(f"qExp_E6NFD_{N}")
        lems.extend(["map_add", "map_mul", "map_C", "smul_eq_C_mul"])
        return ", ".join(lems)

    blines.extend([
        f"theorem map_U{N}Z : PowerSeries.map (Int.castRingHom ℂ) U{N}Z = qExpansion 1 U{N}_int_fd.form := by",
        f"  rw [U{N}Z, U{N}_int_fd]",
        f"  simp only [{_simp_lemmas_for(u_nz, U_tags)}]",
        "  simp",
        "",
        f"theorem map_V{N}Z : PowerSeries.map (Int.castRingHom ℂ) V{N}Z = qExpansion 1 V{N}_int_fd.form := by",
        f"  rw [V{N}Z, V{N}_int_fd]",
        f"  simp only [{_simp_lemmas_for(v_nz, V_tags)}]",
        "  simp",
        "",
    ])

    if is_fricke:
        # Prove map_PartZ : map PartZ = qExpansion 1 F_fd.dual
        dual_terms_mf = []
        for c, bi in f_nz:
            tag = fg["basis_tags"][bi]
            if tag[0] == "e4":
                dual_terms_mf.append(f"({_fmt_int_paren(c * (N ** 4))} : ℂ) • e4NForm {N}")
            elif tag[0] == "e4N":
                dual_terms_mf.append(f"({_fmt_int_paren(c)} : ℂ) • e4Form {N}")
            else:
                wi, wj = dual_map[tag[1]][0], dual_map[tag[2]][0]
                dual_terms_mf.append(
                    f"({_fmt_int_paren(c * (N ** 2))} : ℂ) • ModularForm.mcast (by norm_num) (g{N}_{wi}.thetaForm.mul g{N}_{wj}.thetaForm)"
                )
        acc_dmf = dual_terms_mf[0]
        for p in dual_terms_mf[1:]:
            acc_dmf = f"({acc_dmf}) + {p}"
        blines.extend([
            f"theorem map_Part{N}Z : PowerSeries.map (Int.castRingHom ℂ) Part{N}Z = qExpansion 1 Part{N}MF := by",
            f"  have hform : Part{N}MF = {acc_dmf} := by",
            "    ext τ",
            f"    simp only [Part{N}MF, F{N}_fd, FrickeDualMF.add, FrickeDualMF.smul, FrickeDualMF.mul,",
            f"      FrickeDualMF.E4, FrickeDualMF.E4N, FrickeDualMF.thetaOfEvenQuat,",
            f"      {', '.join(f'thFD_{N}_{k}' for k in sorted(used_fd_lats))},",
            f"      {', '.join(f'dual_thetaForm_{N}_{k}' for k in sorted(dual_lats_needed))},",
            "      FunLike.coe_add, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,",
            "      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]",
            "    push_cast; ring",
            f"  rw [hform, Part{N}Z, qExpansion_eq_qExpansionAt]",
            "  simp only [map_add, map_mul, map_C, map_smul, ModularForm.qExpansion_mcast, qExpansion_mul',",
            f"    map_thetaZ, map_e4Z {N}, map_e4NZ {N}, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]",
            "  simp",
            "",
        ])
    else:
        blines.extend([
            f"theorem map_Part{N}Z : PowerSeries.map (Int.castRingHom ℂ) Part{N}Z = qExpansion 1 Part{N}MF :=",
            f"  map_heckeProdTwoZ (by decide : Odd {N}) F{N}_fd.form F{N} (by rw [F{N}_fd_form]; exact map_F{N})",
            "",
        ])

    # Section 2: Lift Bezout<N>_Raw to Cert / TCert and Sturm equality!
    blines.extend([
        "/-! ## 2. Lift `Bezout_Raw` certificate and apply Sturm's theorem in `M₁₂` -/",
        "",
        f"private theorem agree_thB_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    AgreeTo {M_bez} (thetaZ (lat{N} k)) (zN (shB_{N} k)) := fun n hn ↦ by",
        f"  have htake (l : List ℕ) : zN (l.take {M_bez + 1}) n = zN l n := by",
        f"    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_bez + 1})]",
        f"  simpa [shB_{N}, htake] using agree{N}_sturm k hk n (by omega)",
        "",
    ])

    if use_polytrunc:
        for k in sorted(used_bez_lats):
            blines.append(
                f"private theorem tcert_thB_{N}_{k} : TCert {M_bez} (thetaZ g{N}_{k}) thB_val_{N}_{k} :="
            )
            blines.append(
                f"  (TCert.of_agreeTo_zN (agree_thB_{N} (k := {k}) (by decide))).congr thB_{N}_{k}_eq"
            )
        blines.append("")
        for nm, ser, agree_thm in [
            ("e4", "e4Z", f"agreeZ_e4_{N}"),
            ("e4N", f"e4NZ {N}", f"agreeZ_e4N_{N}"),
            ("e6", "e6Z", f"agreeZ_e6_{N}"),
            ("e6N", f"e6NZ {N}", f"agreeZ_e6N_{N}"),
            ("pent", "PowerSeries.pentagonalSeries ℤ", f"agreeZ_pent{N}"),
            ("pentN", f"PowerSeries.expand {N} (by norm_num) (PowerSeries.pentagonalSeries ℤ)", f"agreeZ_pentN{N}"),
        ]:
            blines.extend([
                f"private theorem tcert_{nm}B_{N} : TCert {M_bez} ({ser}) {nm}B_val_{N} :=",
                f"  (TCert.of_agreeTo_zT (fun n hn ↦ by",
                f"    have htake : zT ({nm}Tab{N}.take {K_bez}) n = zT {nm}Tab{N} n := by",
                f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {K_bez})]",
                f"    simpa [htake] using {agree_thm} n (by omega))).congr {nm}B_{N}_eq",
                "",
            ])

        for _, i in u_nz:
            blines.append(f"private theorem tcert_Umon_{N}_{i} : TCert {M_bez} ({_monomial_z(U_tags[i], N)}) tabUmon_{N}_{i} :=")
            blines.append(f"  ({_monomial_tcert(U_tags[i], N)}).congr tabUmon_{N}_{i}_eq")
        u_idx_set = {i for _, i in u_nz}
        for _, j in v_nz:
            if j not in u_idx_set:
                blines.append(f"private theorem tcert_Umon_{N}_{j} : TCert {M_bez} ({_monomial_z(V_tags[j], N)}) tabUmon_{N}_{j} :=")
                blines.append(f"  ({_monomial_tcert(V_tags[j], N)}).congr tabUmon_{N}_{j}_eq")
        blines.append("")

        def _tcert_sum_mon(pairs, pref: str) -> str:
            parts = [f"(TCert.C_mul ({c}) tcert_{pref}_{N}_{i})" for c, i in pairs]
            return _fold_tree(parts, lambda a, b: f"(({a}).add ({b}))")

        blines.append(f"private theorem tcert_Bez_{N} : TCert {M_bez} ((U{N}Z * F{N} + V{N}Z * Part{N}Z) - C {_fmt_int_paren(D_bez)} * etaSymZ {N}) tabBez_{N} := by")
        blines.append(f"  have hU : TCert {M_bez} U{N}Z tabUb_{N} := {_tcert_sum_mon(u_nz, 'Umon')}")
        blines.append(f"  have hV : TCert {M_bez} V{N}Z tabVb_{N} := {_tcert_sum_mon(v_nz, v_pref)}")
        cf_parts, cp_parts = [], []
        for c, bi in f_nz:
            tag = fg["basis_tags"][bi]
            if tag[0] == "e4":
                cf_parts.append(f"(TCert.C_mul ({c}) tcert_e4B_{N})")
                cp_parts.append(f"(TCert.C_mul ({c * (N ** 4)}) tcert_e4NB_{N})")
            elif tag[0] == "e4N":
                cf_parts.append(f"(TCert.C_mul ({c}) tcert_e4NB_{N})")
                cp_parts.append(f"(TCert.C_mul ({c}) tcert_e4B_{N})")
            else:
                i, j = tag[1], tag[2]
                wi, wj = dual_map[i][0], dual_map[j][0]
                cf_parts.append(f"(TCert.C_mul ({c}) ((tcert_thB_{N}_{i}.mul tcert_thB_{N}_{j}).congr tabPairB_{N}_{i}_{j}_eq))")
                cp_parts.append(f"(TCert.C_mul ({c * (N ** 2)}) ((tcert_thB_{N}_{wi}.mul tcert_thB_{N}_{wj}).congr tabPairB_{N}_{wi}_{wj}_eq))")
        acc_cf = cf_parts[0]
        for p in cf_parts[1:]:
            acc_cf = f"({acc_cf}).add {p}"
        acc_cp = cp_parts[0]
        for p in cp_parts[1:]:
            acc_cp = f"({acc_cp}).add {p}"
        blines.extend([
            f"  have hF : TCert {M_bez} F{N} tabFb_val_{N} := ({acc_cf}).congr tabFb_{N}_eq",
            f"  have hP : TCert {M_bez} Part{N}Z tabPartb_val_{N} := ({acc_cp}).congr tabPartb_{N}_eq",
            f"  have hPN12 : TCert {M_bez} (PowerSeries.expand {N} (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 12) pentN12_val_{N} :=",
            f"    (tcert_pentNB_{N}.pow 12).congr pentN12_{N}_eq",
            f"  have hE0 : TCert {M_bez} (etaSymZ {N}) tabE0b_val_{N} :=",
            f"    (((tcert_pentB_{N}.pow 12).mul hPN12).X_pow_mul).congr tabE0b_{N}_eq",
            f"  exact ((hU.mul hF).add (hV.mul hP)).sub (TCert.C_mul ({D_bez}) hE0)",
            "",
        ])
    else:
        blines.extend([
            f"private theorem cert_thB_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
            f"    Cert BBb_{N} {M_bez} (thetaZ (lat{N} k)) (Eb_{N} k) (Mb_{N} k) :=",
            f"  cert_of_agree_pure BBb_{N} (agree_thB_{N} hk) (length_shB_{N} k hk)",
            "",
        ])

        for nm, tab, ser, agree_thm in [
            ("e4", f"e4B_{N}", "e4Z", f"agreeZ_e4_{N}"),
            ("e4N", f"e4NB_{N}", f"e4NZ {N}", f"agreeZ_e4N_{N}"),
            ("e6", f"e6B_{N}", "e6Z", f"agreeZ_e6_{N}"),
            ("e6N", f"e6NB_{N}", f"e6NZ {N}", f"agreeZ_e6N_{N}"),
            ("pent", f"pentB_{N}", "PowerSeries.pentagonalSeries ℤ", f"agreeZ_pent{N}"),
            ("pentN", f"pentNB_{N}", f"PowerSeries.expand {N} (by norm_num) (PowerSeries.pentagonalSeries ℤ)", f"agreeZ_pentN{N}"),
        ]:
            e_nm = f"E{nm}b_{N}"
            m_nm = f"M{nm}b_{N}"
            blines.extend([
                f"private theorem cert_{nm}B_{N} : Cert BBb_{N} {M_bez} ({ser}) {e_nm} {m_nm} :=",
                f"  cert_of_agree_zT_pure BBb_{N} (fun n hn ↦ by",
                f"    have htake : zT ({nm}Tab{N}.take {M_bez + 1}) n = zT {nm}Tab{N} n := by",
                f"      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_bez + 1})]",
                f"    simpa [{tab}, htake] using {agree_thm} n (by omega)) length_{tab}",
                "",
            ])

        blines.extend([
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
        ])

        def _cert_sum_mon(pairs, tags, pref: str) -> str:
            parts = [_cmul_lean(f"cert_{pref}_{N}_{i}", c) for c, i in pairs]
            return f"cert_mod_eq ({_fold_tree(parts, lambda a, b: f'(({a}).add ({b}))')})"

        for _, i in u_nz:
            blines.append(f"private theorem cert_Umon_{N}_{i} : Cert BBb_{N} {M_bez} ({_monomial_z(U_tags[i], N)}) eUmon_{N}_{i} mUmon_{N}_{i} :=")
            blines.append(f"  {_monomial_cert(U_tags[i], N)}")
        if is_fricke:
            u_idx_set = {i for _, i in u_nz}
            for _, j in v_nz:
                if j not in u_idx_set:
                    blines.append(f"private theorem cert_Umon_{N}_{j} : Cert BBb_{N} {M_bez} ({_monomial_z(V_tags[j], N)}) eUmon_{N}_{j} mUmon_{N}_{j} :=")
                    blines.append(f"  {_monomial_cert(V_tags[j], N)}")
        else:
            for _, j in v_nz:
                blines.append(f"private theorem cert_Vmon_{N}_{j} : Cert BBb_{N} {M_bez} ({_monomial_z(V_tags[j], N)}) eVmon_{N}_{j} mVmon_{N}_{j} :=")
                blines.append(f"  {_monomial_cert(V_tags[j], N)}")
        blines.append("")

        if not is_fricke:
            agree_rws = ", ".join(f"agree{N}_{fg['basis_tags'][bi][1]} m (by omega)" for _, bi in f_nz)
            blines.extend([
                f"private theorem coeff_F{N}_eq_sh (m : ℕ) (hm : m ≤ {data['M_sturm']}) :",
                f"    coeff m F{N} = {f_sh_lhs} := by",
                f"  rw [F{N}]",
                f"  simp only [map_add, coeff_C_mul, {', '.join(f'bZ_{N}_{bi}' for _, bi in f_nz)}]",
                f"  rw [{agree_rws}]",
                "  simp only [zN]",
                "",
                f"private theorem cert_Part{N} : Cert BBb_{N} {M_bez} Part{N}Z ePartb_{N} mPartb_{N} := by",
                f"  have hExp : AgreeTo {M_bez} (PowerSeries.expand 2 (by norm_num) F{N}) (zT fExpTab_{N}) := fun n hn ↦ by",
                "    rw [zT, fExpTab_" + str(N) + "_ok n hn]",
                "    by_cases h2 : 2 ∣ n",
                "    · obtain ⟨k, rfl⟩ := h2",
                f"      rw [PowerSeries.coeff_expand_mul, Nat.mul_div_right _ (by norm_num),",
                f"        coeff_F{N}_eq_sh k (by omega)]",
                "      simp [dvd_mul_right]",
                "    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h2]; simp [h2]",
                f"  have hEv : AgreeTo {M_bez} (evenPart F{N}) (zT fEvTab_{N}) := fun n hn ↦ by",
                f"    rw [evenPart, PowerSeries.coeff_mk, zT, fEvTab_{N}_ok n hn, coeff_F{N}_eq_sh (2 * n) (by omega)]",
                f"  have hOd : AgreeTo {M_bez} (oddPart F{N}) (zT fOdTab_{N}) := fun n hn ↦ by",
                f"    rw [oddPart, PowerSeries.coeff_mk, zT, fOdTab_{N}_ok n hn, coeff_F{N}_eq_sh (2 * n + 1) (by omega)]",
                f"  have cExp := cert_of_agree_zT_pure BBb_{N} hExp length_fExpTab_{N}",
                f"  have cEv := cert_of_agree_zT_pure BBb_{N} hEv length_fEvTab_{N}",
                f"  have cOd := cert_of_agree_zT_pure BBb_{N} hOd length_fOdTab_{N}",
                f"  have cX : Cert BBb_{N} {M_bez} (PowerSeries.X : ℤ⟦X⟧) BBb_{N} 1 := by",
                "    constructor",
                "    · rw [ev, Finset.sum_eq_single 1]",
                "      · simp",
                "      · intro b _ hb; simp [PowerSeries.coeff_X, hb]",
                f"      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h",
                "    · rw [nu, Finset.sum_eq_single 1]",
                "      · simp",
                "      · intro b _ hb; simp [PowerSeries.coeff_X, hb]",
                f"      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h",
                "  have hsq : Part" + str(N) + "Z = PowerSeries.expand 2 (by norm_num) F" + str(N) + " * (evenPart F" + str(N) + " * evenPart F" + str(N) + " - PowerSeries.X * (oddPart F" + str(N) + " * oddPart F" + str(N) + ")) := by",
                f"    rw [Part{N}Z, heckeProdTwoZ]; ring",
                "  rw [hsq]",
                "  exact cert_mul_modP cExp (cert_mod_eq ((cert_mul_modP cEv cEv).sub (cert_mul_modP cX (cert_mul_modP cOd cOd))))",
                "",
            ])

        blines.append(f"private theorem cert_Bez_{N} : Cert BBb_{N} {M_bez} ((U{N}Z * F{N} + V{N}Z * Part{N}Z) - C {_fmt_int_paren(D_bez)} * etaSymZ {N}) eBez_{N} mBez_{N} := by")
        blines.append(f"  have hU : Cert BBb_{N} {M_bez} U{N}Z eUb_{N} mUb_{N} := {_cert_sum_mon(u_nz, U_tags, 'Umon')}")
        blines.append(f"  have hV : Cert BBb_{N} {M_bez} V{N}Z eVb_{N} mVb_{N} := {_cert_sum_mon(v_nz, V_tags, v_pref)}")
        if is_fricke:
            cf_parts = []
            cp_parts = []
            for c, bi in f_nz:
                tag = fg["basis_tags"][bi]
                if tag[0] == "e4":
                    cf_parts.append(_cmul_lean(f"cert_e4B_{N}", c))
                    cp_parts.append(_cmul_lean(f"cert_e4NB_{N}", c * (N ** 4)))
                elif tag[0] == "e4N":
                    cf_parts.append(_cmul_lean(f"cert_e4NB_{N}", c))
                    cp_parts.append(_cmul_lean(f"cert_e4B_{N}", c))
                else:
                    i, j = tag[1], tag[2]
                    wi, wj = dual_map[i][0], dual_map[j][0]
                    cf_parts.append(_cmul_lean(f"cert_mul_modP (cert_thB_{N} (k := {i}) (by decide)) (cert_thB_{N} (k := {j}) (by decide))", c))
                    cp_parts.append(_cmul_lean(f"cert_mul_modP (cert_thB_{N} (k := {wi}) (by decide)) (cert_thB_{N} (k := {wj}) (by decide))", c * (N ** 2)))
            acc_cf = cf_parts[0]
            for p in cf_parts[1:]:
                acc_cf = f"({acc_cf}).add {p}"
            acc_cp = cp_parts[0]
            for p in cp_parts[1:]:
                acc_cp = f"({acc_cp}).add {p}"
            blines.append(f"  have hF : Cert BBb_{N} {M_bez} F{N} eFb_{N} mFb_{N} := cert_mod_eq ({acc_cf})")
            blines.append(f"  have hP : Cert BBb_{N} {M_bez} Part{N}Z ePartb_{N} mPartb_{N} := cert_mod_eq ({acc_cp})")
        else:
            cf_parts = [_cmul_lean(f"cert_thB_{N} (k := {fg['basis_tags'][bi][1]}) (by decide)", c) for c, bi in f_nz]
            acc_cf = cf_parts[0]
            for p in cf_parts[1:]:
                acc_cf = f"({acc_cf}).add {p}"
            blines.append(f"  have hF : Cert BBb_{N} {M_bez} F{N} eFb_{N} mFb_{N} := cert_mod_eq ({acc_cf})")
            blines.append(f"  have hP : Cert BBb_{N} {M_bez} Part{N}Z ePartb_{N} mPartb_{N} := cert_Part{N}")
        blines.extend([
            f"  have hE0 : Cert BBb_{N} {M_bez} (etaSymZ {N}) eE0b_{N} mE0b_{N} :=",
            f"    cert_etaSymZ_pure cert_pentB_{N} cert_pentNB_{N}",
            f"  exact ((cert_mul_modP hU hF).add (cert_mul_modP hV hP)).sub {_cmul_lean('hE0', D_bez)}",
            "",
        ])

    blines.extend([
        f"theorem sturm_bezout_{N} :",
        f"    ModularForm.mcast (by norm_num) (U{N}_int_fd.form.mul F{N}_fd.form) +",
        f"      ModularForm.mcast (by norm_num) (V{N}_int_fd.form.mul Part{N}MF) =",
        f"    ({_fmt_int_paren(D_bez)} : ℂ) • etaSymFormN {N} (by norm_num) := by",
        f"  have hw : (Γ0N {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
        "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
        f"  rw [card_quotient_Γ prime_{N}] at hi",
        f"  have hiM : i ≤ {M_bez} := by simpa using hi",
        "  rw [hw]",
        f"  let L1 : ModularForm (Γ0N {N}) 12 := ModularForm.mcast (by norm_num) (U{N}_int_fd.form.mul F{N}_fd.form)",
        f"  let L2 : ModularForm (Γ0N {N}) 12 := ModularForm.mcast (by norm_num) (V{N}_int_fd.form.mul Part{N}MF)",
        f"  have ha1 := ModularFormClass.analyticAt_cuspFunction_zero L1 one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have ha2 := ModularFormClass.analyticAt_cuspFunction_zero L2 one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have haE := ModularFormClass.analyticAt_cuspFunction_zero (etaSymFormN {N} (by norm_num)) one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hL : qExpansion 1 (⇑(L1 + L2)) = PowerSeries.map (Int.castRingHom ℂ) (U{N}Z * F{N} + V{N}Z * Part{N}Z) := by",
        f"    rw [FunLike.coe_add, UpperHalfPlane.qExpansion_add ha1 ha2,",
        f"      show qExpansion 1 ⇑L1 = qExpansion 1 ⇑(U{N}_int_fd.form.mul F{N}_fd.form) from ModularForm.qExpansion_mcast _ _ _,",
        f"      show qExpansion 1 ⇑L2 = qExpansion 1 ⇑(V{N}_int_fd.form.mul Part{N}MF) from ModularForm.qExpansion_mcast _ _ _,",
        f"      qExpansion_mul', qExpansion_mul', ← map_U{N}Z, ← map_V{N}Z, F{N}_fd_form, ← map_F{N}, ← map_Part{N}Z]",
        "    simp only [map_add, map_mul]",
        f"  have hR : qExpansion 1 (⇑(({_fmt_int_paren(D_bez)} : ℂ) • etaSymFormN {N} (by norm_num))) =",
        f"      PowerSeries.map (Int.castRingHom ℂ) (C {_fmt_int_paren(D_bez)} * etaSymZ {N}) := by",
        f"    rw [FunLike.coe_smul, UpperHalfPlane.qExpansion_smul haE, ← map_etaSymZ {N} (by norm_num), map_mul, map_C, smul_eq_C_mul]",
        "    simp only [eq_intCast, Int.cast_ofNat]",
        "  change (coeff i) (qExpansion 1 (⇑(L1 + L2))) = _",
        "  rw [hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map]",
        "  congr 1",
        (f"  have h0 := (tcert_Bez_{N}).coeff_eq_zero bez_{N}_zero i hiM" if use_polytrunc else f"  have h0 := (cert_Bez_{N}).coeff_eq_zero eBez_{N}_mod mBez_{N}_lt i hiM"),
        "  rw [map_sub, sub_eq_zero] at h0",
        "  exact h0",
        "",
    ])

    if is_fricke:
        blines.extend([
            f"theorem bezout_{N}_eq (τ : ℍ) :",
            f"    U{N}_fd.form τ * F{N}_fd.form τ + V{N}_fd.form τ * (({N} : ℂ) ^ (-2 : ℤ) * F{N}_fd.dual τ) =",
            f"      etaSymFormN {N} (by norm_num) τ := by",
            f"  have h := congrFun (congrArg DFunLike.coe sturm_bezout_{N}) τ",
            f"  change U{N}_int_fd.form τ * F{N}_fd.form τ + V{N}_int_fd.form τ * F{N}_fd.dual τ =",
            f"      ({_fmt_int_paren(D_bez)} : ℂ) * etaSymFormN {N} (by norm_num) τ at h",
            f"  change ((1 / ({D_bez} : ℚ) : ℚ) : ℂ) * U{N}_int_fd.form τ * F{N}_fd.form τ +",
            f"      ((({N * N} : ℚ) / ({D_bez} : ℚ) : ℚ) : ℂ) * V{N}_int_fd.form τ * (({N} : ℂ) ^ (-2 : ℤ) * F{N}_fd.dual τ) = _",
            f"  have hD : ({D_bez} : ℂ) ≠ 0 := by norm_num",
            f"  have hN0 : ({N} : ℂ) ≠ 0 := by norm_num",
            "  push_cast",
            "  rw [_root_.zpow_neg, _root_.zpow_ofNat]",
            "  field_simp [hD, hN0]",
            f"  linear_combination ({N * N} : ℂ) * h",
            "",
        ])
    else:
        blines.extend([
            f"theorem bezout_{N}_eq (τ : ℍ) :",
            f"    U{N}_fd.form τ * F{N}_fd.form τ + V{N}_fd.form τ * FT2_{N}_fd.form τ =",
            f"      etaSymFormN {N} (by norm_num) τ := by",
            f"  have h := congrFun (congrArg DFunLike.coe sturm_bezout_{N}) τ",
            f"  change U{N}_int_fd.form τ * F{N}_fd.form τ + V{N}_int_fd.form τ * FT2_{N}_fd.form τ =",
            f"      ({_fmt_int_paren(D_bez)} : ℂ) * etaSymFormN {N} (by norm_num) τ at h",
            f"  change ((1 / ({D_bez} : ℚ) : ℚ) : ℂ) * U{N}_int_fd.form τ * F{N}_fd.form τ +",
            f"      ((1 / ({D_bez} : ℚ) : ℚ) : ℂ) * V{N}_int_fd.form τ * FT2_{N}_fd.form τ = _",
            f"  have hD : ({D_bez} : ℂ) ≠ 0 := by norm_num",
            "  push_cast",
            "  field_simp [hD]",
            "  linear_combination h",
            "",
        ])

    blines.extend([f"end TauTrack.Level{N}", ""])
    pb = out_dir / f"Bezout{N}.lean"
    _write(pb, "\n".join(blines))
    return (extra_raw_paths if use_polytrunc else []) + [pr, pb]


def emit_instance(out_dir: Path, data: Dict, fg: Dict) -> Path:
    spec = data["spec"]
    N = data["N"]
    is_fricke = spec.chart_kind == "wt4_fricke"
    a2 = data["an"][2]

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Bridge{N}",
        f"import TauTrack.Level{N}.Bezout{N}",
        "import TauTrack.HeegnerDenom.WeightTwelveInstance",
        "",
        "/-!",
        f"# `DenomBridge` and weight-12 Bézout chart for `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm",
        "open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge",
        "open TauTrack.PeriodBridge",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"private theorem bridge{N}_eq_fd :",
        f"    periodBridge_of_weight_eq E{N}Q cusp{N} modularity_E{N}Q F{N}_fd.form G{N}_fd.form phi{N}MF h{N}MF",
        f"      hφ_eq_{N} (by rw [F{N}_fd_form, G{N}_fd_form]; exact hh_eq_{N})",
        f"      (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
        f"      qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero",
        f"      (fun τ ↦ by rw [F{N}_fd_form, G{N}_fd_form]; exact hweq_{N} τ) = bridge{N} := by",
        f"  simp only [bridge{N}, F{N}_fd_form, G{N}_fd_form]",
        "",
        f"def fricke{N}_fd :",
        f"    (periodBridge_of_weight_eq E{N}Q cusp{N} modularity_E{N}Q F{N}_fd.form G{N}_fd.form phi{N}MF h{N}MF",
        f"      hφ_eq_{N} (by rw [F{N}_fd_form, G{N}_fd_form]; exact hh_eq_{N})",
        f"      (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
        f"      qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero",
        f"      (fun τ ↦ by rw [F{N}_fd_form, G{N}_fd_form]; exact hweq_{N} τ)).FrickeRelation (-1) :=",
        f"  bridge{N}_eq_fd ▸ fricke{N}",
        "",
    ]

    if is_fricke:
        lines.extend([
            f"/-- **Weight-4 Fricke `DenomBridge` for `{spec.label}`**. -/",
            f"def denom{N} : DenomBridge {N} E{N}Q :=",
            f"  ofWeightFourFrickeBridge_of_h (by norm_num : {N} ≠ 2) cusp{N} modularity_E{N}Q",
            f"    F{N}_fd G{N}_fd phi{N}MF h{N}MF phi{N} h{N} map_phi{N} map_h{N}",
            f"    hφ_eq_{N} (by rw [F{N}_fd_form, G{N}_fd_form]; exact hh_eq_{N})",
            f"    (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
            f"    qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero",
            f"    (by rw [F{N}_fd_form]; exact coeff_zero_F{N}MF)",
            f"    (by rw [G{N}_fd_form]; exact coeff_zero_G{N}MF_ne_zero)",
            f"    (fun τ ↦ by rw [F{N}_fd_form, G{N}_fd_form]; exact hweq_{N} τ)",
            f"    fricke{N}_fd",
            "",
            f"theorem denom{N}_d (τ : ℍ) : denom{N}.d τ = F{N}_fd.form τ ^ 6 / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{N}_A (τ : ℍ) : denom{N}.A τ = G{N}_fd.form τ * F{N}_fd.form τ ^ 11 / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{N}_base_f : denom{N}.base.f = cusp{N} := rfl",
            "",
            f"private theorem fricke_T₀_eq_of_eq_{N} {{b₁ b₂ : PeriodBridge {N} E{N}Q}}",
            "    (h : b₁ = b₂) (f : b₂.FrickeRelation (-1)) : (h ▸ f).T₀ = f.T₀ := by",
            "  subst h; rfl",
            "",
            "set_option maxRecDepth 2000 in",
            f"theorem fricke{N}_fd_T₀_ne_zero : fricke{N}_fd.T₀ ≠ 0 :=",
            f"  (fricke_T₀_eq_of_eq_{N} bridge{N}_eq_fd fricke{N}).symm ▸ fricke{N}_T₀_ne_zero",
            "",
            f"/-- **Weight-4 Fricke–Bézout chart (`m = 1`) for `{spec.label}`**. -/",
            f"def bezout{N} : denom{N}.FrickeBezout fricke{N}_fd :=",
            f"  ofWeightFourFrickeBezout (by norm_num : {N} ≠ 2) fricke{N}_fd",
            f"    F{N}_fd U{N}_fd V{N}_fd denom{N}_d bezout_{N}_eq",
            "",
        ])
    else:
        lines.extend([
            f"private theorem fricke_T₀_eq_of_eq_{N} {{b₁ b₂ : PeriodBridge {N} E{N}Q}}",
            "    (h : b₁ = b₂) (f : b₂.FrickeRelation (-1)) : (h ▸ f).T₀ = f.T₀ := by",
            "  subst h; rfl",
            "",
            "set_option maxRecDepth 2000 in",
            f"theorem fricke{N}_fd_T₀ : fricke{N}_fd.T₀ = 0 :=",
            f"  (fricke_T₀_eq_of_eq_{N} bridge{N}_eq_fd fricke{N}).trans fricke{N}_T₀",
            "",
            f"/-- **Weight-2 Hecke `ℓ = 2` `DenomBridge` for `{spec.label}`**. -/",
            f"def denom{N} : DenomBridge {N} E{N}Q :=",
            f"  ofWeightTwoHeckeTwoBridge_of_h (by norm_num : {N} ≠ 2) cusp{N} modularity_E{N}Q",
            f"    F{N}_fd G{N}_fd phi{N}MF h{N}MF phi{N} h{N} map_phi{N} map_h{N}",
            f"    hφ_eq_{N} (by rw [F{N}_fd_form, G{N}_fd_form]; exact hh_eq_{N})",
            f"    (by rw [F{N}_fd_form]; exact qExpansion_F{N}MF_ne_zero)",
            f"    qExpansion_phi{N}MF_ne_zero qExpansion_h{N}MF_ne_zero",
            f"    (by rw [F{N}_fd_form]; exact coeff_zero_F{N}MF)",
            f"    (by rw [G{N}_fd_form]; exact coeff_zero_G{N}MF_ne_zero)",
            f"    (fun τ ↦ by rw [F{N}_fd_form, G{N}_fd_form]; exact hweq_{N} τ)",
            f"    fricke{N}_fd fricke{N}_fd_T₀",
            "",
            f"theorem denom{N}_d (τ : ℍ) : denom{N}.d τ = F{N}_fd.form τ ^ 12 / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{N}_A (τ : ℍ) : denom{N}.A τ = G{N}_fd.form τ * F{N}_fd.form τ ^ 23 / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{N}_base_f : denom{N}.base.f = cusp{N} := rfl",
            "",
            f"/-- **Weight-2 Hecke `ℓ = 2` Bézout chart (`m = 1`, `a₂ = {a2}`) for `{spec.label}`**. -/",
            f"def heckeBezout{N} : denom{N}.HeckeBezout 2 :=",
            f"  ofWeightTwoHeckeTwoBezout (by norm_num : {N} ≠ 2)",
            f"    F{N}_fd FT2_{N}_fd (fun _ ↦ rfl) U{N}_fd V{N}_fd denom{N}_d bezout_{N}_eq ({a2})",
            "    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom" + f"{N}.base Nat.prime_two (by norm_num) ({a2}) (by",
            f"      have h := heckeT_cusp{N}_prime (ℓ := 2) Nat.prime_two",
            f"      have ha : an{N}.getD 2 0 = {a2} := by decide",
            f"      rw [qExpansion_cusp{N}_coeff_eq 2 (by norm_num), ha] at h",
            f"      simpa [denom{N}_base_f] using h) τ)",
            "",
            f"@[simp] theorem heckeBezout{N}_a2 : heckeBezout{N}.a_ℓ = {a2} := rfl",
            "",
        ])

    lines.extend([f"end TauTrack.Level{N}", ""])
    pi = out_dir / f"Instance{N}.lean"
    _write(pi, "\n".join(lines))
    return pi


def emit_all_chart(out_dir: Path, data: Dict, fg: Dict, bez: Dict) -> List[Path]:
    paths: List[Path] = []
    paths.extend(emit_bezout(out_dir, data, fg, bez))
    paths.append(emit_instance(out_dir, data, fg))
    return paths
