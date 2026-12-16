"""T018 Bézout chart, DenomBridge/Instance, and CM BaseCert/BasePoint Lean emitters.

Architecture (memory-safe even for 19,000-bit Bezout / CM scalars on 593a1, 443a1, 659a1, 557a1, 571a1):
  - **Scalar-once, zero-big-list-literal**: every large integer scalar (`cU`, `cV`, `Dbez`,
    `cA10..cA31`, `Dcm`, `c0`, `c1`) is emitted ONCE in a zero-import `*_Coeffs{c}_Raw.lean`
    file (auto-chunked to <= 900 KB per file).
  - Chunk sums (`U_ch{c}_tab`, `A10_ch{c}_tab`, ...) are defined as pure `addScaleT` / `addT`
    expressions (NO giant intermediate `List Int` literals, NO per-chunk `eqTruncT` proofs!),
    so `TCert` holds DIRECTLY by `TCert.addScale` + `TCert.zero` + `TCert.add`!
  - Only the small-integer monomials (`*_Mon{c}_Raw.lean`) and checkpoints (`DT`, `etaRhs`,
    `ZDel`, `T_ref`) are stored as checked `List Int` literals.
  - `map_*` lemmas NEVER unfold named scalars (`simp only [...]` treats each scalar as an
    atomic `ℤ` variable), so elaboration time is O(1) independent of scalar bit-length!
  - `BaseCert{tag}` is split into `BaseCert{tag}_Mon` + 4 independent per-target files
    `BaseCert{tag}_{target}.lean` + thin barrel `BaseCert{tag}.lean`.

Emits per-class (`tag = spec.tag`):
  - Bezout{tag}_Mon{c}_Raw.lean, Bezout{tag}_D_Raw.lean, Bezout{tag}_Coeffs{c}_Raw.lean,
    Bezout{tag}_Raw.lean, Bezout{tag}.lean
  - Instance{tag}.lean
  - BaseCert{tag}_Mon{c}_Raw.lean, BaseCert{tag}_Mon.lean,
    BaseCert{tag}_{t}_Coeffs{c}_Raw.lean, BaseCert{tag}_{t}_Raw.lean, BaseCert{tag}_{t}.lean,
    BaseCert{tag}.lean
  - BasePoint{tag}.lean  (supports Kneg2, Kneg7, Kneg19 and all chart/weight shapes!)
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import common
import t018_registry as reg
from t018_emit_mod import (
    HEADER,
    _fmt_int_paren,
    _fold_tree,
    _gen_fd_expr,
    _gen_mf_expr,
    _gen_tab_expr,
    _gen_tcert_ref,
    _gen_z_expr,
    _mon_fd,
    _mon_mf,
    _mon_tab,
    _mon_tcert,
    _mon_z,
    _norm_tag,
    _write,
    emit_mon_kron_lines,
    kron_mul_proof,
)


def _mon_pexpr(tg: Tuple, N: int) -> str:
    tup = _norm_tag(tg)
    acc = f"PolyExpr.leaf ({_gen_tab_expr(tup[0], N)})"
    for g in tup[1:]:
        acc = f"PolyExpr.mul ({acc}) (PolyExpr.leaf ({_gen_tab_expr(g, N)}))"
    return acc


def _dual_gen_pexpr(g: Tuple, N: int, full_dual_idx: Sequence[int]) -> str:
    if g[0] == "th":
        return f"PolyExpr.scale ({-N}) (PolyExpr.leaf (ofNatList sh{N}_{full_dual_idx[g[1]]}))"
    if g[0] == "e4":
        return f"PolyExpr.scale ({N ** 4}) (PolyExpr.leaf e4NTab{N})"
    if g[0] == "e4N":
        return f"PolyExpr.leaf e4Tab{N}"
    if g[0] == "e6":
        return f"PolyExpr.scale ({N ** 6}) (PolyExpr.leaf e6NTab{N})"
    if g[0] == "e6N":
        return f"PolyExpr.leaf e6Tab{N}"
    raise ValueError(g)


def _dual_mon_pexpr(tg: Tuple, N: int, full_dual_idx: Sequence[int]) -> str:
    tup = _norm_tag(tg)
    acc = _dual_gen_pexpr(tup[0], N, full_dual_idx)
    for g in tup[1:]:
        acc = f"PolyExpr.mul ({acc}) ({_dual_gen_pexpr(g, N, full_dual_idx)})"
    return acc


def _pow_pexpr(e: str, n: int) -> str:
    """PolyExpr whose `evalPolyT k` is definitionally `powT k (evalPolyT k e) n` (for `k > 0`)."""
    acc = "PolyExpr.leaf [1]"
    for _ in range(n):
        acc = f"PolyExpr.mul ({acc}) ({e})"
    return acc


def _hecke_prod_pexpr(ell: int, K: int, D_src: str) -> str:
    """PolyExpr whose `evalPolyT K` is definitionally `heckeProd{ell}T K D_src`."""
    if ell == 2:
        a0 = f"PolyExpr.leaf (slicePartT 2 0 {K} {D_src})"
        a1 = f"PolyExpr.leaf (slicePartT 2 1 {K} {D_src})"
        ex = f"PolyExpr.leaf (expandT 2 {K} {D_src})"
        return f"PolyExpr.mul ({ex}) (PolyExpr.sub (PolyExpr.mul ({a0}) ({a0})) (PolyExpr.shift 1 (PolyExpr.mul ({a1}) ({a1}))))"
    if ell == 3:
        a0 = f"PolyExpr.leaf (slicePartT 3 0 {K} {D_src})"
        a1 = f"PolyExpr.leaf (slicePartT 3 1 {K} {D_src})"
        a2 = f"PolyExpr.leaf (slicePartT 3 2 {K} {D_src})"
        ex = f"PolyExpr.leaf (expandT 3 {K} {D_src})"
        p0 = _pow_pexpr(a0, 3)
        p1 = _pow_pexpr(a1, 3)
        p2 = _pow_pexpr(a2, 3)
        abc = f"PolyExpr.mul (PolyExpr.mul ({a0}) ({a1})) ({a2})"
        return (
            f"PolyExpr.mul ({ex}) (PolyExpr.add ({p0}) "
            f"(PolyExpr.shift 1 (PolyExpr.add (PolyExpr.sub ({p1}) (PolyExpr.scale 3 ({abc}))) "
            f"(PolyExpr.shift 1 ({p2})))))"
        )
    if ell == 5:
        a = f"PolyExpr.leaf (slicePartT 5 0 {K} {D_src})"
        b = f"PolyExpr.leaf (slicePartT 5 1 {K} {D_src})"
        c = f"PolyExpr.leaf (slicePartT 5 2 {K} {D_src})"
        d = f"PolyExpr.leaf (slicePartT 5 3 {K} {D_src})"
        e = f"PolyExpr.leaf (slicePartT 5 4 {K} {D_src})"
        ex = f"PolyExpr.leaf (expandT 5 {K} {D_src})"
        a2, b2, c2, d2, e2 = (_pow_pexpr(x, 2) for x in (a, b, c, d, e))
        b3, c3, d3 = (_pow_pexpr(x, 3) for x in (b, c, d))
        d0 = _pow_pexpr(a, 5)
        t1a = f"PolyExpr.neg (PolyExpr.mul ({a2}) (PolyExpr.add (PolyExpr.mul ({b}) ({e})) (PolyExpr.mul ({c}) ({d}))))"
        t1b = f"PolyExpr.mul (PolyExpr.mul ({a}) ({b})) (PolyExpr.add (PolyExpr.mul ({b}) ({d})) ({c2}))"
        t1c = f"PolyExpr.mul ({b3}) ({c})"
        d1 = f"PolyExpr.add ({_pow_pexpr(b, 5)}) (PolyExpr.mul (PolyExpr.scale 5 ({a})) (PolyExpr.sub (PolyExpr.add ({t1a}) ({t1b})) ({t1c})))"
        t2a = f"PolyExpr.mul (PolyExpr.mul ({a2}) ({e})) (PolyExpr.add (PolyExpr.mul ({c}) ({e})) ({d2}))"
        t2b = (
            f"PolyExpr.mul ({a}) (PolyExpr.add (PolyExpr.sub (PolyExpr.sub (PolyExpr.sub "
            f"(PolyExpr.mul ({b2}) ({e2})) (PolyExpr.mul (PolyExpr.mul (PolyExpr.mul ({b}) ({c})) ({d})) ({e}))) "
            f"(PolyExpr.mul ({b}) ({d3}))) (PolyExpr.mul ({c3}) ({e}))) (PolyExpr.mul ({c2}) ({d2})))"
        )
        t2c = (
            f"PolyExpr.mul ({b}) (PolyExpr.sub (PolyExpr.add (PolyExpr.add "
            f"(PolyExpr.neg (PolyExpr.mul (PolyExpr.mul ({b2}) ({d})) ({e}))) "
            f"(PolyExpr.mul (PolyExpr.mul ({b}) ({c2})) ({e}))) "
            f"(PolyExpr.mul (PolyExpr.mul ({b}) ({c})) ({d2}))) (PolyExpr.mul ({c3}) ({d})))"
        )
        d2p = f"PolyExpr.add ({_pow_pexpr(c, 5)}) (PolyExpr.scale 5 (PolyExpr.add (PolyExpr.add ({t2a}) ({t2b})) ({t2c})))"
        t3a = f"PolyExpr.neg (PolyExpr.mul ({e2}) (PolyExpr.add (PolyExpr.mul ({a}) ({d})) (PolyExpr.mul ({b}) ({c}))))"
        t3b = f"PolyExpr.mul (PolyExpr.mul ({d}) ({e})) (PolyExpr.add (PolyExpr.mul ({b}) ({d})) ({c2}))"
        t3c = f"PolyExpr.mul ({c}) ({d3})"
        d3p = f"PolyExpr.add ({_pow_pexpr(d, 5)}) (PolyExpr.mul (PolyExpr.scale 5 ({e})) (PolyExpr.sub (PolyExpr.add ({t3a}) ({t3b})) ({t3c})))"
        d4 = _pow_pexpr(e, 5)
        return (
            f"PolyExpr.mul ({ex}) (PolyExpr.add ({d0}) (PolyExpr.shift 1 (PolyExpr.add ({d1}) "
            f"(PolyExpr.shift 1 (PolyExpr.add ({d2p}) (PolyExpr.shift 1 (PolyExpr.add ({d3p}) "
            f"(PolyExpr.shift 1 ({d4})))))))))"
        )
    raise ValueError(f"Unsupported ell={ell} for _hecke_prod_pexpr")


def _emit_pow_kron_lines(
    pfx: str,
    K: int,
    base_expr: str,
    base_ser: Sequence[int],
    exp: int,
) -> Tuple[List[str], str, str, List[int]]:
    """Emit step-chained Kronecker check `pfx_p{exp}_ok : eqTruncT K (powT K base_expr exp) pfx_p{exp} = true`."""
    assert exp >= 1 and K >= 1
    out: List[str] = []
    cur_ser = [1] + [0] * (K - 1)
    prev_thm = None
    for j in range(1, exp + 1):
        nxt_ser = common.mul_ser(cur_ser, base_ser[:K], K - 1)
        def_j = f"{pfx}_p{j}"
        thm_j = f"{pfx}_p{j}_ok"
        out.append(f"private def {def_j} : List Int := {common.fmt_list_int(nxt_ser)}")
        out.append("set_option maxRecDepth 200000 in")
        if j == 1:
            out.append(f"private theorem {thm_j} : eqTruncT {K} (powT {K} ({base_expr}) 1) {def_j} = true := by decide +kernel")
        else:
            prf = kron_mul_proof(K, cur_ser, base_ser[:K])
            out.append(f"private theorem {thm_j} : eqTruncT {K} (powT {K} ({base_expr}) {j}) {def_j} = true :=")
            out.append(f"  eqTruncT_mulT_left {prev_thm} ({prf})")
        cur_ser = nxt_ser
        prev_thm = thm_j
    return out, f"{pfx}_p{exp}", f"{pfx}_p{exp}_ok", cur_ser


def _fmt_rat_bare(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def _fmt_K(val: Tuple[Fraction, Fraction], K: str) -> str:
    return f"(⟨{_fmt_rat_bare(val[0])}, {_fmt_rat_bare(val[1])}⟩ : {K})"


def _tag_weight(tg: Tuple) -> int:
    return sum(2 if g[0] == "th" else (4 if g[0] in ("e4", "e4N") else 6) for g in _norm_tag(tg))


def _emit_coeffs_raw(
    out_dir: Path,
    N: int,
    file_prefix: str,
    scalars: Sequence[Tuple[str, int]],
    nonzero_names: Sequence[str] = (),
    max_bytes: int = 900_000,
) -> Tuple[List[Path], List[str]]:
    """Emit zero-import `*_Coeffs{c}_Raw.lean` files defining each named integer scalar ONCE."""
    nz_set = set(nonzero_names)
    chunks: List[List[Tuple[str, int]]] = []
    cur: List[Tuple[str, int]] = []
    cur_sz = 0
    for nm, val in scalars:
        s_len = len(str(val)) + len(nm) + 40
        if cur and cur_sz + s_len > max_bytes:
            chunks.append(cur)
            cur = [(nm, val)]
            cur_sz = s_len
        else:
            cur.append((nm, val))
            cur_sz += s_len
    if cur:
        chunks.append(cur)

    written: List[Path] = []
    imports: List[str] = []
    for ci, ch in enumerate(chunks):
        lines = [HEADER, f"namespace TauTrack.Level{N}", ""]
        for nm, val in ch:
            lines.append(f"def {nm} : Int := {val}")
            if nm in nz_set:
                lines.append(f"theorem {nm}_ne_zero : {nm} ≠ 0 := by decide")
        lines.extend(["", f"end TauTrack.Level{N}", ""])
        p = out_dir / f"{file_prefix}_Coeffs{ci}_Raw.lean"
        _write(p, "\n".join(lines))
        written.append(p)
        imports.append(f"TauTrack.Level{N}.{file_prefix}_Coeffs{ci}_Raw")
    return written, imports


def _build_gen_ser_py(
    level_data: Dict,
    used_th: Set[int],
    uses_e4: bool,
    uses_e6: bool,
    M: int,
) -> Dict[Tuple, List[int]]:
    N = level_data["N"]
    out: Dict[Tuple, List[int]] = {}
    for k in used_th:
        out[("th", k)] = [1] + [2 * int(x) for x in common.pari.qfrep(common.pari_mat(level_data["grams"][k]), M, 1)]
    if uses_e4:
        e4_s = common.e4_series(M)
        out[("e4",)] = e4_s
        out[("e4N",)] = common.expand_ser(e4_s, N, M)
    if uses_e6:
        e6_s = common.e6_series(M)
        out[("e6",)] = e6_s
        out[("e6N",)] = common.expand_ser(e6_s, N, M)
    return out


def _eval_mon_py(tg: Tuple, gen_ser: Dict[Tuple, List[int]], M: int) -> List[int]:
    K = M + 1
    tup = _norm_tag(tg)
    acc = gen_ser[tup[0]][:K]
    for g in tup[1:]:
        acc = common.mul_ser(acc, gen_ser[g][:K], M)
    return acc


def _dual_gen_z(g: Tuple, N: int, full_dual_idx: Sequence[int]) -> str:
    if g[0] == "th":
        return f"(C (-({N} : ℤ)) * thetaZ g{N}_{full_dual_idx[g[1]]})"
    if g[0] == "e4":
        return f"(C ({N ** 4} : ℤ) * e4NZ {N})"
    if g[0] == "e4N":
        return "e4Z"
    if g[0] == "e6":
        return f"(C ({N ** 6} : ℤ) * e6NZ {N})"
    if g[0] == "e6N":
        return "e6Z"
    raise ValueError(g)


def _dual_gen_tab(g: Tuple, N: int, K: int, full_dual_idx: Sequence[int]) -> str:
    if g[0] == "th":
        return f"(scaleT (-{N}) {K} (ofNatList sh{N}_{full_dual_idx[g[1]]}))"
    if g[0] == "e4":
        return f"(scaleT ({N ** 4}) {K} e4NTab{N})"
    if g[0] == "e4N":
        return f"e4Tab{N}"
    if g[0] == "e6":
        return f"(scaleT ({N ** 6}) {K} e6NTab{N})"
    if g[0] == "e6N":
        return f"e6Tab{N}"
    raise ValueError(g)


def _dual_gen_tcert(g: Tuple, N: int, full_dual_idx: Sequence[int]) -> str:
    if g[0] == "th":
        return f"((tcert_mono tcert_th{N}_{full_dual_idx[g[1]]} (by omega)).C_mul (-({N} : ℤ)))"
    if g[0] == "e4":
        return f"((tcert_mono tcert_e4N_{N} (by omega)).C_mul ({N ** 4} : ℤ))"
    if g[0] == "e4N":
        return f"(tcert_mono tcert_e4_{N} (by omega))"
    if g[0] == "e6":
        return f"((tcert_mono tcert_e6N_{N} (by omega)).C_mul ({N ** 6} : ℤ))"
    if g[0] == "e6N":
        return f"(tcert_mono tcert_e6_{N} (by omega))"
    raise ValueError(g)


def _dual_mon_tab(tg: Tuple, N: int, K: int, full_dual_idx: Sequence[int]) -> str:
    tup = _norm_tag(tg)
    acc = _dual_gen_tab(tup[0], N, K, full_dual_idx)
    for g in tup[1:]:
        acc = f"mulT {K} ({acc}) {_dual_gen_tab(g, N, K, full_dual_idx)}"
    return acc


def _dual_mon_tcert(tg: Tuple, N: int, full_dual_idx: Sequence[int]) -> str:
    tup = _norm_tag(tg)
    acc = _dual_gen_tcert(tup[0], N, full_dual_idx)
    for g in tup[1:]:
        acc = f"({acc}).mul {_dual_gen_tcert(g, N, full_dual_idx)}"
    return acc


# ---------------------------------------------------------------------------
# 1. Bezout{tag} (scalar-once, zero-big-list-literal!)
# ---------------------------------------------------------------------------

def emit_bezout(
    out_dir: Path,
    level_data: Dict,
    spec: reg.T018Spec,
    mod_data: Dict,
) -> List[Path]:
    N = spec.N
    tag = spec.tag
    kD = spec.kD
    w0 = spec.w0
    m_bez = spec.m_bez
    k_tot = mod_data["k_tot"]
    M_bez = mod_data["M_bez"]
    K = M_bez + 1
    M_x0_use = max(mod_data["M_x0"], mod_data["M_cm14"], mod_data.get("M_cm20", 0))
    bez = mod_data["bezout"]
    D_bez = bez["D_bez"]
    U_tags = bez["U_tags"]
    cU = bez["cU"]
    V_tags_list = bez["V_tags_list"]
    cV_list = bez["cV_list"]
    DT_sers = bez["DT_sers"]
    is_fricke = spec.chart_kind == "wt4_fricke"
    full_dual_idx = level_data["full_dual_idx"]

    assert spec.chart_kind in ("wt4_fricke", "wt2_hecke", "sqrt_hecke", "sqrt_hecke_two", "sqrt_hecke_4prim")

    u_nz = [(c, i) for i, c in enumerate(cU) if c != 0]
    v_nz_list = [[(c, i) for i, c in enumerate(cV) if c != 0] for cV in cV_list]

    # Collect unique monomials used across U and all V_j
    uniq_mons: List[Tuple] = []
    mon_idx: Dict[Tuple, int] = {}
    for _, i in u_nz:
        tg = _norm_tag(U_tags[i])
        if tg not in mon_idx:
            mon_idx[tg] = len(uniq_mons)
            uniq_mons.append(tg)
    for v_nz, vtags in zip(v_nz_list, V_tags_list):
        for _, i in v_nz:
            tg = _norm_tag(vtags[i])
            if tg not in mon_idx:
                mon_idx[tg] = len(uniq_mons)
                uniq_mons.append(tg)

    used_th: Set[int] = set()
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
    gen_ser = _build_gen_ser_py(level_data, used_th, uses_e4, uses_e6, M_bez)
    mon_sers = [_eval_mon_py(tg, gen_ser, M_bez) for tg in uniq_mons]

    written: List[Path] = []
    mon_imports: List[str] = []

    # 1a. Bezout{tag}_Mon{c}_Raw.lean (chunks of 35 small-integer monomials)
    MON_CHUNK = 35
    mon_chunks = [list(range(i, min(len(uniq_mons), i + MON_CHUNK))) for i in range(0, len(uniq_mons), MON_CHUNK)]
    for ci, idxs in enumerate(mon_chunks):
        mlines = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        ]
        ch_th: Set[int] = set()
        ch_eta = False
        for mi in idxs:
            for g in uniq_mons[mi]:
                if g[0] == "th":
                    ch_th.add(g[1])
                else:
                    ch_eta = True
        for k in sorted(ch_th):
            mlines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
        if ch_eta:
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
                mlines.append(f"def bezMon{tag}_{mi} : List Int := {_gen_tab_expr(tg[0], N)}")
            else:
                mlines.extend(
                    emit_mon_kron_lines(
                        f"bezMon{tag}_{mi}",
                        f"bezMon{tag}_{mi}_ok",
                        K,
                        [_gen_tab_expr(g, N) for g in tg],
                        [gen_ser[g][:K] for g in tg],
                        mon_sers[mi],
                        _mon_tab(tg, N, K),
                    )
                )
            mlines.append("")
        mlines.extend([f"end TauTrack.Level{N}", ""])
        pm = out_dir / f"Bezout{tag}_Mon{ci}_Raw.lean"
        _write(pm, "\n".join(mlines))
        written.append(pm)
        mon_imports.append(f"TauTrack.Level{N}.Bezout{tag}_Mon{ci}_Raw")

    # 1b. Bezout{tag}_D_Raw.lean: D_long (if needed), D_dual or DT_ell checkpoints, and etaRhs checkpoint!
    D_tags = mod_data["D_tags"]
    cD = mod_data["cD"]
    d_nz = [(c, i) for i, c in enumerate(cD) if c != 0]
    ell_max = max(spec.ells) if spec.ells else 1
    M_D_need = M_bez if is_fricke else (ell_max * M_bez + ell_max - 1 if ell_max != 4 else 4 * M_bez + 3)
    needs_D_long = (not is_fricke) and (M_D_need > M_x0_use)

    dlines = [
        HEADER,
        "import TauTrack.HeegnerDenom.PolyTruncPure",
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        f"import TauTrack.Level{N}.X0{tag}_Raw",
    ]
    d_extra_th: Set[int] = set()
    if is_fricke:
        for _, bi in d_nz:
            for g in _norm_tag(D_tags[bi]):
                if g[0] == "th":
                    d_extra_th.add(full_dual_idx[g[1]])
    if needs_D_long:
        for _, bi in d_nz:
            for g in _norm_tag(D_tags[bi]):
                if g[0] == "th":
                    d_extra_th.add(g[1])
    for k in sorted(d_extra_th):
        dlines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
    dlines.extend([
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
    ])

    d_long_chunks: List[Tuple[str, List[Tuple[int, int]]]] = []
    if needs_D_long:
        K_long = M_D_need + 1
        D_ser_long = mod_data["D_ser"][:K_long]
        d_gen = _build_gen_ser_py(level_data, d_extra_th, True, True, M_D_need)
        d_mon_sers = {}
        for _, bi in d_nz:
            tg = _norm_tag(D_tags[bi])
            if tg not in d_mon_sers:
                d_mon_sers[tg] = _eval_mon_py(tg, d_gen, M_D_need)
        # Emit D_long chunks (25 terms each)
        CHUNK_D = 25
        for ci in range(0, len(d_nz), CHUNK_D):
            sub = d_nz[ci : ci + CHUNK_D]
            cser = [0] * K_long
            for c, bi in sub:
                ms = d_mon_sers[_norm_tag(D_tags[bi])]
                for m in range(K_long):
                    cser[m] += c * ms[m]
            cname = f"D{tag}_long_ch{ci // CHUNK_D}"
            d_long_chunks.append((cname, sub))
            expr = "[]"
            pexpr = "PolyExpr.leaf []"
            for c, bi in reversed(sub):
                expr = f"addScaleT {_fmt_int_paren(c)} {K_long} ({_mon_tab(D_tags[bi], N, K_long)}) ({expr})"
                pexpr = f"PolyExpr.addScale {_fmt_int_paren(c)} ({_mon_pexpr(D_tags[bi], N)}) ({pexpr})"
            dlines.append(f"def {cname} : List Int := {common.fmt_list_int(cser)}")
            dlines.append("set_option maxRecDepth 200000 in")
            dlines.append(f"theorem {cname}_ok : eqTruncT {K_long} ({expr}) {cname} = true :=")
            dlines.append(f"  checkPolyEqKron_sound ({pexpr}) {cname} (by decide +kernel)")
            dlines.append("")
        dlines.append(f"def D{tag}_long_tab : List Int := {common.fmt_list_int(D_ser_long)}")
        if len(d_long_chunks) == 1:
            dlines.append(f"theorem D{tag}_long_tab_ok : eqTruncT {K_long} {d_long_chunks[0][0]} D{tag}_long_tab = true := by decide +kernel")
        else:
            se = _fold_tree([x[0] for x in d_long_chunks], lambda a, b: f"addT {K_long} ({a}) ({b})")
            dlines.append("set_option maxRecDepth 200000 in")
            dlines.append(f"theorem D{tag}_long_tab_ok : eqTruncT {K_long} ({se}) D{tag}_long_tab = true := by decide +kernel")
        dlines.append("")

    d_dual_chunks: List[Tuple[str, List[Tuple[int, int]]]] = []
    if is_fricke:
        # Compute D{tag}_dual_tab in chunks of 25
        CHUNK_D = 25
        for ci in range(0, len(d_nz), CHUNK_D):
            sub = d_nz[ci : ci + CHUNK_D]
            cname = f"D{tag}_dual_ch{ci // CHUNK_D}"
            d_dual_chunks.append((cname, sub))
            expr = "[]"
            pexpr = "PolyExpr.leaf []"
            for c, bi in reversed(sub):
                expr = f"addScaleT {_fmt_int_paren(c)} {K} ({_dual_mon_tab(D_tags[bi], N, K, full_dual_idx)}) ({expr})"
                pexpr = f"PolyExpr.addScale {_fmt_int_paren(c)} ({_dual_mon_pexpr(D_tags[bi], N, full_dual_idx)}) ({pexpr})"
            # Evaluate chunk exact in Python
            d_gen_f = _build_gen_ser_py(level_data, d_extra_th, True, True, M_bez)
            cser = [0] * K
            for c, bi in sub:
                acc = None
                sc_d = 1
                for g in _norm_tag(D_tags[bi]):
                    if g[0] == "th":
                        sc_d *= -N
                        sg = d_gen_f[("th", full_dual_idx[g[1]])]
                    elif g[0] == "e4":
                        sc_d *= N ** 4
                        sg = d_gen_f[("e4N",)]
                    elif g[0] == "e4N":
                        sg = d_gen_f[("e4",)]
                    elif g[0] == "e6":
                        sc_d *= N ** 6
                        sg = d_gen_f[("e6N",)]
                    elif g[0] == "e6N":
                        sg = d_gen_f[("e6",)]
                    else:
                        raise ValueError(g)
                    acc = sg[:K] if acc is None else common.mul_ser(acc, sg[:K], M_bez)
                assert acc is not None
                for m in range(K):
                    cser[m] += c * sc_d * acc[m]
            dlines.append(f"def {cname} : List Int := {common.fmt_list_int(cser)}")
            dlines.append("set_option maxRecDepth 200000 in")
            dlines.append(f"theorem {cname}_ok : eqTruncT {K} ({expr}) {cname} = true :=")
            dlines.append(f"  checkPolyEqKron_sound ({pexpr}) {cname} (by decide +kernel)")
            dlines.append("")
        dlines.append(f"def DT{tag}_0_tab : List Int := {common.fmt_list_int(DT_sers[0][:K])}")
        if len(d_dual_chunks) == 1:
            dlines.append(f"theorem DT{tag}_0_ok : eqTruncT {K} {d_dual_chunks[0][0]} DT{tag}_0_tab = true := by decide +kernel")
        else:
            se = _fold_tree([x[0] for x in d_dual_chunks], lambda a, b: f"addT {K} ({a}) ({b})")
            dlines.append("set_option maxRecDepth 200000 in")
            dlines.append(f"theorem DT{tag}_0_ok : eqTruncT {K} ({se}) DT{tag}_0_tab = true := by decide +kernel")
        dlines.append("")
        # etaSym RHS
        pent = common.pent_series(M_bez)
        pentN = common.expand_ser(pent, N, M_bez)
        p12_lines, p12_def, p12_thm, p12 = _emit_pow_kron_lines(f"etaP{tag}", K, f"pentTab{N}", pent, 12)
        dlines.extend(p12_lines)
        pN12 = [1] + [0] * M_bez
        for _ in range(12):
            pN12 = common.mul_ser(pN12, pentN, M_bez)
        dlines.append(f"private def etaPN{tag}_p12 : List Int := {common.fmt_list_int(pN12)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(f"private theorem etaPN{tag}_p12_ok : eqTruncT {K} (powT {K} pentNTab{N} 12) etaPN{tag}_p12 = true := by decide +kernel")
        prod_p = common.mul_ser(p12, pN12, M_bez)
        dlines.append(f"private def etaProd{tag} : List Int := {common.fmt_list_int(prod_p)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(f"private theorem etaProd{tag}_ok : eqTruncT {K} (mulT {K} (powT {K} pentTab{N} 12) (powT {K} pentNTab{N} 12)) etaProd{tag} = true :=")
        dlines.append(f"  eqTruncT_mulT_congr {p12_thm} etaPN{tag}_p12_ok ({kron_mul_proof(K, p12, pN12)})")
        sh_amt = (N + 1) // 2
        eta_rhs = ([0] * sh_amt + prod_p)[:K]
        dlines.append(f"def etaRhs{tag}_tab : List Int := {common.fmt_list_int(eta_rhs)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(
            f"theorem etaRhs{tag}_ok : eqTruncT {K} (shiftT {K} {sh_amt} (mulT {K} (powT {K} pentTab{N} 12) (powT {K} pentNTab{N} 12))) etaRhs{tag}_tab = true :="
        )
        dlines.append(f"  eqTruncT_shiftT_congr etaProd{tag}_ok (by decide +kernel)")
        dlines.append("")
    else:
        D_src = f"D{tag}_long_tab" if needs_D_long else f"D{tag}_tab"
        for vi, (ell, dt_s) in enumerate(zip(spec.ells, DT_sers)):
            hp_fn = {2: "heckeProd2T", 3: "heckeProd3T", 5: "heckeProd5T", 4: "heckeProd4PrimT"}[ell]
            dlines.append(f"def DT{tag}_{vi}_tab : List Int := {common.fmt_list_int(dt_s[:K])}")
            dlines.append("set_option maxRecDepth 200000 in")
            if ell in (2, 3, 5):
                dlines.append(f"theorem DT{tag}_{vi}_ok : eqTruncT {K} ({hp_fn} {K} {D_src}) DT{tag}_{vi}_tab = true :=")
                dlines.append(f"  checkPolyEqKron_sound ({_hecke_prod_pexpr(ell, K, D_src)}) DT{tag}_{vi}_tab (by decide +kernel)")
            else:
                dlines.append(
                    f"theorem DT{tag}_{vi}_ok : eqTruncT {K} ({hp_fn} {K} {D_src}) DT{tag}_{vi}_tab = true := by decide +kernel"
                )
            dlines.append("")
        # etaMin^m_bez RHS
        pent = common.pent_series(M_bez)
        pentN = common.expand_ser(pent, N, M_bez)
        pw0_lines, pw0_def, pw0_thm, pw0 = _emit_pow_kron_lines(f"etaP{tag}", K, f"pentTab{N}", pent, w0)
        dlines.extend(pw0_lines)
        pNw0 = [1] + [0] * M_bez
        for _ in range(w0):
            pNw0 = common.mul_ser(pNw0, pentN, M_bez)
        dlines.append(f"private def etaPN{tag}_pw0 : List Int := {common.fmt_list_int(pNw0)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(f"private theorem etaPN{tag}_pw0_ok : eqTruncT {K} (powT {K} pentNTab{N} {w0}) etaPN{tag}_pw0 = true := by decide +kernel")
        prod_w0 = common.mul_ser(pw0, pNw0, M_bez)
        dlines.append(f"private def etaProd{tag} : List Int := {common.fmt_list_int(prod_w0)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(f"private theorem etaProd{tag}_ok : eqTruncT {K} (mulT {K} (powT {K} pentTab{N} {w0}) (powT {K} pentNTab{N} {w0})) etaProd{tag} = true :=")
        dlines.append(f"  eqTruncT_mulT_congr {pw0_thm} etaPN{tag}_pw0_ok ({kron_mul_proof(K, pw0, pNw0)})")
        sh_w0 = (w0 + N * w0) // 24
        emin_s = ([0] * sh_w0 + prod_w0)[:K]
        dlines.append(f"private def etaMin{tag}_tab : List Int := {common.fmt_list_int(emin_s)}")
        dlines.append("set_option maxRecDepth 200000 in")
        dlines.append(f"private theorem etaMin{tag}_ok : eqTruncT {K} (shiftT {K} {sh_w0} (mulT {K} (powT {K} pentTab{N} {w0}) (powT {K} pentNTab{N} {w0}))) etaMin{tag}_tab = true :=")
        dlines.append(f"  eqTruncT_shiftT_congr etaProd{tag}_ok (by decide +kernel)")
        # Step-chain powT K (...) m_bez using etaMin_ok!
        cur_s = [1] + [0] * M_bez
        prev_t = None
        for mj in range(1, m_bez + 1):
            nxt_s = common.mul_ser(cur_s, emin_s, M_bez)
            is_last = mj == m_bez
            def_m = f"etaRhs{tag}_tab" if is_last else f"etaRhs{tag}_m{mj}"
            thm_m = f"etaRhs{tag}_ok" if is_last else f"etaRhs{tag}_m{mj}_ok"
            vis = "" if is_last else "private "
            dlines.append(f"{vis}def {def_m} : List Int := {common.fmt_list_int(nxt_s)}")
            dlines.append("set_option maxRecDepth 200000 in")
            dlines.append(f"{vis}theorem {thm_m} : eqTruncT {K} (powT {K} (shiftT {K} {sh_w0} (mulT {K} (powT {K} pentTab{N} {w0}) (powT {K} pentNTab{N} {w0}))) {mj}) {def_m} = true :=")
            if mj == 1:
                dlines.append(f"  eqTruncT_mulT_right etaMin{tag}_ok (by decide +kernel)")
            else:
                dlines.append(f"  eqTruncT_mulT_congr {prev_t} etaMin{tag}_ok ({kron_mul_proof(K, cur_s, emin_s)})")
            cur_s = nxt_s
            prev_t = thm_m
        dlines.append("")

    dlines.extend([f"end TauTrack.Level{N}", ""])
    p_d = out_dir / f"Bezout{tag}_D_Raw.lean"
    _write(p_d, "\n".join(dlines))
    written.append(p_d)

    # 1c. Bezout{tag}_Coeffs{c}_Raw.lean (scalar-once, zero imports!)
    scalars: List[Tuple[str, int]] = [(f"Dbez{tag}", D_bez)]
    for idx_u, (c, _) in enumerate(u_nz):
        scalars.append((f"cU{tag}_{idx_u}", c))
    for vi, v_nz in enumerate(v_nz_list):
        for idx_v, (c, _) in enumerate(v_nz):
            scalars.append((f"cV{tag}_{vi}_{idx_v}", c))
    c_paths, c_imps = _emit_coeffs_raw(out_dir, N, f"Bezout{tag}", scalars, nonzero_names=[f"Dbez{tag}"])
    written.extend(c_paths)

    # 1d. Bezout{tag}_Raw.lean (ZERO big list literals! Pure addScaleT/addT expressions + Kronecker allZeroT!)
    rlines = [
        HEADER,
        "import TauTrack.HeegnerDenom.PolyTruncPure",
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        f"import TauTrack.Level{N}.Bezout{tag}_D_Raw",
    ]
    for imp in mon_imports + c_imps:
        rlines.append(f"import {imp}")
    rlines.extend([
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure",
        "open TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
    ])

    def _emit_comb_expr(prefix: str, nz_list: List[Tuple[int, int]], scalar_pfx: str, tags_ref: Sequence[Tuple]) -> List[Tuple[str, List[Tuple[int, int, int]]]]:
        CHUNK = 25
        ch_info: List[Tuple[str, List[Tuple[int, int, int]]]] = []
        for ci in range(0, len(nz_list), CHUNK):
            sub = [(idx_s, c, bi) for idx_s, (c, bi) in enumerate(nz_list[ci : ci + CHUNK], start=ci)]
            cname = f"{prefix}_ch{ci // CHUNK}"
            ch_info.append((cname, sub))
            expr = "[]"
            for idx_s, _, bi in reversed(sub):
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                expr = f"addScaleT {scalar_pfx}_{idx_s} {K} bezMon{tag}_{mi} ({expr})"
            rlines.append(f"def {cname}_tab : List Int := {expr}")
        rlines.append(f"def {prefix}_tab : List Int := {_fold_tree([f'{c[0]}_tab' for c in ch_info], lambda a, b: f'addT {K} ({a}) ({b})')}")
        rlines.append("")
        return ch_info

    u_chunks = _emit_comb_expr(f"U{tag}", u_nz, f"cU{tag}", U_tags)
    v_chunks_list = [
        _emit_comb_expr(f"V{tag}_{vi}", v_nz, f"cV{tag}_{vi}", vtags)
        for vi, (v_nz, vtags) in enumerate(zip(v_nz_list, V_tags_list))
    ]
    lhs_terms = [f"mulT {K} U{tag}_tab D{tag}_tab"] + [
        f"mulT {K} V{tag}_{vi}_tab DT{tag}_{vi}_tab" for vi in range(len(v_nz_list))
    ]
    lhs_expr = _fold_tree(lhs_terms, lambda a, b: f"addT {K} ({a}) ({b})")
    lhs_pterms = [f"PolyExpr.mul (PolyExpr.leaf U{tag}_tab) (PolyExpr.leaf D{tag}_tab)"] + [
        f"PolyExpr.mul (PolyExpr.leaf V{tag}_{vi}_tab) (PolyExpr.leaf DT{tag}_{vi}_tab)" for vi in range(len(v_nz_list))
    ]
    lhs_pexpr = _fold_tree(lhs_pterms, lambda a, b: f"PolyExpr.add ({a}) ({b})")
    rlines.extend([
        "set_option maxRecDepth 200000 in",
        f"theorem bezout_zero_{tag} : allZeroT {K} (subT {K} ({lhs_expr}) (scaleT Dbez{tag} {K} etaRhs{tag}_tab)) = true :=",
        f"  checkPolyZeroKron_sound (PolyExpr.sub ({lhs_pexpr}) (PolyExpr.scale Dbez{tag} (PolyExpr.leaf etaRhs{tag}_tab))) (by decide +kernel)",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    p_raw = out_dir / f"Bezout{tag}_Raw.lean"
    _write(p_raw, "\n".join(rlines))
    written.append(p_raw)

    # 1e. Bezout{tag}.lean (PowerSeries + FrickeDualMF + Sturm proof -> bezout_{tag}_eq!)
    blines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{tag}",
        f"import TauTrack.Level{N}.Bezout{tag}_Raw",
        "import TauTrack.PrimeLevel.GeneralWeightChart",
        "",
        "/-!",
        f"# Weight-{k_tot} Bézout identity (`M = {M_bez}`) for `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm PowerSeries TauCeti TauCeti.ModularForm",
        "open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
        "open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraPure TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "open scoped MatrixGroups ModularForm",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"private theorem fact_prime_bez_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_bez_{tag}",
        "",
    ]

    def _bez_mon_simp_args(tg: Tuple) -> str:
        args = []
        if len(tg) > 1:
            args.extend(["FrickeDualMF.mul", "FrickeDualMF.mcast", "ModularForm.qExpansion_mcast", "qExpansion_mul'", "map_mul"])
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

    # Basis monomials (Z + FD + map + TCert)
    for mi, tg in enumerate(uniq_mons):
        wt_m = _tag_weight(tg)
        blines.append(f"private def bezMonZ{tag}_{mi} : ℤ⟦X⟧ := {_mon_z(tg, N)}")
        blines.append(f"private def bezMonFD{tag}_{mi} : FrickeDualMF {N} {wt_m} := {_mon_fd(tg, N)}")
        blines.append(f"private theorem map_bezMonZ{tag}_{mi} : PowerSeries.map (Int.castRingHom ℂ) bezMonZ{tag}_{mi} = qExpansion 1 bezMonFD{tag}_{mi}.form := by")
        blines.append(f"  simp only [bezMonZ{tag}_{mi}, bezMonFD{tag}_{mi}, {_bez_mon_simp_args(tg)}]")
        blines.append("  rfl")
        blines.append(f"private theorem tcert_bezMon{tag}_{mi} : TCert {M_bez} bezMonZ{tag}_{mi} bezMon{tag}_{mi} :=")
        if len(tg) == 1:
            blines.append(f"  {_gen_tcert_ref(tg[0], N, M_bez)}")
        else:
            blines.append(f"  ({_mon_tcert(tg, N, M_bez)}).congr bezMon{tag}_{mi}_ok")
        blines.append("")

    blines.extend([
        "private lemma map_C_rat (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C ((n : ℚ) : ℂ) := by",
        "  rw [PowerSeries.map_C]; simp",
        "",
    ])

    # Build U_raw and V_j_raw (scalar-once: NEVER unfold cU_i / cV_i in simp!)
    def _emit_comb_lean(prefix: str, wt_f: int, ch_info: List[Tuple[str, List[Tuple[int, int, int]]]], scalar_pfx: str, tags_ref: Sequence[Tuple]):
        ch_z = []
        ch_fd = []
        for idx_ch, (cname, sub) in enumerate(ch_info):
            zn = f"{prefix}_rawZ_ch{idx_ch}"
            fn = f"{prefix}_rawFD_ch{idx_ch}"
            ch_z.append(zn)
            ch_fd.append(fn)
            z_expr = "0"
            tc_expr = f"TCert.zero {M_bez}"
            fd_parts = []
            used_mis = []
            for idx_s, _, bi in reversed(sub):
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                used_mis.append(mi)
                z_expr = f"C {scalar_pfx}_{idx_s} * bezMonZ{tag}_{mi} + ({z_expr})"
                tc_expr = f"TCert.addScale {scalar_pfx}_{idx_s} tcert_bezMon{tag}_{mi} ({tc_expr})"
            for idx_s, _, bi in sub:
                mi = mon_idx[_norm_tag(tags_ref[bi])]
                fd_parts.append(f"FrickeDualMF.smul ({scalar_pfx}_{idx_s} : ℚ) bezMonFD{tag}_{mi}")
            fd_expr = _fold_tree(fd_parts, lambda a, b: f"({a}).add ({b})")
            blines.append(f"private def {zn} : ℤ⟦X⟧ := {z_expr}")
            blines.append(f"private def {fn} : FrickeDualMF {N} {wt_f} := {fd_expr}")
            blines.append(f"private theorem map_{zn} : PowerSeries.map (Int.castRingHom ℂ) {zn} = qExpansion 1 {fn}.form := by")
            sargs = [zn, fn, "FrickeDualMF.smul", "map_mul", "map_C_rat", "qExpansion_smulN", "add_zero"]
            if len(sub) > 1:
                sargs = [zn, fn, "FrickeDualMF.add", "FrickeDualMF.smul", "map_add", "map_mul", "map_C_rat", "qExpansion_addN", "qExpansion_smulN", "add_zero"]
            sargs.extend(f"map_bezMonZ{tag}_{mi}" for mi in sorted(set(used_mis)))
            blines.append("  simp only [" + ", ".join(sargs) + "]")
            if len(sub) > 1:
                blines.append("  abel")
            # ZERO congr! `tc_expr` matches `{cname}_tab` BY DEFINITION (`rfl`)!
            blines.append(f"private theorem tcert_{zn} : TCert {M_bez} {zn} {cname}_tab := {tc_expr}")
            blines.append("")

        full_z = _fold_tree(ch_z, lambda a, b: f"({a}) + ({b})")
        full_fd = _fold_tree(ch_fd, lambda a, b: f"({a}).add ({b})")
        full_tc = _fold_tree([f"tcert_{zn}" for zn in ch_z], lambda a, b: f"({a}).add ({b})")
        blines.append(f"private def {prefix}_rawZ : ℤ⟦X⟧ := {full_z}")
        blines.append(f"private def {prefix}_raw_fd : FrickeDualMF {N} {wt_f} := {full_fd}")
        blines.append(f"def {prefix}_fd : FrickeDualMF {N} {wt_f} := FrickeDualMF.smul ((Dbez{tag} : ℚ)⁻¹) {prefix}_raw_fd")
        blines.append(f"private theorem map_{prefix}_rawZ : PowerSeries.map (Int.castRingHom ℂ) {prefix}_rawZ = qExpansion 1 {prefix}_raw_fd.form := by")
        blines.append(f"  simp only [{prefix}_rawZ, {prefix}_raw_fd, FrickeDualMF.add, map_add, qExpansion_addN, " + ", ".join(f"map_{zn}" for zn in ch_z) + "]")
        blines.append(f"private theorem tcert_{prefix}_rawZ : TCert {M_bez} {prefix}_rawZ {prefix}_tab := {full_tc}")
        blines.append("")

    kU = k_tot - kD
    _emit_comb_lean(f"U{tag}", kU, u_chunks, f"cU{tag}", U_tags)
    kV_list = [12 - kD] if is_fricke else [k_tot - (6 if ell == 4 else (ell + 1)) * kD for ell in spec.ells]
    for vi, (kV, v_ch, vtags) in enumerate(zip(kV_list, v_chunks_list, V_tags_list)):
        _emit_comb_lean(f"V{tag}_{vi}", kV, v_ch, f"cV{tag}_{vi}", vtags)

    # TCert for D_long (if needed), DT_i, and etaRhs
    if needs_D_long:
        ch_d_tc = []
        for idx_ch, (cname, sub) in enumerate(d_long_chunks):
            tc_e = f"TCert.zero {M_D_need}"
            for c, bi in reversed(sub):
                tc_e = f"TCert.addScale {_fmt_int_paren(c)} ({_mon_tcert(D_tags[bi], N, M_D_need)}) ({tc_e})"
            blines.append(f"private theorem tcert_D{tag}_long_ch{idx_ch} : TCert {M_D_need} D{tag}Z_ch{idx_ch} {cname} := by")
            blines.append(f"  have h := ({tc_e}).congr {cname}_ok")
            blines.append(f"  simpa only [D{tag}Z_ch{idx_ch}, x0MonZ{tag}_" +
                          f", x0MonZ{tag}_".join(str(i) for i in range(len(mod_data["D_tags"]))) if False else "")
            # Actually `D{tag}Z_ch{idx_ch}` is private in X0{tag}! Wait: `tcert_D{tag}Z_long` needs a PUBLIC Z expression equal to `D{tag}Z`!
            # Cleanest: prove `D{tag}_long_eq_D{tag}Z` by rebuilding `D{tag}_longZ` in Bezout{tag} OR making `D{tag}Z_ch` non-private in X0{tag}!
            # Even better: check! `D{tag}Z` IS public, and we can simply re-express `D{tag}Z` in `Bezout{tag}.lean`? NO, `D{tag}Z_ch{idx}` is private in X0{tag}!
            # Wait: let's check if we make `D{tag}Z_ch` and `x0MonZ` non-private OR build `D_long_ch` matching `D{tag}Z`!
            blines.pop()
            blines.pop()
            blines.pop()
        # Re-emit cleanly: build `D{tag}_longZ` directly here and prove `map_D{tag}_longZ : map D_longZ = qExpansion 1 D{tag}MF`, then `D_longZ = D{tag}Z` by `map_injective`!
        # WAIT A SECOND!! THAT'S GENIUS!! Zero changes to X0{tag} visibility needed!
        d_ch_z = []
        for idx_ch, (cname, sub) in enumerate(d_long_chunks):
            dzn = f"D{tag}_longZ_ch{idx_ch}"
            d_ch_z.append(dzn)
            z_e = "0"
            tc_e = f"TCert.zero {M_D_need}"
            for c, bi in reversed(sub):
                z_e = f"C {_fmt_int_paren(c)} * ({_mon_z(D_tags[bi], N)}) + ({z_e})"
                tc_e = f"TCert.addScale {_fmt_int_paren(c)} ({_mon_tcert(D_tags[bi], N, M_D_need)}) ({tc_e})"
            blines.append(f"private def {dzn} : ℤ⟦X⟧ := {z_e}")
            blines.append(f"private theorem tcert_{dzn} : TCert {M_D_need} {dzn} {cname} := ({tc_e}).congr {cname}_ok")
        full_dlz = _fold_tree(d_ch_z, lambda a, b: f"({a}) + ({b})")
        full_dltc = _fold_tree([f"tcert_{zn}" for zn in d_ch_z], lambda a, b: f"({a}).add ({b})")
        blines.append(f"private def D{tag}_longZ : ℤ⟦X⟧ := {full_dlz}")
        blines.append(f"private theorem tcert_D{tag}_longZ : TCert {M_D_need} D{tag}_longZ D{tag}_long_tab := ({full_dltc}).congr D{tag}_long_tab_ok")
        # Show map D_longZ = qExpansion 1 D{tag}MF? Even simpler: `D_longZ = D{tag}Z` by `ring`? NO, chunks match X0!
        # Actually `D_longZ` has the EXACT SAME chunks (CHUNK=25!) as `D{tag}Z` in X0{tag}!
        # So `D{tag}_longZ = D{tag}Z` holds BY `rfl`!! Wait: let's check: in X0{tag}, `D{tag}Z` folds `D{tag}Z_ch{i}` with `_fold_tree`, and each `D{tag}Z_ch{i}` folds `C c * x0MonZ_{mi} + ...` with `x0MonZ_{mi} := _mon_z(tg, N)` — IDENTICAL UP TO `rfl`!!
        blines.append(f"private theorem D{tag}_longZ_eq : D{tag}_longZ = D{tag}Z := by rfl")
        blines.append(f"private theorem tcert_D{tag}Z_long : TCert {M_D_need} D{tag}Z D{tag}_long_tab := D{tag}_longZ_eq ▸ tcert_D{tag}_longZ")
        blines.append("")

    if is_fricke:
        # Build D_dual_chkZ identical to D{tag}_dualZ (exact same CHUNK=25!) so `rfl` holds!
        dd_ch_z = []
        for idx_ch, (cname, sub) in enumerate(d_dual_chunks):
            dzn = f"D{tag}_dchkZ_ch{idx_ch}"
            dd_ch_z.append(dzn)
            z_e = "0"
            tc_e = f"TCert.zero {M_bez}"
            for c, bi in reversed(sub):
                tup = _norm_tag(D_tags[bi])
                mz = _dual_gen_z(tup[0], N, full_dual_idx)
                for g in tup[1:]:
                    mz = f"({mz}) * {_dual_gen_z(g, N, full_dual_idx)}"
                z_e = f"C {_fmt_int_paren(c)} * ({mz}) + ({z_e})"
                tc_e = f"TCert.addScale {_fmt_int_paren(c)} ({_dual_mon_tcert(D_tags[bi], N, full_dual_idx)}) ({tc_e})"
            blines.append(f"private def {dzn} : ℤ⟦X⟧ := {z_e}")
            blines.append(f"private theorem tcert_{dzn} : TCert {M_bez} {dzn} {cname} := ({tc_e}).congr {cname}_ok")
        full_ddz = _fold_tree(dd_ch_z, lambda a, b: f"({a}) + ({b})")
        full_ddtc = _fold_tree([f"tcert_{zn}" for zn in dd_ch_z], lambda a, b: f"({a}).add ({b})")
        blines.append(f"private def D{tag}_dchkZ : ℤ⟦X⟧ := {full_ddz}")
        blines.append(f"private theorem tcert_DT{tag}_0 : TCert {M_bez} D{tag}_dualZ DT{tag}_0_tab := by")
        blines.append(f"  have h := ({full_ddtc}).congr DT{tag}_0_ok")
        blines.append(f"  exact (show D{tag}_dchkZ = D{tag}_dualZ from rfl) ▸ h")
        blines.append("")
        blines.append(f"private theorem tcert_etaRhs{tag} : TCert {M_bez} (etaSymZ {N}) etaRhs{tag}_tab :=")
        blines.append(f"  (tcert_etaSym (tcert_mono tcert_pent{N} (by omega)) (tcert_mono tcert_pentN{N} (by omega))).congr etaRhs{tag}_ok")
        blines.append("")
        dt_z_names = [f"D{tag}_dualZ"]
        dt_mf_names = [f"D{tag}_fd.dual"]
        dt_map_names = [f"map_D{tag}_dualZ"]
        rhs_z_expr = f"etaSymZ {N}"
        rhs_mf_expr = f"etaSymFormN {N} (by norm_num)"
        rhs_map_proof = f"map_etaSymZ {N} (by norm_num)"
    else:
        D_tc_src = f"tcert_D{tag}Z_long" if needs_D_long else f"(tcert_mono tcert_D{tag}Z (by omega))"
        dt_z_names = []
        dt_mf_names = []
        dt_map_names = []
        for vi, ell in enumerate(spec.ells):
            if ell in (2, 3, 5):
                blines.extend([
                    f"def DT{tag}_{vi}_fd : FrickeDualMF {N} {(ell + 1) * kD} :=",
                    f"  FrickeDualMF.heckeProdPrime (ℓ := {ell}) (by norm_num) (by norm_num) D{tag}_fd D{tag}Z D{tag}_dualZ map_D{tag}Z map_D{tag}_dualZ",
                    "",
                    f"private theorem map_DT{tag}_{vi}Z : PowerSeries.map (Int.castRingHom ℂ) (heckeProdPrimeZ {ell} D{tag}Z) = qExpansion 1 DT{tag}_{vi}_fd.form :=",
                    f"  map_heckeProdPrimeZ (ℓ := {ell}) (by norm_num) (by norm_num) D{tag}_fd.form D{tag}Z map_D{tag}Z",
                    "",
                ])
                if ell == 2:
                    blines.append(f"private theorem tcert_DT{tag}_{vi} : TCert {M_bez} (heckeProdPrimeZ 2 D{tag}Z) DT{tag}_{vi}_tab :=")
                    blines.append(f"  heckeProdTwoZ_eq D{tag}Z ▸ (tcert_heckeProd2 (tcert_mono {D_tc_src} (by omega))).congr DT{tag}_{vi}_ok")
                elif ell == 3:
                    blines.append(f"private theorem tcert_DT{tag}_{vi} : TCert {M_bez} (heckeProdPrimeZ 3 D{tag}Z) DT{tag}_{vi}_tab :=")
                    blines.append(f"  heckeProd3Z_eq D{tag}Z ▸ (tcert_heckeProd3 (tcert_mono {D_tc_src} (by omega))).congr DT{tag}_{vi}_ok")
                elif ell == 5:
                    blines.append(f"private theorem tcert_DT{tag}_{vi} : TCert {M_bez} (heckeProdPrimeZ 5 D{tag}Z) DT{tag}_{vi}_tab :=")
                    blines.append(f"  heckeProd5Z_eq D{tag}Z ▸ (tcert_heckeProd5 (tcert_mono {D_tc_src} (by omega))).congr DT{tag}_{vi}_ok")
                blines.append("")
                dt_z_names.append(f"heckeProdPrimeZ {ell} D{tag}Z")
                dt_mf_names.append(f"DT{tag}_{vi}_fd.form")
                dt_map_names.append(f"map_DT{tag}_{vi}Z")
            else:
                # ℓ = 4 (T_4^prim, wired once HeckeFourChart.lean is added)
                blines.extend([
                    f"def DT{tag}_{vi}_fd : FrickeDualMF {N} {6 * kD} :=",
                    f"  FrickeDualMF.heckeProd4Prim (by norm_num) D{tag}_fd D{tag}Z D{tag}_dualZ map_D{tag}Z map_D{tag}_dualZ",
                    "",
                    f"private theorem map_DT{tag}_{vi}Z : PowerSeries.map (Int.castRingHom ℂ) (heckeProd4PrimZ D{tag}Z) = qExpansion 1 DT{tag}_{vi}_fd.form :=",
                    f"  map_heckeProd4PrimZ (by norm_num) D{tag}_fd.form D{tag}Z map_D{tag}Z",
                    "",
                    f"private theorem tcert_DT{tag}_{vi} : TCert {M_bez} (heckeProd4PrimZ D{tag}Z) DT{tag}_{vi}_tab :=",
                    f"  (tcert_heckeProd4Prim (tcert_mono {D_tc_src} (by omega))).congr DT{tag}_{vi}_ok",
                    "",
                ])
                dt_z_names.append(f"heckeProd4PrimZ D{tag}Z")
                dt_mf_names.append(f"DT{tag}_{vi}_fd.form")
                dt_map_names.append(f"map_DT{tag}_{vi}Z")

        blines.extend([
            f"private theorem tcert_etaRhs{tag} : TCert {M_bez} (etaMinZ {N} {w0} ^ {m_bez}) etaRhs{tag}_tab :=",
            f"  ((tcert_etaMin (w₀ := {w0}) (tcert_mono tcert_pent{N} (by omega)) (tcert_mono tcert_pentN{N} (by omega))).pow {m_bez}).congr etaRhs{tag}_ok",
            "",
            f"def etaMin{tag}_fd : FrickeDualMF {N} {w0} := frickeDualEtaMin {N} {w0} (by norm_num) (by decide) (by decide)",
            f"private def etaRhs{tag}_fd : FrickeDualMF {N} {k_tot} := FrickeDualMF.mcast (by norm_num) (etaMin{tag}_fd.pow {m_bez})",
            f"private theorem map_etaRhs{tag}Z : PowerSeries.map (Int.castRingHom ℂ) (etaMinZ {N} {w0} ^ {m_bez}) = qExpansion 1 etaRhs{tag}_fd.form := by",
            f"  rw [map_pow, map_etaMinZ {N} {w0} (by norm_num) (by decide) (by decide)]",
            f"  change qExpansion 1 etaMin{tag}_fd.form ^ {m_bez} = qExpansion 1 (ModularForm.mcast _ (mfPowN etaMin{tag}_fd.form {m_bez}))",
            "  rw [ModularForm.qExpansion_mcast, qExpansion_mfPowN]",
            "",
        ])
        rhs_z_expr = f"etaMinZ {N} {w0} ^ {m_bez}"
        rhs_mf_expr = f"etaRhs{tag}_fd.form"
        rhs_map_proof = f"map_etaRhs{tag}Z"

    # Sturm identity in M_{k_tot}(Γ₀(N))!
    z_lhs_terms = [f"U{tag}_rawZ * D{tag}Z"] + [f"V{tag}_{vi}_rawZ * ({dt_z_names[vi]})" for vi in range(len(v_nz_list))]
    tc_lhs_terms = [f"(tcert_U{tag}_rawZ.mul (tcert_mono tcert_D{tag}Z (by omega)))"] + [
        f"(tcert_V{tag}_{vi}_rawZ.mul tcert_DT{tag}_{vi})" for vi in range(len(v_nz_list))
    ]
    mf_lhs_terms = [f"ModularForm.mcast (by norm_num) (U{tag}_raw_fd.form.mul D{tag}_fd.form)"] + [
        f"ModularForm.mcast (by norm_num) (V{tag}_{vi}_raw_fd.form.mul {dt_mf_names[vi]})"
        for vi in range(len(v_nz_list))
    ]
    z_lhs_full = _fold_tree(z_lhs_terms, lambda a, b: f"({a}) + ({b})")
    tc_lhs_full = _fold_tree(tc_lhs_terms, lambda a, b: f"({a}).add ({b})")
    mf_lhs_full = _fold_tree(mf_lhs_terms, lambda a, b: f"({a}) + ({b})")

    M_sturm_bez = common.sturm_bound(N, k_tot)
    blines.extend([
        f"private def bezLhsMF_{tag} : ModularForm (Γ {N}) {k_tot} := {mf_lhs_full}",
        f"private def bezRhsMF_{tag} : ModularForm (Γ {N}) {k_tot} := ((Dbez{tag} : ℤ) : ℂ) • ({rhs_mf_expr})",
        "",
        f"private theorem bezout_sturm_{tag} : bezLhsMF_{tag} = bezRhsMF_{tag} := by",
        f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
        "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
        f"  rw [card_quotient_Γ prime_{N}] at hi",
        f"  have hiM : i ≤ {M_bez} := le_trans (by simpa using hi) (by norm_num)",
        f"  have hzero := (({tc_lhs_full}).sub (tcert_etaRhs{tag}.C_mul Dbez{tag})).coeff_eq_zero bezout_zero_{tag} i hiM",
        "  rw [map_sub, sub_eq_zero] at hzero",
        f"  have hL : qExpansion 1 bezLhsMF_{tag} = PowerSeries.map (Int.castRingHom ℂ) ({z_lhs_full}) := by",
        f"    simp only [bezLhsMF_{tag}, qExpansion_addN, ModularForm.qExpansion_mcast, qExpansion_mul',",
        f"      map_add, map_mul, map_U{tag}_rawZ, map_D{tag}Z, " +
        ", ".join([f"map_V{tag}_{vi}_rawZ, {dt_map_names[vi]}" for vi in range(len(v_nz_list))]) + "]",
        f"  have hR : qExpansion 1 bezRhsMF_{tag} = PowerSeries.map (Int.castRingHom ℂ) (C Dbez{tag} * ({rhs_z_expr})) := by",
        f"    rw [bezRhsMF_{tag}, qExpansion_smulN, ← {rhs_map_proof}, map_mul, PowerSeries.map_C]; simp",
        "  rw [hw, hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map, hzero]",
        "",
    ])
    if is_fricke:
        blines.extend([
            f"/-- **Weight-12 Fricke Bézout identity for `{spec.label}`**. -/",
            f"theorem bezout_{tag}_eq (τ : ℍ) :",
            f"    U{tag}_fd.form τ * D{tag}_fd.form τ + V{tag}_0_fd.form τ * D{tag}_fd.dual τ =",
            f"      etaSymFormN {N} (by norm_num) τ := by",
            f"  have h := congrFun (congrArg DFunLike.coe bezout_sturm_{tag}) τ",
            f"  have hD : ((Dbez{tag} : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr Dbez{tag}_ne_zero",
            f"  simp only [bezLhsMF_{tag}, bezRhsMF_{tag}, FunLike.coe_add, FunLike.coe_smul,",
            "    ModularForm.coe_mul, ModularForm.mcast_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,",
            "    smul_eq_mul] at h",
            f"  simp only [U{tag}_fd, V{tag}_0_fd, FrickeDualMF.smul, FunLike.coe_smul, Pi.smul_apply,",
            "    smul_eq_mul, Rat.cast_inv, Rat.cast_intCast]",
            "  field_simp [hD]; linear_combination h",
        ])
    else:
        sum_eq_lhs = " + ".join(
            [f"U{tag}_fd.form τ * D{tag}_fd.form τ"]
            + [f"V{tag}_{vi}_fd.form τ * DT{tag}_{vi}_fd.form τ" for vi in range(len(v_nz_list))]
        )
        v_fd_list = ", ".join(f"V{tag}_{vi}_fd" for vi in range(len(v_nz_list)))
        blines.extend([
            f"/-- **Weight-{k_tot} `etaMin` Bézout identity for `{spec.label}`**. -/",
            f"theorem bezout_{tag}_eq (τ : ℍ) :",
            f"    {sum_eq_lhs} = etaMinForm {N} {w0} (by norm_num) (by decide) (by decide) τ ^ {m_bez} := by",
            f"  have h := congrFun (congrArg DFunLike.coe bezout_sturm_{tag}) τ",
            f"  have hD : ((Dbez{tag} : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr Dbez{tag}_ne_zero",
            f"  have hR : etaRhs{tag}_fd.form τ = etaMinForm {N} {w0} (by norm_num) (by decide) (by decide) τ ^ {m_bez} := by",
            f"    change (etaMin{tag}_fd.pow {m_bez}).form τ = _; rw [FrickeDualMF.pow_form_apply]; rfl",
            f"  simp only [bezLhsMF_{tag}, bezRhsMF_{tag}, FunLike.coe_add, FunLike.coe_smul,",
            "    ModularForm.coe_mul, ModularForm.mcast_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,",
            "    smul_eq_mul] at h",
            "  rw [hR] at h",
            f"  simp only [U{tag}_fd, {v_fd_list}, FrickeDualMF.smul, FunLike.coe_smul, Pi.smul_apply,",
            "    smul_eq_mul, Rat.cast_inv, Rat.cast_intCast]",
            "  field_simp [hD]; linear_combination h",
        ])

    blines.extend(["", "end", "", f"end TauTrack.Level{N}", ""])
    p_bez = out_dir / f"Bezout{tag}.lean"
    _write(p_bez, "\n".join(blines))
    written.append(p_bez)
    return written


# ---------------------------------------------------------------------------
# 2. Instance{tag}.lean (`DenomBridge` + Fricke/Hecke Bézout chart)
# ---------------------------------------------------------------------------

def emit_instance(
    out_dir: Path,
    spec: reg.T018Spec,
    mod_data: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    kD = spec.kD
    p_exp = 24 // kD
    w0 = spec.w0
    q0 = 12 // w0
    m_bez = spec.m_bez
    is_sqrt = mod_data["is_sqrt"]
    an = mod_data["an"]

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Bridge{tag}",
        f"import TauTrack.Level{N}.Bezout{tag}",
        "import TauTrack.HeegnerDenom.WeightTwelveInstance",
        "import TauTrack.PrimeLevel.SqrtWeightInstance",
        "",
        "/-!",
        f"# `DenomBridge` and Bézout chart for `{spec.label}` (`{spec.chart_kind}`)",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm",
        "open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge",
        "open TauTrack.PeriodBridge TauTrack.PrimeLevel",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"private theorem fact_prime_inst_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_inst_{tag}",
        "",
    ]

    if spec.chart_kind == "wt4_fricke":
        lines.extend([
            f"def denom{tag} : DenomBridge {N} E{tag}Q :=",
            f"  ofWeightFourFrickeBridge_of_h (by norm_num : {N} ≠ 2) cusp{tag} modularity_E{tag}Q",
            f"    D{tag}_fd A{tag}_fd phi{tag}MF h{tag}MF phiInt{tag} h{tag}Z map_phiInt{tag} map_h{tag}Z",
            f"    hφ_eq_{tag} hh_eq_{tag} qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
            f"    qExpansion_h{tag}MF_ne_zero coeff_zero_F{tag}MF coeff_zero_A{tag}MF_ne_zero hweq_{tag} fricke{tag}",
            "",
            f"theorem denom{tag}_d (τ : ℍ) : denom{tag}.d τ = D{tag}_fd.form τ ^ 6 / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{tag}_A (τ : ℍ) : denom{tag}.A τ = A{tag}_fd.form τ * D{tag}_fd.form τ ^ 11 / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{tag}_base_f : denom{tag}.base.f = cusp{tag} := rfl",
            "",
            f"def bezout{tag} : denom{tag}.FrickeBezout fricke{tag} :=",
            f"  ofWeightFourFrickeBezout (by norm_num : {N} ≠ 2) fricke{tag} D{tag}_fd U{tag}_fd",
            f"    (FrickeDualMF.smul ({N * N} : ℚ) V{tag}_0_fd) denom{tag}_d fun τ ↦ by",
            f"      have h := bezout_{tag}_eq τ",
            f"      simp only [FrickeDualMF.smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]",
            "      push_cast",
            "      rw [_root_.zpow_neg, _root_.zpow_ofNat]",
            f"      have hN : ({N} : ℂ) ≠ 0 := by norm_num",
            f"      field_simp [hN]; linear_combination ({N * N} : ℂ) * h",
        ])
    elif spec.chart_kind == "wt2_hecke":
        ell = spec.ells[0]
        a_ell = an[ell]
        lines.extend([
            f"def denom{tag} : DenomBridge {N} E{tag}Q :=",
            f"  ofWeightTwoHeckeTwoBridge_of_h (by norm_num : {N} ≠ 2) cusp{tag} modularity_E{tag}Q",
            f"    D{tag}_fd A{tag}_fd phi{tag}MF h{tag}MF phiInt{tag} h{tag}Z map_phiInt{tag} map_h{tag}Z",
            f"    hφ_eq_{tag} hh_eq_{tag} qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
            f"    qExpansion_h{tag}MF_ne_zero coeff_zero_F{tag}MF coeff_zero_A{tag}MF_ne_zero hweq_{tag} fricke{tag} fricke{tag}_T₀",
            "",
            f"theorem denom{tag}_d (τ : ℍ) : denom{tag}.d τ = D{tag}_fd.form τ ^ 12 / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{tag}_A (τ : ℍ) : denom{tag}.A τ = A{tag}_fd.form τ * D{tag}_fd.form τ ^ 23 / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{tag}_base_f : denom{tag}.base.f = cusp{tag} := rfl",
            "",
            f"def heckeBezout{tag} : denom{tag}.HeckeBezout {ell} :=",
            f"  ofWeightKEtaMinHeckeBezout (ℓ := {ell}) (w₀ := {w0}) (q₀ := {q0}) (kD := 2) (p := 12) (m := {m_bez})",
            f"    (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)",
            f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"    D{tag}_fd DT{tag}_0_fd (fun _ ↦ rfl) U{tag}_fd V{tag}_0_fd denom{tag}_d bezout_{tag}_eq ({_fmt_int_paren(a_ell)})",
            f"    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom{tag}.base (by norm_num) (by norm_num) ({_fmt_int_paren(a_ell)}) (by",
            f"      have h := heckeT_cusp{tag}_prime (ℓ := {ell}) (by norm_num)",
            f"      have ha : an{tag}.getD {ell} 0 = {_fmt_int_paren(a_ell)} := by decide",
            f"      rw [qExpansion_cusp{tag}_coeff_eq {ell} (by norm_num), ha] at h",
            f"      simpa [denom{tag}_base_f] using h) τ)",
            "",
            f"@[simp] theorem heckeBezout{tag}_a : heckeBezout{tag}.a_ℓ = {_fmt_int_paren(a_ell)} := rfl",
        ])
    elif spec.chart_kind == "sqrt_hecke":
        ell = spec.ells[0]
        a_ell = an[ell]
        lines.extend([
            f"def denom{tag} : DenomBridge {N} E{tag}Q :=",
            f"  ofSqrtWeightBridge_of_h (kD := {kD}) (p := {p_exp}) (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num)",
            f"    cusp{tag} modularity_E{tag}Q D{tag}_fd A{tag}_fd phi{tag}MF hD{tag}MF phiInt{tag} hD{tag}Z",
            f"    map_phiInt{tag} map_hD{tag}Z hφ_eq_{tag} qExpansion_D{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
            f"    qExpansion_hD{tag}MF_ne_zero coeff_zero_A{tag}MF_ne_zero F{tag}MF h{tag}MF coe_F{tag}MF coe_h{tag}MF_mul",
            f"    qExpansion_F{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero coeff_zero_F{tag}MF hh_eq_{tag} hweq_{tag} fricke{tag} fricke{tag}_T₀",
            "",
            f"theorem denom{tag}_d (τ : ℍ) : denom{tag}.d τ = D{tag}_fd.form τ ^ {p_exp} / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{tag}_A (τ : ℍ) : denom{tag}.A τ = A{tag}_fd.form τ * D{tag}_fd.form τ ^ {2 * p_exp - 2} / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{tag}_base_f : denom{tag}.base.f = cusp{tag} := rfl",
            "",
            f"def heckeBezout{tag} : denom{tag}.HeckeBezout {ell} :=",
            f"  ofWeightKEtaMinHeckeBezout (ℓ := {ell}) (w₀ := {w0}) (q₀ := {q0}) (kD := {kD}) (p := {p_exp}) (m := {m_bez})",
            f"    (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)",
            f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"    D{tag}_fd DT{tag}_0_fd (fun _ ↦ rfl) U{tag}_fd V{tag}_0_fd denom{tag}_d bezout_{tag}_eq ({_fmt_int_paren(a_ell)})",
            f"    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom{tag}.base (by norm_num) (by norm_num) ({_fmt_int_paren(a_ell)}) (by",
            f"      have h := heckeT_cusp{tag}_prime (ℓ := {ell}) (by norm_num)",
            f"      have ha : an{tag}.getD {ell} 0 = {_fmt_int_paren(a_ell)} := by decide",
            f"      rw [qExpansion_cusp{tag}_coeff_eq {ell} (by norm_num), ha] at h",
            f"      simpa [denom{tag}_base_f] using h) τ)",
            "",
            f"@[simp] theorem heckeBezout{tag}_a : heckeBezout{tag}.a_ℓ = {_fmt_int_paren(a_ell)} := rfl",
        ])
    elif spec.chart_kind == "sqrt_hecke_two":
        e1, e2 = spec.ells
        a1, a2 = an[e1], an[e2]
        lines.extend([
            f"def denom{tag} : DenomBridge {N} E{tag}Q :=",
            f"  ofSqrtWeightBridge_of_h (kD := {kD}) (p := {p_exp}) (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num)",
            f"    cusp{tag} modularity_E{tag}Q D{tag}_fd A{tag}_fd phi{tag}MF hD{tag}MF phiInt{tag} hD{tag}Z",
            f"    map_phiInt{tag} map_hD{tag}Z hφ_eq_{tag} qExpansion_D{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
            f"    qExpansion_hD{tag}MF_ne_zero coeff_zero_A{tag}MF_ne_zero F{tag}MF h{tag}MF coe_F{tag}MF coe_h{tag}MF_mul",
            f"    qExpansion_F{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero coeff_zero_F{tag}MF hh_eq_{tag} hweq_{tag} fricke{tag} fricke{tag}_T₀",
            "",
            f"theorem denom{tag}_d (τ : ℍ) : denom{tag}.d τ = D{tag}_fd.form τ ^ {p_exp} / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{tag}_A (τ : ℍ) : denom{tag}.A τ = A{tag}_fd.form τ * D{tag}_fd.form τ ^ {2 * p_exp - 2} / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{tag}_base_f : denom{tag}.base.f = cusp{tag} := rfl",
            "",
            f"def heckeBezoutTwo{tag} : denom{tag}.HeckeBezoutTwo {e1} {e2} :=",
            f"  ofWeightKEtaMinHeckeBezoutTwo (ℓ₁ := {e1}) (ℓ₂ := {e2}) (w₀ := {w0}) (q₀ := {q0}) (kD := {kD}) (p := {p_exp}) (m := {m_bez})",
            f"    (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)",
            f"    (by norm_num) (by norm_num) (by norm_num)",
            f"    D{tag}_fd DT{tag}_0_fd DT{tag}_1_fd (fun _ ↦ rfl) (fun _ ↦ rfl)",
            f"    U{tag}_fd V{tag}_0_fd V{tag}_1_fd denom{tag}_d bezout_{tag}_eq ({_fmt_int_paren(a1)}) ({_fmt_int_paren(a2)})",
            f"    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom{tag}.base (by norm_num) (by norm_num) ({_fmt_int_paren(a1)}) (by",
            f"      have h := heckeT_cusp{tag}_prime (ℓ := {e1}) (by norm_num)",
            f"      have ha : an{tag}.getD {e1} 0 = {_fmt_int_paren(a1)} := by decide",
            f"      rw [qExpansion_cusp{tag}_coeff_eq {e1} (by norm_num), ha] at h; simpa [denom{tag}_base_f] using h) τ)",
            f"    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom{tag}.base (by norm_num) (by norm_num) ({_fmt_int_paren(a2)}) (by",
            f"      have h := heckeT_cusp{tag}_prime (ℓ := {e2}) (by norm_num)",
            f"      have ha : an{tag}.getD {e2} 0 = {_fmt_int_paren(a2)} := by decide",
            f"      rw [qExpansion_cusp{tag}_coeff_eq {e2} (by norm_num), ha] at h; simpa [denom{tag}_base_f] using h) τ)",
            "",
            f"@[simp] theorem heckeBezoutTwo{tag}_a1 : heckeBezoutTwo{tag}.a_ℓ₁ = {_fmt_int_paren(a1)} := rfl",
            f"@[simp] theorem heckeBezoutTwo{tag}_a2 : heckeBezoutTwo{tag}.a_ℓ₂ = {_fmt_int_paren(a2)} := rfl",
        ])
    elif spec.chart_kind == "sqrt_hecke_4prim":
        a2 = an[2]
        lines.extend([
            f"def denom{tag} : DenomBridge {N} E{tag}Q :=",
            f"  ofSqrtWeightBridge_of_h (kD := {kD}) (p := {p_exp}) (by norm_num : {N} ≠ 2) (by norm_num) (by norm_num)",
            f"    cusp{tag} modularity_E{tag}Q D{tag}_fd A{tag}_fd phi{tag}MF hD{tag}MF phiInt{tag} hD{tag}Z",
            f"    map_phiInt{tag} map_hD{tag}Z hφ_eq_{tag} qExpansion_D{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero",
            f"    qExpansion_hD{tag}MF_ne_zero coeff_zero_A{tag}MF_ne_zero F{tag}MF h{tag}MF coe_F{tag}MF coe_h{tag}MF_mul",
            f"    qExpansion_F{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero coeff_zero_F{tag}MF hh_eq_{tag} hweq_{tag} fricke{tag} fricke{tag}_T₀",
            "",
            f"theorem denom{tag}_d (τ : ℍ) : denom{tag}.d τ = D{tag}_fd.form τ ^ {p_exp} / etaSymFormN {N} (by norm_num) τ ^ 2 := rfl",
            f"theorem denom{tag}_A (τ : ℍ) : denom{tag}.A τ = A{tag}_fd.form τ * D{tag}_fd.form τ ^ {2 * p_exp - 2} / etaSymFormN {N} (by norm_num) τ ^ 4 := rfl",
            f"theorem denom{tag}_base_f : denom{tag}.base.f = cusp{tag} := rfl",
            "",
            f"def heckeBezout4_{tag} : denom{tag}.HeckeBezout4 :=",
            f"  ofWeightKEtaMinHeckeBezout4 (w₀ := {w0}) (q₀ := {q0}) (kD := {kD}) (p := {p_exp}) (m := {m_bez})",
            f"    (by norm_num : {N} ≠ 2) (by norm_num) (by decide) (by decide) (by norm_num)",
            f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"    D{tag}_fd DT{tag}_0_fd (fun _ ↦ rfl) U{tag}_fd V{tag}_0_fd denom{tag}_d bezout_{tag}_eq ({_fmt_int_paren(a2)})",
            f"    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom{tag}.base (by norm_num) (by norm_num) ({_fmt_int_paren(a2)}) (by",
            f"      have h := heckeT_cusp{tag}_prime (ℓ := 2) (by norm_num)",
            f"      have ha : an{tag}.getD 2 0 = {_fmt_int_paren(a2)} := by decide",
            f"      rw [qExpansion_cusp{tag}_coeff_eq 2 (by norm_num), ha] at h; simpa [denom{tag}_base_f] using h) τ)",
            "",
            f"@[simp] theorem heckeBezout4_{tag}_a2 : heckeBezout4_{tag}.a_2 = {_fmt_int_paren(a2)} := rfl",
        ])

    lines.extend(["", "end", "", f"end TauTrack.Level{N}", ""])
    pi = out_dir / f"Instance{tag}.lean"
    _write(pi, "\n".join(lines))
    return pi


# ---------------------------------------------------------------------------
# 3. BaseCert{tag} (split per target, scalar-once, zero-big-list-literal!)
# ---------------------------------------------------------------------------

def emit_base_cert(
    out_dir: Path,
    level_data: Dict,
    spec: reg.T018Spec,
    mod_data: Dict,
) -> List[Path]:
    N = spec.N
    tag = spec.tag
    kD = spec.kD
    is_sqrt = mod_data["is_sqrt"]
    cm = mod_data["cm"]
    cm_eval = mod_data["cm_eval"]
    evals = cm_eval["evals"]
    j0 = cm["j0"]
    dK = cm_eval["dK"]
    tK = cm_eval["tK"]
    p40, p41 = cm_eval["pi4"]
    p60, p61 = cm_eval["pi6"]
    d_eig = level_data["spec_eigens"][tag]["d"]
    field = spec.cm_field

    M_max = max(ev["M"] for ev in evals.values())
    K_max = M_max + 1
    uses_wt20 = any(ev["W_cm"] == 20 for ev in evals.values())

    # Collect unique monomials across all 4 targets
    uniq_mons: List[Tuple] = []
    mon_idx: Dict[Tuple, int] = {}
    for ev in evals.values():
        for tg_l, c0_l, c1_l in ((ev["t1"], ev["cA10"], ev["cA11"]), (ev["t2"], ev["cA20"], ev["cA21"]), (ev["t3"], ev["cA30"], ev["cA31"])):
            for tg, c0, c1 in zip(tg_l, c0_l, c1_l):
                if c0 != 0 or c1 != 0:
                    nt = _norm_tag(tg)
                    if nt not in mon_idx:
                        mon_idx[nt] = len(uniq_mons)
                        uniq_mons.append(nt)

    used_th: Set[int] = set()
    for tg in uniq_mons:
        for g in tg:
            if g[0] == "th":
                used_th.add(g[1])
    gen_ser = _build_gen_ser_py(level_data, used_th, True, True, M_max)
    mon_sers = [_eval_mon_py(tg, gen_ser, M_max) for tg in uniq_mons]

    written: List[Path] = []
    mon_raw_imps: List[str] = []

    # 3a. BaseCert{tag}_Mon{c}_Raw.lean (chunks of 35 small-integer monomials)
    MON_CHUNK = 35
    mon_chunks = [list(range(i, min(len(uniq_mons), i + MON_CHUNK))) for i in range(0, len(uniq_mons), MON_CHUNK)]
    for ci, idxs in enumerate(mon_chunks):
        mlines = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        ]
        ch_th: Set[int] = set()
        ch_eta = False
        for mi in idxs:
            for g in uniq_mons[mi]:
                if g[0] == "th":
                    ch_th.add(g[1])
                else:
                    ch_eta = True
        for k in sorted(ch_th):
            mlines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
        if ch_eta:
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
                mlines.append(f"def cmMon{tag}_{mi} : List Int := {_gen_tab_expr(tg[0], N)}")
            else:
                mlines.extend(
                    emit_mon_kron_lines(
                        f"cmMon{tag}_{mi}",
                        f"cmMon{tag}_{mi}_ok",
                        K_max,
                        [_gen_tab_expr(g, N) for g in tg],
                        [gen_ser[g][:K_max] for g in tg],
                        mon_sers[mi],
                        _mon_tab(tg, N, K_max),
                    )
                )
            mlines.append("")
        mlines.extend([f"end TauTrack.Level{N}", ""])
        pm = out_dir / f"BaseCert{tag}_Mon{ci}_Raw.lean"
        _write(pm, "\n".join(mlines))
        written.append(pm)
        mon_raw_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_Mon{ci}_Raw")

    # 3b. BaseCert{tag}_Ref_Raw.lean: E4^2, E4^3, E4*E6, E4^2*E6, (E4^2*E6^2 if wt20), Delta, ZDel!
    e4_s = gen_ser[("e4",)]
    e6_s = gen_ser[("e6",)]
    e4_2_s = common.mul_ser(e4_s, e4_s, M_max)
    e4_3_s = common.mul_ser(e4_2_s, e4_s, M_max)
    e4e6_s = common.mul_ser(e4_s, e6_s, M_max)
    e42e6_s = common.mul_ser(e4_2_s, e6_s, M_max)
    pent_cm = common.pent_series(M_max)
    delta_s = common.delta_series(M_max)
    zdel_s = [e4_3_s[m] - j0 * delta_s[m] for m in range(K_max)]

    p24_lines, _, p24_thm, _ = _emit_pow_kron_lines(f"cmPent{tag}", K_max, f"pentTab{N}", pent_cm, 24)
    ref_lines = [
        HEADER,
        "import TauTrack.HeegnerDenom.PolyTruncPure",
        "import TauTrack.PrimeLevel.PolyTruncExtraPure",
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        "",
        "open TauTrack.HeegnerDenom.PolyTruncPure",
        "open TauTrack.PrimeLevel.PolyTruncExtraPure",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"def cmE4_2_{tag}_tab : List Int := {common.fmt_list_int(e4_2_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmE4_2_{tag}_ok : eqTruncT {K_max} (mulT {K_max} e4Tab{N} e4Tab{N}) cmE4_2_{tag}_tab = true :=",
        f"  {kron_mul_proof(K_max, e4_s, e4_s)}",
        "",
        f"def cmE4_3_{tag}_tab : List Int := {common.fmt_list_int(e4_3_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmE4_3_{tag}_ok : eqTruncT {K_max} (mulT {K_max} cmE4_2_{tag}_tab e4Tab{N}) cmE4_3_{tag}_tab = true :=",
        f"  {kron_mul_proof(K_max, e4_2_s, e4_s)}",
        "",
        f"def cmE4E6_{tag}_tab : List Int := {common.fmt_list_int(e4e6_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmE4E6_{tag}_ok : eqTruncT {K_max} (mulT {K_max} e4Tab{N} e6Tab{N}) cmE4E6_{tag}_tab = true :=",
        f"  {kron_mul_proof(K_max, e4_s, e6_s)}",
        "",
        f"def cmE42E6_{tag}_tab : List Int := {common.fmt_list_int(e42e6_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmE42E6_{tag}_ok : eqTruncT {K_max} (mulT {K_max} cmE4_2_{tag}_tab e6Tab{N}) cmE42E6_{tag}_tab = true :=",
        f"  {kron_mul_proof(K_max, e4_2_s, e6_s)}",
        "",
        *p24_lines,
        f"def cmDel_{tag}_tab : List Int := {common.fmt_list_int(delta_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmDel_{tag}_ok : eqTruncT {K_max} (shiftT {K_max} 1 (powT {K_max} pentTab{N} 24)) cmDel_{tag}_tab = true :=",
        f"  eqTruncT_shiftT_congr {p24_thm} (by decide +kernel)",
        "",
        f"def cmZDel_{tag}_tab : List Int := {common.fmt_list_int(zdel_s)}",
        "set_option maxRecDepth 200000 in",
        f"theorem cmZDel_{tag}_ok : eqTruncT {K_max} (subT {K_max} cmE4_3_{tag}_tab (scaleT {_fmt_int_paren(j0)} {K_max} cmDel_{tag}_tab)) cmZDel_{tag}_tab = true := by decide +kernel",
        "",
    ]
    if uses_wt20:
        e42e62_s = common.mul_ser(e42e6_s, e6_s, M_max)
        ref_lines.extend([
            f"def cmE42E62_{tag}_tab : List Int := {common.fmt_list_int(e42e62_s)}",
            "set_option maxRecDepth 200000 in",
            f"theorem cmE42E62_{tag}_ok : eqTruncT {K_max} (mulT {K_max} cmE42E6_{tag}_tab e6Tab{N}) cmE42E62_{tag}_tab = true :=",
            f"  {kron_mul_proof(K_max, e42e6_s, e6_s)}",
            "",
        ])
    ref_lines.extend([f"end TauTrack.Level{N}", ""])
    p_ref_raw = out_dir / f"BaseCert{tag}_Ref_Raw.lean"
    _write(p_ref_raw, "\n".join(ref_lines))
    written.append(p_ref_raw)

    # 3c. BaseCert{tag}_Ref.lean + chunked BaseCert{tag}_Mon{c}.lean + barrel BaseCert{tag}_Mon.lean!
    rl_ref = [
        HEADER,
        f"import TauTrack.Level{N}.X0{tag}",
        f"import TauTrack.Level{N}.BaseCert{tag}_Ref_Raw",
        "import TauTrack.PrimeLevel.GeneralWeightChart",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm PowerSeries TauCeti TauCeti.ModularForm",
        "open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
        "open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge",
        "open scoped MatrixGroups ModularForm",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"private theorem fact_prime_cmRef_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_cmRef_{tag}",
        "",
        f"def cmE4_2Z_{tag} : ℤ⟦X⟧ := e4Z * e4Z",
        f"def cmE4_3Z_{tag} : ℤ⟦X⟧ := cmE4_2Z_{tag} * e4Z",
        f"def cmE4E6Z_{tag} : ℤ⟦X⟧ := e4Z * e6Z",
        f"def cmE42E6Z_{tag} : ℤ⟦X⟧ := cmE4_2Z_{tag} * e6Z",
        f"def cmZDelZ_{tag} : ℤ⟦X⟧ := cmE4_3Z_{tag} - C {_fmt_int_paren(j0)} * deltaZ",
        "",
        f"def cmE4_2MF_{tag} : ModularForm (Γ {N}) 8 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e4Form {N}))",
        f"def cmE4_3MF_{tag} : ModularForm (Γ {N}) 12 := ModularForm.mcast (by norm_num) (cmE4_2MF_{tag}.mul (e4Form {N}))",
        f"def cmE4E6MF_{tag} : ModularForm (Γ {N}) 10 := ModularForm.mcast (by norm_num) ((e4Form {N}).mul (e6Form {N}))",
        f"def cmE42E6MF_{tag} : ModularForm (Γ {N}) 14 := ModularForm.mcast (by norm_num) (cmE4_2MF_{tag}.mul (e6Form {N}))",
        f"def cmZDelMF_{tag} : ModularForm (Γ {N}) 12 := cmE4_3MF_{tag} - ({_fmt_int_paren(j0)} : ℂ) • deltaFormN {N}",
        "",
        f"theorem map_cmE4_2Z_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmE4_2Z_{tag} = qExpansion 1 cmE4_2MF_{tag} := by",
        f"  rw [cmE4_2Z_{tag}, cmE4_2MF_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z {N}]",
        f"theorem map_cmE4_3Z_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmE4_3Z_{tag} = qExpansion 1 cmE4_3MF_{tag} := by",
        f"  rw [cmE4_3Z_{tag}, cmE4_3MF_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_cmE4_2Z_{tag}, map_e4Z {N}]",
        f"theorem map_cmE4E6Z_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmE4E6Z_{tag} = qExpansion 1 cmE4E6MF_{tag} := by",
        f"  rw [cmE4E6Z_{tag}, cmE4E6MF_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z {N}, map_e6Z {N}]",
        f"theorem map_cmE42E6Z_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmE42E6Z_{tag} = qExpansion 1 cmE42E6MF_{tag} := by",
        f"  rw [cmE42E6Z_{tag}, cmE42E6MF_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_cmE4_2Z_{tag}, map_e6Z {N}]",
        f"theorem map_cmZDelZ_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmZDelZ_{tag} = qExpansion 1 cmZDelMF_{tag} := by",
        f"  rw [cmZDelZ_{tag}, cmZDelMF_{tag}, qExpansion_subN, qExpansion_smulN, map_sub, map_mul, PowerSeries.map_C, map_cmE4_3Z_{tag}, map_deltaZ {N}]; simp",
        "",
        f"theorem tcert_cmE4_2_{tag} : TCert {M_max} cmE4_2Z_{tag} cmE4_2_{tag}_tab :=",
        f"  ((tcert_mono tcert_e4_{N} (by omega)).mul (tcert_mono tcert_e4_{N} (by omega))).congr cmE4_2_{tag}_ok",
        f"theorem tcert_cmE4_3_{tag} : TCert {M_max} cmE4_3Z_{tag} cmE4_3_{tag}_tab :=",
        f"  (tcert_cmE4_2_{tag}.mul (tcert_mono tcert_e4_{N} (by omega))).congr cmE4_3_{tag}_ok",
        f"theorem tcert_cmE4E6_{tag} : TCert {M_max} cmE4E6Z_{tag} cmE4E6_{tag}_tab :=",
        f"  ((tcert_mono tcert_e4_{N} (by omega)).mul (tcert_mono tcert_e6_{N} (by omega))).congr cmE4E6_{tag}_ok",
        f"theorem tcert_cmE42E6_{tag} : TCert {M_max} cmE42E6Z_{tag} cmE42E6_{tag}_tab :=",
        f"  (tcert_cmE4_2_{tag}.mul (tcert_mono tcert_e6_{N} (by omega))).congr cmE42E6_{tag}_ok",
        f"theorem tcert_cmDel_{tag} : TCert {M_max} deltaZ cmDel_{tag}_tab := by",
        "  have hdel : deltaZ = PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 := by simp [deltaZ]",
        f"  rw [hdel]; exact ((tcert_mono tcert_pent{N} (by omega)).pow 24).X_pow_mul.congr cmDel_{tag}_ok",
        f"theorem tcert_cmZDel_{tag} : TCert {M_max} cmZDelZ_{tag} cmZDel_{tag}_tab :=",
        f"  (tcert_cmE4_3_{tag}.sub (tcert_cmDel_{tag}.C_mul {_fmt_int_paren(j0)})).congr cmZDel_{tag}_ok",
        "",
    ]
    if uses_wt20:
        rl_ref.extend([
            f"def cmE42E62Z_{tag} : ℤ⟦X⟧ := cmE42E6Z_{tag} * e6Z",
            f"def cmE42E62MF_{tag} : ModularForm (Γ {N}) 20 := ModularForm.mcast (by norm_num) (cmE42E6MF_{tag}.mul (e6Form {N}))",
            f"theorem map_cmE42E62Z_{tag} : PowerSeries.map (Int.castRingHom ℂ) cmE42E62Z_{tag} = qExpansion 1 cmE42E62MF_{tag} := by",
            f"  rw [cmE42E62Z_{tag}, cmE42E62MF_{tag}, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_cmE42E6Z_{tag}, map_e6Z {N}]",
            f"theorem tcert_cmE42E62_{tag} : TCert {M_max} cmE42E62Z_{tag} cmE42E62_{tag}_tab :=",
            f"  (tcert_cmE42E6_{tag}.mul (tcert_mono tcert_e6_{N} (by omega))).congr cmE42E62_{tag}_ok",
            "",
        ])
    rl_ref.extend(["end", "", f"end TauTrack.Level{N}", ""])
    p_ref = out_dir / f"BaseCert{tag}_Ref.lean"
    _write(p_ref, "\n".join(rl_ref))
    written.append(p_ref)

    mon_mod_imps = [f"TauTrack.Level{N}.BaseCert{tag}_Ref"]
    for ci, idxs in enumerate(mon_chunks):
        mc = [
            HEADER,
            f"import TauTrack.Level{N}.X0{tag}",
            f"import TauTrack.Level{N}.BaseCert{tag}_Mon{ci}_Raw",
            "import TauTrack.PrimeLevel.GeneralWeightChart",
            "",
            "open UpperHalfPlane hiding I",
            "open ModularForm PowerSeries TauCeti TauCeti.ModularForm",
            "open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker",
            "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
            "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
            "open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge",
            "open scoped MatrixGroups ModularForm",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "noncomputable section",
            "",
            f"private theorem fact_prime_cmMon_{tag}_{ci} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
            f"attribute [local instance] fact_prime_cmMon_{tag}_{ci}",
            "",
        ]
        for mi in idxs:
            tg = uniq_mons[mi]
            wt_m = _tag_weight(tg)
            cm_args = []
            if len(tg) > 1:
                cm_args.extend(["ModularForm.qExpansion_mcast", "qExpansion_mul'", "map_mul"])
            kinds = {g[0] for g in tg}
            if "th" in kinds:
                cm_args.append("map_thetaZ")
            if "e4" in kinds:
                cm_args.append(f"map_e4Z {N}")
            if "e4N" in kinds:
                cm_args.append(f"map_e4NZ {N}")
            if "e6" in kinds:
                cm_args.append(f"map_e6Z {N}")
            if "e6N" in kinds:
                cm_args.append(f"map_e6NZ {N}")
            mc.append(f"def cmMonZ{tag}_{mi} : ℤ⟦X⟧ := {_mon_z(tg, N)}")
            mc.append(f"def cmMonMF{tag}_{mi} : ModularForm (Γ {N}) {wt_m} := {_mon_mf(tg, N)}")
            mc.append(f"theorem map_cmMonZ{tag}_{mi} : PowerSeries.map (Int.castRingHom ℂ) cmMonZ{tag}_{mi} = qExpansion 1 cmMonMF{tag}_{mi} := by")
            mc.append(f"  simp only [cmMonZ{tag}_{mi}, cmMonMF{tag}_{mi}, {', '.join(cm_args)}]")
            mc.append(f"theorem tcert_cmMon{tag}_{mi} : TCert {M_max} cmMonZ{tag}_{mi} cmMon{tag}_{mi} :=")
            if len(tg) == 1:
                mc.append(f"  {_gen_tcert_ref(tg[0], N, M_max)}")
            else:
                mc.append(f"  ({_mon_tcert(tg, N, M_max)}).congr cmMon{tag}_{mi}_ok")
            mc.append("")
        mc.extend(["end", "", f"end TauTrack.Level{N}", ""])
        pmc = out_dir / f"BaseCert{tag}_Mon{ci}.lean"
        _write(pmc, "\n".join(mc))
        written.append(pmc)
        mon_mod_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_Mon{ci}")

    barrel_mon = [HEADER] + [f"import {imp}" for imp in mon_mod_imps] + [""]
    p_mon = out_dir / f"BaseCert{tag}_Mon.lean"
    _write(p_mon, "\n".join(barrel_mon))
    written.append(p_mon)

    # 3d. Per-target files: BaseCert{tag}_{tname}_{Coeffs*_Raw, Raw, .lean}!
    def _target_spec(tname: str, W_cm: int, M_ev: int):
        """Return (targZ, targMF, targTab_expr, targTCert, mapTarg_proof, final_stmt_lhs, final_rhs_T_expr, cancel_code)."""
        K_ev = M_ev + 1
        if tname == "phi":
            # phiS * E4^3 = val * E4^2 * E6  =>  phiMF * E4 = (val / d_eig) * E6!
            return (
                f"phiS{tag}Z * cmE4_3Z_{tag}",
                f"ModularForm.mcast (by norm_num) ((({d_eig} : ℂ) • phi{tag}MF).mul cmE4_3MF_{tag})",
                f"mulT {K_ev} phiS{tag}_tab cmE4_3_{tag}_tab",
                f"(tcert_mono tcert_phiS{tag}Z (by omega)).mul (tcert_mono tcert_cmE4_3_{tag} (by omega))",
                f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_phiS{tag}Z, map_cmE4_3Z_{tag}]",
                f"phi{tag}MF τ₁ * ModularForm.E₄ τ₁",
                f"ModularForm.E₆ τ₁",
                "phi",
            )
        if not is_sqrt and kD == 4:
            if tname in ("F", "G"):
                base_n = f"D{tag}" if tname == "F" else f"A{tag}"
                return (
                    f"{base_n}Z * cmE4E6Z_{tag}",
                    f"ModularForm.mcast (by norm_num) ({base_n}MF.mul cmE4E6MF_{tag})",
                    f"mulT {K_ev} {base_n}_tab cmE4E6_{tag}_tab",
                    f"(tcert_mono tcert_{base_n}Z (by omega)).mul (tcert_mono tcert_cmE4E6_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_{base_n}Z, map_cmE4E6Z_{tag}]",
                    f"{base_n}MF τ₁",
                    f"ModularForm.E₄ τ₁",
                    "cancel_e4e6",
                )
            # h (wt 10): h * E4 = val * E4^2 * E6 => h = val * (E4 * E6)
            return (
                f"hD{tag}Z * e4Z",
                f"ModularForm.mcast (by norm_num) (h{tag}MF.mul (e4Form {N}))",
                f"mulT {K_ev} hD{tag}_tab e4Tab{N}",
                f"(tcert_mono tcert_hD{tag}Z (by omega)).mul (tcert_mono tcert_e4_{N} (by omega))",
                f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, ← h{tag}Z_eq, map_h{tag}Z, map_e4Z {N}]" if False else f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_h{tag}Z, map_e4Z {N}]",
                f"h{tag}MF τ₁",
                f"(ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁)",
                "cancel_e4",
            )
        if not is_sqrt and kD == 2:
            if tname in ("F", "G"):
                base_n = f"D{tag}" if tname == "F" else f"A{tag}"
                return (
                    f"{base_n}Z * cmE4_3Z_{tag}",
                    f"ModularForm.mcast (by norm_num) ({base_n}MF.mul cmE4_3MF_{tag})",
                    f"mulT {K_ev} {base_n}_tab cmE4_3_{tag}_tab",
                    f"(tcert_mono tcert_{base_n}Z (by omega)).mul (tcert_mono tcert_cmE4_3_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_{base_n}Z, map_cmE4_3Z_{tag}]",
                    f"{base_n}MF τ₁ * ModularForm.E₄ τ₁",
                    f"ModularForm.E₆ τ₁",
                    "cancel_e4_2",
                )
            # h (wt 6): h * E4^2 = val * E4^2 * E6 => h = val * E6
            return (
                f"hD{tag}Z * cmE4_2Z_{tag}",
                f"ModularForm.mcast (by norm_num) (h{tag}MF.mul cmE4_2MF_{tag})",
                f"mulT {K_ev} hD{tag}_tab cmE4_2_{tag}_tab",
                f"(tcert_mono tcert_hD{tag}Z (by omega)).mul (tcert_mono tcert_cmE4_2_{tag} (by omega))",
                f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_h{tag}Z, map_cmE4_2Z_{tag}]",
                f"h{tag}MF τ₁",
                f"ModularForm.E₆ τ₁",
                "cancel_e4_2_direct",
            )
        if is_sqrt and kD == 2:
            if tname == "D":
                return (
                    f"D{tag}Z * cmE4_3Z_{tag}",
                    f"ModularForm.mcast (by norm_num) (D{tag}MF.mul cmE4_3MF_{tag})",
                    f"mulT {K_ev} D{tag}_tab cmE4_3_{tag}_tab",
                    f"(tcert_mono tcert_D{tag}Z (by omega)).mul (tcert_mono tcert_cmE4_3_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_D{tag}Z, map_cmE4_3Z_{tag}]",
                    f"D{tag}MF τ₁ * ModularForm.E₄ τ₁",
                    f"ModularForm.E₆ τ₁",
                    "cancel_e4_2",
                )
            if tname == "A":
                return (
                    f"A{tag}Z * cmE4E6Z_{tag}",
                    f"ModularForm.mcast (by norm_num) (A{tag}MF.mul cmE4E6MF_{tag})",
                    f"mulT {K_ev} A{tag}_tab cmE4E6_{tag}_tab",
                    f"(tcert_mono tcert_A{tag}Z (by omega)).mul (tcert_mono tcert_cmE4E6_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_A{tag}Z, map_cmE4E6Z_{tag}]",
                    f"A{tag}MF τ₁",
                    f"ModularForm.E₄ τ₁",
                    "cancel_e4e6",
                )
            # hD (wt 8): hD * E6 = val * E4^2 * E6 => hD = val * E4^2
            return (
                f"hD{tag}Z * e6Z",
                f"ModularForm.mcast (by norm_num) (hD{tag}MF.mul (e6Form {N}))",
                f"mulT {K_ev} hD{tag}_tab e6Tab{N}",
                f"(tcert_mono tcert_hD{tag}Z (by omega)).mul (tcert_mono tcert_e6_{N} (by omega))",
                f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_hD{tag}Z, map_e6Z {N}]",
                f"hD{tag}MF τ₁",
                f"ModularForm.E₄ τ₁ ^ 2",
                "cancel_e6",
            )
        if is_sqrt and kD == 4:
            if tname == "D":
                return (
                    f"D{tag}Z * cmE4E6Z_{tag}",
                    f"ModularForm.mcast (by norm_num) (D{tag}MF.mul cmE4E6MF_{tag})",
                    f"mulT {K_ev} D{tag}_tab cmE4E6_{tag}_tab",
                    f"(tcert_mono tcert_D{tag}Z (by omega)).mul (tcert_mono tcert_cmE4E6_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_D{tag}Z, map_cmE4E6Z_{tag}]",
                    f"D{tag}MF τ₁",
                    f"ModularForm.E₄ τ₁",
                    "cancel_e4e6",
                )
            if tname == "A":
                return (
                    f"A{tag}Z * e6Z",
                    f"ModularForm.mcast (by norm_num) (A{tag}MF.mul (e6Form {N}))",
                    f"mulT {K_ev} A{tag}_tab e6Tab{N}",
                    f"(tcert_mono tcert_A{tag}Z (by omega)).mul (tcert_mono tcert_e6_{N} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_A{tag}Z, map_e6Z {N}]",
                    f"A{tag}MF τ₁",
                    f"ModularForm.E₄ τ₁ ^ 2",
                    "cancel_e6",
                )
            # hD (wt 14): direct!
            return (
                f"hD{tag}Z",
                f"hD{tag}MF",
                f"hD{tag}_tab",
                f"(tcert_mono tcert_hD{tag}Z (by omega))",
                f"exact map_hD{tag}Z",
                f"hD{tag}MF τ₁",
                f"(ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁)",
                "direct14",
            )
        if is_sqrt and kD == 6:
            if tname == "D":
                return (
                    f"D{tag}Z * cmE4_2Z_{tag}",
                    f"ModularForm.mcast (by norm_num) (D{tag}MF.mul cmE4_2MF_{tag})",
                    f"mulT {K_ev} D{tag}_tab cmE4_2_{tag}_tab",
                    f"(tcert_mono tcert_D{tag}Z (by omega)).mul (tcert_mono tcert_cmE4_2_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_D{tag}Z, map_cmE4_2Z_{tag}]",
                    f"D{tag}MF τ₁",
                    f"ModularForm.E₆ τ₁",
                    "cancel_e4_2_direct",
                )
            if tname == "A":
                # A (wt 12) * E4^2 = val_raw * E4^2 * E6^2 => A = val_raw * E6^2 = (val_raw*(j0-1728)/j0) * E4^3!
                return (
                    f"A{tag}Z * cmE4_2Z_{tag}",
                    f"ModularForm.mcast (by norm_num) (A{tag}MF.mul cmE4_2MF_{tag})",
                    f"mulT {K_ev} A{tag}_tab cmE4_2_{tag}_tab",
                    f"(tcert_mono tcert_A{tag}Z (by omega)).mul (tcert_mono tcert_cmE4_2_{tag} (by omega))",
                    f"rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_A{tag}Z, map_cmE4_2Z_{tag}]",
                    f"A{tag}MF τ₁",
                    f"ModularForm.E₆ τ₁ ^ 2",
                    "cancel_e4_2_wt20",
                )
            # hD (wt 20): direct!
            return (
                f"hD{tag}Z",
                f"hD{tag}MF",
                f"hD{tag}_tab",
                f"(tcert_mono tcert_hD{tag}Z (by omega))",
                f"exact map_hD{tag}Z",
                f"hD{tag}MF τ₁",
                f"(ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁ ^ 2)",
                "direct20",
            )
        raise ValueError((tname, is_sqrt, kD))

    target_mod_imps: List[str] = []
    for tname, ev in evals.items():
        W_cm = ev["W_cm"]
        M_ev = ev["M"]
        K_ev = M_ev + 1
        M_sturm_cm = common.sturm_bound(N, W_cm)
        Dcm, c0cm, c1cm = ev["D_cm"], ev["c0"], ev["c1"]
        t1, t2, t3 = ev["t1"], ev["t2"], ev["t3"]
        a_specs = [
            ("A10", W_cm - 4, t1, ev["cA10"]),
            ("A11", W_cm - 4, t1, ev["cA11"]),
            ("A20", W_cm - 6, t2, ev["cA20"]),
            ("A21", W_cm - 6, t2, ev["cA21"]),
            ("A30", W_cm - 12, t3, ev["cA30"]),
            ("A31", W_cm - 12, t3, ev["cA31"]),
        ]
        # 1) Coeffs raw (scalar-once, zero imports!)
        scalars_t: List[Tuple[str, int]] = [
            (f"Dcm{tag}_{tname}", Dcm),
            (f"c0cm{tag}_{tname}", c0cm),
            (f"c1cm{tag}_{tname}", c1cm),
        ]
        nz_by_a: Dict[str, List[Tuple[int, int]]] = {}
        for anm, _, tgs, cs in a_specs:
            nz = [(c, i) for i, c in enumerate(cs) if c != 0]
            nz_by_a[anm] = nz
            for idx_s, (c, _) in enumerate(nz):
                scalars_t.append((f"c{anm}_{tag}_{tname}_{idx_s}", c))
        cp, c_imps = _emit_coeffs_raw(out_dir, N, f"BaseCert{tag}_{tname}", scalars_t, nonzero_names=[f"Dcm{tag}_{tname}"])
        written.extend(cp)

        # 2) BaseCert{tag}_{tname}_Tabs_Raw.lean + _Re_Raw.lean + _Im_Raw.lean
        #    Uses factored (e4 - p40*e4N) / (e6 - p60*e6N) + PolyTruncFast.checkPolyZeroKronFast
        #    so every cmA*_tab is evaluated AT MOST ONCE per file (never in boundPoly, never twice!).
        targZ, targMF, targTab, targTC, mapTarg, lhs_stmt, rhs_T, cancel_kind = _target_spec(tname, W_cm, M_ev)
        T_tab = f"cmE42E6_{tag}_tab" if W_cm == 14 else f"cmE42E62_{tag}_tab"
        T_z = f"cmE42E6Z_{tag}" if W_cm == 14 else f"cmE42E62Z_{tag}"
        T_mf = f"cmE42E6MF_{tag}" if W_cm == 14 else f"cmE42E62MF_{tag}"
        T_tc = f"tcert_cmE42E6_{tag}" if W_cm == 14 else f"tcert_cmE42E62_{tag}"
        T_map = f"map_cmE42E6Z_{tag}" if W_cm == 14 else f"map_cmE42E62Z_{tag}"

        tab_rl = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
            f"import TauTrack.Level{N}.X0{tag}_Raw",
            f"import TauTrack.Level{N}.EtaCert{N}_Raw",
            f"import TauTrack.Level{N}.BaseCert{tag}_Ref_Raw",
        ]
        for imp in mon_raw_imps + c_imps:
            tab_rl.append(f"import {imp}")
        tab_rl.extend([
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
            "",
            f"namespace TauTrack.Level{N}",
            "",
        ])

        ch_by_a: Dict[str, List[Tuple[str, List[Tuple[int, int, int]]]]] = {}
        for anm, _, tgs, _ in a_specs:
            nz = nz_by_a[anm]
            if not nz:
                ch_by_a[anm] = []
                tab_rl.append(f"def cm{anm}_{tag}_{tname}_tab : List Int := []")
                tab_rl.append(f"def cm{anm}_{tag}_{tname}_bexpr : PolyExpr := PolyExpr.leaf []")
                tab_rl.append(f"theorem cm{anm}_{tag}_{tname}_bexpr_eq : evalPolyT {K_ev} cm{anm}_{tag}_{tname}_bexpr = cm{anm}_{tag}_{tname}_tab := rfl")
            else:
                CHUNK = 25
                chs = []
                for ci in range(0, len(nz), CHUNK):
                    sub = [(idx_s, c, bi) for idx_s, (c, bi) in enumerate(nz[ci : ci + CHUNK], start=ci)]
                    cname = f"cm{anm}_{tag}_{tname}_ch{ci // CHUNK}"
                    chs.append((cname, sub))
                    ex = "[]"
                    bex = "PolyExpr.leaf []"
                    for idx_s, _, bi in reversed(sub):
                        mi = mon_idx[_norm_tag(tgs[bi])]
                        ex = f"addScaleT c{anm}_{tag}_{tname}_{idx_s} {K_ev} cmMon{tag}_{mi} ({ex})"
                        bex = f"PolyExpr.addScale c{anm}_{tag}_{tname}_{idx_s} (PolyExpr.leaf cmMon{tag}_{mi}) ({bex})"
                    tab_rl.append(f"def {cname}_tab : List Int := {ex}")
                    tab_rl.append(f"def {cname}_bexpr : PolyExpr := {bex}")
                    tab_rl.append(f"theorem {cname}_bexpr_eq : evalPolyT {K_ev} {cname}_bexpr = {cname}_tab := rfl")
                ch_by_a[anm] = chs
                tab_rl.append(f"def cm{anm}_{tag}_{tname}_tab : List Int := {_fold_tree([f'{c[0]}_tab' for c in chs], lambda a, b: f'addT {K_ev} ({a}) ({b})')}")
                tab_rl.append(f"def cm{anm}_{tag}_{tname}_bexpr : PolyExpr := {_fold_tree([f'{c[0]}_bexpr' for c in chs], lambda a, b: f'PolyExpr.add ({a}) ({b})')}")
                if len(chs) == 1:
                    tab_rl.append(f"theorem cm{anm}_{tag}_{tname}_bexpr_eq : evalPolyT {K_ev} cm{anm}_{tag}_{tname}_bexpr = cm{anm}_{tag}_{tname}_tab := {chs[0][0]}_bexpr_eq")
                else:
                    eqs = ", ".join(f"{c[0]}_bexpr_eq" for c in chs)
                    tab_rl.append(f"theorem cm{anm}_{tag}_{tname}_bexpr_eq : evalPolyT {K_ev} cm{anm}_{tag}_{tname}_bexpr = cm{anm}_{tag}_{tname}_tab := by")
                    tab_rl.append(f"  simp only [cm{anm}_{tag}_{tname}_bexpr, cm{anm}_{tag}_{tname}_tab, evalPolyT, {eqs}]")
            tab_rl.append("")

        tab_rl.extend([f"end TauTrack.Level{N}", ""])
        p_tabs = out_dir / f"BaseCert{tag}_{tname}_Tabs_Raw.lean"
        _write(p_tabs, "\n".join(tab_rl))
        written.append(p_tabs)

        p4_im = p40 + tK * p41
        p6_im = p60 + tK * p61
        e4_re_tab = f"subT {K_ev} e4Tab{N} (scaleT {_fmt_int_paren(p40)} {K_ev} e4NTab{N})"
        e6_re_tab = f"subT {K_ev} e6Tab{N} (scaleT {_fmt_int_paren(p60)} {K_ev} e6NTab{N})"
        e4_im_tab = f"subT {K_ev} e4Tab{N} (scaleT {_fmt_int_paren(p4_im)} {K_ev} e4NTab{N})"
        e6_im_tab = f"subT {K_ev} e6Tab{N} (scaleT {_fmt_int_paren(p6_im)} {K_ev} e6NTab{N})"
        e4_re_p = f"PolyExpr.sub (PolyExpr.leaf e4Tab{N}) (PolyExpr.scale {_fmt_int_paren(p40)} (PolyExpr.leaf e4NTab{N}))"
        e6_re_p = f"PolyExpr.sub (PolyExpr.leaf e6Tab{N}) (PolyExpr.scale {_fmt_int_paren(p60)} (PolyExpr.leaf e6NTab{N}))"
        e4_im_p = f"PolyExpr.sub (PolyExpr.leaf e4Tab{N}) (PolyExpr.scale {_fmt_int_paren(p4_im)} (PolyExpr.leaf e4NTab{N}))"
        e6_im_p = f"PolyExpr.sub (PolyExpr.leaf e6Tab{N}) (PolyExpr.scale {_fmt_int_paren(p6_im)} (PolyExpr.leaf e6NTab{N}))"

        # Factored Re equation (each cmA* appears AT MOST ONCE!):
        # Dcm * M - (c0 * T + (A10 * (E4 - p40 E4N) - (dK p41) * (A11 * E4N)) + (A20 * (E6 - p60 E6N) - (dK p61) * (A21 * E6N)) + A30 * ZDel) = 0
        re_rhs = (
            f"addT {K_ev} (addT {K_ev} (addT {K_ev} (scaleT c0cm{tag}_{tname} {K_ev} {T_tab}) "
            f"(subT {K_ev} (mulT {K_ev} cmA10_{tag}_{tname}_tab ({e4_re_tab})) "
            f"(scaleT {_fmt_int_paren(dK * p41)} {K_ev} (mulT {K_ev} cmA11_{tag}_{tname}_tab e4NTab{N})))) "
            f"(subT {K_ev} (mulT {K_ev} cmA20_{tag}_{tname}_tab ({e6_re_tab})) "
            f"(scaleT {_fmt_int_paren(dK * p61)} {K_ev} (mulT {K_ev} cmA21_{tag}_{tname}_tab e6NTab{N})))) "
            f"(mulT {K_ev} cmA30_{tag}_{tname}_tab cmZDel_{tag}_tab)"
        )
        im_rhs = (
            f"addT {K_ev} (addT {K_ev} (addT {K_ev} (scaleT c1cm{tag}_{tname} {K_ev} {T_tab}) "
            f"(subT {K_ev} (mulT {K_ev} cmA11_{tag}_{tname}_tab ({e4_im_tab})) "
            f"(scaleT {_fmt_int_paren(p41)} {K_ev} (mulT {K_ev} cmA10_{tag}_{tname}_tab e4NTab{N})))) "
            f"(subT {K_ev} (mulT {K_ev} cmA21_{tag}_{tname}_tab ({e6_im_tab})) "
            f"(scaleT {_fmt_int_paren(p61)} {K_ev} (mulT {K_ev} cmA20_{tag}_{tname}_tab e6NTab{N})))) "
            f"(mulT {K_ev} cmA31_{tag}_{tname}_tab cmZDel_{tag}_tab)"
        )
        if targTab.startswith(f"mulT {K_ev} "):
            parts_tt = targTab[len(f"mulT {K_ev} "):].split()
            assert len(parts_tt) == 2, f"Unexpected targTab: {targTab}"
            targPexpr = f"PolyExpr.mul (PolyExpr.leaf {parts_tt[0]}) (PolyExpr.leaf {parts_tt[1]})"
        else:
            targPexpr = f"PolyExpr.leaf {targTab}"

        # 2b) Chunked exact literal evaluation of each cmA* (`<= 3` chunks = `<= 75` terms per decide!)
        #     Each leaf group `G{gi}_Raw` takes ~1.2 GB / 3s; combiner `A{nm}_Raw` takes ~0.1s;
        #     then `Re_Raw` and `Im_Raw` check `checkPolyZeroKron_sound` on just 5 leaf literals (~1 GB / 1.5s)!
        a_raw_imps: List[str] = []
        rest_lines = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Tabs_Raw",
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
            "",
            f"namespace TauTrack.Level{N}",
            "",
        ]
        MAX_LEAF_CH = 3
        for anm, _, tgs, _ in a_specs:
            chs = ch_by_a[anm]
            if not chs:
                rest_lines.append(f"def cm{anm}_{tag}_{tname}_lit : List Int := []")
                rest_lines.append(
                    f"theorem cm{anm}_{tag}_{tname}_lit_ok : eqTruncT {K_ev} cm{anm}_{tag}_{tname}_tab cm{anm}_{tag}_{tname}_lit = true := eqTruncT_refl {K_ev} []"
                )
                rest_lines.append("")
                continue

            ch_sers: List[List[int]] = []
            for _, sub in chs:
                acc = [0] * K_ev
                for _, c, bi in sub:
                    ms = mon_sers[mon_idx[_norm_tag(tgs[bi])]]
                    for m in range(K_ev):
                        acc[m] += c * ms[m]
                ch_sers.append(acc)

            if len(chs) <= MAX_LEAF_CH:
                tot = [sum(s[m] for s in ch_sers) for m in range(K_ev)]
                rest_lines.append(f"def cm{anm}_{tag}_{tname}_lit : List Int := {common.fmt_list_int(tot)}")
                rest_lines.append("set_option maxRecDepth 200000 in")
                rest_lines.append(
                    f"theorem cm{anm}_{tag}_{tname}_lit_ok : eqTruncT {K_ev} cm{anm}_{tag}_{tname}_tab cm{anm}_{tag}_{tname}_lit = true := by decide +kernel"
                )
                rest_lines.append("")
            else:
                leaf_imps: List[str] = []
                leaf_counter = [0]

                def _build_tree_ok(lo: int, hi: int, is_root: bool) -> Tuple[str, List[int]]:
                    sz = hi - lo
                    if sz <= MAX_LEAF_CH:
                        gi = leaf_counter[0]
                        leaf_counter[0] += 1
                        gname = f"cm{anm}_{tag}_{tname}_g{gi}"
                        sub_names = [f"{chs[idx][0]}_tab" for idx in range(lo, hi)]
                        sub_expr = _fold_tree(sub_names, lambda a, b: f"addT {K_ev} ({a}) ({b})")
                        g_ser = [sum(ch_sers[idx][m] for idx in range(lo, hi)) for m in range(K_ev)]
                        glines = [
                            HEADER,
                            "import TauTrack.HeegnerDenom.PolyTruncPure",
                            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
                            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Tabs_Raw",
                            "",
                            "open TauTrack.HeegnerDenom.PolyTruncPure",
                            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
                            "",
                            f"namespace TauTrack.Level{N}",
                            "",
                            f"def {gname}_lit : List Int := {common.fmt_list_int(g_ser)}",
                            "set_option maxRecDepth 200000 in",
                            f"theorem {gname}_lit_ok : eqTruncT {K_ev} ({sub_expr}) {gname}_lit = true := by decide +kernel",
                            "",
                            f"end TauTrack.Level{N}",
                            "",
                        ]
                        pg = out_dir / f"BaseCert{tag}_{tname}_{anm}_G{gi}_Raw.lean"
                        _write(pg, "\n".join(glines))
                        written.append(pg)
                        leaf_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_{tname}_{anm}_G{gi}_Raw")
                        return (f"{gname}_lit_ok", g_ser)
                    mid = lo + sz // 2
                    l_pf, l_ser = _build_tree_ok(lo, mid, False)
                    r_pf, r_ser = _build_tree_ok(mid, hi, False)
                    s_ser = [l_ser[m] + r_ser[m] for m in range(K_ev)]
                    if is_root:
                        return (f"eqTruncT_addT_congr ({l_pf}) ({r_pf}) (by decide +kernel)", s_ser)
                    return (f"eqTruncT_addT_congr ({l_pf}) ({r_pf}) (eqTruncT_refl {K_ev} _)", s_ser)

                root_pf, tot_ser = _build_tree_ok(0, len(chs), True)
                alines = [
                    HEADER,
                    "import TauTrack.HeegnerDenom.PolyTruncPure",
                    "import TauTrack.PrimeLevel.PolyTruncExtraPure",
                    f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Tabs_Raw",
                ]
                for imp in leaf_imps:
                    alines.append(f"import {imp}")
                alines.extend([
                    "",
                    "open TauTrack.HeegnerDenom.PolyTruncPure",
                    "open TauTrack.PrimeLevel.PolyTruncExtraPure",
                    "",
                    f"namespace TauTrack.Level{N}",
                    "",
                    f"def cm{anm}_{tag}_{tname}_lit : List Int := {common.fmt_list_int(tot_ser)}",
                    "set_option maxRecDepth 200000 in",
                    f"theorem cm{anm}_{tag}_{tname}_lit_ok : eqTruncT {K_ev} cm{anm}_{tag}_{tname}_tab cm{anm}_{tag}_{tname}_lit = true :=",
                    f"  {root_pf}",
                    "",
                    f"end TauTrack.Level{N}",
                    "",
                ])
                pa = out_dir / f"BaseCert{tag}_{tname}_{anm}_Raw.lean"
                _write(pa, "\n".join(alines))
                written.append(pa)
                a_raw_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_{tname}_{anm}_Raw")

        rest_lines.extend([f"end TauTrack.Level{N}", ""])
        p_rest = out_dir / f"BaseCert{tag}_{tname}_ARest_Raw.lean"
        _write(p_rest, "\n".join(rest_lines))
        written.append(p_rest)
        a_raw_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_{tname}_ARest_Raw")

        def _re_pexpr_lit() -> str:
            ref = lambda a: f"PolyExpr.leaf cm{a}_{tag}_{tname}_lit"
            return (
                f"PolyExpr.sub (PolyExpr.scale Dcm{tag}_{tname} ({targPexpr})) "
                f"(PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.scale c0cm{tag}_{tname} (PolyExpr.leaf {T_tab})) "
                f"(PolyExpr.sub (PolyExpr.mul ({ref('A10')}) ({e4_re_p})) "
                f"(PolyExpr.scale {_fmt_int_paren(dK * p41)} (PolyExpr.mul ({ref('A11')}) (PolyExpr.leaf e4NTab{N}))))) "
                f"(PolyExpr.sub (PolyExpr.mul ({ref('A20')}) ({e6_re_p})) "
                f"(PolyExpr.scale {_fmt_int_paren(dK * p61)} (PolyExpr.mul ({ref('A21')}) (PolyExpr.leaf e6NTab{N}))))) "
                f"(PolyExpr.mul ({ref('A30')}) (PolyExpr.leaf cmZDel_{tag}_tab)))"
            )

        def _im_pexpr_lit() -> str:
            ref = lambda a: f"PolyExpr.leaf cm{a}_{tag}_{tname}_lit"
            return (
                f"PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.scale c1cm{tag}_{tname} (PolyExpr.leaf {T_tab})) "
                f"(PolyExpr.sub (PolyExpr.mul ({ref('A11')}) ({e4_im_p})) "
                f"(PolyExpr.scale {_fmt_int_paren(p41)} (PolyExpr.mul ({ref('A10')}) (PolyExpr.leaf e4NTab{N}))))) "
                f"(PolyExpr.sub (PolyExpr.mul ({ref('A21')}) ({e6_im_p})) "
                f"(PolyExpr.scale {_fmt_int_paren(p61)} (PolyExpr.mul ({ref('A20')}) (PolyExpr.leaf e6NTab{N}))))) "
                f"(PolyExpr.mul ({ref('A31')}) (PolyExpr.leaf cmZDel_{tag}_tab))"
            )

        re_rl = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Tabs_Raw",
        ]
        for imp in a_raw_imps:
            re_rl.append(f"import {imp}")
        re_rl.extend([
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem cm_{tag}_{tname}_re_zero : allZeroT {K_ev} (subT {K_ev} (scaleT Dcm{tag}_{tname} {K_ev} ({targTab})) ({re_rhs})) = true :=",
            f"  allZeroT_of_eqTruncT_congr",
            f"    (eqTruncT_subT_congr (eqTruncT_refl {K_ev} _)",
            f"      (eqTruncT_addT_congr",
            f"        (eqTruncT_addT_congr",
            f"          (eqTruncT_addT_congr (eqTruncT_refl {K_ev} _)",
            f"            (eqTruncT_subT_congr",
            f"              (eqTruncT_mulT_left cmA10_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"              (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA11_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _)) (eqTruncT_refl {K_ev} _))",
            f"              (eqTruncT_refl {K_ev} _))",
            f"            (eqTruncT_refl {K_ev} _))",
            f"          (eqTruncT_subT_congr",
            f"            (eqTruncT_mulT_left cmA20_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"            (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA21_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _)) (eqTruncT_refl {K_ev} _))",
            f"            (eqTruncT_refl {K_ev} _))",
            f"          (eqTruncT_refl {K_ev} _))",
            f"        (eqTruncT_mulT_left cmA30_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"        (eqTruncT_refl {K_ev} _))",
            f"      (eqTruncT_refl {K_ev} _))",
            f"    (checkPolyZeroKron_sound ({_re_pexpr_lit()}) (by decide +kernel))",
            "",
            f"end TauTrack.Level{N}",
            "",
        ])
        p_re = out_dir / f"BaseCert{tag}_{tname}_Re_Raw.lean"
        _write(p_re, "\n".join(re_rl))
        written.append(p_re)

        im_rl = [
            HEADER,
            "import TauTrack.HeegnerDenom.PolyTruncPure",
            "import TauTrack.PrimeLevel.PolyTruncExtraPure",
            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Tabs_Raw",
        ]
        for imp in a_raw_imps:
            im_rl.append(f"import {imp}")
        im_rl.extend([
            "",
            "open TauTrack.HeegnerDenom.PolyTruncPure",
            "open TauTrack.PrimeLevel.PolyTruncExtraPure",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "set_option maxRecDepth 200000 in",
            f"theorem cm_{tag}_{tname}_im_zero : allZeroT {K_ev} ({im_rhs}) = true :=",
            f"  allZeroT_of_eqTruncT_congr",
            f"    (eqTruncT_addT_congr",
            f"      (eqTruncT_addT_congr",
            f"        (eqTruncT_addT_congr (eqTruncT_refl {K_ev} _)",
            f"          (eqTruncT_subT_congr",
            f"            (eqTruncT_mulT_left cmA11_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"            (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA10_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _)) (eqTruncT_refl {K_ev} _))",
            f"            (eqTruncT_refl {K_ev} _))",
            f"          (eqTruncT_refl {K_ev} _))",
            f"        (eqTruncT_subT_congr",
            f"          (eqTruncT_mulT_left cmA21_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"          (eqTruncT_scaleT_congr (eqTruncT_mulT_left cmA20_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _)) (eqTruncT_refl {K_ev} _))",
            f"          (eqTruncT_refl {K_ev} _))",
            f"        (eqTruncT_refl {K_ev} _))",
            f"      (eqTruncT_mulT_left cmA31_{tag}_{tname}_lit_ok (eqTruncT_refl {K_ev} _))",
            f"      (eqTruncT_refl {K_ev} _))",
            f"    (checkPolyZeroKron_sound ({_im_pexpr_lit()}) (by decide +kernel))",
            "",
            f"end TauTrack.Level{N}",
            "",
        ])
        p_im = out_dir / f"BaseCert{tag}_{tname}_Im_Raw.lean"
        _write(p_im, "\n".join(im_rl))
        written.append(p_im)

        # 3) BaseCert{tag}_{tname}.lean (Sturm + eval_of_cm_ideal_wt!)
        tl = [
            HEADER,
            f"import TauTrack.Level{N}.BaseCert{tag}_Mon",
            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Re_Raw",
            f"import TauTrack.Level{N}.BaseCert{tag}_{tname}_Im_Raw",
            "",
            "open UpperHalfPlane hiding I",
            "open ModularForm PowerSeries TauCeti TauCeti.ModularForm Matrix.SpecialLinearGroup",
            "open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker",
            "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
            "open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge",
            "open TauTrack.HeegnerDenom.CmIdealFourteen TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge",
            "open scoped MatrixGroups ModularForm",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "noncomputable section",
            "",
            f"private theorem fact_prime_cm_{tag}_{tname} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
            f"attribute [local instance] fact_prime_cm_{tag}_{tname}",
            "",
            "private lemma map_C_int (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C (n : ℂ) := by",
            "  rw [PowerSeries.map_C]; simp",
            "",
        ]
        for anm, wt_a, tgs, _ in a_specs:
            chs = ch_by_a[anm]
            if not chs:
                tl.extend([
                    f"private def cm{anm}Z_{tag}_{tname} : ℤ⟦X⟧ := 0",
                    f"private def cm{anm}MF_{tag}_{tname} : ModularForm (Γ {N}) {wt_a} := 0",
                    f"private theorem map_cm{anm}Z_{tag}_{tname} : PowerSeries.map (Int.castRingHom ℂ) cm{anm}Z_{tag}_{tname} = qExpansion 1 cm{anm}MF_{tag}_{tname} := by simp only [cm{anm}Z_{tag}_{tname}, cm{anm}MF_{tag}_{tname}, map_zero]; rw [qExpansion_eq_qExpansionAt (0 : ModularForm (Γ {N}) {wt_a}), map_zero]",
                    f"private theorem tcert_cm{anm}Z_{tag}_{tname} : TCert {M_ev} cm{anm}Z_{tag}_{tname} cm{anm}_{tag}_{tname}_tab := TCert.zero {M_ev}",
                    "",
                ])
            else:
                ch_z, ch_mf = [], []
                for idx_ch, (cname, sub) in enumerate(chs):
                    zn = f"cm{anm}Z_{tag}_{tname}_ch{idx_ch}"
                    fn = f"cm{anm}MF_{tag}_{tname}_ch{idx_ch}"
                    ch_z.append(zn)
                    ch_mf.append(fn)
                    ze = "0"
                    tce = f"TCert.zero {M_ev}"
                    mf_parts = []
                    for idx_s, _, bi in reversed(sub):
                        mi = mon_idx[_norm_tag(tgs[bi])]
                        ze = f"C c{anm}_{tag}_{tname}_{idx_s} * cmMonZ{tag}_{mi} + ({ze})"
                        tce = f"TCert.addScale c{anm}_{tag}_{tname}_{idx_s} (tcert_mono tcert_cmMon{tag}_{mi} (by omega)) ({tce})"
                    for idx_s, _, bi in sub:
                        mi = mon_idx[_norm_tag(tgs[bi])]
                        mf_parts.append(f"((c{anm}_{tag}_{tname}_{idx_s} : ℤ) : ℂ) • cmMonMF{tag}_{mi}")
                    mfe = _fold_tree(mf_parts, lambda a, b: f"({a}) + ({b})")
                    tl.append(f"private def {zn} : ℤ⟦X⟧ := {ze}")
                    tl.append(f"private def {fn} : ModularForm (Γ {N}) {wt_a} := {mfe}")
                    tl.append(f"private theorem map_{zn} : PowerSeries.map (Int.castRingHom ℂ) {zn} = qExpansion 1 {fn} := by")
                    sargs = [zn, fn, "map_mul", "map_C_int", "qExpansion_smulN", "add_zero"]
                    if len(sub) > 1:
                        sargs = [zn, fn, "map_add", "map_mul", "map_C_int", "qExpansion_addN", "qExpansion_smulN", "add_zero"]
                    sargs.extend(f"map_cmMonZ{tag}_{mi}" for mi in sorted({mon_idx[_norm_tag(tgs[bi])] for _, _, bi in sub}))
                    tl.append("  simp only [" + ", ".join(sargs) + "]")
                    if len(sub) > 3:
                        tl.append("  abel")
                    tl.append(f"private theorem tcert_{zn} : TCert {M_ev} {zn} {cname}_tab := {tce}")
                    tl.append("")
                tl.append(f"private def cm{anm}Z_{tag}_{tname} : ℤ⟦X⟧ := {_fold_tree(ch_z, lambda a, b: f'({a}) + ({b})')}")
                tl.append(f"private def cm{anm}MF_{tag}_{tname} : ModularForm (Γ {N}) {wt_a} := {_fold_tree(ch_mf, lambda a, b: f'({a}) + ({b})')}")
                tl.append(f"private theorem map_cm{anm}Z_{tag}_{tname} : PowerSeries.map (Int.castRingHom ℂ) cm{anm}Z_{tag}_{tname} = qExpansion 1 cm{anm}MF_{tag}_{tname} := by")
                if len(ch_z) > 1:
                    tl.append(f"  simp only [cm{anm}Z_{tag}_{tname}, cm{anm}MF_{tag}_{tname}, map_add, qExpansion_addN, " + ", ".join(f"map_{zn}" for zn in ch_z) + "]")
                else:
                    tl.append(f"  exact map_{ch_z[0]}")
                tl.append(f"private theorem tcert_cm{anm}Z_{tag}_{tname} : TCert {M_ev} cm{anm}Z_{tag}_{tname} cm{anm}_{tag}_{tname}_tab := {_fold_tree([f'tcert_{zn}' for zn in ch_z], lambda a, b: f'({a}).add ({b})')}")
                tl.append("")

        # Re & Im Sturm proofs in M_{W_cm}(Γ₀(N))
        tl.extend([
            f"private def targZ_{tag}_{tname} : ℤ⟦X⟧ := {targZ}",
            f"private def targMF_{tag}_{tname} : ModularForm (Γ {N}) {W_cm} := {targMF}",
            f"private theorem map_targZ_{tag}_{tname} : PowerSeries.map (Int.castRingHom ℂ) targZ_{tag}_{tname} = qExpansion 1 targMF_{tag}_{tname} := by",
            f"  dsimp only [targZ_{tag}_{tname}, targMF_{tag}_{tname}]; {mapTarg}",
            f"private theorem tcert_targZ_{tag}_{tname} : TCert {M_ev} targZ_{tag}_{tname} ({targTab}) := {targTC}",
            "",
            f"private def reLhsMF_{tag}_{tname} : ModularForm (Γ {N}) {W_cm} := ((Dcm{tag}_{tname} : ℤ) : ℂ) • targMF_{tag}_{tname}",
            f"private def reRhsMF_{tag}_{tname} : ModularForm (Γ {N}) {W_cm} :=",
            f"  ((c0cm{tag}_{tname} : ℤ) : ℂ) • {T_mf} +",
            f"  (ModularForm.mcast (by norm_num) (cmA10MF_{tag}_{tname}.mul (e4Form {N} - (({_fmt_int_paren(p40)} : ℤ) : ℂ) • e4NForm {N})) -",
            f"    (({_fmt_int_paren(dK * p41)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (cmA11MF_{tag}_{tname}.mul (e4NForm {N}))) +",
            f"  (ModularForm.mcast (by norm_num) (cmA20MF_{tag}_{tname}.mul (e6Form {N} - (({_fmt_int_paren(p60)} : ℤ) : ℂ) • e6NForm {N})) -",
            f"    (({_fmt_int_paren(dK * p61)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (cmA21MF_{tag}_{tname}.mul (e6NForm {N}))) +",
            f"  ModularForm.mcast (by norm_num) (cmA30MF_{tag}_{tname}.mul cmZDelMF_{tag})",
            "",
            f"private def imRhsMF_{tag}_{tname} : ModularForm (Γ {N}) {W_cm} :=",
            f"  ((c1cm{tag}_{tname} : ℤ) : ℂ) • {T_mf} +",
            f"  (ModularForm.mcast (by norm_num) (cmA11MF_{tag}_{tname}.mul (e4Form {N} - (({_fmt_int_paren(p4_im)} : ℤ) : ℂ) • e4NForm {N})) -",
            f"    (({_fmt_int_paren(p41)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (cmA10MF_{tag}_{tname}.mul (e4NForm {N}))) +",
            f"  (ModularForm.mcast (by norm_num) (cmA21MF_{tag}_{tname}.mul (e6Form {N} - (({_fmt_int_paren(p6_im)} : ℤ) : ℂ) • e6NForm {N})) -",
            f"    (({_fmt_int_paren(p61)} : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (cmA20MF_{tag}_{tname}.mul (e6NForm {N}))) +",
            f"  ModularForm.mcast (by norm_num) (cmA31MF_{tag}_{tname}.mul cmZDelMF_{tag})",
            "",
            f"private theorem re_sturm_{tag}_{tname} : reLhsMF_{tag}_{tname} = reRhsMF_{tag}_{tname} := by",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_ev} := le_trans (by simpa using hi) (by norm_num)",
            f"  have htc : TCert {M_ev} (C Dcm{tag}_{tname} * targZ_{tag}_{tname} - (",
            f"      C c0cm{tag}_{tname} * {T_z} +",
            f"      (cmA10Z_{tag}_{tname} * (e4Z - C {_fmt_int_paren(p40)} * e4NZ {N}) - C {_fmt_int_paren(dK * p41)} * (cmA11Z_{tag}_{tname} * e4NZ {N})) +",
            f"      (cmA20Z_{tag}_{tname} * (e6Z - C {_fmt_int_paren(p60)} * e6NZ {N}) - C {_fmt_int_paren(dK * p61)} * (cmA21Z_{tag}_{tname} * e6NZ {N})) +",
            f"      cmA30Z_{tag}_{tname} * cmZDelZ_{tag})) _ :=",
            f"    (tcert_targZ_{tag}_{tname}.C_mul Dcm{tag}_{tname}).sub (",
            f"      (((({T_tc} |> fun t ↦ tcert_mono t (by omega)).C_mul c0cm{tag}_{tname}).add",
            f"        ((tcert_cmA10Z_{tag}_{tname}.mul ((tcert_mono tcert_e4_{N} (by omega)).sub ((tcert_mono tcert_e4N_{N} (by omega)).C_mul {_fmt_int_paren(p40)}))).sub",
            f"          ((tcert_cmA11Z_{tag}_{tname}.mul (tcert_mono tcert_e4N_{N} (by omega))).C_mul {_fmt_int_paren(dK * p41)}))).add",
            f"        ((tcert_cmA20Z_{tag}_{tname}.mul ((tcert_mono tcert_e6_{N} (by omega)).sub ((tcert_mono tcert_e6N_{N} (by omega)).C_mul {_fmt_int_paren(p60)}))).sub",
            f"          ((tcert_cmA21Z_{tag}_{tname}.mul (tcert_mono tcert_e6N_{N} (by omega))).C_mul {_fmt_int_paren(dK * p61)}))).add",
            f"        (tcert_cmA30Z_{tag}_{tname}.mul (tcert_mono tcert_cmZDel_{tag} (by omega))))",
            f"  have hz := htc.coeff_eq_zero cm_{tag}_{tname}_re_zero i hiM",
            "  rw [map_sub, sub_eq_zero] at hz",
            f"  have hL : qExpansion 1 reLhsMF_{tag}_{tname} = PowerSeries.map (Int.castRingHom ℂ) (C Dcm{tag}_{tname} * targZ_{tag}_{tname}) := by",
            f"    rw [reLhsMF_{tag}_{tname}, qExpansion_smulN, ← map_targZ_{tag}_{tname}, map_mul, map_C_int]",
            f"  have hR : qExpansion 1 reRhsMF_{tag}_{tname} = PowerSeries.map (Int.castRingHom ℂ) (",
            f"      C c0cm{tag}_{tname} * {T_z} +",
            f"      (cmA10Z_{tag}_{tname} * (e4Z - C {_fmt_int_paren(p40)} * e4NZ {N}) - C {_fmt_int_paren(dK * p41)} * (cmA11Z_{tag}_{tname} * e4NZ {N})) +",
            f"      (cmA20Z_{tag}_{tname} * (e6Z - C {_fmt_int_paren(p60)} * e6NZ {N}) - C {_fmt_int_paren(dK * p61)} * (cmA21Z_{tag}_{tname} * e6NZ {N})) +",
            f"      cmA30Z_{tag}_{tname} * cmZDelZ_{tag}) := by",
            f"    simp only [reRhsMF_{tag}_{tname}, qExpansion_addN, qExpansion_subN, qExpansion_smulN, qExpansion_mul', ModularForm.qExpansion_mcast,",
            f"      map_add, map_sub, map_mul, map_C_int,",
            f"      {T_map}, map_cmA10Z_{tag}_{tname}, map_cmA11Z_{tag}_{tname}, map_cmA20Z_{tag}_{tname}, map_cmA21Z_{tag}_{tname}, map_cmA30Z_{tag}_{tname},",
            f"      map_e4Z {N}, map_e4NZ {N}, map_e6Z {N}, map_e6NZ {N}, map_cmZDelZ_{tag}]",
            "  rw [hw, hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map, hz]",
            "",
            f"private theorem im_sturm_{tag}_{tname} : (0 : ModularForm (Γ {N}) {W_cm}) = imRhsMF_{tag}_{tname} := by",
            f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
            "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
            f"  rw [card_quotient_Γ prime_{N}] at hi",
            f"  have hiM : i ≤ {M_ev} := le_trans (by simpa using hi) (by norm_num)",
            f"  have htc : TCert {M_ev} (",
            f"      C c1cm{tag}_{tname} * {T_z} +",
            f"      (cmA11Z_{tag}_{tname} * (e4Z - C {_fmt_int_paren(p4_im)} * e4NZ {N}) - C {_fmt_int_paren(p41)} * (cmA10Z_{tag}_{tname} * e4NZ {N})) +",
            f"      (cmA21Z_{tag}_{tname} * (e6Z - C {_fmt_int_paren(p6_im)} * e6NZ {N}) - C {_fmt_int_paren(p61)} * (cmA20Z_{tag}_{tname} * e6NZ {N})) +",
            f"      cmA31Z_{tag}_{tname} * cmZDelZ_{tag}) _ :=",
            f"    (((({T_tc} |> fun t ↦ tcert_mono t (by omega)).C_mul c1cm{tag}_{tname}).add",
            f"      ((tcert_cmA11Z_{tag}_{tname}.mul ((tcert_mono tcert_e4_{N} (by omega)).sub ((tcert_mono tcert_e4N_{N} (by omega)).C_mul {_fmt_int_paren(p4_im)}))).sub",
            f"        ((tcert_cmA10Z_{tag}_{tname}.mul (tcert_mono tcert_e4N_{N} (by omega))).C_mul {_fmt_int_paren(p41)}))).add",
            f"      ((tcert_cmA21Z_{tag}_{tname}.mul ((tcert_mono tcert_e6_{N} (by omega)).sub ((tcert_mono tcert_e6N_{N} (by omega)).C_mul {_fmt_int_paren(p6_im)}))).sub",
            f"        ((tcert_cmA20Z_{tag}_{tname}.mul (tcert_mono tcert_e6N_{N} (by omega))).C_mul {_fmt_int_paren(p61)}))).add",
            f"      (tcert_cmA31Z_{tag}_{tname}.mul (tcert_mono tcert_cmZDel_{tag} (by omega)))",
            f"  have hz := htc.coeff_eq_zero cm_{tag}_{tname}_im_zero i hiM",
            f"  have hR : qExpansion 1 imRhsMF_{tag}_{tname} = PowerSeries.map (Int.castRingHom ℂ) (",
            f"      C c1cm{tag}_{tname} * {T_z} +",
            f"      (cmA11Z_{tag}_{tname} * (e4Z - C {_fmt_int_paren(p4_im)} * e4NZ {N}) - C {_fmt_int_paren(p41)} * (cmA10Z_{tag}_{tname} * e4NZ {N})) +",
            f"      (cmA21Z_{tag}_{tname} * (e6Z - C {_fmt_int_paren(p6_im)} * e6NZ {N}) - C {_fmt_int_paren(p61)} * (cmA20Z_{tag}_{tname} * e6NZ {N})) +",
            f"      cmA31Z_{tag}_{tname} * cmZDelZ_{tag}) := by",
            f"    simp only [imRhsMF_{tag}_{tname}, qExpansion_addN, qExpansion_subN, qExpansion_smulN, qExpansion_mul', ModularForm.qExpansion_mcast,",
            f"      map_add, map_sub, map_mul, map_C_int,",
            f"      {T_map}, map_cmA10Z_{tag}_{tname}, map_cmA11Z_{tag}_{tname}, map_cmA20Z_{tag}_{tname}, map_cmA21Z_{tag}_{tname}, map_cmA31Z_{tag}_{tname},",
            f"      map_e4Z {N}, map_e4NZ {N}, map_e6Z {N}, map_e6NZ {N}, map_cmZDelZ_{tag}]",
            f"  rw [hw, qExpansion_eq_qExpansionAt (0 : ModularForm (Γ {N}) {W_cm}), map_zero, hR, map_zero, PowerSeries.coeff_map, hz]; simp",
            "",
        ])

        # Exact reduced value in Q(omega) for cm_eval_{tag}_{tname}
        val_raw = ev["val_K"]
        val_out = (val_raw[0] / d_eig, val_raw[1] / d_eig) if tname == "phi" else val_raw
        q0_out, q1_out = val_out
        # Check exact integer equality c0 / Dcm == q0_out (* d_eig if phi) and c1 / Dcm == q1_out (* d_eig if phi) via decide!
        scale_fac = d_eig if tname == "phi" else 1
        tl.extend([
            f"private theorem val_re_{tag}_{tname} : c0cm{tag}_{tname} * {q0_out.denominator} = ({q0_out.numerator * scale_fac}) * Dcm{tag}_{tname} := by decide",
            f"private theorem val_im_{tag}_{tname} : c1cm{tag}_{tname} * {q1_out.denominator} = ({q1_out.numerator * scale_fac}) * Dcm{tag}_{tname} := by decide",
            "",
            f"theorem cm_eval_{tag}_{tname} {{τ₀ τ₁ : ℍ}} {{γ₁ γ_N : SL(2, ℤ)}}",
            "    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL " + str(N) + " • τ₁ = γ_N • τ₀)",
            "    {πC ωC : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)",
            f"    (hπ4 : πC ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ωC)",
            f"    (hπ6 : πC ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ωC)",
            f"    (hω_sq : ωC ^ 2 = ({_fmt_int_paren(dK)} : ℂ) + ({_fmt_int_paren(tK)} : ℂ) * ωC)",
            f"    (hj : j τ₁ = ({_fmt_int_paren(j0)} : ℂ)) :",
            f"    {lhs_stmt} = (({_fmt_rat_bare(q0_out)} : ℂ) + ({_fmt_rat_bare(q1_out)} : ℂ) * ωC) * {rhs_T} := by",
            f"  have hDne : ((Dcm{tag}_{tname} : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr Dcm{tag}_{tname}_ne_zero",
            f"  have hre0 := congrFun (congrArg DFunLike.coe re_sturm_{tag}_{tname}) τ₁",
            f"  have him0 := congrFun (congrArg DFunLike.coe im_sturm_{tag}_{tname}) τ₁",
            f"  have hev := eval_of_cm_ideal_wt h1 hN hDne hπ hπ4 hπ6 hω_sq hj",
            f"    (c₀ := ((c0cm{tag}_{tname} : ℤ) : ℂ)) (c₁ := ((c1cm{tag}_{tname} : ℤ) : ℂ))",
            f"    (M := targMF_{tag}_{tname} τ₁) (T := {T_mf} τ₁)",
            f"    (A₁₀ := cmA10MF_{tag}_{tname} τ₁) (A₁₁ := cmA11MF_{tag}_{tname} τ₁)",
            f"    (A₂₀ := cmA20MF_{tag}_{tname} τ₁) (A₂₁ := cmA21MF_{tag}_{tname} τ₁)",
            f"    (A₃₀ := cmA30MF_{tag}_{tname} τ₁) (A₃₁ := cmA31MF_{tag}_{tname} τ₁)",
            f"    (by simp only [reLhsMF_{tag}_{tname}, reRhsMF_{tag}_{tname}, cmZDelMF_{tag}, cmE4_3MF_{tag}, cmE4_2MF_{tag},",
            "        FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,",
            "        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply] at hre0; linear_combination hre0)",
            f"    (by simp only [imRhsMF_{tag}_{tname}, cmZDelMF_{tag}, cmE4_3MF_{tag}, cmE4_2MF_{tag},",
            "        FunLike.coe_zero, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ModularForm.coe_mul, ModularForm.mcast_apply,",
            "        Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, deltaFormN_apply] at him0; linear_combination him0)",
            f"  have hq0 : ((c0cm{tag}_{tname} : ℤ) : ℂ) / ((Dcm{tag}_{tname} : ℤ) : ℂ) = ({scale_fac} : ℂ) * ({_fmt_rat_bare(q0_out)} : ℂ) := by",
            f"    have h := congrArg (Int.cast (R := ℂ)) val_re_{tag}_{tname}; push_cast at h; field_simp [hDne]; linear_combination h",
            f"  have hq1 : ((c1cm{tag}_{tname} : ℤ) : ℂ) / ((Dcm{tag}_{tname} : ℤ) : ℂ) = ({scale_fac} : ℂ) * ({_fmt_rat_bare(q1_out)} : ℂ) := by",
            f"    have h := congrArg (Int.cast (R := ℂ)) val_im_{tag}_{tname}; push_cast at h; field_simp [hDne]; linear_combination h",
            f"  have hrat : (((c0cm{tag}_{tname} : ℤ) : ℂ) + ((c1cm{tag}_{tname} : ℤ) : ℂ) * ωC) / ((Dcm{tag}_{tname} : ℤ) : ℂ) =",
            f"      ({scale_fac} : ℂ) * (({_fmt_rat_bare(q0_out)} : ℂ) + ({_fmt_rat_bare(q1_out)} : ℂ) * ωC) := by",
            "    rw [add_div, mul_div_right_comm, hq0, hq1]; ring",
            "  rw [hrat] at hev",
            f"  have hE4 : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj (by norm_num)",
            f"  have hE6 : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj (by norm_num)",
        ])
        if cancel_kind == "phi":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE4_3MF_{tag}, cmE4_2MF_{tag}, cmE42E6MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, FunLike.coe_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, e4Form_apply, e6Form_apply] at hev",
                f"  have hd0 : ({d_eig} : ℂ) ≠ 0 := by norm_num",
                "  apply mul_right_cancel₀ (mul_ne_zero hd0 (pow_ne_zero 2 hE4)); linear_combination hev",
            ])
        elif cancel_kind == "cancel_e4e6":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE4E6MF_{tag}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ (mul_ne_zero hE4 hE6); linear_combination hev",
            ])
        elif cancel_kind == "cancel_e4":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ hE4; linear_combination hev",
            ])
        elif cancel_kind == "cancel_e4_2":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE4_3MF_{tag}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination hev",
            ])
        elif cancel_kind == "cancel_e4_2_direct":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination hev",
            ])
        elif cancel_kind == "cancel_e6":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ hE6; linear_combination hev",
            ])
        elif cancel_kind == "direct14":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  linear_combination hev",
            ])
        elif cancel_kind == "cancel_e4_2_wt20":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E62MF_{tag}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  apply mul_right_cancel₀ (pow_ne_zero 2 hE4); linear_combination hev",
            ])
        elif cancel_kind == "direct20":
            tl.extend([
                f"  simp only [targMF_{tag}_{tname}, cmE42E62MF_{tag}, cmE42E6MF_{tag}, cmE4_2MF_{tag}, ModularForm.mcast_apply,",
                "    ModularForm.coe_mul, Pi.mul_apply, e4Form_apply, e6Form_apply] at hev",
                "  linear_combination hev",
            ])

        tl.extend(["", "end", "", f"end TauTrack.Level{N}", ""])
        pt = out_dir / f"BaseCert{tag}_{tname}.lean"
        _write(pt, "\n".join(tl))
        written.append(pt)
        target_mod_imps.append(f"TauTrack.Level{N}.BaseCert{tag}_{tname}")

    # 3e. Thin barrel BaseCert{tag}.lean
    barrel = [HEADER] + [f"import {imp}" for imp in target_mod_imps] + [""]
    pb = out_dir / f"BaseCert{tag}.lean"
    _write(pb, "\n".join(barrel))
    written.append(pb)
    return written


# ---------------------------------------------------------------------------
# 4. BasePoint{tag}.lean (supports Kneg2, Kneg7, Kneg19 and all 5 chart shapes!)
# ---------------------------------------------------------------------------

def emit_basepoint(
    out_dir: Path,
    spec: reg.T018Spec,
    mod_data: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    kD = spec.kD
    is_sqrt = mod_data["is_sqrt"]
    cm = mod_data["cm"]
    cm_eval = mod_data["cm_eval"]
    K = spec.cm_field
    j0 = cm["j0"]
    b_cm = cm["b_cm"]
    pa, pb = cm["pi"]
    p40, p41 = cm_eval["pi4"]
    p60, p61 = cm_eval["pi6"]
    dK, tK = cm_eval["dK"], cm_eval["tK"]
    g1 = cm["gamma1"]
    gN = cm["gamma_N"]
    gJ = cm["gamma_J"]
    pj, qj = gJ[0]
    rj_N, sj = gJ[1]

    d0 = cm_eval["d0"]
    a0 = cm_eval["a0"]
    phi0 = cm_eval["phi0"]
    h0 = cm_eval["h0"]
    xK = cm_eval["xK"]
    yK = cm_eval["yK"]

    if K == "Kneg2":
        split_imp = "import TauTrack.HeegnerBridge.Instances.SplitNeg2"
        fact_K = "TauTrack.Index11.fact_neg2"
        gal_K = "TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2"
        finrank_K, hdiscr_K, hCl_K = "finrank_Kneg2", "hdiscr_Kneg2", "hCl_Kneg2"
        iota_K, iota_mk = "ιKneg2", "ιKneg2_mk"
        intK = "intKneg2"
        isInt_K, exInt_K = "isIntegral_mk_int_Kneg2", "exists_int_coords_Kneg2"
        hp_fn, hp_mul, hp_ne = "heegnerPrime_Kneg2_of_split", "heegnerPrime_Kneg2_mul", "heegnerPrime_Kneg2_ne"
        sC, sC_sq, tau0_nm, coe_tau0, j_tau0 = "s2C", "s2C_sq", "tau0Neg2", "coe_tau0Neg2", "j_tau0Neg2_eq"
        ωC_str = "s2C"
        D_rad = 2
        hb = b_cm // 2
        # n' = pa - pb*sqrt(-2)
        np_a, np_b = pa, -pb
        tau1_expr = f"(-{hb} + s2C) / {N}"
    elif K == "Kneg7":
        split_imp = "import TauTrack.HeegnerDenom.SplitNeg7"
        fact_K = "TauTrack.Index11.fact_neg7"
        gal_K = "TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7"
        finrank_K, hdiscr_K, hCl_K = "finrank_Kneg7", "hdiscr_Kneg7", "hCl_Kneg7"
        iota_K, iota_mk = "ιKneg7", "ιKneg7_mk"
        intK = "intKneg7"
        isInt_K, exInt_K = "isIntegral_mk_int_Kneg7", "exists_int_coords_Kneg7"
        hp_fn, hp_mul, hp_ne = "heegnerPrime_Kneg7_of_split", "heegnerPrime_Kneg7_mul", "heegnerPrime_Kneg7_ne"
        sC, sC_sq, tau0_nm, coe_tau0, j_tau0 = "s7", "s7_sq", "tau0", "coe_tau0", "j_tau0_eq"
        ωC_str = "(1 + s7) / 2"
        D_rad = 7
        np_a, np_b = pa + pb, -pb
        tau1_expr = f"(-{b_cm} + s7) / {2 * N}"
    elif K == "Kneg19":
        split_imp = "import TauTrack.PrimeLevel.Kneg19"
        fact_K = "TauTrack.PrimeLevel.fact_neg19"
        gal_K = "TauTrack.PrimeLevel.isGalois_Kneg19 TauTrack.PrimeLevel.isTotallyComplex_Kneg19"
        finrank_K, hdiscr_K, hCl_K = "finrank_Kneg19", "hdiscr_Kneg19", "hCl_Kneg19"
        iota_K, iota_mk = "ιKneg19", "ιKneg19_mk"
        intK = "intKneg19"
        isInt_K, exInt_K = "isIntegral_mk_int_Kneg19", "exists_int_coords_Kneg19"
        hp_fn, hp_mul, hp_ne = "heegnerPrime_Kneg19_of_split", "heegnerPrime_Kneg19_mul", "heegnerPrime_Kneg19_ne"
        sC, sC_sq, tau0_nm, coe_tau0, j_tau0 = "s19", "s19_sq", "tau0Neg19", "coe_tau0Neg19", "j_tau0Neg19_eq"
        ωC_str = "(1 + s19) / 2"
        D_rad = 19
        np_a, np_b = pa + pb, -pb
        tau1_expr = f"(-{b_cm} + s19) / {2 * N}"
    else:
        raise ValueError(K)

    # Exact integer lattice transition for hlat_bot:
    # We need `intK np_a np_b * c = (N*n - b_shift*m) + m * omega` where `b_shift = hb` (Kneg2) or `(b_cm + 1) // 2` (Kneg7/19)!
    # Since `intK pa pb * intK np_a np_b = N`:
    #   c = (1/N) * intK pa pb * ((N*n - b_shift*m) + m*omega)
    #     = (pa*n + ((...)/N)*m) + (pb*n + ((...)/N)*m) * omega!
    b_shift = (b_cm // 2) if K == "Kneg2" else ((b_cm + 1) // 2)
    # In Z[omega] with omega^2 = dK + tK*omega:
    #   (pa + pb*omega) * (-b_shift + omega) = (-pa*b_shift + dK*pb) + (pa - pb*b_shift + tK*pb)*omega
    num_c0 = -pa * b_shift + dK * pb
    num_c1 = pa - pb * b_shift + tK * pb
    assert num_c0 % N == 0 and num_c1 % N == 0, f"hlat_bot integrality failed for {spec.label}: {(num_c0, num_c1)} mod {N}"
    m0_c = num_c0 // N
    m1_c = num_c1 // N
    # Inverse for converse direction: `(np_a + np_b*omega) * (a + b*omega) = (np_a*a + dK*np_b*b) + (np_a*b + np_b*a + tK*np_b*b)*omega`
    # equals `(N*n' - b_shift*m') + m'*omega` where `m' = np_a*b + np_b*a + tK*np_b*b`,
    # and `n' = (np_a*a + dK*np_b*b + b_shift*m') / N`!
    n_a_num = np_a + b_shift * np_b
    n_b_num = dK * np_b + b_shift * (np_a + tK * np_b)
    assert n_a_num % N == 0 and n_b_num % N == 0
    n_a = n_a_num // N
    n_b = n_b_num // N

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Instance{tag}",
        f"import TauTrack.Level{N}.BaseCert{tag}",
        "import TauTrack.HeegnerDenom.SingularModuli",
        split_imp,
        "",
        "/-!",
        f"# Conductor-1 CM base point `yK{tag}` and `heckeBaseOne{tag}` for `{spec.label}` over `{K}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve",
        "open CongruenceSubgroup ModularForm",
        "open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder",
        "open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)",
        "open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances",
        "open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve",
        "open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.HeegnerDenom.CmIdealFourteen",
        "open TauTrack.Kolyvagin TauTrack.PeriodBridge TauTrack.PrimeLevel",
        "open scoped MatrixGroups PeriodPair Real NumberField",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"attribute [local instance] {fact_K} {gal_K}",
        f"private theorem fact_prime_bp_{tag} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        f"attribute [local instance] fact_prime_bp_{tag}",
        "",
        "/-! ## 1. Split prime, conductor-1 CM point `τ₁`, and lattice identifications -/",
        "",
        f"def H{tag} : HeegnerPrime {K} {N} := {hp_fn} prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
        f"theorem H{tag}_mul : H{tag}.𝔫 * H{tag}.𝔫' = Ideal.span {{({N} : 𝓞 {K})}} := {hp_mul} prime_{N} ({pa}) ({pb}) (by norm_num) (by norm_num)",
        f"theorem H{tag}_ne : H{tag}.𝔫 ≠ H{tag}.𝔫' := {hp_ne} prime_{N} (by norm_num) ({pa}) ({pb}) (by norm_num) (by norm_num)",
        "",
        f"def tau{tag} : ℍ := ⟨{tau1_expr}, by simp [{sC}, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < {D_rad})]⟩",
        f"@[simp] theorem coe_tau{tag} : (tau{tag} : ℂ) = {tau1_expr} := rfl",
        "",
        f"theorem hlat_top_{tag} :",
        f"    ((scaleGL {N} • tau{tag}).periodPair.lattice : Set ℂ) = {iota_K} '' (Set.range (algebraMap (𝓞 {K}) {K})) := by",
        "  ext z; constructor",
        "  · intro hz",
        "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
        f"    refine ⟨(⟨((n - {b_shift} * m : ℤ) : ℚ), (m : ℚ)⟩ : {K}),",
        f"      ⟨⟨⟨((n - {b_shift} * m : ℤ) : ℚ), (m : ℚ)⟩, {isInt_K} _ _⟩, rfl⟩, ?_⟩",
        f"    simp only [{iota_K}, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
        f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{tag}]",
        "    push_cast; ring",
        "  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩",
        f"    obtain ⟨a, b, hab⟩ := {exInt_K} y",
        f"    refine PeriodPair.mem_lattice.mpr ⟨b, a + {b_shift} * b, ?_⟩",
        f"    change _ = {iota_K} (y : {K}); rw [hab]",
        f"    simp only [{iota_K}, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
        f"      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau{tag}]",
        "    push_cast; ring",
        "",
        f"theorem hlat_bot_{tag} :",
        f"    (((Units.mk0 ({N} : ℂ) (by norm_num)) • tau{tag}.periodPair).lattice : Set ℂ) =",
        f"      {iota_K} '' (algebraMap (𝓞 {K}) {K} '' (H{tag}.𝔫' : Set (𝓞 {K}))) := by",
        "  ext z; constructor",
        "  · intro hz",
        "    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz",
        f"    let c : 𝓞 {K} := ⟨⟨((({pa}) * n + ({m0_c}) * m : ℤ) : ℚ), ((({pb}) * n + ({m1_c}) * m : ℤ) : ℚ)⟩, {isInt_K} _ _⟩",
        f"    refine ⟨({intK} ({np_a}) ({np_b}) * c : 𝓞 {K}),",
        f"      ⟨{intK} ({np_a}) ({np_b}) * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩",
        f"    have hpc : (({intK} ({np_a}) ({np_b}) * c : 𝓞 {K}) : {K}) = ⟨(({N} * n - {b_shift} * m : ℤ) : ℚ), (m : ℚ)⟩ := by",
        f"      change (⟨({np_a} : ℚ), ({np_b} : ℚ)⟩ : {K}) * ⟨((({pa}) * n + ({m0_c}) * m : ℤ) : ℚ), ((({pb}) * n + ({m1_c}) * m : ℤ) : ℚ)⟩ = _",
        "      ext",
        f"      · change ({np_a} : ℚ) * (({pa}) * n + ({m0_c}) * m : ℤ) + ({dK}) * ({np_b} : ℚ) * (({pb}) * n + ({m1_c}) * m : ℤ) = ({N} * n - {b_shift} * m : ℤ); push_cast; ring",
        f"      · change ({np_a} : ℚ) * (({pb}) * n + ({m1_c}) * m : ℤ) + ({np_b} : ℚ) * (({pa}) * n + ({m0_c}) * m : ℤ) + ({tK}) * ({np_b} : ℚ) * (({pb}) * n + ({m1_c}) * m : ℤ) = (m : ℤ); push_cast; ring",
        f"    change {iota_K} (({intK} ({np_a}) ({np_b}) * c : 𝓞 {K}) : {K}) = _",
        "    rw [hpc]",
        f"    simp only [{iota_K}, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
        f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{tag}]",
        "    push_cast; ring",
        "  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩",
        "    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy",
        f"    obtain ⟨a, b, hab⟩ := {exInt_K} c",
        f"    refine PeriodPair.mem_lattice.mpr ⟨({np_b}) * a + ({np_a + tK * np_b}) * b, ({n_a}) * a + ({n_b}) * b, ?_⟩",
        f"    have hpc : (({intK} ({np_a}) ({np_b}) * c : 𝓞 {K}) : {K}) =",
        f"        ⟨((({np_a}) * a + ({dK * np_b}) * b : ℤ) : ℚ), ((({np_b}) * a + ({np_a + tK * np_b}) * b : ℤ) : ℚ)⟩ := by",
        f"      change (⟨({np_a} : ℚ), ({np_b} : ℚ)⟩ : {K}) * (c : {K}) = _; rw [hab]; ext",
        f"      · change ({np_a} : ℚ) * a + ({dK}) * ({np_b} : ℚ) * b = (({np_a}) * a + ({dK * np_b}) * b : ℤ); push_cast; ring",
        f"      · change ({np_a} : ℚ) * b + ({np_b} : ℚ) * a + ({tK}) * ({np_b} : ℚ) * b = (({np_b}) * a + ({np_a + tK * np_b}) * b : ℤ); push_cast; ring",
        f"    change _ = {iota_K} (({intK} ({np_a}) ({np_b}) * c : 𝓞 {K}) : {K})",
        "    rw [hpc]",
        f"    simp only [{iota_K}, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,",
        f"      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau{tag}]",
        "    push_cast; ring",
        "",
        "/-! ## 2. `SL₂(ℤ)` matrices `γ₁`, `γ_N`, `γ_J` and `j(τ₁) = j₀` -/",
        "",
        f"private def gamma1_{tag} : SL(2, ℤ) := ⟨!![{g1[0][0]}, {g1[0][1]}; {g1[1][0]}, {g1[1][1]}], by norm_num [Matrix.det_fin_two_of]⟩",
        f"private def gammaN_{tag} : SL(2, ℤ) := ⟨!![{gN[0][0]}, {gN[0][1]}; {gN[1][0]}, {gN[1][1]}], by norm_num [Matrix.det_fin_two_of]⟩",
        f"private def gammaJ_{tag} : SL(2, ℤ) := ⟨!![{pj}, {qj}; {rj_N}, {sj}], by norm_num [Matrix.det_fin_two_of]⟩",
        "",
        f"private theorem gammaJ_{tag}_mem : gammaJ_{tag} ∈ Gamma0 {N} := by",
        f"  rw [Gamma0_mem]; change (({rj_N} : ℤ) : ZMod {N}) = 0; decide",
        "",
        f"private theorem piC_{tag}_ne_zero : (({pa} : ℂ) + ({pb} : ℂ) * ({ωC_str})) ≠ 0 := by",
        f"  intro h; have him := congrArg Complex.im h; simp [{sC}] at him",
        "",
        f"private theorem tau{tag}_eq_smul : tau{tag} = gamma1_{tag} • {tau0_nm} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_specialLinearGroup_apply, coe_tau{tag}]",
        f"  simp only [gamma1_{tag}, {coe_tau0}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast",
        f"  have hd : ({g1[1][0]} : ℂ) * ({ωC_str}) + ({g1[1][1]} : ℂ) ≠ 0 := by convert piC_{tag}_ne_zero using 1; ring",
        f"  rw [div_eq_div_iff (by norm_num) hd]",
        f"  linear_combination ({g1[1][0]} : ℂ) * ({'1' if K == 'Kneg2' else '1 / 2'} : ℂ) * {sC_sq}",
        "",
        f"private theorem scale{N}_smul_tau{tag} : scaleGL {N} • tau{tag} = gammaN_{tag} • {tau0_nm} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau{tag}]",
        f"  simp only [gammaN_{tag}, {coe_tau0}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast; ring",
        "",
        f"private theorem denom_gamma1_{tag} :",
        f"    denom gamma1_{tag} {tau0_nm} = {iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) * denom gammaN_{tag} {tau0_nm} := by",
        f"  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, {coe_tau0}, {iota_mk}]",
        f"  simp only [gamma1_{tag}, gammaN_{tag}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]",
        "  push_cast; ring",
        "",
        f"private theorem j_tau{tag} : j tau{tag} = ({_fmt_int_paren(j0)} : ℂ) := by",
        f"  rw [tau{tag}_eq_smul, j_smul_SL2Z, {j_tau0}]",
        "",
        f"private theorem fricke_gammaJ_{tag} : fricke {N} (gammaJ_{tag} • tau{tag}) = UpperHalfPlane.J • tau{tag} := by",
        "  apply UpperHalfPlane.ext",
        f"  rw [coe_fricke, coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_tau{tag}]",
        f"  simp only [gammaJ_{tag}, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,",
        "    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]",
        "  push_cast",
    ]
    num_den_f = N if K == "Kneg2" else 2 * N
    b_top = hb if K == "Kneg2" else b_cm
    sq_fac = f"(-({pj} : ℂ))" if K == "Kneg2" else f"(-({pj} : ℂ) / 2)"
    lines.extend([
        f"  have hden1 : ({N} : ℂ) * (({pj} : ℂ) * ((-{b_top} + {sC}) / {num_den_f}) + ({qj} : ℂ)) ≠ 0 := by",
        f"    intro h0; have him := congrArg Complex.im h0; simp [{sC}] at him",
        f"  have hconj : starRingEnd ℂ ((-{b_top} + {sC}) / {num_den_f}) = (-{b_top} - {sC}) / {num_den_f} := by",
        f"    simp [{sC}, map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal]; ring",
        "  rw [hconj]",
        f"  have hstep : (-1 : ℂ) / ({N} * ((({pj} : ℂ) * ((-{b_top} + {sC}) / {num_den_f}) + ({qj} : ℂ)) / (({rj_N} : ℂ) * ((-{b_top} + {sC}) / {num_den_f}) + ({sj} : ℂ)))) =",
        f"      -((-({b_top} : ℂ) - {sC}) / {num_den_f}) := by",
        f"    rw [← mul_div_assoc, div_div_eq_mul_div, ← neg_div, div_eq_div_iff hden1 (by norm_num : ({num_den_f} : ℂ) ≠ 0)]",
        f"    linear_combination {sq_fac} * {sC_sq}",
        "  simpa only [neg_div] using hstep",
        "",
        "/-! ## 3. Exact CM point `yK` and `heckeBaseOne` -/",
        "",
    ])

    a1_w, _, a3_w, _, _ = spec.work_ainvs
    dy_re = 2 * yK[0] + a1_w * xK[0] + a3_w
    dy_proj = "re" if dy_re != 0 else "im"
    d0_s, a0_s, phi0_s, h0_s = _fmt_K(d0, K), _fmt_K(a0, K), _fmt_K(phi0, K), _fmt_K(h0, K)

    lines.extend([
        f"theorem nonsingular_yK{tag} : (E{tag}Q⁄{K}).toAffine.Nonsingular {_fmt_K(xK, K)} {_fmt_K(yK, K)} := by",
        "  rw [Affine.nonsingular_iff, Affine.equation_iff]",
        "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
        "  refine ⟨by simp only [pow_succ, pow_zero, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def], Or.inr ?_⟩",
        f"  intro h; have := congrArg QuadraticAlgebra.{dy_proj} h; simp at this; norm_num [QuadraticAlgebra.norm_def] at this",
        "",
        f"def yK{tag} : (E{tag}Q⁄{K}).toAffine.Point := .some {_fmt_K(xK, K)} {_fmt_K(yK, K)} nonsingular_yK{tag}",
        "",
        f"private theorem hω_sq_{tag} : ({ωC_str}) ^ 2 = ({_fmt_int_paren(dK)} : ℂ) + ({_fmt_int_paren(tK)} : ℂ) * ({ωC_str}) := by",
        f"  linear_combination {sC_sq if K == 'Kneg2' else f'{sC_sq} / 4'}",
        "",
        f"private theorem hπ4_{tag} : ({iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K})) ^ 4 = ({_fmt_int_paren(p40)} : ℂ) + ({_fmt_int_paren(p41)} : ℂ) * ({ωC_str}) := by",
        f"  have hK : (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) ^ 4 = ⟨({p40} : ℚ), ({p41} : ℚ)⟩ := by",
        "    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num",
        f"  rw [← map_pow, hK, {iota_mk}]; push_cast; ring",
        "",
        f"private theorem hπ6_{tag} : ({iota_K} (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K})) ^ 6 = ({_fmt_int_paren(p60)} : ℂ) + ({_fmt_int_paren(p61)} : ℂ) * ({ωC_str}) := by",
        f"  have hK : (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) ^ 6 = ⟨({p60} : ℚ), ({p61} : ℚ)⟩ := by",
        "    simp only [pow_succ, pow_zero, one_mul]; ext <;> simp <;> norm_num",
        f"  rw [← map_pow, hK, {iota_mk}]; push_cast; ring",
        "",
        f"private theorem cm_{tag}_phi : phi{tag}MF tau{tag} * ModularForm.E₄ tau{tag} = {iota_K} {phi0_s} * ModularForm.E₆ tau{tag} := by",
        f"  rw [cm_eval_{tag}_phi tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
        "",
    ])

    # Shape-specific CM lemmas + hd_tau_ne_zero + heckeBaseOne constructor!
    hd_proj = "re" if d0[0] != 0 else "im"
    hphi_proj = "re" if phi0[0] != 0 else "im"
    hpi_proj = "re" if pa != 0 else "im"
    p_exp = 24 // kD

    if not is_sqrt and kD == 4:
        lines.extend([
            f"private theorem cm_{tag}_D : D{tag}MF tau{tag} = {iota_K} {d0_s} * ModularForm.E₄ tau{tag} := by",
            f"  rw [cm_eval_{tag}_F tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_A : A{tag}MF tau{tag} = {iota_K} {a0_s} * ModularForm.E₄ tau{tag} := by",
            f"  rw [cm_eval_{tag}_G tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_H : h{tag}MF tau{tag} = {iota_K} {h0_s} * (ModularForm.E₄ tau{tag} * ModularForm.E₆ tau{tag}) := by",
            f"  rw [cm_eval_{tag}_h tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            "",
            f"private theorem hd_tau{tag}_ne_zero : denom{tag}.d tau{tag} ≠ 0 := by",
            f"  rw [denom{tag}_d]",
            f"  have hE4 : ModularForm.E₄ tau{tag} ≠ 0 := E4_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have hfK : {d0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this",
            f"  have hF_ne : D{tag}MF tau{tag} ≠ 0 := by rw [cm_{tag}_D]; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE4",
            f"  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{tag}))",
        ])
        ctor = "heckeBaseOne_of_wt4_cm_eval"
    elif not is_sqrt and kD == 2:
        lines.extend([
            f"private theorem cm_{tag}_D : D{tag}MF tau{tag} * ModularForm.E₄ tau{tag} = {iota_K} {d0_s} * ModularForm.E₆ tau{tag} := by",
            f"  rw [cm_eval_{tag}_F tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_A : A{tag}MF tau{tag} * ModularForm.E₄ tau{tag} = {iota_K} {a0_s} * ModularForm.E₆ tau{tag} := by",
            f"  rw [cm_eval_{tag}_G tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_H : h{tag}MF tau{tag} = {iota_K} {h0_s} * ModularForm.E₆ tau{tag} := by",
            f"  rw [cm_eval_{tag}_h tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            "",
            f"private theorem hd_tau{tag}_ne_zero : denom{tag}.d tau{tag} ≠ 0 := by",
            f"  rw [denom{tag}_d]",
            f"  have hE6 : ModularForm.E₆ tau{tag} ≠ 0 := E6_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have hfK : {d0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this",
            f"  have hF_ne : D{tag}MF tau{tag} ≠ 0 := by",
            f"    intro h0; have h := cm_{tag}_D; rw [h0, zero_mul] at h; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE6 h.symm",
            f"  exact div_ne_zero (pow_ne_zero 12 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{tag}))",
        ])
        ctor = "heckeBaseOne_of_wt2_cm_eval"
    elif is_sqrt and kD == 2:
        lines.extend([
            f"private theorem cm_{tag}_D : D{tag}MF tau{tag} * ModularForm.E₄ tau{tag} = {iota_K} {d0_s} * ModularForm.E₆ tau{tag} := by",
            f"  rw [cm_eval_{tag}_D tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_A : A{tag}MF tau{tag} = {iota_K} {a0_s} * ModularForm.E₄ tau{tag} := by",
            f"  rw [cm_eval_{tag}_A tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_H : hD{tag}MF tau{tag} = {iota_K} {h0_s} * ModularForm.E₄ tau{tag} ^ 2 := by",
            f"  rw [cm_eval_{tag}_hD tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            "",
            f"private theorem hd_tau{tag}_ne_zero : denom{tag}.d tau{tag} ≠ 0 := by",
            f"  rw [denom{tag}_d]",
            f"  have hE6 : ModularForm.E₆ tau{tag} ≠ 0 := E6_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have hfK : {d0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this",
            f"  have hF_ne : D{tag}MF tau{tag} ≠ 0 := by",
            f"    intro h0; have h := cm_{tag}_D; rw [h0, zero_mul] at h; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE6 h.symm",
            f"  exact div_ne_zero (pow_ne_zero 12 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{tag}))",
        ])
        ctor = "heckeBaseOne_of_sqrt_wt2_cm_eval"
    elif is_sqrt and kD == 4:
        lines.extend([
            f"private theorem cm_{tag}_D : D{tag}MF tau{tag} = {iota_K} {d0_s} * ModularForm.E₄ tau{tag} := by",
            f"  rw [cm_eval_{tag}_D tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_A : A{tag}MF tau{tag} = {iota_K} {a0_s} * ModularForm.E₄ tau{tag} ^ 2 := by",
            f"  rw [cm_eval_{tag}_A tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_H : hD{tag}MF tau{tag} = {iota_K} {h0_s} * (ModularForm.E₄ tau{tag} ^ 2 * ModularForm.E₆ tau{tag}) := by",
            f"  rw [cm_eval_{tag}_hD tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            "",
            f"private theorem hd_tau{tag}_ne_zero : denom{tag}.d tau{tag} ≠ 0 := by",
            f"  rw [denom{tag}_d]",
            f"  have hE4 : ModularForm.E₄ tau{tag} ≠ 0 := E4_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have hfK : {d0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this",
            f"  have hF_ne : D{tag}MF tau{tag} ≠ 0 := by rw [cm_{tag}_D]; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE4",
            f"  exact div_ne_zero (pow_ne_zero 6 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{tag}))",
        ])
        ctor = "heckeBaseOne_of_sqrt_wt4_cm_eval"
    elif is_sqrt and kD == 6:
        lines.extend([
            f"private theorem cm_{tag}_D : D{tag}MF tau{tag} = {iota_K} {d0_s} * ModularForm.E₆ tau{tag} := by",
            f"  rw [cm_eval_{tag}_D tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            f"private theorem cm_{tag}_A : A{tag}MF tau{tag} = {iota_K} {a0_s} * ModularForm.E₄ tau{tag} ^ 3 := by",
            f"  have hE4 : ModularForm.E₄ tau{tag} ≠ 0 := E4_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have h62 : ModularForm.E₆ tau{tag} ^ 2 = ((({j0} : ℂ) - 1728) / ({j0} : ℂ)) * ModularForm.E₄ tau{tag} ^ 3 := by",
            f"    have h := E6_sq_div_E4_cube tau{tag} hE4; rw [j_tau{tag}] at h; exact (div_eq_iff (pow_ne_zero 3 hE4)).mp h",
            f"  rw [cm_eval_{tag}_A tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, h62, {iota_mk}]",
            "  push_cast; ring",
            f"private theorem cm_{tag}_H : hD{tag}MF tau{tag} = {iota_K} {h0_s} * (ModularForm.E₄ tau{tag} ^ 2 * ModularForm.E₆ tau{tag} ^ 2) := by",
            f"  rw [cm_eval_{tag}_hD tau{tag}_eq_smul scale{N}_smul_tau{tag} denom_gamma1_{tag} hπ4_{tag} hπ6_{tag} hω_sq_{tag} j_tau{tag}, {iota_mk}]; push_cast; ring",
            "",
            f"private theorem hd_tau{tag}_ne_zero : denom{tag}.d tau{tag} ≠ 0 := by",
            f"  rw [denom{tag}_d]",
            f"  have hE6 : ModularForm.E₆ tau{tag} ≠ 0 := E6_ne_zero_of_j_eq j_tau{tag} (by norm_num)",
            f"  have hfK : {d0_s} ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this",
            f"  have hF_ne : D{tag}MF tau{tag} ≠ 0 := by rw [cm_{tag}_D]; exact mul_ne_zero ((map_ne_zero {iota_K}).mpr hfK) hE6",
            f"  exact div_ne_zero (pow_ne_zero 4 hF_ne) (pow_ne_zero 2 (etaSymFormN_ne_zero {N} (by norm_num) tau{tag}))",
        ])
        ctor = "heckeBaseOne_of_sqrt_wt6_cm_eval"
    else:
        raise ValueError((is_sqrt, kD))

    lines.extend([
        "",
        f"private theorem hconj_tau{tag} :",
        f"    conjPointC E{tag}Q (denom{tag}.base.param tau{tag}) =",
        f"      (-1 : ℤ) • denom{tag}.base.param tau{tag} + ratPointC E{tag}Q fricke{tag}.T₀ :=",
        f"  hconj_of_fricke_gammaJ denom{tag} fricke{tag} hd_tau{tag}_ne_zero gammaJ_{tag} gammaJ_{tag}_mem fricke_gammaJ_{tag}",
        "",
        f"def heckeBaseOne{tag} : HeckeBaseOne denom{tag} fricke{tag} {K} {finrank_K} :=",
        f"  {ctor} (by norm_num : {N} ≠ 2) denom{tag} fricke{tag}",
    ])
    if is_sqrt:
        lines.extend([
            f"    D{tag}MF A{tag}MF phi{tag}MF hD{tag}MF denom{tag}_d denom{tag}_A",
            f"    (U_dom F{tag}MF phi{tag}MF h{tag}MF)",
            f"    (mem_closure_U_dom F{tag}MF phi{tag}MF h{tag}MF qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero)",
            f"    (hU_lift_of_sqrt_weight_eq (by norm_num : {N} ≠ 2) denom{tag} cusp{tag} denom{tag}_base_f",
            f"      D{tag}MF A{tag}MF phi{tag}MF hD{tag}MF F{tag}MF h{tag}MF denom{tag}_d coe_F{tag}MF coe_h{tag}MF_mul",
            f"      hφ_eq_{tag} hh_eq_{tag} qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero",
            f"      coeff_zero_F{tag}MF coeff_zero_A{tag}MF_ne_zero hweq_{tag})",
        ])
    else:
        lines.extend([
            f"    D{tag}MF A{tag}MF phi{tag}MF h{tag}MF denom{tag}_d denom{tag}_A",
            f"    (U_dom D{tag}MF phi{tag}MF h{tag}MF)",
            f"    (mem_closure_U_dom D{tag}MF phi{tag}MF h{tag}MF qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero)",
            f"    (hU_lift_of_weight_eq (by norm_num : {N} ≠ 2) denom{tag} cusp{tag} denom{tag}_base_f",
            f"      D{tag}MF A{tag}MF phi{tag}MF h{tag}MF denom{tag}_d hφ_eq_{tag} hh_eq_{tag}",
            f"      qExpansion_F{tag}MF_ne_zero qExpansion_phi{tag}MF_ne_zero qExpansion_h{tag}MF_ne_zero",
            f"      coeff_zero_F{tag}MF coeff_zero_A{tag}MF_ne_zero hweq_{tag})",
        ])

    lines.extend([
        f"    {finrank_K} {hdiscr_K} {hCl_K} H{tag} H{tag}_mul H{tag}_ne",
        f"    {iota_K} {tau0_nm} tau{tag} gamma1_{tag} gammaN_{tag} tau{tag}_eq_smul scale{N}_smul_tau{tag}",
        f"    (⟨({pa} : ℚ), ({pb} : ℚ)⟩ : {K}) denom_gamma1_{tag}",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hpi_proj} h; norm_num at this)",
        f"    ({_fmt_int_paren(j0)} : ℚ) j_tau{tag} (by norm_num) (by norm_num)",
        f"    hlat_top_{tag} hlat_bot_{tag} hconj_tau{tag}",
        f"    {d0_s} {a0_s} {phi0_s} {h0_s}",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hd_proj} h; norm_num at this)",
        f"    (by intro h; have := congrArg QuadraticAlgebra.{hphi_proj} h; norm_num at this)",
        f"    cm_{tag}_D cm_{tag}_A cm_{tag}_phi cm_{tag}_H",
        f"    {_fmt_K(xK, K)} {_fmt_K(yK, K)} nonsingular_yK{tag}",
        "    (by simp only [pow_succ, pow_zero, mul_one, one_mul]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])"
        if is_sqrt else
        "    (by simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
        "    (by simp only [pow_succ, pow_zero, mul_one, one_mul, WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])"
        if is_sqrt else
        "    (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
        "",
        f"@[simp] theorem heckeBaseOne{tag}_yK : heckeBaseOne{tag}.yK = yK{tag} := rfl",
        "",
        "end",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    pbp = out_dir / f"BasePoint{tag}.lean"
    _write(pbp, "\n".join(lines))
    return pbp
