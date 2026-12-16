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
