"""Emit modularity & period-bridge Lean modules for a prime-level rank-0 curve:
  - Lattices<N>.lean
  - Theta<N>_<k>_Raw.lean  (zero-import BoxSlicePure, k = 0..nlat-1)
  - Theta<N>_Facts_Raw.lean
  - Theta<N>.lean
  - Newform<N>.lean
  - EtaCert<N>_Raw.lean
  - EtaCert<N>.lean
  - X0<N>_Raw.lean         (zero-import BoxSlicePure Kronecker check)
  - X0<N>.lean
  - Modularity<N>.lean
  - Bridge<N>.lean
"""

from __future__ import annotations

import math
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


def _fmt_mat4(M: Sequence[Sequence[int]]) -> str:
    rows = [", ".join(str(x) for x in row) for row in M]
    return "!![" + "; ".join(rows) + "]"


def _fmt_int_paren(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def _fmt_rat_arg(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


# ---------------------------------------------------------------------------
# Fast exact per-a-slice histogram via 3x3 ellipsoid Cholesky enumeration
# ---------------------------------------------------------------------------

def _slice_hist_for_a(G: List[List[int]], bs: Tuple[int, int, int, int], Mk: int, a_val: int) -> List[int]:
    """Exact histogram of qf(a_val, b, c, d) / 2 <= Mk over b in [-b1..b1], c in [-b2..b2], d in [-b3..b3]."""
    _, b1, b2, b3 = bs
    lim = 2 * Mk
    # 3x3 submatrix G3 on (b, c, d)
    # q(a, b, c, d) = G00 a^2 + 2a(G01 b + G02 c + G03 d) + G11 b^2 + 2 G12 bc + 2 G13 bd + G22 c^2 + 2 G23 cd + G33 d^2
    # Complete the square iteratively: b first, then c, then d!
    G00, G01, G02, G03 = G[0]
    G11, G12, G13 = G[1][1], G[1][2], G[1][3]
    G22, G23 = G[2][2], G[2][3]
    G33 = G[3][3]

    # Precompute Schur complement eliminating b:
    # G11*(b + (G01 a + G12 c + G13 d)/G11)^2 + rest(a, c, d) <= lim
    # => G11 * rest(a, c, d) = C22 c^2 + 2 C23 c d + C33 d^2 + 2 a (C02 c + C03 d) + C00 a^2 <= G11 * lim
    C22 = G11 * G22 - G12 * G12
    C23 = G11 * G23 - G12 * G13
    C33 = G11 * G33 - G13 * G13
    C02 = G11 * G02 - G12 * G01
    C03 = G11 * G03 - G13 * G01
    C00 = G11 * G00 - G01 * G01

    # Eliminate c from C:
    # C22*(c + (C02 a + C23 d)/C22)^2 + rest2(a, d) <= G11 * lim
    # => C22 * rest2(a, d) = D33 d^2 + 2 a D03 d + D00 a^2 <= C22 * G11 * lim
    D33 = C22 * C33 - C23 * C23
    D03 = C22 * C03 - C23 * C02
    D00 = C22 * C00 - C02 * C02

    # Bound on d: D33 d^2 + 2 a D03 d + D00 a^2 <= C22 * G11 * lim
    rhs_d = C22 * G11 * lim - D00 * a_val * a_val
    disc_d = (a_val * D03) ** 2 + D33 * rhs_d
    hist = [0] * (Mk + 1)
    if disc_d < 0:
        return hist
    sd = math.isqrt(disc_d)
    d_lo = max(-b3, (-a_val * D03 - sd) // D33 - 1)
    d_hi = min(b3, (-a_val * D03 + sd) // D33 + 1)

    t0 = G00 * a_val * a_val
    for d in range(d_lo, d_hi + 1):
        # Check exact bound on c:
        # C22 c^2 + 2*(C02 a + C23 d)*c + (C33 d^2 + 2 a C03 d + C00 a^2) <= G11 * lim
        lin_c = C02 * a_val + C23 * d
        const_c = C33 * d * d + 2 * a_val * C03 * d + C00 * a_val * a_val
        disc_c = lin_c * lin_c - C22 * (const_c - G11 * lim)
        if disc_c < 0:
            continue
        sc = math.isqrt(disc_c)
        c_lo = max(-b2, (-lin_c - sc) // C22 - 1)
        c_hi = min(b2, (-lin_c + sc) // C22 + 1)
        td = t0 + 2 * a_val * G03 * d + G33 * d * d
        b_lin_d = G01 * a_val + G13 * d
        for c in range(c_lo, c_hi + 1):
            lin_b = b_lin_d + G12 * c
            const_b = td + 2 * (a_val * G02 + G23 * d) * c + G22 * c * c
            disc_b = lin_b * lin_b - G11 * (const_b - lim)
            if disc_b < 0:
                continue
            sb = math.isqrt(disc_b)
            b_lo = max(-b1, (-lin_b - sb) // G11 - 1)
            b_hi = min(b1, (-lin_b + sb) // G11 + 1)
            for b in range(b_lo, b_hi + 1):
                q = const_b + b * (G11 * b + 2 * lin_b)
                if 0 <= q <= lim and (q & 1) == 0:
                    hist[q >> 1] += 1
    return hist


# ---------------------------------------------------------------------------
# 1. Lattices<N>.lean
# ---------------------------------------------------------------------------

def emit_lattices(out_dir: Path, data: Dict) -> Path:
    N = data["N"]
    nlat = data["nlat"]
    grams = data["grams"]
    adjs = data["adjs"]
    lines = [
        HEADER,
        "import TauTrack.Siegel.EvenQuatGramCusp",
        "",
        "/-!",
        f"# {nlat} quaternary maximal-order Gram matrices of discriminant {N}",
        "",
        f"Fricke-closed family `g{N}_0, …, g{N}_{nlat - 1} : EvenQuatGram {N}` of level {N}",
        f"and determinant `{N}²`, spanning `M₂(Γ₀({N}))` (`dim = {data['dim_M2']}`).",
        "-/",
        "",
        "open Matrix",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel",
        "",
        f"theorem prime_{N} : Nat.Prime {N} := by norm_num",
        "",
    ]
    for k in range(nlat):
        G = grams[k]
        A = adjs[k]
        ds, us = common.ldl_witness(G)
        lines.extend([
            f"/-- Lattice `{k}` of level {N}. -/",
            f"def g{N}_{k} : EvenQuatGram {N} where",
            f"  G := {_fmt_mat4(G)}",
            f"  A := {_fmt_mat4(A)}",
            "  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl",
            "  even := by decide",
            "  evenA := by decide",
            "  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide",
            "  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]",
            "  pos := fun x hx ↦ by",
            "    refine lt_of_lt_of_eq (pos_of_squares x hx",
            f"      (d0 := {_fmt_rat_arg(ds[0])}) (d1 := {_fmt_rat_arg(ds[1])}) (d2 := {_fmt_rat_arg(ds[2])}) (d3 := {_fmt_rat_arg(ds[3])})",
            "      (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"      {' '.join(_fmt_rat_arg(u) for u in us)}) ?_",
            "    simp [Fin.sum_univ_four]",
            "    ring",
            "",
        ])
    lines.append(f"/-- Indexed family of the {nlat} level-{N} lattices. -/")
    lines.append(f"def lat{N} : ℕ → EvenQuatGram {N}")
    for k in range(nlat - 1):
        lines.append(f"  | {k} => g{N}_{k}")
    lines.append(f"  | _ => g{N}_{nlat - 1}")
    lines.append("")
    lines.append(f"end TauTrack.Level{N}")
    lines.append("")
    p = out_dir / f"Lattices{N}.lean"
    _write(p, "\n".join(lines))
    return p


# ---------------------------------------------------------------------------
# 2. Theta<N>_<k>_Raw.lean, Theta<N>_Facts_Raw.lean, Theta<N>.lean
# ---------------------------------------------------------------------------

def emit_theta_files(out_dir: Path, data: Dict) -> Tuple[List[Path], List[int]]:
    N = data["N"]
    nlat = data["nlat"]
    grams = data["grams"]
    adjs = data["adjs"]
    thetas = data["thetas"]
    lat_M = data["lat_M"]
    M_nf = data["M_nf"]
    M_sturm = data["M_sturm"]

    written: List[Path] = []
    bits_list: List[int] = []
    bs_list: List[Tuple[int, int, int, int]] = []
    fast_flags: List[bool] = []

    for k in range(nlat):
        G = grams[k]
        A = adjs[k]
        Mk = lat_M[k]
        sh = thetas[k]
        assert len(sh) == Mk + 1
        b0, b1, b2, b3 = common.box_bounds(A, N, Mk)
        bs_list.append((b0, b1, b2, b3))
        box_vol = (2 * b0 + 1) * (2 * b1 + 1) * (2 * b2 + 1) * (2 * b3 + 1)
        max_sh = max(sh)
        bits = max(17, max(box_vol, max_sh).bit_length() + 1)
        assert box_vol < (1 << bits) and max_sh < (1 << bits)
        bits_list.append(bits)

        use_fast = Mk > 450
        fast_flags.append(use_fast)

        # Compute a = 0 slice and positive a = 1..b0 slices
        sl_zero = _slice_hist_for_a(G, (b0, b1, b2, b3), Mk, 0)
        q_expr = (
            f"  {G[0][0]} * a * a + {G[1][1]} * b * b + {G[2][2]} * c * c + {G[3][3]} * d * d + "
            f"({2 * G[0][1]}) * a * b + ({2 * G[0][2]}) * a * c + ({2 * G[0][3]}) * a * d + "
            f"({2 * G[1][2]}) * b * c + ({2 * G[1][3]}) * b * d + ({2 * G[2][3]}) * c * d"
        )

        if use_fast:
            W = (Mk // 64) + 1
            assert Mk < 64 * W and Mk + 1 <= 64 * W
            ch = common.lower_cholesky(G)
            ch_str = ", ".join(
                str(ch[key])
                for key in ("D", "w0", "w1", "w2", "w3", "v10", "v11", "v20", "v21", "v22", "v30", "v31", "v32", "v33")
            )
            # Partition a = 1..b0 by actual ellipsoid point count (budget <= 12,000 points/part)
            PART_BUDGET = 12000
            a_hists = [_slice_hist_for_a(G, (b0, b1, b2, b3), Mk, a_v) for a_v in range(1, b0 + 1)]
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
                tot = sl_zero[m] + 2 * sum(h[m] for h in slice_hists)
                assert tot == sh[m], f"Slice mismatch N={N} lat={k} m={m}: {tot} != {sh[m]}"

            # 1) Theta<N>_<k>_Def_Raw.lean
            def_lines = [
                HEADER,
                "import TauTrack.HeegnerDenom.FastThetaPure",
                "",
                "/-!",
                f"# Zero-import definitions & lower-triangular Cholesky data for level-{N} lattice `g{N}_{k}` up to `q^{Mk}`",
                "-/",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure",
                "",
                f"/-- `r_{k}(2m)`, `m ≤ {Mk}`, for `g{N}_{k}`. -/",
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

            # 2) Theta<N>_<k>_Part<p>_Raw.lean (p = 0 is a=0; p = 1..nsl are positive slices)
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
                    "/-!",
                    f"# FastThetaPure 64-bucket slice `{p_idx}` (`lo={lo_v}, len={ln_v}`) for level-{N} lattice `g{N}_{k}`",
                    "-/",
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

            # 3) Theta<N>_<k>_Raw.lean assembling hist<N>_<k>_of_chol (pure term mode, zero WHNF unfolding!)
            nsl = len(slice_lens)
            ls_str = "[" + ", ".join(str(x) for x in slice_lens) + "]"
            raw_lines = [HEADER, f"import TauTrack.Level{N}.Theta{N}_{k}_Def_Raw"]
            for p_idx in range(len(parts_spec)):
                raw_lines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Part{p_idx}_Raw")
            raw_lines.extend([
                "",
                "/-!",
                f"# Assembled zero-import histogram `hist{N}_{k}_of_chol` for level-{N} lattice `g{N}_{k}` up to `q^{Mk}`",
                "-/",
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
            # Chain positive slices from j = nsl down to 1
            for j in range(nsl, 0, -1):
                lo_j, ln_j, _ = parts_spec[j]
                if j == 1:
                    prev_lo_expr = f"({b0} + 1)"
                else:
                    lo_prev, ln_prev, _ = parts_spec[j - 1]
                    prev_lo_expr = f"({lo_prev} + {ln_prev})"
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
                    ha = _slice_hist_for_a(G, (b0, b1, b2, b3), Mk, a_v)
                    for m in range(Mk + 1):
                        h_acc[m] += ha[m]
                slice_lens.append(ln)
                slice_hists.append(h_acc)
                pos += ln
            assert sum(slice_lens) == b0
            # Exact assertion: sl_zero + 2 * sum(slice_hists) == sh!
            for m in range(Mk + 1):
                tot = sl_zero[m] + 2 * sum(h[m] for h in slice_hists)
                assert tot == sh[m], f"Slice mismatch N={N} lat={k} m={m}: {tot} != {sh[m]}"

            lines = [
                HEADER,
                "import TauTrack.HeegnerDenom.BoxSlicePure",
                "",
                "/-!",
                f"# Zero-import even-halved packed histogram for level-{N} lattice `g{N}_{k}` up to `q^{Mk}`",
                "-/",
                "",
                f"namespace TauTrack.Level{N}",
                "",
                "open TauTrack.HeegnerDenom.BoxSlicePure",
                "",
                f"/-- `r_{k}(2m)`, `m ≤ {Mk}`, for `g{N}_{k}`. -/",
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

    # Theta<N>_Facts_Raw.lean
    flines = [HEADER]
    for k in range(nlat):
        flines.append(f"import TauTrack.Level{N}.Theta{N}_{k}_Raw")
    flines.extend([
        "",
        "/-!",
        f"# Zero-import length, bound, and newform-combination checks for `sh{N}_0..{nlat - 1}`",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"/-- Coefficients `a₀, …, a_{M_nf}` of `f_{N}`. -/",
        f"def an{N} : List Int := {common.fmt_list_int(data['an'])}",
        "",
    ])
    for k in range(nlat):
        flines.append("set_option maxRecDepth 100000 in")
        flines.append(f"theorem sh{N}_{k}_len : sh{N}_{k}.length = {lat_M[k] + 1} := by decide +kernel")
    flines.append("")
    for k in range(nlat):
        flines.append("set_option maxRecDepth 100000 in")
        flines.append(f"theorem sh{N}_{k}_lt : ∀ x ∈ sh{N}_{k}, x < 2 ^ {bits_list[k]} := by decide +kernel")
    flines.append("")
    # Linear combination for f_N: sum c_j * sh_j[m] = nf_den * an[m]
    nf_terms = data["nf_terms"]
    nf_den = data["nf_den"]
    # Linear-time O(M) kernel verification of the newform combination (avoids O(M^2) List.getD!)
    flines.extend([
        "private def scaleList (c : Int) : List Nat → List Int",
        "  | [] => []",
        "  | x :: xs => (c * (x : Int)) :: scaleList c xs",
        "",
        "private theorem scaleList_length (c : Int) : ∀ xs : List Nat, (scaleList c xs).length = xs.length",
        "  | [] => rfl",
        "  | _ :: xs => congrArg Nat.succ (scaleList_length c xs)",
        "",
        "private theorem scaleList_getD (c : Int) : ∀ (xs : List Nat) (m : Nat),",
        "    m < xs.length → (scaleList c xs).getD m 0 = c * (xs.getD m 0 : Int)",
        "  | [], _, h => absurd h (Nat.not_lt_zero _)",
        "  | _ :: _, 0, _ => rfl",
        "  | _ :: xs, m + 1, h => scaleList_getD c xs m (Nat.lt_of_succ_lt_succ h)",
        "",
        "private def addScaled (c : Int) : List Nat → List Int → List Int",
        "  | x :: xs, a :: acc => (a + c * (x : Int)) :: addScaled c xs acc",
        "  | _, _ => []",
        "",
        "private theorem addScaled_length (c : Int) : ∀ (xs : List Nat) (acc : List Int),",
        "    xs.length = acc.length → (addScaled c xs acc).length = acc.length",
        "  | [], [], _ => rfl",
        "  | _ :: xs, _ :: acc, h => congrArg Nat.succ (addScaled_length c xs acc (Nat.succ.inj h))",
        "  | [], _ :: _, h => Nat.noConfusion h",
        "  | _ :: _, [], h => Nat.noConfusion h",
        "",
        "private theorem addScaled_getD (c : Int) : ∀ (xs : List Nat) (acc : List Int) (m : Nat),",
        "    m < xs.length → m < acc.length →",
        "    (addScaled c xs acc).getD m 0 = acc.getD m 0 + c * (xs.getD m 0 : Int)",
        "  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)",
        "  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)",
        "  | _ :: _, _ :: _, 0, _, _ => rfl",
        "  | _ :: xs, _ :: acc, m + 1, hx, ha =>",
        "      addScaled_getD c xs acc m (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ ha)",
        "",
        "private def eqScaled (d : Int) : List Int → List Int → Bool",
        "  | [], [] => true",
        "  | x :: xs, y :: ys => decide (x = d * y) && eqScaled d xs ys",
        "  | _, _ => false",
        "",
        "private theorem eqScaled_sound (d : Int) : ∀ (xs ys : List Int),",
        "    eqScaled d xs ys = true → ∀ m < xs.length, xs.getD m 0 = d * ys.getD m 0",
        "  | [], [], _, _, hm => absurd hm (Nat.not_lt_zero _)",
        "  | _ :: xs, _ :: ys, h, m, hm => by",
        "      simp only [eqScaled, Bool.and_eq_true, decide_eq_true_eq] at h",
        "      cases m with",
        "      | zero => exact h.1",
        "      | succ k => exact eqScaled_sound d xs ys h.2 k (Nat.lt_of_succ_lt_succ hm)",
        "  | [], _ :: _, h, _, _ => Bool.noConfusion h",
        "  | _ :: _, [], h, _, _ => Bool.noConfusion h",
        "",
    ])
    # Build left-nested accumulator acc_0, acc_1, ..., acc_{r-1}
    i0, c0 = nf_terms[0]
    acc_expr = f"scaleList ({c0}) sh{N}_{i0}"
    lhs_expr = f"({c0}) * (sh{N}_{i0}.getD m 0 : Int)"
    flines.append(f"private def combAcc{N}_0 : List Int := {acc_expr}")
    flines.append(
        f"private theorem combAcc{N}_0_len : combAcc{N}_0.length = {M_nf + 1} := by"
    )
    flines.append(f"  rw [combAcc{N}_0, scaleList_length, sh{N}_{i0}_len]")
    for step_i, (idx, c) in enumerate(nf_terms[1:], start=1):
        flines.append(
            f"private def combAcc{N}_{step_i} : List Int := addScaled ({c}) sh{N}_{idx} combAcc{N}_{step_i - 1}"
        )
        flines.append(
            f"private theorem combAcc{N}_{step_i}_len : combAcc{N}_{step_i}.length = {M_nf + 1} := by"
        )
        flines.append(
            f"  rw [combAcc{N}_{step_i}, addScaled_length _ _ _ (by rw [sh{N}_{idx}_len, combAcc{N}_{step_i - 1}_len]), combAcc{N}_{step_i - 1}_len]"
        )
        lhs_expr = f"({lhs_expr}) + ({c}) * (sh{N}_{idx}.getD m 0 : Int)"
    last_i = len(nf_terms) - 1
    flines.extend([
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem sh{N}_comb_ok : eqScaled {nf_den} combAcc{N}_{last_i} an{N} = true := by decide +kernel",
        "",
        f"theorem sh{N}_comb : ∀ m ≤ {M_nf},",
        f"    {lhs_expr} = {nf_den} * an{N}.getD m 0 := by",
        "  intro m hm",
        f"  have h := eqScaled_sound {nf_den} combAcc{N}_{last_i} an{N} sh{N}_comb_ok m (by rw [combAcc{N}_{last_i}_len]; exact Nat.lt_succ_of_le hm)",
    ])
    for step_i in range(last_i, 0, -1):
        idx, c = nf_terms[step_i]
        flines.append(
            f"  rw [combAcc{N}_{step_i}, addScaled_getD _ _ _ m (by rw [sh{N}_{idx}_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc{N}_{step_i - 1}_len]; exact Nat.lt_succ_of_le hm)] at h"
        )
    flines.append(
        f"  rw [combAcc{N}_0, scaleList_getD _ _ m (by rw [sh{N}_{i0}_len]; exact Nat.lt_succ_of_le hm)] at h"
    )
    flines.extend([
        "  exact h",
        "",
        f"/-- The {nlat} theta shell lists indexed by `Nat`. -/",
        f"def sh{N} : Nat → List Nat",
    ])
    for k in range(nlat - 1):
        flines.append(f"  | {k} => sh{N}_{k}")
    flines.append(f"  | _ => sh{N}_{nlat - 1}")
    flines.extend(["", f"end TauTrack.Level{N}", ""])
    pf = out_dir / f"Theta{N}_Facts_Raw.lean"
    _write(pf, "\n".join(flines))
    written.append(pf)

    # Theta<N>.lean
    tlines = [
        HEADER,
        f"import TauTrack.Level{N}.Lattices{N}",
        "import TauTrack.HeegnerDenom.BoxSliceBridge",
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
        "",
        "/-!",
        f"# Assembled level-{N} theta series up to `q^{M_nf}` (newform lattices) and `q^{M_sturm}` (all lattices)",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker",
        "  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine",
        "open TauTrack.HeegnerDenom.BoxSliceBridge",
        "",
    ]
    for k in range(nlat):
        b0, b1, b2, b3 = bs_list[k]
        Mk = lat_M[k]
        tlines.extend([
            f"theorem qf_g{N}_{k} (a b c d : ℤ) : qf g{N}_{k}.G a b c d = q{N}_{k} a b c d := by",
            f"  simp [qf, q{N}_{k}, g{N}_{k}]",
            "",
        ])
        if fast_flags[k]:
            tlines.extend([
                f"theorem hist{N}_{k}_pure :",
                f"    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ {bits_list[k]}) {Mk} q{N}_{k} {b0} {b1} {b2} {b3} =",
                f"      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ {bits_list[k]}) sh{N}_{k} :=",
                f"  hist{N}_{k}_of_chol fun a b c d ↦ by",
                f"    dsimp only [chol{N}_{k}, q{N}_{k}]",
                "    ring",
                "",
            ])
        tlines.extend([
            f"/-- **`θ_{k}` up to `q^{Mk}`.** -/",
            f"theorem agree{N}_{k} : AgreeTo {Mk} (thetaZ g{N}_{k}) (zN sh{N}_{k}) :=",
            f"  agree_thetaZ_of_boxPowP (by norm_num) g{N}_{k} q{N}_{k} qf_g{N}_{k} {b0} {b1} {b2} {b3} sh{N}_{k}",
            f"    sh{N}_{k}_len sh{N}_{k}_lt (by norm_num) (by decide) (by decide) (by decide)",
            f"    (by decide) (by decide) hist{N}_{k}_pure",
            "",
        ])
    tlines.extend([
        f"theorem agree{N}_sturm : ∀ k < {nlat}, AgreeTo {M_sturm} (thetaZ (lat{N} k)) (zN (sh{N} k)) := by",
        "  intro k hk n hn",
        "  interval_cases k",
    ])
    for k in range(nlat):
        if lat_M[k] == M_sturm:
            tlines.append(f"  · exact agree{N}_{k} n hn")
        else:
            tlines.append(f"  · exact agree{N}_{k} n (by omega)")
    tlines.extend(["", f"end TauTrack.Level{N}", ""])
    pt = out_dir / f"Theta{N}.lean"
    _write(pt, "\n".join(tlines))
    written.append(pt)
    return written, bits_list


# ---------------------------------------------------------------------------
# 3. Newform<N>.lean
# ---------------------------------------------------------------------------

def emit_newform(out_dir: Path, data: Dict) -> Path:
    N = data["N"]
    S_nf = data["S_nf"]
    M_sq = (S_nf - 1) ** 2
    M_nf = data["M_nf"]
    nf_terms = data["nf_terms"]
    nf_den = data["nf_den"]
    assert nf_den == 2, f"Expected nf_den=2 for N={N}, got {nf_den}"
    assert sum(c for _, c in nf_terms) == 0

    # Pick last lattice in nf_terms as reference for halfDiffCusp!
    # Wait: halfDiffCusp g_i g_ref = (1/2) * (theta_i - theta_ref).
    # So sum_{i != ref} c_i * halfDiffCusp g_i g_ref = (1/2) * sum c_i * theta_i = f_N!
    ref_idx = nf_terms[-1][0]
    other_terms = [(idx, c) for idx, c in nf_terms if idx != ref_idx]
    assert len(other_terms) >= 1

    # Build cusp<N> as a left-associated sum of `(c : ℂ) • g_i.halfDiffCusp g_ref prime_N`
    def _term_cusp(idx: int, c: int) -> str:
        base = f"g{N}_{idx}.halfDiffCusp g{N}_{ref_idx} prime_{N}"
        if c == 1:
            return base
        return f"({_fmt_int_paren(c)} : ℂ) • {base}"

    cusp_expr = _term_cusp(other_terms[0][0], other_terms[0][1])
    for idx, c in other_terms[1:]:
        cusp_expr = f"({cusp_expr}) + {_term_cusp(idx, c)}"

    # Build explicit linear combination for qExpansion_cusp<N>_coeff
    coeff_rhs_parts = []
    for pos_i, (idx, c) in enumerate(nf_terms):
        rterm = f"(g{N}_{idx}.lattice.representationNumber (2 * m) : ℂ)"
        if c == 1:
            coeff_rhs_parts.append(rterm if pos_i == 0 else f"+ {rterm}")
        elif c == -1:
            coeff_rhs_parts.append(f"-{rterm}" if pos_i == 0 else f"- {rterm}")
        elif c > 0:
            coeff_rhs_parts.append(f"{c} * {rterm}" if pos_i == 0 else f"+ {c} * {rterm}")
        else:
            coeff_rhs_parts.append(f"({c}) * {rterm}" if pos_i == 0 else f"- {-c} * {rterm}")
    coeff_rhs = "(" + " ".join(coeff_rhs_parts) + ") / 2"

    # Build qExpansion_cusp<N>_coeff proof using qExpansion_add / qExpansion_smul cleanly via recursion!
    # Actually use a clean local helper `qExpansion_add_cusp` / `qExpansion_smul_cusp`!
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Theta{N}",
        "import TauTrack.BSDLadder.PrimeLevelNewform",
        "import TauTrack.Siegel.EvenQuatGramCusp",
        "",
        "/-!",
        f"# The rational newform `f_{N}` of level {N} and weight 2",
        "",
        f"Constructs `cusp{N}` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a",
        f"TauCeti `Newform {N} 2` via `TableEigen {N}` (`S = {S_nf}`, `M = {M_sq}`), and proves",
        f"`frickeSign = -1` (`a_{N} = 1`, `f_{N} ∣₂ W_{N} = -f_{N}`).",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open HeckeRing.GL2",
        "open scoped MatrixGroups ModularForm",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel",
        "  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine",
        "",
        f"private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 {N}).map (mapGL ℝ)) 2) :",
        "    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by",
        f"  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        f"  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_add hf hg",
        "",
        f"private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 {N}).map (mapGL ℝ)) 2) :",
        "    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by",
        f"  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map {N})",
        "  exact UpperHalfPlane.qExpansion_smul hf c",
        "",
        f"/-- **`f_{N}`** as a weight-2 cusp form on `Γ₀({N})`. -/",
        f"def cusp{N} : CuspForm ((Gamma0 {N}).map (mapGL ℝ)) 2 :=",
        f"  {cusp_expr}",
        "",
        f"theorem qExpansion_cusp{N}_coeff (m : ℕ) :",
        f"    (qExpansion 1 cusp{N}).coeff m =",
        f"      {coeff_rhs} := by",
        f"  rw [cusp{N}]",
        "  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,",
        "    EvenQuatGram.qExpansion_halfDiffCusp_coeff]",
        "  ring",
        "",
        f"/-- **The coefficients `a₀, …, a_{M_nf}` of `f_{N}`.** -/",
        f"theorem qExpansion_cusp{N}_coeff_eq (m : ℕ) (hm : m ≤ {M_nf}) :",
        f"    (qExpansion 1 cusp{N}).coeff m = (an{N}.getD m 0 : ℤ) := by",
    ]
    h_vars = []
    for idx, _ in nf_terms:
        lines.append(f"  have h{idx} := agree{N}_{idx} m hm")
        h_vars.append(f"h{idx}")
    lines.extend([
        f"  rw [coeff_thetaZ, zN] at {' '.join(h_vars)}",
        f"  have hs := sh{N}_comb m hm",
        f"  rw [{', '.join('← ' + hv for hv in h_vars)}] at hs",
        "  have hc := congrArg (Int.cast : ℤ → ℂ) hs",
        "  push_cast at hc",
        f"  rw [qExpansion_cusp{N}_coeff]",
        "  linear_combination hc / 2",
        "",
        f"/-- **`TableEigen {N}` for `f_{N}`**: `S = {S_nf}`, `M = {M_sq} = ({S_nf} − 1)²`. -/",
        f"def table{N} : TableEigen {N} where",
        f"  f := cusp{N}",
        f"  a := fun m ↦ an{N}.getD m 0",
        f"  S := {S_nf}",
        f"  M := {M_sq}",
        f"  prime := prime_{N}",
        "  sturm := by decide",
        "  S_le := by norm_num",
        "  two_lt := by norm_num",
        "  sq_le := by norm_num",
        f"  coeff m hm := qExpansion_cusp{N}_coeff_eq m (by omega)",
        "  one := by decide",
        "  hecke := by",
        "    intro p hpS hp i hi",
        "    interval_cases p <;> first",
        "      | (exfalso; revert hp; decide)",
        "      | (revert i; decide +kernel)",
        "",
        f"/-- **`f_{N}` as a TauCeti `Newform {N} 2` of trivial nebentypus.** -/",
        f"def newform{N} : Newform {N} 2 := table{N}.newform",
        "",
        f"theorem coe_newform{N} : ⇑newform{N}.toCuspForm = ⇑cusp{N} := table{N}.coe_newform",
        "",
        f"theorem newform{N}_χ : newform{N}.χ = 1 := table{N}.newform_χ",
        "",
        f"theorem qExpansion_newform{N}_coeff_eq (m : ℕ) (hm : m ≤ {M_nf}) :",
        f"    (qExpansion 1 newform{N}.toCuspForm).coeff m = (an{N}.getD m 0 : ℤ) := by",
        f"  rw [coe_newform{N}]",
        f"  exact qExpansion_cusp{N}_coeff_eq m hm",
        "",
        f"theorem coeff_cusp{N}_level : (qExpansion 1 cusp{N}).coeff {N} = 1 := by",
        f"  rw [qExpansion_cusp{N}_coeff_eq {N} (by norm_num)]",
        "  norm_cast",
        "",
        f"/-- **The Fricke sign of `newform{N}` is `−1`**: `a_{N} = −ε_{N} = 1`. -/",
        f"theorem frickeSign_newform{N} : newform{N}.frickeSign newform{N}_χ = -1 := by",
        f"  have hpsq : ¬ {N} ^ 2 ∣ {N} := by norm_num",
        f"  have h := newform{N}.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform{N}_χ",
        f"    prime_{N} dvd_rfl hpsq",
        "  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,",
        f"    newform{N}.atkinLehnerSign_self newform{N}_χ, coe_newform{N},",
        f"    coeff_cusp{N}_level] at h",
        "  linear_combination h",
        "",
        f"/-- **Fricke action on `cusp{N}`**: `f_{N} ∣₂ W_{N} = −f_{N}`. -/",
        f"theorem slash_fricke_cusp{N} :",
        f"    (⇑cusp{N} ∣[(2 : ℤ)] frickeGL ℝ {N}) = -⇑cusp{N} := by",
        f"  have h := coe_normalizedFrickeOperatorCusp (N := {N}) 2 newform{N}.toCuspForm",
        f"  rw [newform{N}.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform{N}_χ,",
        f"    frickeSign_newform{N}, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h",
        f"  rw [← coe_newform{N}, ← h]",
        "  ext τ",
        "  simp",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    p = out_dir / f"Newform{N}.lean"
    _write(p, "\n".join(lines))
    return p


# ---------------------------------------------------------------------------
# 4. EtaCert<N>_Raw.lean & EtaCert<N>.lean
# ---------------------------------------------------------------------------

def emit_eta_cert(out_dir: Path, data: Dict) -> List[Path]:
    N = data["N"]
    M = data["M_sturm"]
    M_x0 = data["M_x0"]
    pent = common.pent_series(M)
    pentN = common.expand_ser(pent, N, M)
    e4 = common.e4_series(M)
    e4N = common.expand_ser(e4, N, M)
    e6 = common.e6_series(M)
    e6N = common.expand_ser(e6, N, M)
    de4 = [n * e4[n] for n in range(M_x0 + 1)]
    de4N = [n * e4N[n] for n in range(M_x0 + 1)]

    # Largest |k| with k*(3k-1)/2 <= M:
    k_pent = 1
    while k_pent * (3 * k_pent - 1) // 2 <= M or k_pent * (3 * k_pent + 1) // 2 <= M:
        k_pent += 1
    # Check: for |k| > k_pent, k*(3k-1) >= 2*(M+1)
    assert (-k_pent - 1) * (3 * (-k_pent - 1) - 1) >= 2 * (M + 1)
    assert (k_pent + 1) * (3 * (k_pent + 1) - 1) >= 2 * (M + 1)

    rlines = [
        HEADER,
        "/-!",
        f"# Zero-import `q^{M}` tables for `pent`, `pent_{N}`, `E₄`, `E₄,{N}`, `E₆`, `E₆,{N}`",
        "-/",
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
        f"def de4Tab{N} : List Int := {common.fmt_list_int(de4)}",
        "",
        f"def de4NTab{N} : List Int := {common.fmt_list_int(de4N)}",
        "",
        "set_option maxRecDepth 100000 in",
        f"theorem pentTab{N}_len : pentTab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem pentNTab{N}_len : pentNTab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem e4Tab{N}_len : e4Tab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem e4NTab{N}_len : e4NTab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem e6Tab{N}_len : e6Tab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem e6NTab{N}_len : e6NTab{N}.length = {M + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem de4Tab{N}_len : de4Tab{N}.length = {M_x0 + 1} := by decide +kernel",
        "set_option maxRecDepth 100000 in",
        f"theorem de4NTab{N}_len : de4NTab{N}.length = {M_x0 + 1} := by decide +kernel",
        "",
        f"end TauTrack.Level{N}",
        "",
    ]
    pr = out_dir / f"EtaCert{N}_Raw.lean"
    _write(pr, "\n".join(rlines))

    # EtaCert<N>.lean
    elines = [
        HEADER,
        f"import TauTrack.Level{N}.EtaCert{N}_Raw",
        "import TauTrack.HeegnerDenom.DeltaFormN",
        "import TauTrack.HeegnerBridge.Instances.BaseOneModularCert",
        "",
        "/-!",
        f"# Certified `q^{M}` tables for `pent`, `E₄`, `E₆` and their level-{N} expansions",
        "-/",
        "",
        "open PowerSeries",
        "open TauTrack.BSDLadder.X0ThirtySeven (zT)",
        "open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)",
        "open TauTrack.HeegnerBridge.Instances",
        "open TauTrack.HeegnerDenom.DeltaFormN",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"private theorem pent_bound{N} {{k : ℤ}} (h : pentagonal k ≤ {M}) : -{k_pent} ≤ k ∧ k ≤ {k_pent} := by",
        "  rw [pentagonal_def] at h",
        "  by_contra hk",
        f"  have h2 : {2 * (M + 1)} ≤ k * (3 * k - 1) := by",
        "    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith",
        f"  have hM : {M + 1} ≤ k * (3 * k - 1) / 2 := by omega",
        "  have := Int.toNat_le.mp h",
        "  omega",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem pent{N}_val :",
        f"    ∀ k ∈ Finset.Icc (-{k_pent} : ℤ) {k_pent}, pentagonal k ≤ {M} → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab{N} (pentagonal k) := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem pent{N}_nonzero :",
        f"    ∀ m ≤ {M}, zT pentTab{N} m ≠ 0 → ∃ k ∈ Finset.Icc (-{k_pent} : ℤ) {k_pent}, pentagonal k = m := by",
        "  decide +kernel",
        "",
        f"theorem agreeZ_pent{N} : AgreeTo {M} (pentagonalSeries ℤ) (zT pentTab{N}) := by",
        "  intro n hn",
        "  by_cases h : n ∈ Set.range pentagonal",
        "  · obtain ⟨k, rfl⟩ := h",
        f"    have hk := pent_bound{N} hn",
        "    rw [coeff_pentagonalSeries_pentagonal]",
        f"    exact pent{N}_val k (Finset.mem_Icc.mpr hk) hn",
        "  · rw [coeff_pentagonalSeries_eq_zero ℤ h]",
        "    by_contra hne",
        f"    obtain ⟨k, -, hk⟩ := pent{N}_nonzero n hn (Ne.symm hne)",
        "    exact h ⟨k, hk⟩",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem pentN{N}_expand_ok :",
        f"    ∀ n ≤ {M}, pentNTab{N}.getD n 0 = if {N} ∣ n then pentTab{N}.getD (n / {N}) 0 else 0 := by",
        "  decide +kernel",
        "",
        f"theorem agreeZ_pentN{N} :",
        f"    AgreeTo {M} (PowerSeries.expand {N} (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab{N}) :=",
        f"  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent{N} n (by omega)) pentN{N}_expand_ok",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem e4List_{N}_eq : e4List {M} = e4Tab{N} := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem e6List_{N}_eq : e6List {M} = e6Tab{N} := by decide +kernel",
        "",
        f"theorem agreeZ_e4_{N} : AgreeTo {M} e4Z (zT e4Tab{N}) := by",
        f"  rw [← e4List_{N}_eq]; exact agreeZ_e4 {M}",
        "",
        f"theorem agreeZ_e6_{N} : AgreeTo {M} e6Z (zT e6Tab{N}) := by",
        f"  rw [← e6List_{N}_eq]; exact agreeZ_e6 {M}",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem e4N{N}_expand_ok :",
        f"    ∀ n ≤ {M}, e4NTab{N}.getD n 0 = if {N} ∣ n then e4Tab{N}.getD (n / {N}) 0 else 0 := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem e6N{N}_expand_ok :",
        f"    ∀ n ≤ {M}, e6NTab{N}.getD n 0 = if {N} ∣ n then e6Tab{N}.getD (n / {N}) 0 else 0 := by",
        "  decide +kernel",
        "",
        f"theorem agreeZ_e4N_{N} : AgreeTo {M} (e4NZ {N}) (zT e4NTab{N}) :=",
        f"  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_{N} n (by omega)) e4N{N}_expand_ok",
        "",
        f"theorem agreeZ_e6N_{N} : AgreeTo {M} (e6NZ {N}) (zT e6NTab{N}) :=",
        f"  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_{N} n (by omega)) e6N{N}_expand_ok",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem de4_{N}_ok :",
        f"    ∀ n ≤ {M_x0}, de4Tab{N}.getD n 0 = (n : ℤ) * e4Tab{N}.getD n 0 := by decide +kernel",
        "",
        "set_option maxRecDepth 100000 in",
        f"private theorem de4N_{N}_ok :",
        f"    ∀ n ≤ {M_x0}, de4NTab{N}.getD n 0 = (n : ℤ) * e4NTab{N}.getD n 0 := by decide +kernel",
        "",
        f"theorem agreeZ_de4_{N} : AgreeTo {M_x0} (Szpiro.Cartier.theta e4Z) (zT de4Tab{N}) := fun n hn ↦ by",
        f"  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_{N} n (by omega), zT, zT, de4_{N}_ok n hn]",
        "",
        f"theorem agreeZ_de4N_{N} : AgreeTo {M_x0} (Szpiro.Cartier.theta (e4NZ {N})) (zT de4NTab{N}) := fun n hn ↦ by",
        f"  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_{N} n (by omega), zT, zT, de4N_{N}_ok n hn]",
        "",
        f"end TauTrack.Level{N}",
        "",
    ]
    pe = out_dir / f"EtaCert{N}.lean"
    _write(pe, "\n".join(elines))
    return [pr, pe]


# ---------------------------------------------------------------------------
# 5. X0<N>_Raw.lean & X0<N>.lean
# ---------------------------------------------------------------------------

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
    # Lean Int.emod returns a value in [0, M) for M > 0 (Python % does the same!)
    return (a * b) % M


def _cmul_lean(expr: str, c: int) -> str:
    if c >= 0:
        return f"(cert_cmul_pos ({expr}) {c} (Int.natCast_nonneg {c}))"
    return f"(cert_cmul_neg ({expr}) {-c} (Int.natCast_nonneg {-c}))"


def _lin_comb_lean(terms: List[Tuple[int, str]], mul_op: str = "*", zero_str: str = "0") -> str:
    """Emit a clean left-associated sum of `(c, expr)` terms."""
    nz = [(c, e) for c, e in terms if c != 0]
    if not nz:
        return zero_str
    parts = []
    for c, e in nz:
        if c == 1:
            parts.append(e)
        elif c == -1:
            parts.append(f"(-1) {mul_op} ({e})" if mul_op == "*" else f"(-1 : ℂ) • ({e})")
        else:
            if mul_op == "*":
                parts.append(f"{_fmt_int_paren(c)} * ({e})")
            elif mul_op == "C":
                parts.append(f"C {_fmt_int_paren(c)} * ({e})")
            elif mul_op == "smul":
                parts.append(f"({_fmt_int_paren(c)} : ℂ) • ({e})")
            elif mul_op == "abs":
                parts.append(f"{abs(c)} * ({e})")
            else:
                raise ValueError(mul_op)
    acc = parts[0]
    for p in parts[1:]:
        acc = f"({acc}) + {p}"
    return acc


def emit_x0(out_dir: Path, data: Dict, fg: Dict) -> List[Path]:
    spec = data["spec"]
    N = data["N"]
    M_x0 = data["M_x0"]
    wt = fg["wt"]
    basis_tags = fg["basis_tags"]
    cF = fg["cF"]
    cG = fg["cG"]
    lead_c = fg["lead_c"]
    nf_terms = data["nf_terms"]
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    b4_2 = 2 * b4

    # Active basis indices appearing in F or G
    active_b = [i for i in range(len(basis_tags)) if cF[i] != 0 or cG[i] != 0]
    # Collect lattices referenced in active_b or nf_terms
    used_lats = set(idx for idx, _ in nf_terms)
    uses_e4 = False
    uses_e4N = False
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            used_lats.add(tag[1])
        elif tag[0] == "pair":
            used_lats.add(tag[1])
            used_lats.add(tag[2])
        elif tag[0] == "e4":
            uses_e4 = True
        elif tag[0] == "e4N":
            uses_e4N = True
    used_lats_sorted = sorted(used_lats)

    # Compute exact mS bound in Python to choose BB = 2^bits!
    thetas_x0 = {k: data["thetas"][k][: M_x0 + 1] for k in used_lats_sorted}
    Mn = {k: sum(thetas_x0[k]) for k in used_lats_sorted}
    DMn = {k: sum(i * v for i, v in enumerate(thetas_x0[k])) for k in used_lats_sorted}
    e4_x0 = common.e4_series(M_x0)
    e4N_x0 = common.expand_ser(e4_x0, N, M_x0)
    de4_x0 = [i * v for i, v in enumerate(e4_x0)]
    de4N_x0 = [i * v for i, v in enumerate(e4N_x0)]
    mE4 = _pack_zabs(e4_x0)
    mE4N = _pack_zabs(e4N_x0)
    dmE4 = _pack_zabs(de4_x0)
    dmE4N = _pack_zabs(de4N_x0)

    def m_basis(bi: int) -> int:
        tag = basis_tags[bi]
        if tag[0] == "th":
            return Mn[tag[1]]
        if tag[0] == "e4":
            return mE4
        if tag[0] == "e4N":
            return mE4N
        return Mn[tag[1]] * Mn[tag[2]]

    def dm_basis(bi: int) -> int:
        tag = basis_tags[bi]
        if tag[0] == "th":
            return DMn[tag[1]]
        if tag[0] == "e4":
            return dmE4
        if tag[0] == "e4N":
            return dmE4N
        return DMn[tag[1]] * Mn[tag[2]] + Mn[tag[1]] * DMn[tag[2]]

    mF = sum(abs(cF[bi]) * m_basis(bi) for bi in active_b if cF[bi] != 0)
    mG = sum(abs(cG[bi]) * m_basis(bi) for bi in active_b if cG[bi] != 0)
    dmF = sum(abs(cF[bi]) * dm_basis(bi) for bi in active_b if cF[bi] != 0)
    dmG = sum(abs(cG[bi]) * dm_basis(bi) for bi in active_b if cG[bi] != 0)
    mH = mF * dmG + mG * dmF
    mPhi = sum(abs(c) * Mn[idx] for idx, c in nf_terms)
    mI = (
        4 * (mG * mG * mG)
        + abs(b2) * (mG * mG * mF)
        + abs(b4_2) * (mG * (mF * mF))
        + abs(b6) * (mF * mF * mF)
    )
    mS = 4 * (mH * mH) + (mPhi * mPhi) * (mF * mI)

    bits = ((mS.bit_length() + 16 + 63) // 64) * 64
    BB = 1 << bits
    MM = BB ** (M_x0 + 1)
    assert mS < BB

    # Verify exact Kronecker identity mod MM in Python!
    E_th = {k: _pack_ip(BB, thetas_x0[k]) for k in used_lats_sorted}
    DE_th = {k: _pack_dp(BB, thetas_x0[k]) for k in used_lats_sorted}
    E_e4 = _pack_zp(BB, e4_x0)
    E_e4N = _pack_zp(BB, e4N_x0)
    DE_e4 = _pack_zp(BB, de4_x0)
    DE_e4N = _pack_zp(BB, de4N_x0)

    def e_basis(bi: int) -> int:
        tag = basis_tags[bi]
        if tag[0] == "th":
            return E_th[tag[1]]
        if tag[0] == "e4":
            return E_e4
        if tag[0] == "e4N":
            return E_e4N
        return _mul_mod(MM, E_th[tag[1]], E_th[tag[2]])

    def de_basis(bi: int) -> int:
        tag = basis_tags[bi]
        if tag[0] == "th":
            return DE_th[tag[1]]
        if tag[0] == "e4":
            return DE_e4
        if tag[0] == "e4N":
            return DE_e4N
        return _mul_mod(MM, DE_th[tag[1]], E_th[tag[2]]) + _mul_mod(MM, E_th[tag[1]], DE_th[tag[2]])

    eF_v = sum(cF[bi] * e_basis(bi) for bi in active_b if cF[bi] != 0) % MM
    eG_v = sum(cG[bi] * e_basis(bi) for bi in active_b if cG[bi] != 0) % MM
    deF_v = sum(cF[bi] * de_basis(bi) for bi in active_b if cF[bi] != 0) % MM
    deG_v = sum(cG[bi] * de_basis(bi) for bi in active_b if cG[bi] != 0) % MM
    eH_v = (_mul_mod(MM, eF_v, deG_v) - _mul_mod(MM, eG_v, deF_v)) % MM
    ePhi_v = sum(c * E_th[idx] for idx, c in nf_terms) % MM
    eG2 = _mul_mod(MM, eG_v, eG_v)
    eF2 = _mul_mod(MM, eF_v, eF_v)
    eI_v = (
        4 * _mul_mod(MM, eG2, eG_v)
        + b2 * _mul_mod(MM, eG2, eF_v)
        + b4_2 * _mul_mod(MM, eG_v, eF2)
        + b6 * _mul_mod(MM, eF2, eF_v)
    ) % MM
    eS_v = (
        4 * _mul_mod(MM, eH_v, eH_v)
        - _mul_mod(MM, _mul_mod(MM, ePhi_v, ePhi_v), _mul_mod(MM, eF_v, eI_v))
    ) % MM
    assert eS_v == 0, f"Kronecker X0 check FAILED for N={N}!"

    # --- Emit X0<N>_Raw.lean ---
    rlines = [
        HEADER,
        f"import TauTrack.Level{N}.Theta{N}_Facts_Raw",
    ]
    if uses_e4 or uses_e4N:
        rlines.append(f"import TauTrack.Level{N}.EtaCert{N}_Raw")
    rlines.extend([
        "",
        "/-!",
        f"# Zero-import weight-{4 * wt + 4} Kronecker certificate for `X₀({N}) → {spec.label}` (Sturm {M_x0})",
        "-/",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.HeegnerDenom.BoxSlicePure",
        "",
        f"def BBx0_{N} : Int := 2 ^ {bits}",
        f"def MMx0_{N} : Int := BBx0_{N} ^ {M_x0 + 1}",
        "",
        f"def shX0_{N} (k : Nat) : List Nat := (sh{N} k).take {M_x0 + 1}",
        "",
        "set_option maxRecDepth 100000 in",
        f"theorem length_shX0_{N} : ∀ k < {data['nlat']}, (shX0_{N} k).length = {M_x0 + 1} := by decide +kernel",
        "",
        f"def Ex0_{N} (k : Nat) : Int := packIP BBx0_{N} (shX0_{N} k)",
        f"def Mx0_{N} (k : Nat) : Int := packIP 1 (shX0_{N} k)",
        f"def DEx0_{N} (k : Nat) : Int := packDP BBx0_{N} 0 (shX0_{N} k)",
        f"def DMx0_{N} (k : Nat) : Int := packDP 1 0 (shX0_{N} k)",
        "",
    ])
    if uses_e4:
        rlines.extend([
            f"def e4X0_{N} : List Int := e4Tab{N}.take {M_x0 + 1}",
            f"theorem length_e4X0_{N} : e4X0_{N}.length = {M_x0 + 1} := by decide +kernel",
            f"def Ee4_{N} : Int := packZP BBx0_{N} e4X0_{N}",
            f"def Me4_{N} : Int := packZAbsP e4X0_{N}",
            f"def DEe4_{N} : Int := packZP BBx0_{N} de4Tab{N}",
            f"def DMe4_{N} : Int := packZAbsP de4Tab{N}",
            "",
        ])
    if uses_e4N:
        rlines.extend([
            f"def e4NX0_{N} : List Int := e4NTab{N}.take {M_x0 + 1}",
            f"theorem length_e4NX0_{N} : e4NX0_{N}.length = {M_x0 + 1} := by decide +kernel",
            f"def Ee4N_{N} : Int := packZP BBx0_{N} e4NX0_{N}",
            f"def Me4N_{N} : Int := packZAbsP e4NX0_{N}",
            f"def DEe4N_{N} : Int := packZP BBx0_{N} de4NTab{N}",
            f"def DMe4N_{N} : Int := packZAbsP de4NTab{N}",
            "",
        ])

    # Emit per-basis packed evaluations (only for active_b!)
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            i = tag[1]
            rlines.append(f"def eB_{N}_{bi} : Int := Ex0_{N} {i}")
            rlines.append(f"def mB_{N}_{bi} : Int := Mx0_{N} {i}")
            rlines.append(f"def deB_{N}_{bi} : Int := DEx0_{N} {i}")
            rlines.append(f"def dmB_{N}_{bi} : Int := DMx0_{N} {i}")
        elif tag[0] == "e4":
            rlines.append(f"def eB_{N}_{bi} : Int := Ee4_{N}")
            rlines.append(f"def mB_{N}_{bi} : Int := Me4_{N}")
            rlines.append(f"def deB_{N}_{bi} : Int := DEe4_{N}")
            rlines.append(f"def dmB_{N}_{bi} : Int := DMe4_{N}")
        elif tag[0] == "e4N":
            rlines.append(f"def eB_{N}_{bi} : Int := Ee4N_{N}")
            rlines.append(f"def mB_{N}_{bi} : Int := Me4N_{N}")
            rlines.append(f"def deB_{N}_{bi} : Int := DEe4N_{N}")
            rlines.append(f"def dmB_{N}_{bi} : Int := DMe4N_{N}")
        else:
            i, j = tag[1], tag[2]
            rlines.append(f"def eB_{N}_{bi} : Int := mulModP MMx0_{N} (Ex0_{N} {i}) (Ex0_{N} {j})")
            rlines.append(f"def mB_{N}_{bi} : Int := Mx0_{N} {i} * Mx0_{N} {j}")
            rlines.append(f"def deB_{N}_{bi} : Int := mulModP MMx0_{N} (DEx0_{N} {i}) (Ex0_{N} {j}) + mulModP MMx0_{N} (Ex0_{N} {i}) (DEx0_{N} {j})")
            rlines.append(f"def dmB_{N}_{bi} : Int := DMx0_{N} {i} * Mx0_{N} {j} + Mx0_{N} {i} * DMx0_{N} {j}")
    rlines.append("")

    f_nz = [(cF[bi], bi) for bi in active_b if cF[bi] != 0]
    g_nz = [(cG[bi], bi) for bi in active_b if cG[bi] != 0]

    def _raw_sum(pairs, prefix: str, use_abs: bool = False) -> str:
        if use_abs:
            parts = [f"{abs(c)} * {prefix}_{N}_{bi}" for c, bi in pairs]
        else:
            parts = [f"{_fmt_int_paren(c)} * {prefix}_{N}_{bi}" for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    def _raw_sum_nf(use_abs: bool = False) -> str:
        if use_abs:
            parts = [f"{abs(c)} * Mx0_{N} {idx}" for idx, c in nf_terms]
        else:
            parts = [f"{_fmt_int_paren(c)} * Ex0_{N} {idx}" for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    rlines.extend([
        f"def eF_{N} : Int := ({_raw_sum(f_nz, 'eB')}) % MMx0_{N}",
        f"def eG_{N} : Int := ({_raw_sum(g_nz, 'eB')}) % MMx0_{N}",
        f"def deF_{N} : Int := ({_raw_sum(f_nz, 'deB')}) % MMx0_{N}",
        f"def deG_{N} : Int := ({_raw_sum(g_nz, 'deB')}) % MMx0_{N}",
        f"def eH_{N} : Int := (mulModP MMx0_{N} eF_{N} deG_{N} - mulModP MMx0_{N} eG_{N} deF_{N}) % MMx0_{N}",
        f"def ePhi_{N} : Int := ({_raw_sum_nf(False)}) % MMx0_{N}",
        f"def eG2_{N} : Int := mulModP MMx0_{N} eG_{N} eG_{N}",
        f"def eF2_{N} : Int := mulModP MMx0_{N} eF_{N} eF_{N}",
        f"def eI_{N} : Int := (4 * mulModP MMx0_{N} eG2_{N} eG_{N} + {_fmt_int_paren(b2)} * mulModP MMx0_{N} eG2_{N} eF_{N} + {_fmt_int_paren(b4_2)} * mulModP MMx0_{N} eG_{N} eF2_{N} + {_fmt_int_paren(b6)} * mulModP MMx0_{N} eF2_{N} eF_{N}) % MMx0_{N}",
        f"def eS_{N} : Int := 4 * mulModP MMx0_{N} eH_{N} eH_{N} - mulModP MMx0_{N} (mulModP MMx0_{N} ePhi_{N} ePhi_{N}) (mulModP MMx0_{N} eF_{N} eI_{N})",
        "",
        f"def mF_{N} : Int := {_raw_sum(f_nz, 'mB', True)}",
        f"def mG_{N} : Int := {_raw_sum(g_nz, 'mB', True)}",
        f"def dmF_{N} : Int := {_raw_sum(f_nz, 'dmB', True)}",
        f"def dmG_{N} : Int := {_raw_sum(g_nz, 'dmB', True)}",
        f"def mH_{N} : Int := mF_{N} * dmG_{N} + mG_{N} * dmF_{N}",
        f"def mPhi_{N} : Int := {_raw_sum_nf(True)}",
        f"def mG2_{N} : Int := mG_{N} * mG_{N}",
        f"def mF2_{N} : Int := mF_{N} * mF_{N}",
        f"def mI_{N} : Int := 4 * (mG2_{N} * mG_{N}) + {abs(b2)} * (mG2_{N} * mF_{N}) + {abs(b4_2)} * (mG_{N} * mF2_{N}) + {abs(b6)} * (mF2_{N} * mF_{N})",
        f"def mS_{N} : Int := 4 * (mH_{N} * mH_{N}) + (mPhi_{N} * mPhi_{N}) * (mF_{N} * mI_{N})",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem eS_{N}_mod : eS_{N} % MMx0_{N} = 0 := by decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"theorem mS_{N}_lt : mS_{N} < BBx0_{N} := by decide +kernel",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    pr = out_dir / f"X0{N}_Raw.lean"
    _write(pr, "\n".join(rlines))

    # --- Emit X0<N>.lean ---
    xlines = [
        HEADER,
        f"import TauTrack.Level{N}.Newform{N}",
        f"import TauTrack.Level{N}.X0{N}_Raw",
        "import TauTrack.BSDLadder.ThetaParam",
    ]
    if uses_e4 or uses_e4N:
        xlines.append(f"import TauTrack.Level{N}.EtaCert{N}")
    xlines.extend([
        "",
        "/-!",
        f"# `X₀({N})` covers `{spec.label}`: weight-{wt} parametrization and weight-{4 * wt + 4} Weierstrass identity",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open PowerSeries",
        "open scoped MatrixGroups",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam",
        "open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)",
        "open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)",
        "open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge",
    ])
    if uses_e4 or uses_e4N:
        xlines.append("open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN")
    xlines.extend([
        "",
        f"theorem agreeX0_{N} : ∀ k < {data['nlat']}, AgreeTo {M_x0} (thetaZ (lat{N} k)) (zN (shX0_{N} k)) := by",
        "  intro k hk n hn",
        f"  have htake (l : List ℕ) : zN (l.take {M_x0 + 1}) n = zN l n := by",
        f"    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_x0 + 1})]",
        f"  simpa [shX0_{N}, htake] using agree{N}_sturm k hk n (by omega)",
        "",
        "/-! ## Basis elements and integral series -/",
        "",
    ])

    # Define bZ_{N}_{bi} : ℤ⟦X⟧ for each bi in active_b
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            xlines.append(f"noncomputable def bZ_{N}_{bi} : ℤ⟦X⟧ := thetaZ g{N}_{tag[1]}")
        elif tag[0] == "e4":
            xlines.append(f"noncomputable def bZ_{N}_{bi} : ℤ⟦X⟧ := e4Z")
        elif tag[0] == "e4N":
            xlines.append(f"noncomputable def bZ_{N}_{bi} : ℤ⟦X⟧ := e4NZ {N}")
        else:
            xlines.append(f"noncomputable def bZ_{N}_{bi} : ℤ⟦X⟧ := thetaZ g{N}_{tag[1]} * thetaZ g{N}_{tag[2]}")
    xlines.append("")

    def _series_sum(pairs, pref: str) -> str:
        parts = [f"C {_fmt_int_paren(c)} * {pref}_{N}_{bi}" for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    def _nf_series_sum() -> str:
        parts = [f"C {_fmt_int_paren(c)} * thetaZ g{N}_{idx}" for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    xlines.extend([
        f"noncomputable def phi{N} : ℤ⟦X⟧ := {_nf_series_sum()}",
        f"noncomputable def F{N} : ℤ⟦X⟧ := {_series_sum(f_nz, 'bZ')}",
        f"noncomputable def G{N} : ℤ⟦X⟧ := {_series_sum(g_nz, 'bZ')}",
        f"noncomputable def h{N} : ℤ⟦X⟧ := F{N} * Szpiro.Cartier.theta G{N} - G{N} * Szpiro.Cartier.theta F{N}",
        f"noncomputable def inner{N} : ℤ⟦X⟧ :=",
        f"  4 * G{N} ^ 3 + C {_fmt_int_paren(b2)} * G{N} ^ 2 * F{N} + C {_fmt_int_paren(b4_2)} * G{N} * F{N} ^ 2 + C {_fmt_int_paren(b6)} * F{N} ^ 3",
        "",
        f"private theorem cert_thX0_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    Cert BBx0_{N} {M_x0} (thetaZ (lat{N} k)) (Ex0_{N} k) (Mx0_{N} k) :=",
        f"  cert_of_agree_pure BBx0_{N} (agreeX0_{N} k hk) (length_shX0_{N} k hk)",
        "",
        f"private theorem cert_dthX0_{N} {{k : ℕ}} (hk : k < {data['nlat']}) :",
        f"    Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta (thetaZ (lat{N} k))) (DEx0_{N} k) (DMx0_{N} k) :=",
        f"  cert_theta_of_agree_pure BBx0_{N} (agreeX0_{N} k hk) (length_shX0_{N} k hk)",
        "",
    ])
    if uses_e4:
        xlines.extend([
            f"private theorem agree_e4X0_{N} : AgreeTo {M_x0} e4Z (zT e4X0_{N}) := fun n hn ↦ by",
            f"  have htake : zT (e4Tab{N}.take {M_x0 + 1}) n = zT e4Tab{N} n := by",
            f"    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_x0 + 1})]",
            f"  simpa [e4X0_{N}, htake] using agreeZ_e4_{N} n (by omega)",
            "",
            f"private theorem cert_e4X0_{N} : Cert BBx0_{N} {M_x0} e4Z Ee4_{N} Me4_{N} :=",
            f"  cert_of_agree_zT_pure BBx0_{N} agree_e4X0_{N} length_e4X0_{N}",
            "",
            f"private theorem cert_de4X0_{N} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta e4Z) DEe4_{N} DMe4_{N} :=",
            f"  cert_of_agree_zT_pure BBx0_{N} agreeZ_de4_{N} de4Tab{N}_len",
            "",
        ])
    if uses_e4N:
        xlines.extend([
            f"private theorem agree_e4NX0_{N} : AgreeTo {M_x0} (e4NZ {N}) (zT e4NX0_{N}) := fun n hn ↦ by",
            f"  have htake : zT (e4NTab{N}.take {M_x0 + 1}) n = zT e4NTab{N} n := by",
            f"    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < {M_x0 + 1})]",
            f"  simpa [e4NX0_{N}, htake] using agreeZ_e4N_{N} n (by omega)",
            "",
            f"private theorem cert_e4NX0_{N} : Cert BBx0_{N} {M_x0} (e4NZ {N}) Ee4N_{N} Me4N_{N} :=",
            f"  cert_of_agree_zT_pure BBx0_{N} agree_e4NX0_{N} length_e4NX0_{N}",
            "",
            f"private theorem cert_de4NX0_{N} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta (e4NZ {N})) DEe4N_{N} DMe4N_{N} :=",
            f"  cert_of_agree_zT_pure BBx0_{N} agreeZ_de4N_{N} de4NTab{N}_len",
            "",
        ])

    # Per-basis Certs
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            i = tag[1]
            xlines.append(f"private theorem cert_b_{N}_{bi} : Cert BBx0_{N} {M_x0} bZ_{N}_{bi} eB_{N}_{bi} mB_{N}_{bi} := cert_thX0_{N} (k := {i}) (by decide)")
            xlines.append(f"private theorem cert_db_{N}_{bi} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta bZ_{N}_{bi}) deB_{N}_{bi} dmB_{N}_{bi} := cert_dthX0_{N} (k := {i}) (by decide)")
        elif tag[0] == "e4":
            xlines.append(f"private theorem cert_b_{N}_{bi} : Cert BBx0_{N} {M_x0} bZ_{N}_{bi} eB_{N}_{bi} mB_{N}_{bi} := cert_e4X0_{N}")
            xlines.append(f"private theorem cert_db_{N}_{bi} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta bZ_{N}_{bi}) deB_{N}_{bi} dmB_{N}_{bi} := cert_de4X0_{N}")
        elif tag[0] == "e4N":
            xlines.append(f"private theorem cert_b_{N}_{bi} : Cert BBx0_{N} {M_x0} bZ_{N}_{bi} eB_{N}_{bi} mB_{N}_{bi} := cert_e4NX0_{N}")
            xlines.append(f"private theorem cert_db_{N}_{bi} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta bZ_{N}_{bi}) deB_{N}_{bi} dmB_{N}_{bi} := cert_de4NX0_{N}")
        else:
            i, j = tag[1], tag[2]
            xlines.append(f"private theorem cert_b_{N}_{bi} : Cert BBx0_{N} {M_x0} bZ_{N}_{bi} eB_{N}_{bi} mB_{N}_{bi} :=")
            xlines.append(f"  cert_mul_modP (cert_thX0_{N} (k := {i}) (by decide)) (cert_thX0_{N} (k := {j}) (by decide))")
            xlines.append(f"private theorem cert_db_{N}_{bi} : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta bZ_{N}_{bi}) deB_{N}_{bi} dmB_{N}_{bi} := by")
            xlines.append(f"  rw [bZ_{N}_{bi}, Szpiro.Cartier.theta_mul]")
            xlines.append(f"  exact (cert_mul_modP (cert_dthX0_{N} (k := {i}) (by decide)) (cert_thX0_{N} (k := {j}) (by decide))).add")
            xlines.append(f"    (cert_mul_modP (cert_thX0_{N} (k := {i}) (by decide)) (cert_dthX0_{N} (k := {j}) (by decide)))")
    xlines.append("")

    xlines.extend([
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

    def _cert_comb(pairs, cpref: str) -> str:
        parts = [_cmul_lean(f"{cpref}_{N}_{bi}", c) for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return f"cert_mod_eq ({acc})"

    def _cert_nf() -> str:
        parts = [_cmul_lean(f"cert_thX0_{N} (k := {idx}) (by decide)", c) for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}).add {p}"
        return f"cert_mod_eq ({acc})"

    xlines.extend([
        f"private theorem cert_S{N} :",
        f"    Cert BBx0_{N} {M_x0} (4 * h{N} ^ 2 - phi{N} ^ 2 * (F{N} * inner{N})) eS_{N} mS_{N} := by",
        f"  have hF : Cert BBx0_{N} {M_x0} F{N} eF_{N} mF_{N} :=",
        f"    {_cert_comb(f_nz, 'cert_b')}",
        f"  have hG : Cert BBx0_{N} {M_x0} G{N} eG_{N} mG_{N} :=",
        f"    {_cert_comb(g_nz, 'cert_b')}",
        f"  have hDF : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta F{N}) deF_{N} dmF_{N} := by",
        f"    rw [F{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"    exact {_cert_comb(f_nz, 'cert_db')}",
        f"  have hDG : Cert BBx0_{N} {M_x0} (Szpiro.Cartier.theta G{N}) deG_{N} dmG_{N} := by",
        f"    rw [G{N}]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]",
        f"    exact {_cert_comb(g_nz, 'cert_db')}",
        f"  have hH : Cert BBx0_{N} {M_x0} h{N} eH_{N} mH_{N} :=",
        "    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))",
        f"  have hP : Cert BBx0_{N} {M_x0} phi{N} ePhi_{N} mPhi_{N} :=",
        f"    {_cert_nf()}",
        f"  have hG2 : Cert BBx0_{N} {M_x0} (G{N} * G{N}) eG2_{N} mG2_{N} := cert_mul_modP hG hG",
        f"  have hF2 : Cert BBx0_{N} {M_x0} (F{N} * F{N}) eF2_{N} mF2_{N} := cert_mul_modP hF hF",
        f"  have h1 := {_cmul_lean('cert_mul_modP hG2 hG', 4)}",
        f"  have h2 := {_cmul_lean('cert_mul_modP hG2 hF', b2)}",
        f"  have h3 := {_cmul_lean('cert_mul_modP hG hF2', b4_2)}",
        f"  have h4 := {_cmul_lean('cert_mul_modP hF2 hF', b6)}",
        f"  have hI : Cert BBx0_{N} {M_x0} inner{N} eI_{N} mI_{N} := by",
        "    have h := cert_mod_eq (((h1.add h2).add h3).add h4)",
        f"    have heq : C 4 * (G{N} * G{N} * G{N}) + C {_fmt_int_paren(b2)} * (G{N} * G{N} * F{N}) +",
        f"        C {_fmt_int_paren(b4_2)} * (G{N} * (F{N} * F{N})) + C {_fmt_int_paren(b6)} * (F{N} * F{N} * F{N}) = inner{N} := by",
        f"      rw [inner{N}]; simp only [map_ofNat]; ring",
        "    rwa [heq] at h",
        f"  have hS : C 4 * (h{N} * h{N}) - (phi{N} * phi{N}) * (F{N} * inner{N}) =",
        f"      4 * h{N} ^ 2 - phi{N} ^ 2 * (F{N} * inner{N}) := by simp only [map_ofNat]; ring",
        "  rw [← hS]",
        f"  exact ({_cmul_lean('cert_mul_modP hH hH', 4)}).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))",
        "",
        f"theorem coeffs{N} : ∀ n ≤ {M_x0},",
        f"    coeff n (4 * h{N} ^ 2) = coeff n (phi{N} ^ 2 * (F{N} * inner{N})) := by",
        "  intro n hn",
        f"  have h := cert_S{N}.coeff_eq_zero eS_{N}_mod mS_{N}_lt n hn",
        "  rw [map_sub, sub_eq_zero] at h",
        "  exact h",
        "",
        f"/-! ## Modular forms on `Γ₀({N})` and Sturm's bound -/",
        "",
        "noncomputable section Forms",
        "",
    ])

    # Define bMF_{N}_{bi} : ModularForm (Γ N) wt
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            xlines.append(f"def bMF_{N}_{bi} : ModularForm (Γ {N}) 2 := g{N}_{tag[1]}.thetaForm")
        elif tag[0] == "e4":
            xlines.append(f"def bMF_{N}_{bi} : ModularForm (Γ {N}) 4 := e4Form {N}")
        elif tag[0] == "e4N":
            xlines.append(f"def bMF_{N}_{bi} : ModularForm (Γ {N}) 4 := e4NForm {N}")
        else:
            xlines.append(f"def bMF_{N}_{bi} : ModularForm (Γ {N}) 4 := ModularForm.mcast (by norm_num) (g{N}_{tag[1]}.thetaForm.mul g{N}_{tag[2]}.thetaForm)")
    xlines.append("")
    for bi in active_b:
        tag = basis_tags[bi]
        if tag[0] == "th":
            xlines.append(f"theorem map_bZ_{N}_{bi} : PowerSeries.map (Int.castRingHom ℂ) bZ_{N}_{bi} = qExpansion 1 bMF_{N}_{bi} := map_thetaZ g{N}_{tag[1]}")
        elif tag[0] == "e4":
            xlines.append(f"theorem map_bZ_{N}_{bi} : PowerSeries.map (Int.castRingHom ℂ) bZ_{N}_{bi} = qExpansion 1 bMF_{N}_{bi} := map_e4Z {N}")
        elif tag[0] == "e4N":
            xlines.append(f"theorem map_bZ_{N}_{bi} : PowerSeries.map (Int.castRingHom ℂ) bZ_{N}_{bi} = qExpansion 1 bMF_{N}_{bi} := map_e4NZ {N}")
        else:
            xlines.append(f"theorem map_bZ_{N}_{bi} : PowerSeries.map (Int.castRingHom ℂ) bZ_{N}_{bi} = qExpansion 1 bMF_{N}_{bi} := by")
            xlines.append(f"  simp only [bZ_{N}_{bi}, map_mul, map_thetaZ, bMF_{N}_{bi}, ModularForm.qExpansion_mcast, qExpansion_mul']")
    xlines.append("")

    def _mf_sum(pairs, pref: str) -> str:
        parts = [f"({_fmt_int_paren(c)} : ℂ) • {pref}_{N}_{bi}" for c, bi in pairs]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    def _nf_mf_sum() -> str:
        parts = [f"({_fmt_int_paren(c)} : ℂ) • g{N}_{idx}.thetaForm" for idx, c in nf_terms]
        acc = parts[0]
        for p in parts[1:]:
            acc = f"({acc}) + {p}"
        return acc

    h_wt = 2 * wt + 2
    i_wt = 3 * wt
    tot_wt = 4 * wt + 4

    def _cusp_rhs_term(idx: int, c: int) -> str:
        base = f"((1 / 2 : ℂ) * (g{N}_{idx}.thetaForm τ - g{N}_{nf_terms[-1][0]}.thetaForm τ))"
        if c == 1:
            return base
        return f"({_fmt_int_paren(c)} : ℂ) * {base}"

    xlines.extend([
        f"def F{N}MF : ModularForm (Γ {N}) {wt} := {_mf_sum(f_nz, 'bMF')}",
        f"def G{N}MF : ModularForm (Γ {N}) {wt} := {_mf_sum(g_nz, 'bMF')}",
        f"def phi{N}MF : ModularForm (Γ {N}) 2 := {_nf_mf_sum()}",
        "",
        f"theorem coe_phi{N}MF (τ : ℍ) : phi{N}MF τ = 2 * cusp{N} τ := by",
        f"  change ({' + '.join(f'({_fmt_int_paren(c)} : ℂ) * g{N}_{idx}.thetaForm τ' for idx, c in nf_terms)}) =",
        f"    2 * ({' + '.join(_cusp_rhs_term(idx, c) for idx, c in nf_terms[:-1])})",
        "  ring",
        "",
        f"theorem map_F{N} : PowerSeries.map (Int.castRingHom ℂ) F{N} = qExpansion 1 F{N}MF := by",
        f"  rw [F{N}, qExpansion_eq_qExpansionAt F{N}MF, F{N}MF]",
        f"  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,",
        f"    {', '.join(f'map_bZ_{N}_{bi}' for _, bi in f_nz)}]",
        "  simp",
        "",
        f"theorem map_G{N} : PowerSeries.map (Int.castRingHom ℂ) G{N} = qExpansion 1 G{N}MF := by",
        f"  rw [G{N}, qExpansion_eq_qExpansionAt G{N}MF, G{N}MF]",
        f"  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,",
        f"    {', '.join(f'map_bZ_{N}_{bi}' for _, bi in g_nz)}]",
        "  simp",
        "",
        f"theorem map_phi{N} : PowerSeries.map (Int.castRingHom ℂ) phi{N} = qExpansion 1 phi{N}MF := by",
        f"  rw [phi{N}, qExpansion_eq_qExpansionAt phi{N}MF, phi{N}MF]",
        "  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]",
        "  simp",
        "",
        f"def h{N}MF : ModularForm (Γ {N}) {h_wt} :=",
        f"  ModularForm.mcast (by norm_num) (F{N}MF.mul (Derivative.serreDerivativeMF {wt} G{N}MF Γ_le)) -",
        f"    ModularForm.mcast (by norm_num) (G{N}MF.mul (Derivative.serreDerivativeMF {wt} F{N}MF Γ_le))",
        "",
        "open Derivative in",
        f"theorem coe_h{N}MF : ⇑h{N}MF = ⇑F{N}MF * D ⇑G{N}MF - ⇑G{N}MF * D ⇑F{N}MF := by",
        "  funext τ",
        f"  simp only [h{N}MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]",
        f"  change F{N}MF τ * serreDerivative {wt} G{N}MF τ - G{N}MF τ * serreDerivative {wt} F{N}MF τ = _",
        "  simp only [serreDerivative_apply]",
        "  ring",
        "",
        f"theorem qExpansion_h{N}MF : qExpansion 1 h{N}MF =",
        f"    qExpansion 1 F{N}MF * TauTrack.theta (qExpansion 1 G{N}MF) -",
        f"      qExpansion 1 G{N}MF * TauTrack.theta (qExpansion 1 F{N}MF) := by",
        f"  have hf := isQNice F{N}MF",
        f"  have hg := isQNice G{N}MF",
        f"  rw [coe_h{N}MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt",
        "    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt",
        "    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,",
        "    qExpansion_D hg, qExpansion_D hf]",
        "",
        f"theorem map_h{N} : PowerSeries.map (Int.castRingHom ℂ) h{N} = qExpansion 1 h{N}MF := by",
        f"  rw [h{N}, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,",
        f"    map_F{N}, map_G{N}, qExpansion_h{N}MF, cartier_theta_eq, cartier_theta_eq]",
        "",
        f"def i{N}MF : ModularForm (Γ {N}) {i_wt} :=",
        f"  (4 : ℂ) • ModularForm.mcast (by norm_num) (G{N}MF.mul (G{N}MF.mul G{N}MF)) +",
        f"    ({_fmt_int_paren(b2)} : ℂ) • ModularForm.mcast (by norm_num) ((G{N}MF.mul G{N}MF).mul F{N}MF) +",
        f"    ({_fmt_int_paren(b4_2)} : ℂ) • ModularForm.mcast (by norm_num) (G{N}MF.mul (F{N}MF.mul F{N}MF)) +",
        f"    ({_fmt_int_paren(b6)} : ℂ) • ModularForm.mcast (by norm_num) (F{N}MF.mul (F{N}MF.mul F{N}MF))",
        "",
        f"def lhs{tot_wt}_{N} : ModularForm (Γ {N}) {tot_wt} :=",
        f"  (4 : ℂ) • ModularForm.mcast (by norm_num) (h{N}MF.mul h{N}MF)",
        "",
        f"def rhs{tot_wt}_{N} : ModularForm (Γ {N}) {tot_wt} :=",
        f"  ModularForm.mcast (by norm_num) ((phi{N}MF.mul phi{N}MF).mul (F{N}MF.mul i{N}MF))",
        "",
        f"theorem qExpansion_lhs{tot_wt}_{N} :",
        f"    qExpansion 1 lhs{tot_wt}_{N} = PowerSeries.map (Int.castRingHom ℂ) (4 * h{N} ^ 2) := by",
        f"  rw [qExpansion_eq_qExpansionAt, lhs{tot_wt}_{N}, map_smul, ← qExpansion_eq_qExpansionAt,",
        f"    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h{N}, map_ofNat,",
        "    smul_eq_C_mul, map_ofNat C]",
        "  ring",
        "",
    ])

    extra_i = []
    if any(v < 0 for v in (b2, b4_2, b6)):
        extra_i.append("map_neg")
    if any(v == 0 for v in (b2, b4_2, b6)):
        extra_i.append("map_zero")
    extra_i_s = (", " + ", ".join(extra_i)) if extra_i else ""

    xlines.extend([
        f"theorem qExpansion_i{N}MF :",
        f"    qExpansion 1 i{N}MF = PowerSeries.map (Int.castRingHom ℂ) inner{N} := by",
        f"  rw [qExpansion_eq_qExpansionAt, i{N}MF]",
        "  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,",
        "    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]",
        f"  simp only [inner{N}, map_mul, map_add, map_pow{extra_i_s}, map_ofNat, map_F{N}, map_G{N}]",
        "  ring",
        "",
    ])

    xlines.extend([
        f"theorem qExpansion_rhs{tot_wt}_{N} :",
        f"    qExpansion 1 rhs{tot_wt}_{N} = PowerSeries.map (Int.castRingHom ℂ) (phi{N} ^ 2 * (F{N} * inner{N})) := by",
        f"  rw [rhs{tot_wt}_{N}, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',",
        f"    qExpansion_mul', qExpansion_i{N}MF, map_mul, map_mul, map_pow, map_phi{N}, map_F{N}]",
        "  ring",
        "",
        f"/-- **The weight-{tot_wt} Weierstrass identity in `M_{tot_wt}(Γ₀({N}))`** (Sturm bound {M_x0}). -/",
        f"theorem sturm{tot_wt}_{N} : lhs{tot_wt}_{N} = rhs{tot_wt}_{N} := by",
        f"  have hw : (Γ {N}).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 {N}",
        "  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_",
        f"  rw [card_quotient_Γ prime_{N}] at hi",
        f"  have hiM : i ≤ {M_x0} := by simpa using hi",
        f"  rw [hw, qExpansion_lhs{tot_wt}_{N}, qExpansion_rhs{tot_wt}_{N}, coeff_map, coeff_map, coeffs{N} i hiM]",
        "",
        f"/-- **The weight-{tot_wt} Weierstrass identity in `ℤ⟦q⟧`.** -/",
        f"theorem rel{N} :",
        f"    4 * (F{N} * Szpiro.Cartier.theta G{N} - G{N} * Szpiro.Cartier.theta F{N}) ^ 2 =",
        f"      phi{N} ^ 2 * (F{N} * (4 * G{N} ^ 3 + C {_fmt_int_paren(b2)} * G{N} ^ 2 * F{N} +",
        f"        C {_fmt_int_paren(b4_2)} * G{N} * F{N} ^ 2 + C {_fmt_int_paren(b6)} * F{N} ^ 3)) := by",
        "  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective",
        f"  change PowerSeries.map (Int.castRingHom ℂ) (4 * h{N} ^ 2) =",
        f"    PowerSeries.map (Int.castRingHom ℂ) (phi{N} ^ 2 * (F{N} * inner{N}))",
        f"  rw [← qExpansion_lhs{tot_wt}_{N}, ← qExpansion_rhs{tot_wt}_{N}, sturm{tot_wt}_{N}]",
        "",
        "end Forms",
        "",
        "/-! ## Low coefficients -/",
        "",
        "private theorem coeff_mul_two (A B : ℤ⟦X⟧) :",
        "    coeff 2 (A * B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B := by",
        "  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]",
        "  simp [Finset.sum_range_succ]",
        "",
        "private theorem coeff_mul_one (A B : ℤ⟦X⟧) :",
        "    coeff 1 (A * B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by",
        "  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]",
        "  simp [Finset.sum_range_succ]",
        "",
        "private theorem coeff_mul_zero (A B : ℤ⟦X⟧) :",
        "    coeff 0 (A * B) = coeff 0 A * coeff 0 B := by",
        "  simp [PowerSeries.coeff_zero_eq_constantCoeff]",
        "",
    ])

    # Prove coeff 0, 1, 2 for each active bZ_{N}_{bi}
    def _val_b(bi: int, m: int) -> int:
        tag = basis_tags[bi]
        if tag[0] == "th":
            return thetas_x0[tag[1]][m]
        if tag[0] == "e4":
            return e4_x0[m]
        if tag[0] == "e4N":
            return e4N_x0[m]
        a_s, b_s = thetas_x0[tag[1]], thetas_x0[tag[2]]
        return sum(a_s[r] * b_s[m - r] for r in range(m + 1))

    for bi in active_b:
        tag = basis_tags[bi]
        for m in (0, 1, 2):
            v = _val_b(bi, m)
            xlines.append(f"private theorem coeff_bZ_{N}_{bi}_{m} : coeff {m} bZ_{N}_{bi} = {_fmt_int_paren(v)} := by")
            if tag[0] == "th":
                xlines.append(f"  rw [bZ_{N}_{bi}, agree{N}_{tag[1]} {m} (by norm_num)]; decide")
            elif tag[0] == "e4":
                xlines.append(f"  rw [bZ_{N}_{bi}, agreeZ_e4_{N} {m} (by norm_num)]; decide")
            elif tag[0] == "e4N":
                xlines.append(f"  rw [bZ_{N}_{bi}, agreeZ_e4N_{N} {m} (by norm_num)]; decide")
            else:
                fn = ["coeff_mul_zero", "coeff_mul_one", "coeff_mul_two"][m]
                i, j = tag[1], tag[2]
                rws = []
                for r in range(m + 1):
                    rws.append(f"agree{N}_{i} {r} (by norm_num)")
                    if j != i:
                        rws.append(f"agree{N}_{j} {r} (by norm_num)")
                xlines.append(f"  rw [bZ_{N}_{bi}, {fn}, {', '.join(rws)}]; decide")
    xlines.append("")

    for m, val, nm in [(0, 0, "zero"), (1, 0, "one"), (2, lead_c, "two")]:
        rws = ", ".join(f"coeff_bZ_{N}_{bi}_{m}" for _, bi in f_nz)
        xlines.extend([
            f"theorem coeff_F{N}_{nm} : coeff {m} F{N} = {val} := by",
            f"  rw [F{N}]",
            f"  simp only [map_add, coeff_C_mul, {rws}]",
            "  norm_num",
            "",
        ])
    rws_g0 = ", ".join(f"coeff_bZ_{N}_{bi}_0" for _, bi in g_nz)
    xlines.extend([
        f"theorem coeff_G{N}_zero : coeff 0 G{N} = {lead_c} := by",
        f"  rw [G{N}]",
        f"  simp only [map_add, coeff_C_mul, {rws_g0}]",
        "  norm_num",
        "",
        f"theorem coeff_h{N}_two : coeff 2 h{N} = {-2 * lead_c * lead_c} := by",
        f"  rw [h{N}, map_sub, coeff_mul_two, coeff_mul_two,",
        f"    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,",
        f"    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,",
        f"    coeff_F{N}_zero, coeff_F{N}_one, coeff_F{N}_two, coeff_G{N}_zero]",
        "  norm_num",
        "",
        f"theorem coeff_phi{N}_eq (m : ℕ) :",
        f"    ((coeff m phi{N} : ℤ) : ℂ) = 2 * (qExpansion 1 cusp{N}).coeff m := by",
        f"  rw [phi{N}]",
        "  simp only [map_add, coeff_C_mul, coeff_thetaZ]",
        f"  rw [qExpansion_cusp{N}_coeff]",
        "  push_cast",
        "  ring",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    px = out_dir / f"X0{N}.lean"
    _write(px, "\n".join(xlines))
    return [pr, px]


# ---------------------------------------------------------------------------
# 6. Modularity<N>.lean
# ---------------------------------------------------------------------------

def _weierstrass_eq_str(ainvs: Tuple[int, int, int, int, int], xvar: str = "x", yvar: str = "y") -> str:
    a1, a2, a3, a4, a6 = ainvs
    lhs_parts = [f"{yvar} ^ 2"]
    if a1 == 1:
        lhs_parts.append(f"+ {xvar} * {yvar}")
    elif a1 == -1:
        lhs_parts.append(f"- {xvar} * {yvar}")
    elif a1 > 0:
        lhs_parts.append(f"+ {a1} * {xvar} * {yvar}")
    elif a1 < 0:
        lhs_parts.append(f"- {-a1} * {xvar} * {yvar}")
    if a3 == 1:
        lhs_parts.append(f"+ {yvar}")
    elif a3 == -1:
        lhs_parts.append(f"- {yvar}")
    elif a3 > 0:
        lhs_parts.append(f"+ {a3} * {yvar}")
    elif a3 < 0:
        lhs_parts.append(f"- {-a3} * {yvar}")
    rhs_parts = [f"{xvar} ^ 3"]
    if a2 == 1:
        rhs_parts.append(f"+ {xvar} ^ 2")
    elif a2 == -1:
        rhs_parts.append(f"- {xvar} ^ 2")
    elif a2 > 0:
        rhs_parts.append(f"+ {a2} * {xvar} ^ 2")
    elif a2 < 0:
        rhs_parts.append(f"- {-a2} * {xvar} ^ 2")
    if a4 == 1:
        rhs_parts.append(f"+ {xvar}")
    elif a4 == -1:
        rhs_parts.append(f"- {xvar}")
    elif a4 > 0:
        rhs_parts.append(f"+ {a4} * {xvar}")
    elif a4 < 0:
        rhs_parts.append(f"- {-a4} * {xvar}")
    if a6 > 0:
        rhs_parts.append(f"+ {a6}")
    elif a6 < 0:
        rhs_parts.append(f"- {-a6}")
    return " ".join(lhs_parts) + " = " + " ".join(rhs_parts)


def emit_modularity_lean(out_dir: Path, data: Dict, fg: Dict) -> Path:
    spec = data["spec"]
    N = data["N"]
    lead_c = fg["lead_c"]
    ainvs = spec.work_ainvs
    inv = common.curve_invariants(ainvs)
    disc = inv["disc"]
    # Discriminant exponent (2 for NS curves, 1 for 139a1/179a1)
    disc_exp = 2 if abs(disc) == N * N else 1
    assert disc == -(N ** disc_exp)

    # Small primes dividing 2 * lead_c (excluding N, which is handled by split-node!)
    from sympy import factorint
    small_primes = sorted(p for p in factorint(2 * lead_c).keys() if p != N)
    assert all(p <= 37 for p in small_primes), f"Unexpected large prime dividing lead_c: {small_primes}"
    x0, y0, m1, m2 = common.split_node_mod_N(ainvs, N)
    # Exact polynomial remainder ((y-y0)-m1*(x-x0))*((y-y0)-m2*(x-x0)) - (x-x0)^3 - ((y^2+a1 x y+a3 y) - (x^3+a2 x^2+a4 x+a6))
    # Compute exact integer coefficients of N * (cy*y + cx*x + c0) + c2*x^2!
    # Expand:
    # LHS = (y-y0)^2 - (m1+m2)(x-x0)(y-y0) + m1*m2*(x-x0)^2 - (x-x0)^3
    #     = y^2 - 2 y0 y + y0^2 - (m1+m2)(xy - x0 y - y0 x + x0 y0) + m1 m2 (x^2 - 2 x0 x + x0^2) - (x^3 - 3 x0 x^2 + 3 x0^2 x - x0^3)
    a1, a2, a3, a4, a6 = ainvs
    # Diff = LHS - (y^2 + a1 xy + a3 y - x^3 - a2 x^2 - a4 x - a6)
    d_xy = -(m1 + m2) - a1
    d_x2 = m1 * m2 + 3 * x0 + a2
    d_y = -2 * y0 + (m1 + m2) * x0 - a3
    d_x = (m1 + m2) * y0 - 2 * m1 * m2 * x0 - 3 * x0 * x0 + a4
    d_1 = y0 * y0 - (m1 + m2) * x0 * y0 + m1 * m2 * x0 * x0 + x0 ** 3 + a6
    assert all(v % N == 0 for v in (d_xy, d_x2, d_y, d_x, d_1))
    q_xy, q_x2, q_y, q_x, q_1 = d_xy // N, d_x2 // N, d_y // N, d_x // N, d_1 // N

    is_ns = spec.ns_k is not None
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.X0{N}",
        "import TauTrack.BSDLadder.PrimeLevelCurve",
        "import TauTrack.HeegnerDenom.HondaUnit",
        "import TauTrack.Manin.LevelN",
    ]
    if is_ns:
        lines.append("import TauTrack.NeumannSetzer.Descent")
    lines.extend([
        "",
        "/-!",
        f"# Eichler–Shimura and modularity for `{spec.label}` (working model `{list(ainvs)}`)",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open PowerSeries WeierstrassCurve TauCeti TauCeti.ModularForm FixedDetMatrices HeckeRing.GL2",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "open TauTrack.S56 TauTrack.BSDLadder.PrimeLevel TauTrack.BSDLadder.HondaParam TauTrack.HeegnerDenom TauTrack.Manin.LevelN",
    ])
    if is_ns:
        lines.append("open TauTrack.NeumannSetzer")
    lines.extend([
        "",
        f"instance fact_prime_{N} : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        "",
    ])
    if is_ns:
        k_ns = spec.ns_k
        lines.extend([
            f"/-- Working minimal integral model `nsCurve1 ({k_ns}) = {list(ainvs)}` for `{spec.label}`. -/",
            f"abbrev curve{N} : WeierstrassCurve ℤ := nsCurve1 ({k_ns})",
            f"abbrev E{N}Q : WeierstrassCurve ℚ := nsE1 ({k_ns})",
            f"theorem hN_ns_{N} : ({N} : ℤ) = (4 * ({k_ns}) + 1) ^ 2 + 64 := by norm_num",
            f"theorem Δ_curve{N} : curve{N}.Δ = {disc} := by simp [Δ, b₂, b₄, b₆, b₈]",
            f"instance isElliptic_E{N}Q : E{N}Q.IsElliptic := isElliptic_nsE1 ({k_ns})",
            "",
        ])
    else:
        lines.extend([
            f"/-- Integral minimal model of `{spec.label}`: `{list(ainvs)}`. -/",
            f"abbrev curve{N} : WeierstrassCurve ℤ := ⟨{a1}, {a2}, {a3}, {a4}, {a6}⟩",
            f"theorem Δ_curve{N} : curve{N}.Δ = {disc} := by simp [Δ, b₂, b₄, b₆, b₈]",
            f"abbrev E{N}Q : WeierstrassCurve ℚ := curve{N}.baseChange ℚ",
            f"instance isElliptic_E{N}Q : E{N}Q.IsElliptic := by",
            f"  unfold E{N}Q; rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve{N}]; norm_num",
            "",
        ])

    eq_xy = _weierstrass_eq_str(ainvs, "x", "y")
    eq_q = _weierstrass_eq_str(ainvs, "q.1", "q.2")
    lines.extend([
        f"theorem not_dvd_Δ_curve{N} {{p : ℕ}} (hp : p.Prime) (hN : p ≠ {N}) :",
        f"    ¬ (p : ℤ) ∣ curve{N}.Δ := by",
        f"  rw [Δ_curve{N}]",
        f"  exact not_natCast_dvd_of_natAbs_eq_pow (n := {disc_exp}) hp prime_{N} hN (by norm_num)",
        "",
        f"theorem isElliptic_curve{N}_map {{p : ℕ}} [hp : Fact p.Prime] (hN : p ≠ {N}) :",
        f"    (curve{N}.map (Int.castRingHom (ZMod p))).IsElliptic := by",
        "  refine ⟨?_⟩",
        "  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]",
        f"  exact not_dvd_Δ_curve{N} hp.out hN",
        "",
        f"theorem curve{N}_equation_iff (p : ℕ) (x y : ZMod p) :",
        f"    (curve{N}.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔",
        f"      {eq_xy} := by",
        "  rw [Affine.equation_iff]",
        "  simp only [WeierstrassCurve.map, eq_intCast]",
        "  push_cast",
        "  constructor <;> intro h <;> linear_combination h",
        "",
        f"theorem frobeniusTrace_curve{N} (p : ℕ) [Fact p.Prime] :",
        f"    (curve{N}.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -",
        f"      Nat.card {{q : ZMod p × ZMod p // {eq_q}}} := by",
        "  rw [frobeniusTrace_def, pointCount_def,",
        "    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦",
        f"      curve{N}_equation_iff p q.1 q.2), Nat.card_zmod]",
        "  push_cast; ring",
        "",
    ])

    # Small primes dividing 2 * lead_c
    for p in small_primes:
        ap = data["an"][p]
        cnt = p - ap
        lines.extend([
            f"theorem card_curve{N}_p{p} : Nat.card {{q : ZMod {p} × ZMod {p} // {eq_q}}} = {cnt} := by",
            "  rw [Nat.card_eq_fintype_card]; decide +kernel",
            "",
            f"private theorem fact_prime_{N}_p{p} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
            f"attribute [local instance] fact_prime_{N}_p{p}",
            f"theorem frobeniusTrace_curve{N}_p{p} :",
            f"    (curve{N}.map (Int.castRingHom (ZMod {p}))).frobeniusTrace = {_fmt_int_paren(ap)} := by",
            f"  rw [frobeniusTrace_curve{N}, card_curve{N}_p{p}]; norm_num",
            "",
        ])

    # Split node at p = N
    lines.extend([
        f"/-- **`a_{N} = 1`**: split multiplicative node `({x0}, {y0})` with slopes `{m1} ≠ {m2}` mod `{N}`. -/",
        f"theorem frobeniusTrace_curve{N}_level :",
        f"    (curve{N}.map (Int.castRingHom (ZMod {N}))).frobeniusTrace = 1 := by",
        f"  refine frobeniusTrace_eq_one_of_split_node curve{N} {x0} {y0} {m1} {m2} (by decide) fun x y ↦ ?_",
        f"  rw [curve{N}_equation_iff]",
        f"  have hN0 : ({N} : ZMod {N}) = 0 := by decide",
        f"  have hid : ((y - {y0}) - {m1} * (x - {x0})) * ((y - {y0}) - {m2} * (x - {x0})) - (x - {x0}) ^ 3 =",
        f"      ({eq_xy.split(' = ')[0]}) - ({eq_xy.split(' = ')[1]}) := by",
        f"    calc ((y - {y0}) - {m1} * (x - {x0})) * ((y - {y0}) - {m2} * (x - {x0})) - (x - {x0}) ^ 3",
        f"        = ({eq_xy.split(' = ')[0]}) - ({eq_xy.split(' = ')[1]}) +",
        f"            ({N} : ZMod {N}) * ({_fmt_int_paren(q_xy)} * x * y + {_fmt_int_paren(q_x2)} * x ^ 2 + {_fmt_int_paren(q_y)} * y + {_fmt_int_paren(q_x)} * x + {_fmt_int_paren(q_1)}) := by ring",
        f"      _ = ({eq_xy.split(' = ')[0]}) - ({eq_xy.split(' = ')[1]}) := by rw [hN0, zero_mul, add_zero]",
        "  constructor",
        "  · intro h; linear_combination h + hid",
        "  · intro h; linear_combination h - hid",
        "",
        f"theorem coeff_phi{N}_eq_newform (m : ℕ) :",
        f"    ((coeff m phi{N} : ℤ) : ℂ) = 2 * ac newform{N} m := by",
        f"  rw [ac, coe_newform{N}]",
        f"  exact coeff_phi{N}_eq m",
        "",
        f"/-- **Eichler–Shimura at every odd prime `p ≠ {N}` with `p ∤ {lead_c}`**. -/",
        f"theorem frobeniusTrace_curve{N}_of_unit {{p : ℕ}} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : p ≠ {N})",
        f"    (hpc : ¬ (p : ℤ) ∣ {lead_c}) :",
        f"    ((curve{N}.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =",
        f"      (qExpansion 1 cusp{N}).coeff p := by",
        f"  have : (curve{N}.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_curve{N}_map hN",
        f"  obtain ⟨a, ha⟩ := even_R newform{N} newform{N}_χ prime_{N} hp.out",
        f"    (R := fun n ↦ coeff n phi{N}) coeff_phi{N}_eq_newform hN",
        f"  have ha' : coeff p phi{N} = 2 * a := by rw [ha]; ring",
        f"  have hφ_0 : coeff 0 phi{N} = 0 := by",
        f"    have := coeff_phi{N}_eq_newform 0; rw [ac_zero, mul_zero] at this; exact_mod_cast this",
        f"  have hφ_1 : coeff 1 phi{N} = 2 := by",
        f"    have := coeff_phi{N}_eq_newform 1; rw [ac_one, mul_one] at this; exact_mod_cast this",
        f"  have hG0 : constantCoeff G{N} = {lead_c} := by",
        f"    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_G{N}_zero",
        f"  have hrel :",
        f"      4 * (F{N} * Szpiro.Cartier.theta G{N} - G{N} * Szpiro.Cartier.theta F{N}) ^ 2 =",
        f"        phi{N} ^ 2 * (F{N} * (4 * G{N} ^ 3 + C curve{N}.b₂ * G{N} ^ 2 * F{N} +",
        f"          C (2 * curve{N}.b₄) * G{N} * F{N} ^ 2 + C curve{N}.b₆ * F{N} ^ 3)) := by",
        f"    have hb2 : curve{N}.b₂ = {_fmt_int_paren(inv['b2'])} := by norm_num [b₂]",
        f"    have hb4 : 2 * curve{N}.b₄ = {_fmt_int_paren(2 * inv['b4'])} := by norm_num [b₄]",
        f"    have hb6 : curve{N}.b₆ = {_fmt_int_paren(inv['b6'])} := by norm_num [b₆]",
        f"    rw [hb2, hb4, hb6]; exact rel{N}",
        f"  have key := frobeniusTrace_eq_of_rel_unit hp2 curve{N} hpc",
        f"    coeff_F{N}_zero coeff_F{N}_one coeff_F{N}_two hG0 hφ_0 hφ_1 hrel ha'",
        f"    (R_prime_mul_prime_mul newform{N} newform{N}_χ prime_{N} hp.out",
        f"      (R := fun n ↦ coeff n phi{N}) coeff_phi{N}_eq_newform hN)",
        f"    (fun m hm ↦ R_prime_mul newform{N} hp.out (R := fun n ↦ coeff n phi{N})",
        f"      coeff_phi{N}_eq_newform hm)",
        "  rw [key]",
        f"  have hc := coeff_phi{N}_eq p",
        "  rw [ha'] at hc; push_cast at hc; linear_combination hc / 2",
        "",
        f"/-- **Eichler–Shimura at EVERY prime `p`**: `a_p(E) = a_p(f_{N})`. -/",
        f"theorem traces{N} (p : ℕ) [hp : Fact p.Prime] :",
        f"    ((curve{N}.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =",
        f"      (qExpansion 1 cusp{N}).coeff p := by",
    ])
    for p in small_primes:
        lines.extend([
            f"  rcases eq_or_ne p {p} with rfl | hp{p}",
            f"  · rw [frobeniusTrace_curve{N}_p{p}, qExpansion_cusp{N}_coeff_eq {p} (by norm_num)]; norm_cast",
        ])
    lines.extend([
        f"  rcases eq_or_ne p {N} with rfl | hN",
        f"  · rw [frobeniusTrace_curve{N}_level, coeff_cusp{N}_level]; norm_cast",
        f"  refine frobeniusTrace_curve{N}_of_unit hp2 hN fun hdvd ↦ ?_",
        f"  have hdvdN : p ∣ {lead_c} := Int.ofNat_dvd.mp hdvd",
    ])
    # Prove p | lead_c -> p in small_primes via hp.out.dvd_mul!
    fac_dict = factorint(lead_c)
    q_list = sorted(fac_dict.keys())
    if len(q_list) == 1:
        q0 = q_list[0]
        lines.append(f"  have hfac : ({lead_c} : ℕ) = {q0} ^ {fac_dict[q0]} := by norm_num")
        lines.append("  rw [hfac] at hdvdN")
        lines.append(f"  exact hp{q0} ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hdvdN))")
    else:
        rhs_r = f"{q_list[-1]} ^ {fac_dict[q_list[-1]]}"
        for q in reversed(q_list[:-1]):
            rhs_r = f"{q} ^ {fac_dict[q]} * ({rhs_r})"
        lines.append(f"  have hfac : ({lead_c} : ℕ) = {rhs_r} := by norm_num")
        lines.append("  rw [hfac] at hdvdN")
        for idx_q, q in enumerate(q_list[:-1]):
            src = "hdvdN" if idx_q == 0 else f"hrem{idx_q - 1}"
            lines.append(f"  rcases hp.out.dvd_mul.mp {src} with hq{q} | hrem{idx_q}")
            lines.append(f"  · exact hp{q} ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hq{q}))")
        qlast = q_list[-1]
        lines.append(f"  exact hp{qlast} ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (hp.out.dvd_of_dvd_pow hrem{len(q_list) - 2}))")

    lines.extend([
        "",
        f"theorem Δ_curve{N}_dvd : (({N} : ℕ) : ℤ) ∣ curve{N}.Δ := by rw [Δ_curve{N}]; norm_num",
        f"theorem Δ_curve{N}_not_dvd : ¬ (({N} : ℕ) : ℤ) ^ 12 ∣ curve{N}.Δ := by rw [Δ_curve{N}]; norm_num",
        "",
        f"theorem LFunction_E{N}Q_level_pow (e : ℕ) : E{N}Q.LFunction ({N} ^ e) = 1 := by",
        f"  rw [LFunction_baseChange_prime_pow_of_dvd curve{N} {N} Δ_curve{N}_dvd Δ_curve{N}_not_dvd e,",
        f"    frobeniusTrace_curve{N}_level, one_pow]",
        "",
        f"/-- **Modularity of `E{N}Q`**: `(E{N}Q.LFunction n : ℂ) = (qExpansion 1 cusp{N}).coeff n`. -/",
        f"theorem modularity_E{N}Q (n : ℕ) :",
        f"    (E{N}Q.LFunction n : ℂ) = (qExpansion 1 cusp{N}).coeff n := by",
        f"  rw [← coe_newform{N}]",
        f"  change (E{N}Q.LFunction n : ℂ) = ac newform{N} n",
        "  induction n using Nat.recOnPosPrimePosCoprime with",
        "  | prime_pow p e hp he =>",
        "    clear he",
        "    have : Fact p.Prime := ⟨hp⟩",
        f"    by_cases hN : p = {N}",
        "    · subst hN",
        f"      rw [LFunction_E{N}Q_level_pow, coeff_level_pow newform{N} newform{N}_χ prime_{N} e,",
        f"        ac, coe_newform{N}, coeff_cusp{N}_level, one_pow]",
        "      norm_cast",
        f"    · have hap : (E{N}Q.LFunction p : ℂ) = ac newform{N} p := by",
        f"        rw [LFunction_baseChange_prime curve{N} p (not_dvd_Δ_curve{N} hp hN),",
        f"          ac, coe_newform{N}]",
        f"        exact traces{N} p",
        "      induction e using Nat.twoStepInduction with",
        f"      | zero => simp [E{N}Q.isMultiplicative_LFunction.map_one]",
        "      | one => simpa using hap",
        "      | more e ih0 ih1 =>",
        f"        rw [LFunction_baseChange_prime_pow_add_two curve{N} p (not_dvd_Δ_curve{N} hp hN) e,",
        f"          coeff_prime_pow_add_two newform{N} newform{N}_χ prime_{N} hp hN e, ← hap, ← ih0, ← ih1,",
        f"          LFunction_baseChange_prime curve{N} p (not_dvd_Δ_curve{N} hp hN)]",
        "        push_cast; ring",
        "  | zero => simp [ac_zero]",
        f"  | one => simp [E{N}Q.isMultiplicative_LFunction.map_one]",
        "  | coprime a b _ _ hab iha ihb =>",
        f"    rw [E{N}Q.isMultiplicative_LFunction.map_mul_of_coprime hab, ac_mul_coprime newform{N} hab,",
        "      ← iha, ← ihb]",
        "    push_cast; ring",
        "",
        f"/-- Hecke eigenform relation for `cusp{N}` at every prime `ℓ`. -/",
        f"theorem heckeT_cusp{N}_prime {{ℓ : ℕ}} [NeZero ℓ] (hℓ : ℓ.Prime) :",
        f"    heckeTCuspNat (N := {N}) 2 ℓ (res cusp{N}) =",
        f"      ((qExpansion 1 cusp{N}).coeff ℓ) • res cusp{N} := by",
        f"  have hres : newform{N}.toCuspForm = res cusp{N} := by",
        f"    ext τ; exact congrFun coe_newform{N} τ",
        f"  have hT := newform{N}.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ",
        "  rw [hres] at hT",
        f"  have hcoe : (qExpansion 1 (res cusp{N})).coeff ℓ = (qExpansion 1 cusp{N}).coeff ℓ := rfl",
        "  rwa [hcoe] at hT",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    pm = out_dir / f"Modularity{N}.lean"
    _write(pm, "\n".join(lines))
    return pm


# ---------------------------------------------------------------------------
# 7. Bridge<N>.lean
# ---------------------------------------------------------------------------

def _find_manin_bezout(data: Dict, target: int) -> Tuple[int, int, int, int, int, int]:
    """Find two primes p1, p2 != N with u*(1+p1-a_{p1}) + v*(1+p2-a_{p2}) = target."""
    N = data["N"]
    an = data["an"]
    primes = [p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31) if p != N]
    for i, p1 in enumerate(primes):
        m1 = 1 + p1 - an[p1]
        if m1 == target:
            return p1, p1, 1, 0, an[p1], an[p1]
        for p2 in primes[i + 1 :]:
            m2 = 1 + p2 - an[p2]
            g = math.gcd(m1, m2)
            if target % g == 0:
                # xgcd(m1, m2)
                a, b = m1, m2
                x0, x1 = 1, 0
                y0, y1 = 0, 1
                while b != 0:
                    q = a // b
                    a, b = b, a - q * b
                    x0, x1 = x1, x0 - q * x1
                    y0, y1 = y1, y0 - q * y1
                scale = target // a
                u, v = x0 * scale, y0 * scale
                assert u * m1 + v * m2 == target
                return p1, p2, u, v, an[p1], an[p2]
    raise AssertionError(f"Could not find 2-prime Manin Bezout for target={target} at N={N}")


def emit_bridge(out_dir: Path, data: Dict, fg: Dict) -> Path:
    spec = data["spec"]
    N = data["N"]
    wt = fg["wt"]
    is_ns = spec.ns_k is not None
    ainvs = spec.work_ainvs
    inv = common.curve_invariants(ainvs)

    E_pari = common.pari.ellinit(list(ainvs))
    om = float(E_pari.omega()[0])
    mult = 1 if is_ns else 2
    Lcert = common.compute_fricke_L_cert(data, target_hi=mult * om * 0.9)
    B_req = Lcert["L_hi_rat"] / mult
    Pcert = common.compute_real_period_cert(ainvs, B_req)

    # Manin primes giving target = 2 (NS) or 1 (trivial torsion)
    manin_target = 2 if is_ns else 1
    mp1, mp2, u_m, v_m, ap1, ap2 = _find_manin_bezout(data, manin_target)

    # Rational 2-torsion point for NS curves: on nsCurve1 k = [1, k, 0, 4, 4k+1], T₀ = (-k, k/2) ??
    # Let's compute exact rational 2-torsion point from 4 X^3 + b2 X^2 + 2 b4 X + b6 = 0!
    if is_ns:
        # On nsCurve1 k: b2 = 4k+1, b4 = 8, b6 = 16k+4 -> 4 x^3 + (4k+1) x^2 + 16 x + (16k+4) = (x^2 + 4)*(4x + 4k + 1)!!
        # Wait: root is x0 = -(4k+1)/4, y0 = -x0/2 = (4k+1)/8!
        k_ns = spec.ns_k
        x0_t = Fraction(-(4 * k_ns + 1), 4)
        y0_t = Fraction(4 * k_ns + 1, 8)
        assert y0_t ** 2 + ainvs[0] * x0_t * y0_t + ainvs[2] * y0_t == x0_t ** 3 + ainvs[1] * x0_t ** 2 + ainvs[3] * x0_t + ainvs[4]
        assert 2 * y0_t + ainvs[0] * x0_t + ainvs[2] == 0

    tot_wt = 4 * wt + 4
    nf_terms = data["nf_terms"]

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Modularity{N}",
        "import TauTrack.HeegnerDenom.PrimeLevelBridge",
        "",
        "/-!",
        f"# Period bridge, `FrickeRelation`, and `L(f_{N}, 1)` evaluation for `{spec.label}`",
        "-/",
        "",
        "open UpperHalfPlane hiding I",
        "open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup",
        "open WeierstrassCurve PowerSeries ModularForm TauCeti",
        "open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.PeriodBridge TauTrack.EichlerFricke",
        "open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.HeegnerBridge.Instances",
    ]
    if is_ns:
        lines.append("open TauTrack.NeumannSetzer")
    lines.extend([
        "open scoped MatrixGroups PeriodPair",
        "",
        "local notation \"𝒟\" => Derivative.normalizedDerivOfComplex",
        "",
        "noncomputable section",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "/-! ## 1. `PeriodBridge` from the Weierstrass differential identity -/",
        "",
        f"theorem qExpansion_F{N}MF_ne_zero : qExpansion 1 F{N}MF ≠ 0 := by",
        "  intro h0",
        f"  have h := congrArg (PowerSeries.coeff 2) h0",
        f"  rw [← map_F{N}, PowerSeries.coeff_map, coeff_F{N}_two, map_zero] at h",
        "  norm_num at h",
        "",
        f"theorem qExpansion_phi{N}MF_ne_zero : qExpansion 1 phi{N}MF ≠ 0 := by",
        "  intro h0",
        "  have h := congrArg (PowerSeries.coeff 1) h0",
        f"  rw [← map_phi{N}, PowerSeries.coeff_map, eq_intCast, map_zero] at h",
        f"  have ha1 : an{N}.getD 1 0 = 1 := by decide",
        f"  rw [coeff_phi{N}_eq, qExpansion_cusp{N}_coeff_eq 1 (by norm_num), ha1] at h",
        "  norm_num at h",
        "",
        f"theorem qExpansion_h{N}MF_ne_zero : qExpansion 1 h{N}MF ≠ 0 := by",
        "  intro h0",
        f"  have h := congrArg (PowerSeries.coeff 2) h0",
        f"  rw [← map_h{N}, PowerSeries.coeff_map, coeff_h{N}_two, map_zero] at h",
        "  norm_num at h",
        "",
        f"theorem coeff_zero_F{N}MF : (qExpansion 1 F{N}MF).coeff 0 = 0 := by",
        f"  rw [← map_F{N}, PowerSeries.coeff_map, coeff_F{N}_zero]; simp",
        "",
        f"theorem coeff_zero_G{N}MF_ne_zero : (qExpansion 1 G{N}MF).coeff 0 ≠ 0 := by",
        f"  rw [← map_G{N}, PowerSeries.coeff_map, coeff_G{N}_zero]; norm_num",
        "",
        f"theorem hweq_{N} (τ : ℍ) :",
        f"    4 * h{N}MF τ ^ 2 = phi{N}MF τ ^ 2 * (F{N}MF τ * (4 * G{N}MF τ ^ 3 +",
        f"      (E{N}Q.b₂ : ℂ) * G{N}MF τ ^ 2 * F{N}MF τ + 2 * (E{N}Q.b₄ : ℂ) * G{N}MF τ * F{N}MF τ ^ 2 +",
        f"      (E{N}Q.b₆ : ℂ) * F{N}MF τ ^ 3)) := by",
        f"  have h := congrFun (congrArg DFunLike.coe sturm{tot_wt}_{N}) τ",
        f"  change 4 * (h{N}MF τ * h{N}MF τ) = (phi{N}MF τ * phi{N}MF τ) * (F{N}MF τ * (",
        f"    4 * (G{N}MF τ * (G{N}MF τ * G{N}MF τ)) + ({_fmt_int_paren(inv['b2'])} : ℂ) * ((G{N}MF τ * G{N}MF τ) * F{N}MF τ) +",
        f"    ({_fmt_int_paren(2 * inv['b4'])} : ℂ) * (G{N}MF τ * (F{N}MF τ * F{N}MF τ)) +",
        f"    ({_fmt_int_paren(inv['b6'])} : ℂ) * (F{N}MF τ * (F{N}MF τ * F{N}MF τ)))) at h",
        f"  have hb2 : (E{N}Q.b₂ : ℂ) = ({_fmt_int_paren(inv['b2'])} : ℂ) := by norm_num [WeierstrassCurve.b₂]",
        f"  have hb4 : (E{N}Q.b₄ : ℂ) = ({_fmt_int_paren(inv['b4'])} : ℂ) := by norm_num [WeierstrassCurve.b₄]",
        f"  have hb6 : (E{N}Q.b₆ : ℂ) = ({_fmt_int_paren(inv['b6'])} : ℂ) := by norm_num [WeierstrassCurve.b₆]",
        "  rw [hb2, hb4, hb6]; linear_combination h",
        "",
        f"theorem hφ_eq_{N} : (⇑phi{N}MF : ℍ → ℂ) = fun τ ↦ 2 * cusp{N} τ := funext coe_phi{N}MF",
        "",
        f"theorem hh_eq_{N} : (⇑h{N}MF : ℍ → ℂ) = fun τ ↦ F{N}MF τ * 𝒟 (⇑G{N}MF) τ - G{N}MF τ * 𝒟 (⇑F{N}MF) τ :=",
        f"  coe_h{N}MF",
        "",
        f"/-- **Period bridge for `{spec.label}`**. -/",
        f"def bridge{N} : PeriodBridge {N} E{N}Q :=",
        f"  periodBridge_of_weight_eq E{N}Q cusp{N} modularity_E{N}Q F{N}MF G{N}MF phi{N}MF h{N}MF",
        f"    hφ_eq_{N} hh_eq_{N} qExpansion_F{N}MF_ne_zero qExpansion_phi{N}MF_ne_zero",
        f"    qExpansion_h{N}MF_ne_zero hweq_{N}",
        "",
        f"@[simp] theorem bridge{N}_f : bridge{N}.f = cusp{N} := rfl",
        "",
        f"theorem frickeEigen_cusp{N} : FrickeEigen cusp{N} (-1) :=",
        f"  frickeEigen_neg_one_of_slash cusp{N} slash_fricke_cusp{N}",
        "",
        "/-! ## 2. Fricke-series interval bounds for `L(f, 1).re` -/",
        "",
        f"private def cR{N} (m : ℕ) : ℝ := ((coeff m phi{N} : ℤ) : ℝ) / 2",
        "",
        f"private theorem coeff_cusp{N}_eq_cR (m : ℕ) : (qExpansion 1 cusp{N}).coeff m = (cR{N} m : ℂ) := by",
        f"  have h := coeff_phi{N}_eq m; rw [cR{N}]; push_cast; linear_combination -h / 2",
        "",
        f"private theorem cR{N}_eq_tab (m : ℕ) (hm : m < {Lcert['M']}) : cR{N} m = (an{N}.getD m 0 : ℝ) := by",
        f"  have h := coeff_cusp{N}_eq_cR m; rw [qExpansion_cusp{N}_coeff_eq m (by omega)] at h; exact_mod_cast h.symm",
        "",
        f"private theorem abs_cR{N}_le (m : ℕ) : |cR{N} m| ≤ ({_fmt_rat_arg(Lcert['C_abs'])} : ℝ) * (4 * (m : ℝ) + 1) ^ 4 := by",
    ])
    for idx, _ in nf_terms:
        lines.append(
            f"  have h{idx} := EvenQuatGram.rep_le_four_m_add_one g{N}_{idx} "
            "(by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m"
        )
        lines.append(f"  have h{idx}_0 : (0 : ℝ) ≤ g{N}_{idx}.lattice.representationNumber (2 * m) := by positivity")
    lines.extend([
        f"  have hdef : cR{N} m = ({' + '.join(f'({_fmt_int_paren(c)} : ℝ) * (g{N}_{idx}.lattice.representationNumber (2 * m) : ℝ)' for idx, c in nf_terms)}) / 2 := by",
        f"    rw [cR{N}, phi{N}]; simp only [map_add, coeff_C_mul, coeff_thetaZ]; push_cast; ring",
        "  rw [hdef, abs_le]; constructor <;> linarith",
        "",
        f"private theorem q{N}_bounds :",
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
        f"private theorem frickeSumLo_{N}_gt :",
        f"    (0 : ℚ) < 2 * (frickeSumLo an{N} {Lcert['M']} {_fmt_rat_arg(Lcert['qlo'])} {_fmt_rat_arg(Lcert['qhi'])} - {_fmt_rat_arg(Lcert['err_tail'])}) := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem frickeSumHi_{N}_lt :",
        f"    2 * (frickeSumHi an{N} {Lcert['M']} {_fmt_rat_arg(Lcert['qlo'])} {_fmt_rat_arg(Lcert['qhi'])} + {_fmt_rat_arg(Lcert['err_tail'])}) < {_fmt_rat_arg(Lcert['L_hi_rat'])} := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 200000 in",
        f"private theorem tail_le_{N} :",
        f"    ({_fmt_rat_arg(Lcert['C_abs'])} : ℚ) * 1200000 * ((6 / 5 : ℚ) * {_fmt_rat_arg(Lcert['qhi'])}) ^ {Lcert['M']} /",
        f"      (1 - (6 / 5 : ℚ) * {_fmt_rat_arg(Lcert['qhi'])}) ≤ {_fmt_rat_arg(Lcert['err_tail'])} := by",
        "  decide +kernel",
        "",
        f"theorem L{N}_re_bounds :",
        f"    0 < (ModularForm.L two_pos cusp{N} 1).re ∧",
        f"    (ModularForm.L two_pos cusp{N} 1).re < ({_fmt_rat_arg(Lcert['L_hi_rat'])} : ℝ) := by",
        f"  have h := L_re_bounds_of_fricke_table cusp{N} frickeEigen_cusp{N} cR{N} coeff_cusp{N}_eq_cR",
        f"    an{N} {Lcert['M']} (by norm_num) cR{N}_eq_tab (by norm_num) abs_cR{N}_le",
        f"    (qlo := {_fmt_rat_arg(Lcert['qlo'])}) (qhi := {_fmt_rat_arg(Lcert['qhi'])}) (by norm_num)",
        f"    (by push_cast; exact q{N}_bounds.1) (by push_cast; exact q{N}_bounds.2)",
        f"    (by push_cast; norm_num) (err_tail := {_fmt_rat_arg(Lcert['err_tail'])}) (by",
        f"      have ht := Rat.cast_le (K := ℝ).mpr tail_le_{N}; push_cast at ht ⊢; exact ht)",
        f"  have hlo := Rat.cast_lt (K := ℝ).mpr frickeSumLo_{N}_gt",
        f"  have hhi := Rat.cast_lt (K := ℝ).mpr frickeSumHi_{N}_lt",
        "  push_cast at hlo hhi",
        "  exact ⟨by linarith, by linarith⟩",
        "",
        f"theorem L{N}_re_pos : 0 < (ModularForm.L two_pos cusp{N} 1).re := L{N}_re_bounds.1",
        "",
        "/-! ## 3. Real period lower bound `Ω(E) ≥ B` -/",
        "",
        f"theorem isGlobalMinimal_E{N}Q : E{N}Q.IsGlobalMinimal ℤ :=",
    ])
    if is_ns:
        lines.append(f"  isGlobalMinimal_nsE1 hN_ns_{N}")
    else:
        lines.extend([
            f"  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve{N}",
            f"    (by rw [Δ_curve{N}, Int.isCoprime_iff_gcd_eq_one]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; decide)",
        ])
    pc3, pc2, pc1, pc0 = Pcert["p_coeffs"]
    c3, c2, c1_c, c0 = Pcert["c_coeffs"]
    a1_p, a2_p, s_p = Pcert["a1"], Pcert["a2"], Pcert["s"]
    M1_p, M2_p, B1_p, B2_p, B_p = Pcert["M1"], Pcert["M2"], Pcert["B1"], Pcert["B2"], Pcert["B"]
    g2_p, g3_p = Pcert["g2"], Pcert["g3"]

    lines.extend([
        "",
        f"theorem minimalRealPeriod_E{N}Q_ge : ({_fmt_rat_arg(B_p)} : ℝ) ≤ E{N}Q.minimalRealPeriod := by",
        f"  refine minimalRealPeriod_ge_of_two_bounds E{N}Q isGlobalMinimal_E{N}Q",
        f"    (by change (curve{N}.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve{N}]; norm_num)",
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
    # Positive proof of 4 t^3 + pc2 t^2 + pc1 t + pc0 > 0 for t > 0:
    if pc2 >= 0 and pc1 >= 0:
        lines.extend([
            f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
            f"        4 * t ^ 3 + {_fmt_rat_arg(pc2)} * t ^ 2 + {_fmt_rat_arg(pc1)} * t + {_fmt_rat_arg(pc0)} := by simp only [t]; ring",
            "    rw [hid]; nlinarith [sq_nonneg t]",
        ])
    else:
        # Complete the square on 4 t^2 + pc2 t + pc1 = 4*(t + pc2/8)^2 + (pc1 - pc2^2/16) > 0!
        shift_q = pc2 / 8
        rem_q = pc1 - (pc2 * pc2) / 16
        assert rem_q > 0
        lines.extend([
            f"    have hid : 4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)} =",
            f"        t * (4 * (t + {_fmt_rat_arg(shift_q)}) ^ 2 + {_fmt_rat_arg(rem_q)}) + {_fmt_rat_arg(pc0)} := by simp only [t]; ring",
            f"    rw [hid]; nlinarith [sq_nonneg (t + {_fmt_rat_arg(shift_q)})]",
        ])
    # h1 on Ioo a1 a2
    if a1_p == a2_p:
        lines.append("  · intro X hX; exfalso; exact absurd (hX.1.trans hX.2) (lt_irrefl _)")
    else:
        d_len = a2_p - a1_p
        # M1*(X - a1) - C(X) = t * (M1 - pc1 - 12*a1*t - 4*t^2) = t * (c_const + 4*t*(d_len - t) + ...)
        # Since f(t) = M1 - pc1 - 12*a1*t - 4*t^2 is concave on [0, d_len] with f(0) >= 0 and f(d_len) >= 0,
        # write f(t) = ((d_len - t) / d_len) * f(0) + (t / d_len) * f(d_len) + 4 * t * (d_len - t)!!
        f0 = M1_p - pc1
        fd = M1_p - (4 * d_len * d_len + 12 * a1_p * d_len + pc1)
        assert f0 >= 0 and fd >= 0
        lines.extend([
            "  · intro X hX",
            f"    set t : ℝ := X - {_fmt_rat_arg(a1_p)}",
            f"    set u : ℝ := {_fmt_rat_arg(a2_p)} - X",
            "    have ht : 0 < t := sub_pos.mpr hX.1",
            "    have hu : 0 < u := sub_pos.mpr hX.2",
            f"    have hid : {_fmt_rat_arg(M1_p)} * t - (4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)}) =",
            f"        t * ({_fmt_rat_arg(f0 / d_len)} * u + {_fmt_rat_arg(fd / d_len)} * t + 4 * t * u) := by simp only [t, u]; ring",
            "    have hnn : 0 ≤ t * (" + f"{_fmt_rat_arg(f0 / d_len)} * u + {_fmt_rat_arg(fd / d_len)} * t + 4 * t * u) := by positivity",
            "    linarith",
        ])
    # h2 on Ioi a2
    lines.extend([
        "  · intro X hX",
        f"    set u : ℝ := X - {_fmt_rat_arg(a2_p)}",
        "    have hu : 0 < u := sub_pos.mpr hX",
        f"    have hid : {_fmt_rat_arg(M2_p)} * (X - {_fmt_rat_arg(s_p)}) ^ 3 - (4 * X ^ 3 - {_fmt_rat_arg(g2_p)} * X - {_fmt_rat_arg(g3_p)}) =",
        f"        {_fmt_rat_arg(c3)} * u ^ 3 + {_fmt_rat_arg(c2)} * u ^ 2 + {_fmt_rat_arg(c1_c)} * u + {_fmt_rat_arg(c0)} := by simp only [u]; ring",
        "    have hnn : 0 ≤ " + f"{_fmt_rat_arg(c3)} * u ^ 3 + {_fmt_rat_arg(c2)} * u ^ 2 + {_fmt_rat_arg(c1_c)} * u + {_fmt_rat_arg(c0)} := by positivity",
        "    linarith",
    ])
    # hB: B <= 4*sqrt(a2-a1)/sqrt(M1) + 4/sqrt(M2*(a2-s))
    delta_p = a2_p - s_p
    lines.append("  · have h2 : (" + _fmt_rat_arg(B2_p) + f" : ℝ) ≤ 4 / √({_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)})) := by")
    lines.append(f"      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]")
    lines.append(f"      have hsq : (({_fmt_rat_arg(B2_p)} : ℝ) * √({_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)}))) ^ 2 ≤ 4 ^ 2 := by")
    lines.append(f"        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num")
    lines.append("      nlinarith [Real.sqrt_nonneg (" + f"{_fmt_rat_arg(M2_p)} * ({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(s_p)}))]")
    if a1_p == a2_p:
        lines.append("    have h1 : (0 : ℝ) ≤ 4 * √(" + f"{_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)}) / √({_fmt_rat_arg(M1_p)}) := by positivity")
        lines.append("    linarith")
    else:
        lines.append("    have h1 : (" + _fmt_rat_arg(B1_p) + f" : ℝ) ≤ 4 * √({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)}) / √({_fmt_rat_arg(M1_p)}) := by")
        lines.append(f"      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]")
        lines.append(f"      have hsq : (({_fmt_rat_arg(B1_p)} : ℝ) * √({_fmt_rat_arg(M1_p)})) ^ 2 ≤ (4 * √({_fmt_rat_arg(a2_p)} - {_fmt_rat_arg(a1_p)})) ^ 2 := by")
        lines.append(f"        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num")
        lines.append(f"      nlinarith [Real.sqrt_nonneg ({_fmt_rat_arg(M1_p)} : ℝ), Real.sqrt_nonneg (({_fmt_rat_arg(a2_p)} : ℝ) - {_fmt_rat_arg(a1_p)})]")
        lines.append("    linarith")

    lines.extend([
        "",
        "/-! ## 4. Manin lattice relation & `FrickeRelation (-1)` -/",
        "",
    ])
    # Manin lemma
    lines.append(f"private theorem manin_{N}_mem : ({manin_target} : ℂ) * ModularForm.L two_pos bridge{N}.f 1 ∈ (E{N}Q.baseChange ℂ).periodLattice := by")
    lines.append(f"  have h1 := manin_mul_L_mem_periodLattice bridge{N} (p := {mp1}) (by norm_num) (by norm_num) ({ap1}) (by")
    lines.append(f"    have hT := heckeT_cusp{N}_prime (ℓ := {mp1}) (by norm_num)")
    lines.append(f"    have ha : an{N}.getD {mp1} 0 = {ap1} := by decide")
    lines.append(f"    rw [qExpansion_cusp{N}_coeff_eq {mp1} (by norm_num), ha] at hT; exact_mod_cast hT)")
    if mp2 != mp1:
        lines.append(f"  have h2 := manin_mul_L_mem_periodLattice bridge{N} (p := {mp2}) (by norm_num) (by norm_num) ({ap2}) (by")
        lines.append(f"    have hT := heckeT_cusp{N}_prime (ℓ := {mp2}) (by norm_num)")
        lines.append(f"    have ha : an{N}.getD {mp2} 0 = {ap2} := by decide")
        lines.append(f"    rw [qExpansion_cusp{N}_coeff_eq {mp2} (by norm_num), ha] at hT; exact_mod_cast hT)")
        lines.append(f"  have hcomb := Submodule.add_mem _ (Submodule.smul_mem _ ({u_m} : ℤ) h1) (Submodule.smul_mem _ ({v_m} : ℤ) h2)")
        lines.append("  simp only [zsmul_eq_mul] at hcomb")
        lines.append("  convert hcomb using 1; push_cast; ring")
    else:
        lines.append("  simpa using h1")
    lines.append("")

    if is_ns:
        lines.extend([
            f"theorem L{N}_re_lt_minimalRealPeriod :",
            f"    (ModularForm.L two_pos cusp{N} 1).re < E{N}Q.minimalRealPeriod := by",
            f"  linarith [L{N}_re_bounds.2, minimalRealPeriod_E{N}Q_ge]",
            "",
            f"theorem L{N}_re_lt_three_halves :",
            f"    (2 : ℝ) * (ModularForm.L two_pos cusp{N} 1).re < (3 : ℝ) * E{N}Q.minimalRealPeriod := by",
            f"  linarith [L{N}_re_bounds.1, L{N}_re_lt_minimalRealPeriod]",
            "",
            f"theorem nonsingular_T0_{N} : E{N}Q.toAffine.Nonsingular {_fmt_rat_arg(x0_t)} {_fmt_rat_arg(y0_t)} := by",
            "  rw [Affine.nonsingular_iff, Affine.equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
            "  norm_num",
            "",
            f"/-- **Fricke relation for `{spec.label}`** with 2-torsion point `T₀ = ({x0_t}, {y0_t})`. -/",
            f"def fricke{N} : bridge{N}.FrickeRelation (-1) :=",
            f"  frickeRelation_of_two_torsion bridge{N} frickeEigen_cusp{N} isGlobalMinimal_E{N}Q",
            f"    (by change (curve{N}.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve{N}]; norm_num)",
            f"    manin_{N}_mem L{N}_re_pos L{N}_re_lt_minimalRealPeriod",
            f"    nonsingular_T0_{N} (by simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)",
            "    fun X hX ↦ by",
            f"      have hb2 : (E{N}Q.b₂ : ℝ) = {_fmt_int_paren(inv['b2'])} := by norm_num [WeierstrassCurve.b₂]",
            f"      have hb4 : (E{N}Q.b₄ : ℝ) = {_fmt_int_paren(inv['b4'])} := by norm_num [WeierstrassCurve.b₄]",
            f"      have hb6 : (E{N}Q.b₆ : ℝ) = {_fmt_int_paren(inv['b6'])} := by norm_num [WeierstrassCurve.b₆]",
            "      rw [hb2, hb4, hb6] at hX",
            f"      have hfac : (4 * X + ({inv['b2']} : ℝ)) * (X ^ 2 + 4) = 0 := by linear_combination hX",
            "      have hpos : (0 : ℝ) < X ^ 2 + 4 := by nlinarith [sq_nonneg X]",
            "      have hlin := (mul_eq_zero.mp hfac).resolve_right hpos.ne'",
            "      linarith",
            "",
            f"theorem fricke{N}_T₀_ne_zero : fricke{N}.T₀ ≠ 0 := Affine.Point.some_ne_zero _",
            "",
        ])
    else:
        lines.extend([
            f"theorem L{N}_re_lt_two_minimalRealPeriod :",
            f"    (ModularForm.L two_pos cusp{N} 1).re < 2 * E{N}Q.minimalRealPeriod := by",
            f"  linarith [L{N}_re_bounds.2, minimalRealPeriod_E{N}Q_ge]",
            "",
            f"/-- **Fricke relation for `{spec.label}`** with `T₀ = 0`. -/",
            f"def fricke{N} : bridge{N}.FrickeRelation (-1) :=",
            f"  frickeRelation_of_trivial_torsion bridge{N} frickeEigen_cusp{N} (by simpa using manin_{N}_mem)",
            "",
            f"theorem fricke{N}_T₀ : fricke{N}.T₀ = 0 := rfl",
            "",
        ])

    lines.extend([f"end TauTrack.Level{N}", ""])
    pb = out_dir / f"Bridge{N}.lean"
    _write(pb, "\n".join(lines))
    return pb


def emit_all_modularity(out_dir: Path, data: Dict, fg: Dict) -> List[Path]:
    paths: List[Path] = []
    paths.append(emit_lattices(out_dir, data))
    tpaths, _ = emit_theta_files(out_dir, data)
    paths.extend(tpaths)
    paths.append(emit_newform(out_dir, data))
    paths.extend(emit_eta_cert(out_dir, data))
    paths.extend(emit_x0(out_dir, data, fg))
    paths.append(emit_modularity_lean(out_dir, data, fg))
    paths.append(emit_bridge(out_dir, data, fg))
    return paths
