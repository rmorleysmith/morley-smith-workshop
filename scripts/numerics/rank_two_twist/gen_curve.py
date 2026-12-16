"""Generate P<pair>/Curve.lean and P<pair>/Twist.lean for a rank-two twist E = E0 (x) chi_{-q}.

Curve.lean: Cremona's minimal model E, the short model W : Y^2 = X^3 + A2 X^2 + A4 X + A6 under
X = 4x + h, Y = 8y + 4 a1 x + 4 a3 (integral, and equal to the twist by d = -q of the short model
of E0, so that its cubic is d^3 f0(X/d)), no torsion (two point counts), two independent integral
points (two parity functionals, S51.RankLower).
Twist.lean: E is TauCeti's integral twist of E0 by (t, n) = (1, (q + 1)/4) after a change of
variables over Z, a_n(E) = (n/q) a_n(E0) (TwistRule.LFunction_twist), and the twisted table.

Every certificate is recomputed here in exact arithmetic (and again by the Lean kernel).
Run: ~/Math/.venv/bin/python -I gen_curve.py <pair>
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import grid_cert as gc  # noqa: E402
from gen_pair import LEVEL, lean_int, header, curve_certs  # noqa: E402
from pair_data import disc, change, add, mul  # noqa: E402

SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
WORDS = {3: "three", 5: "five", 7: "seven", 11: "eleven", 13: "thirteen", 17: "seventeen",
         19: "nineteen", 23: "twentythree", 29: "twentynine", 31: "thirtyone", 37: "thirtyseven",
         41: "fortyone", 43: "fortythree", 47: "fortyseven", 53: "fiftythree", 59: "fiftynine",
         61: "sixtyone", 67: "sixtyseven", 71: "seventyone", 73: "seventythree", 79: "seventynine",
         83: "eightythree", 89: "eightynine", 97: "ninetyseven"}


def poly_str(c):
    out = "X³"
    for k, v in ((2, c[0]), (1, c[1]), (0, c[2])):
        if v == 0:
            continue
        mono = {2: "X²", 1: "X", 0: ""}[k]
        out += (" + " if v > 0 else " − ") + (str(abs(v)) if (abs(v) != 1 or k == 0) else "") + mono
    return out


def short_model(E, h):
    a1, a2, a3, a4, a6 = E
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    A2 = b2 - 3 * h
    A4 = 8 * b4 - 2 * b2 * h + 3 * h * h
    A6 = 16 * b6 - 8 * b4 * h + b2 * h * h - h ** 3
    return A2, A4, A6


def factor_disc(D, N, q):
    a = b = 0
    m = abs(D)
    while m % N == 0:
        m //= N
        a += 1
    while m % q == 0:
        m //= q
        b += 1
    assert m == 1, D
    return a, b


def run(key):
    import cypari2
    pari = cypari2.Pari()
    d = gc.PAIRS[key]
    E0, N, q, E = d["E0"], d["N"], d["q"], d["E"]
    L = LEVEL[N]
    a1, a2, a3, a4, a6 = E
    # the twist of E0 by (1, n), and the change of variables over Z to E
    n = (q + 1) // 4
    Dq = 1 - 4 * n
    e1, e2, e3, e4, e6 = E0
    tw = (e1, Dq * e2 - n * e1 ** 2, Dq * e3, Dq ** 2 * e4 - 2 * Dq * n * e1 * e3,
          Dq ** 3 * e6 - Dq ** 2 * n * e3 ** 2)
    iso = [int(c) for c in pari.ellisisom(pari.ellinit(list(tw)), pari.ellinit(list(E)))]
    assert iso[0] in (1, -1) and change(tw, *iso) == tuple(Fr(c) for c in E), iso
    # W: the twist by d = -q of the short model of E0
    b20 = e1 * e1 + 4 * e2
    h = Fr(b20 * Dq * 0 + (a1 * a1 + 4 * a2) + b20 * q, 3)  # A2 = b2(E) - 3h = -q b2(E0)
    assert h.denominator == 1
    h = int(h)
    A2, A4, A6 = short_model(E, h)
    f0 = short_model(E0, 0)
    assert (A2, A4, A6) == (-q * f0[0], q * q * f0[1], -q ** 3 * f0[2]), (A2, A4, A6)
    W = (0, A2, 0, A4, A6)
    dE, c4E = disc(E)
    dW, _ = disc(W)
    d0, _ = disc(E0)
    aE, bE = factor_disc(dE, N, q)
    a0, _ = factor_disc(d0, N, q)
    # points: integral on W
    rk = pari.ellrank(pari.ellinit(list(E)))
    assert int(rk[0]) == 2 and int(rk[1]) == 2
    gens = [(Fr(str(P[0])), Fr(str(P[1]))) for P in rk[3]]

    def toW(P):
        x, y = P
        return (4 * x + h, 8 * y + 4 * a1 * x + 4 * a3)

    PW = [toW(P) for P in gens]
    if not all(c.denominator == 1 for P in PW for c in P):
        # some generator is not integral on W: take two independent integral points
        # a P1 + b P2 (|a|, |b| <= 3), preferring a basis (determinant +-1)
        Ep = pari.ellinit(list(E))
        G = [pari(f"[{P[0]}, {P[1]}]") for P in rk[3]]
        cands = []
        for a in range(-3, 4):
            for b in range(-3, 4):
                if (a, b) <= (0, 0) and (a, b) != (0, 0) and (-a, -b) > (0, 0):
                    continue
                if (a, b) == (0, 0):
                    continue
                Q = pari.elladd(Ep, pari.ellmul(Ep, G[0], a), pari.ellmul(Ep, G[1], b))
                if len(Q) < 2:
                    continue
                PQ = (Fr(str(Q[0])), Fr(str(Q[1])))
                QW = toW(PQ)
                if all(c.denominator == 1 for c in QW):
                    cands.append(((a, b), PQ, QW))
        best = None
        for i in range(len(cands)):
            for j in range(i + 1, len(cands)):
                (a, b), (c, e) = cands[i][0], cands[j][0]
                det = a * e - b * c
                if det == 0:
                    continue
                score = (abs(det), max(abs(cands[i][2][0]), abs(cands[j][2][0])))
                if best is None or score < best[0]:
                    best = (score, cands[i], cands[j])
        assert best is not None, cands
        print(f"[{key}] integral points on W: {best[1][0]}, {best[2][0]} (determinant {best[0][0]})")
        gens = [best[1][1], best[2][1]]
        PW = [best[1][2], best[2][2]]
    assert all(c.denominator == 1 for P in PW for c in P), PW
    PW = [(int(P[0]), int(P[1])) for P in PW]
    for (X, Y) in PW:
        assert Y * Y == X ** 3 + A2 * X * X + A4 * X + A6
    tors, pick = curve_certs(key, W, PW[0], PW[1])
    assert tors and pick, (tors, pick)
    return dict(N=N, q=q, n=n, E=E, E0=E0, L=L, iso=iso, h=h, W=W, dE=dE, c4E=c4E, dW=dW,
                aE=aE, bE=bE, a0=a0, gens=gens, PW=PW, tors=tors, pick=pick, f0=f0)


def curve_file(key, R):
    N, q, E, W, h = R["N"], R["q"], R["E"], R["W"], R["h"]
    L = R["L"]
    a1, a2, a3, a4, a6 = E
    ns_ = f"TauTrack.RankTwoTwist.P{key}"
    P1, P2 = R["PW"]
    (t1, t2, c1, c2) = R["tors"]
    (f1, f2) = R["pick"]
    sgnE = "-" if R["dE"] < 0 else ""
    wpoly = poly_str([W[1], W[3], W[4]])
    Ecur = f"y² + {'xy + ' if a1 else ''}y = x³ {'+' if a2 >= 0 else '−'} {'' if abs(a2) == 1 else abs(a2)}x² " \
           f"{'+' if a4 >= 0 else '−'} {abs(a4)}x {'+' if a6 >= 0 else '−'} {abs(a6)}"
    Ecur = Ecur.replace("x³ + 0x² ", "x³ ")
    gstr = ", ".join(f"({g[0]}, {g[1]})" for g in R["gens"])
    s = header("import TauTrack.S51.RankLower\nimport TauTrack.RankTwoTwist.PairRule", f"""
# The twist `{N}a ⊗ χ₋{q}`: the curve, two points, no torsion, rank at least two

`E : {Ecur}` (`curveE`, Cremona's minimal model), of discriminant
`{'−' if R['dE'] < 0 else ''}{N}{'^' + str(R['aE']) if R['aE'] > 1 else ''} · {q}^{R['bE']}` and conductor `{N * q * q} = {N} · {q}²`, is the quadratic twist of
`{L['curve']}` by `χ₋{q}` (`Twist.lean`). Under `X = 4x {'−' if h < 0 else '+'} {abs(h)}`, `Y = 8y{' + ' + str(4 * a1) + 'x' if a1 else ''} + {4 * a3}`
it becomes `W : Y² = {wpoly}` (`curveW`), the twist by `−{q}` of the short model
`Y² = {poly_str(list(R['f0']))}` of `{L['curve']}`.

* `torsion_WQ_eq_bot`: **`W(ℚ)` is torsion-free.** `#W(𝔽_{t1}) = {c1}` and `#W(𝔽_{t2}) = {c2}`,
  counted by the kernel.
* `linearIndependent_pointsW`: **the points `P₁ = ({P1[0]}, {P1[1]})` and `P₂ = ({P2[0]}, {P2[1]})`
  of `W`** (the points {gstr} of `E`) **are linearly independent over `ℤ`**: two parity
  functionals (`S51.even_sum_mul_of_sum_zsmul_eq_zero`) modulo {f1[0]} and {f2[0]}.
* `two_le_finrank_point_WQ`: **`2 ≤ rank W(ℚ)`**.

The template is `RankTwoTwist/P19m83/Curve.lean`; the certificates are recomputed by
`scripts/numerics/rank_two_twist/gen_curve.py`. The curve and its generators are in J. Cremona's
tables; the central zero of its `L`-function comes from B. Gross's formula (1987).""")
    primes = sorted({t1, t2, f1[0], f2[0]})
    s += f"""
open WeierstrassCurve Affine

namespace {ns_}

open TauTrack.S51 TauTrack.RankTwoTwist.Rule

/-- The curve `{N}a ⊗ χ₋{q}`, `{Ecur}` (Cremona's minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨{a1}, {a2}, {a3}, {a4}, {a6}⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = {R['dE']} := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = {sgnE}({N} ^ {R['aE']} * {q} ^ {R['bE']}) := by
  rw [Δ_curveE]
  norm_num

theorem c₄_curveE : curveE.c₄ = {R['c4E']} := by
  simp [c₄, b₂, b₄]

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {{R : Type*}} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 ({R['dE']} : ℚ) (by norm_num)).map _

/-- The model `W : Y² = {wpoly}`, integral. -/
abbrev curveW : WeierstrassCurve ℤ := ⟨0, {W[1]}, 0, {W[3]}, {W[4]}⟩

/-- `W` over `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := curveW.baseChange ℚ

theorem Δ_curveW : curveW.Δ = {R['dW']} := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- Over any commutative ring, the affine points of `W` are the solutions of
`Y² = {wpoly}`. -/
theorem equation_curveW_iff {{R : Type*}} [CommRing R] (x y : R) :
    (curveW.baseChange R).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 {'-' if W[1] < 0 else '+'} {abs(W[1])} * x ^ 2 {'-' if W[3] < 0 else '+'} {abs(W[3])} * x {'-' if W[4] < 0 else '+'} {abs(W[4])} := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `W` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveW {{R : Type*}} [CommRing R] [Algebra ℚ R] :
    (curveW.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveW, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 ({R['dW']} : ℚ) (by norm_num)).map _

/-! ### The two points -/

/-- The `X`-coordinates of `P₁` and `P₂`. -/
def XW : Fin 2 → ℤ := ![{P1[0]}, {P2[0]}]

/-- The `Y`-coordinates of `P₁` and `P₂`. -/
def YW : Fin 2 → ℤ := ![{P1[1]}, {P2[1]}]

theorem nonsingular_pointsW (i : Fin 2) :
    WQ.toAffine.Nonsingular (XW i : ℚ) (YW i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curveW_iff]
  fin_cases i <;> norm_num [XW, YW]

/-- The rational points `P₁ = ({P1[0]}, {P1[1]})` and `P₂ = ({P2[0]}, {P2[1]})` of `W`. -/
def pointsW (i : Fin 2) : WQ.toAffine.Point :=
  .some _ _ (nonsingular_pointsW i)

/-! ### Torsion: the counts modulo {t1} and {t2} -/

""" + "".join(f"private instance prime_{WORDS[p]} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩\n\n" for p in primes)
    for p, c in ((t1, c1), (t2, c2)):
        w = WORDS[p]
        s += f"""theorem not_{w}_dvd_Δ_curveW : ¬ (({p} : ℕ) : ℤ) ∣ curveW.Δ := by
  rw [Δ_curveW]; decide

private instance ellipticW_zmod_{w} : (curveW.map (Int.castRingHom (ZMod {p}))).IsElliptic :=
  isElliptic_map_of_not_dvd curveW {p} not_{w}_dvd_Δ_curveW

/-- `W` has {c} points over `𝔽{str(p).translate(SUB)}`, including the point at infinity. -/
theorem card_point_curveW_zmod_{w} :
    Nat.card (curveW.map (Int.castRingHom (ZMod {p}))).toAffine.Point = {c} := by
  rw [card_point_map_eq_card]
  decide +kernel

"""
    s += f"""/-- **The rational torsion of `W` is trivial.** -/
theorem torsion_WQ_eq_bot : AddCommGroup.torsion WQ.toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curveW not_{WORDS[t1]}_dvd_Δ_curveW not_{WORDS[t2]}_dvd_Δ_curveW
    card_point_curveW_zmod_{WORDS[t1]} card_point_curveW_zmod_{WORDS[t2]} (by norm_num)

"""
    for (p, k, T, c) in (f1, f2):
        w = WORDS[p]
        s += f"""/-! ### The certificate modulo {p} -/

private theorem nonsingularW_zmod_{w} (i : Fin 2) :
    (curveW.map (Int.castRingHom (ZMod {p}))).toAffine.Nonsingular (XW i : ZMod {p})
      (YW i : ZMod {p}) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide +kernel

private theorem nonsingularW_T_{w} :
    (curveW.map (Int.castRingHom (ZMod {p}))).toAffine.Nonsingular {T[0]} {T[1]} := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Modulo {p}: `{k}P₁ = {c[0]}T`, `{k}P₂ = {c[1]}T` with `T = ({T[0]}, {T[1]})`. -/
private theorem certW_{w} (i : Fin 2) :
    {k} • (Point.some _ _ (nonsingularW_zmod_{w} i) :
        (curveW.map (Int.castRingHom (ZMod {p}))).toAffine.Point) =
      (![{c[0]}, {c[1]}] : Fin 2 → ℕ) i • Point.some {T[0]} {T[1]} nonsingularW_T_{w} := by
  fin_cases i <;> decide +kernel

private theorem two_nsmulW_T_{w} : 2 • Point.some {T[0]} {T[1]} nonsingularW_T_{w} = 0 := by
  decide +kernel

"""
    w1, w2 = WORDS[f1[0]], WORDS[f2[0]]
    za = sorted({"zero_add" for f in (f1, f2) if f[3][0] == 0} | {"add_zero" for f in (f1, f2) if f[3][1] == 0})
    zline = f"\n  simp only [{', '.join(za)}] at e1 e2" if za else ""
    s += f"""/-! ### Independence -/

/-- In a relation `a₁P₁ + a₂P₂ = 0` both coefficients are even. -/
theorem even_of_sum_zsmul_pointsW_eq_zero (a : Fin 2 → ℤ) (ha : ∑ i, a i • pointsW i = 0)
    (i : Fin 2) : Even (a i) := by
  have h1 := sum_zsmul_some_zmod_eq_zero curveW {f1[0]} (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_{w1} a ha
  have e1 := even_sum_mul_of_sum_zsmul_eq_zero _ _ {f1[1]} ![{f1[3][0]}, {f1[3][1]}] (Point.some_ne_zero _)
    two_nsmulW_T_{w1} certW_{w1} a h1
  have h2 := sum_zsmul_some_zmod_eq_zero curveW {f2[0]} (by rw [Δ_curveW]; decide) XW YW
    nonsingular_pointsW nonsingularW_zmod_{w2} a ha
  have e2 := even_sum_mul_of_sum_zsmul_eq_zero _ _ {f2[1]} ![{f2[3][0]}, {f2[3][1]}] (Point.some_ne_zero _)
    two_nsmulW_T_{w2} certW_{w2} a h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one] at e1 e2{zline}
  rw [Int.even_iff] at e1 e2 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · change a 1 % 2 = 0
    omega

/-- **The points `P₁` and `P₂` of `W` are linearly independent over `ℤ`.** -/
theorem linearIndependent_pointsW : LinearIndependent ℤ pointsW :=
  linearIndependent_of_forall_even pointsW
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_WQ_eq_bot) even_of_sum_zsmul_pointsW_eq_zero

/-- **`W` has rank at least 2.** -/
theorem two_le_finrank_point_WQ : 2 ≤ Module.finrank ℤ WQ.toAffine.Point := by
  simpa using linearIndependent_pointsW.fintype_card_le_finrank

end {ns_}
"""
    return s


def twist_file(key, R):
    N, q, n, M = R["N"], R["q"], R["n"], gc.PAIRS[key]["M"]
    L = R["L"]
    u, r, s_, t = R["iso"]
    ns_ = f"TauTrack.RankTwoTwist.P{key}"
    sgn0 = "Or.inr" if L["Delta"] < 0 else "Or.inl"
    sgnE = "Or.inr" if R["dE"] < 0 else "Or.inl"
    s = header(f"import {ns_}.Curve\nimport TauTrack.RankTwoTwist.Tables.Table{N}", f"""
# `{N}a ⊗ χ₋{q}`: the coefficients

TauCeti's integral twist of `{L['curve']}` by `(t, n) = (1, {n})`, `t² − 4n = −{q}`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = ({u}, {r}, {s_}, {t})` (`varT_smul`). `E` is
good outside `{{{N}, {q}}}`, multiplicative at {N} and additive at {q}, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/{q}) aₙ({L['curve']})` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `{L['curve']}`, **`aₙ(E) = vE[n]` for `n ≤ {M}`**, where
  `vE = twistList {q} 0 tbl{N}`.""")
    s += f"""
open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open {L['ns']} ({L['curve']} {L['Delta_thm']})

namespace {ns_}

open TauTrack.RankTwoTwist.Rule

instance fact_prime_{q} : Fact (Nat.Prime {q}) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = ({u}, {r}, {s_}, {t})`. -/
def varT : VariableChange ℤ := ⟨{lean_int(u) if u > 0 else '-1'}, {r}, {s_}, {t}⟩

/-- **`E` is the twist of `{L['curve']}` by `χ₋{q}`.** -/
theorem varT_smul : varT • {L['curve']}.quadraticTwistOf 1 {n} = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi {q} 2 *
        ({L['curve']}.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace{N}_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/{q}) aₙ({L['curve']})`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi {q} m * ({L['curve']}.baseChange ℚ).LFunction m :=
  LFunction_twist (N := {N}) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := {n})
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := {L['a']}) (by norm_num) ({sgn0} (by rw [{L['Delta_thm']}]; norm_num)))
    (forall_not_dvd_of_eq_two (a := {R['aE']}) (b := {R['bE']}) (by norm_num) (by norm_num)
      ({sgnE} (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [{L['Delta_thm']}]; norm_num) (by rw [{L['Delta_thm']}]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ {M}`: the table of `{L['curve']}` twisted by `(·/{q})`. -/
def vE : List ℤ := (Table.twistList {q} 0 Tables.tbl{N}).take {M + 1}

/-- **`aₙ(E) = vE[n]` for `n ≤ {M}`.** -/
theorem LFunction_EQ_eq_vE {{m : ℕ}} (hm : m ≤ {M}) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < {M + 1} := by omega
  rw [LFunction_EQ, Tables.LFunction_{L['EQ']}_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end {ns_}
"""
    return s


if __name__ == "__main__":
    key = sys.argv[1]
    R = run(key)
    print({k: R[k] for k in ("iso", "h", "W", "PW", "tors", "pick", "aE", "bE")})
    outdir = os.path.join(gc.LEAN, f"P{key}")
    os.makedirs(outdir, exist_ok=True)
    for name, txt in (("Curve", curve_file(key, R)), ("Twist", twist_file(key, R))):
        with open(os.path.join(outdir, name + ".lean"), "w") as fh:
            fh.write(txt)
