"""Generate `MassFormula/Complete{p}.lean`: unconditional completeness of the class list at level
`p`, from Minkowski's bound `T ≤ 8p/π²` and the local counts of `LocalCount.lean`.

Usage: python gen_complete.py p [p ...]   (run from tau-track/; needs `Level{p}.lean`)

For the maximal order `O_0` of `Q{p}Orders.lean` the script computes, and asserts:
* the structure constants `m` of the basis `ordB{p} 0`;
* a commutator `b_i b_r − b_r b_i` of reduced norm `p`;
* for each prime `ℓ` with `ℓ² ≤ 8p/π²`: the `ℓ + 1` planes of `O_0/ℓO_0` closed under left
  multiplication, with generators, and the witnesses behind the finite checks of `ResidueData`
  (which Lean re-checks by `decide +kernel`).
"""

import itertools
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path("TauTrack/TernarySplit")
OUT = Path("TauTrack/MassFormula")
LMAX = 3  # residue data mod ℓ only for ℓ ≤ LMAX (the checks grow like ℓ⁸)


def parse_mat(txt, name):
    m = re.search(rf"def {name} : Matrix \(Fin 4\) \(Fin 4\) ℤ := !!\[(.*?)\]", txt, re.S)
    return [[int(x) for x in r.split(",")] for r in m.group(1).split(";")]


def parse_vec(txt, name):
    m = re.search(rf"def {name} : Fin \d+ → ℤ := !\[(.*?)\]", txt, re.S)
    return [int(x) for x in m.group(1).split(",")]


def inverse(M):
    n = len(M)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]


def primes_upto(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def data(p):
    txt = (ROOT / f"Q{p}Orders.lean").read_text()
    mB = re.search(rf"abbrev B{p} := ℍ\[ℚ, (-?\d+), 0, (-?\d+)\]", txt)
    c1, c3 = int(mB.group(1)), int(mB.group(2))
    d = parse_vec(txt, f"dO{p}")[0]
    B = [[Fraction(x, d) for x in r] for r in parse_mat(txt, f"OM{p}_0")]
    Binv = inverse(B)

    def mul(x, y):
        a1, b1, e1, d1 = x
        a2, b2, e2, d2 = y
        return (a1 * a2 + c1 * b1 * b2 + c3 * e1 * e2 - c1 * c3 * d1 * d2,
                a1 * b2 + b1 * a2 - c3 * e1 * d2 + c3 * d1 * e2,
                a1 * e2 + e1 * a2 + c1 * b1 * d2 - c1 * d1 * b2,
                a1 * d2 + d1 * a2 + b1 * e2 - e1 * b2)

    def coords(x):
        c = [sum(x[s] * Binv[s][r] for s in range(4)) for r in range(4)]
        assert all(t.denominator == 1 for t in c), c
        return [int(t) for t in c]

    def nrd(x):
        return x[0] ** 2 - c1 * x[1] ** 2 - c3 * x[2] ** 2 + c1 * c3 * x[3] ** 2

    m = [[coords(mul(B[i], B[r])) for r in range(4)] for i in range(4)]
    comm = next((i, r) for i in range(4) for r in range(4)
                if nrd(tuple(a - b for a, b in zip(mul(B[i], B[r]), mul(B[r], B[i])))) == p)
    M = math.floor(8 * p / math.pi ** 2)
    assert Fraction(8 * p) / Fraction('9.869600294464') < M + 1, p
    return c1, c3, m, comm, M


def residue(m, ell):
    V = list(itertools.product(range(ell), repeat=4))
    zero = (0,) * 4

    def Mv(i, v):
        return tuple(sum(m[i][r][s] * v[r] for r in range(4)) % ell for s in range(4))

    def esum(e, u):
        mv = [Mv(i, u) for i in range(4)]
        return tuple(sum(e[i] * mv[i][s] for i in range(4)) % ell for s in range(4))

    closure = {u: frozenset(esum(e, u) for e in itertools.product(range(ell), repeat=4))
               for u in V if u != zero}
    planes = sorted({S for S in closure.values() if len(S) == ell * ell}, key=sorted)
    assert len(planes) == ell + 1
    assert all(len(S) in (ell * ell, ell ** 4) for S in closure.values())
    gens = []
    for S in planes:
        g0 = sorted(S)[1]
        line = {tuple((a * t) % ell for t in g0) for a in range(ell)}
        g1 = next(x for x in sorted(S) if x not in line)
        span = {tuple((a * x + b * y) % ell for x, y in zip(g0, g1))
                for a in range(ell) for b in range(ell)}
        assert span == set(S)
        gens.append((g0, g1))
    std = [tuple(int(r == s) for s in range(4)) for r in range(4)]
    for k, kk in itertools.combinations(range(ell + 1), 2):
        sp = {tuple((a * x + b * y + c * z + e * w) % ell
                    for x, y, z, w in zip(gens[k][0], gens[k][1], gens[kk][0], gens[kk][1]))
              for a, b, c, e in itertools.product(range(ell), repeat=4)}
        assert len(sp) == ell ** 4
    for u, S in closure.items():
        if len(S) == ell ** 4:
            assert all(v in S for v in std)
        else:
            k = planes.index(S)
            assert u in planes[k] and gens[k][0] in S and gens[k][1] in S
    return planes, gens


def vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


def lean(p):
    c1, c3, m, (ia, ib), M = data(p)
    ells = [q for q in primes_upto(M) if q * q <= M and q <= LMAX]
    cubes = [q for q in primes_upto(M) if q ** 3 <= M]

    def method(T):
        if T == 1:
            return ("one",)
        if any(T == q * q for q in ells):
            return ("sq", next(q for q in ells if T == q * q))
        if any(T == q ** 3 for q in cubes):
            return ("cube", next(q for q in cubes if T == q ** 3))
        qs = [q for q in primes_upto(T) if T % q == 0 and T % (q * q) != 0]
        if qs:
            return ("empty", qs[0])
        return ("open",)

    S = [T for T in range(1, M + 1) if method(T) == ("open",)]
    cond = bool(S)
    Sfin = "({" + ", ".join(map(str, S)) + "} : Finset ℕ)"
    hS = (f" (hS : ∀ T ∈ {Sfin},\n    (overModules (order{p} 0) T).encard ≤ localBound {p} T)"
          if cond else "")
    hSarg = " hS" if cond else ""
    suffix = "_of_local" if cond else ""
    out = []
    w = out.append
    hcls = int(re.search(rf"def classList{p} : ClassList {p} \(-?\d+\) \(-?\d+\) (\d+)",
                         (OUT / f"Level{p}.lean").read_text()).group(1))
    w(f"""import TauTrack.MassFormula.LocalCount
import TauTrack.MassFormula.Level{p}

/-!
# Level {p}: completeness of the class list{"" if cond else ", unconditionally"}

For the maximal order `O_0` of `B_{{{p},∞}} = ({c1}, {c3})_ℚ` (`Q{p}Orders.lean`):

* Minkowski (`Minkowski.lean`): every left ideal class has a co-integral representative `K ⊇ O_0`
  with `[K : O_0] ≤ 8·{p}/π² < {M + 1}`;
* the commutator `b_{ia} b_{ib} − b_{ib} b_{ia}` of the basis has reduced norm `{p}`, so
  (`LocalCount.lean`) there is no `O_0`-stable over-lattice of index `T` when some prime `ℓ ∥ T`,
  none of index `ℓ³`, the only one of index `1` is `O_0`, and those of index `ℓ²`
  (`ℓ ∈ {{{", ".join(map(str, ells))}}}`) correspond to the `ℓ + 1` planes of `O_0/ℓO_0` closed under
  left multiplication (`residueData{p}_ℓ`, finite checks);
* these are the local counts `σ₁⁽{p}⁾(√T)` used in `Completeness.lean`.

{("Hence `complete" + str(p) + "_unconditional`: `#Cls_L O_0 = " + str(hcls) + "` and `∑ 1/#O_R(I)^× = (" + str(p) + " − 1)/24`, with no" + chr(10) + "hypothesis.") if not cond else ("Hence `complete" + str(p) + "_of_local`: `#Cls_L O_0 = " + str(hcls) + "` and `∑ 1/#O_R(I)^× = (" + str(p) + " − 1)/24`, given" + chr(10) + "the local counts at the indices `T ∈ " + Sfin + "` only: the `T ≤ 8·" + str(p) + "/π²` other than" + chr(10) + "`1`, `4`, `9` and prime cubes in which every prime divides `T` at least twice.")}

Classical (recalled): Eichler (1955); Pizer (1980); Gross (1987, §1); Voight, *Quaternion
Algebras*, ch. 17 and ch. 25. No novelty is claimed.

Generated by `MassFormula/gen_complete.py {p}`.
-/

open Quaternion

namespace TauTrack.MassFormula.Level{p}

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.TernarySplit.Q{p} TauTrack.TernarySplit.ThetaBrandt

/-- The structure constants of `O_0`: `b_i b_r = ∑_s m_{{irs}} b_s`. -/
def m{p} : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![{(","+chr(10)+"    ").join("![" + ", ".join(vec(m[i][r]) for r in range(4)) + "]" for i in range(4))}]

theorem mul_ordB{p} (i r : Fin 4) :
    ordB{p} 0 i * ordB{p} 0 r = ofCoord (ordB{p} 0) (m{p} i r) := by
  fin_cases i <;> fin_cases r <;>
    ext <;> simp [ordB{p}, qv, OM{p}, OM{p}_0, dO{p}, ofCoord, Fin.sum_univ_four, m{p}] <;> norm_num

theorem ordB{p}_mem (r : Fin 4) : ordB{p} 0 r ∈ order{p} 0 := by
  have := basis_mem_latt (ordB{p} 0) r
  rwa [← toAddSubgroup_order{p}] at this

/-- **A commutator of `O_0` of reduced norm `{p}`.** -/
def commutator{p} : Commutator (order{p} 0) {p} where
  a := ordB{p} 0 {ia}
  b := ordB{p} 0 {ib}
  ha := ordB{p}_mem {ia}
  hb := ordB{p}_mem {ib}
  star_mem := star_mem_order{p} 0 ((order{p} 0).sub_mem ((order{p} 0).mul_mem (ordB{p}_mem {ia})
    (ordB{p}_mem {ib})) ((order{p} 0).mul_mem (ordB{p}_mem {ib}) (ordB{p}_mem {ia})))
  nrd_eq := by
    simp [ordB{p}, qv, OM{p}, OM{p}_0, dO{p}, qnrd]
    norm_num

theorem coprime{p} (ℓ : ℕ) (hℓ : ℓ.Prime) (hlt : ℓ < {p}) : IsCoprime ({p} : ℤ) ℓ := by
  have := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (p := {p}) (by norm_num) hℓ).mpr
    (by omega))
  exact_mod_cast this
""")
    for ell in ells:
        planes, gens = residue(m, ell)
        w(f"""
/-! ### `O_0/{ell}O_0` -/

/-- The `{ell + 1}` planes of `O_0/{ell}O_0` closed under left multiplication. -/
def W{p}_{ell} : Fin {ell + 1} → Finset (Fin 4 → ZMod {ell}) :=
  ![{(","+chr(10)+"    ").join("{" + ", ".join(vec(v) for v in sorted(S)) + "}" for S in planes)}]

/-- Their generators. -/
def g{p}_{ell} : Fin {ell + 1} → Fin 2 → Fin 4 → ZMod {ell} :=
  ![{", ".join("![" + vec(a) + ", " + vec(b) + "]" for a, b in gens)}]

theorem zero_mem{p}_{ell} : ∀ k, (0 : Fin 4 → ZMod {ell}) ∈ W{p}_{ell} k := by
  decide +kernel

theorem plane{p}_{ell} : ∀ k, ∀ w ∈ W{p}_{ell} k, ∃ x y : ZMod {ell}, w = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 := by
  decide +kernel

theorem basis{p}_{ell} : ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod {ell},
    stdV {ell} r = x • g{p}_{ell} k 0 + y • g{p}_{ell} k 1 + (z • g{p}_{ell} k' 0 + t • g{p}_{ell} k' 1) := by
  decide +kernel
""")
        for a in range(ell):
            w(f"""
set_option synthInstance.maxSize 4096 in
theorem gen{p}_{ell}_{a} : ∀ u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} {a} u1 u2 u3 := by
  decide +kernel
""")
        alts = " ∨ ".join(f"u0 = {a}" for a in range(ell))
        pats = " | ".join("rfl" for _ in range(ell))
        names = ", ".join(f"gen{p}_{ell}_{a}" for a in range(ell))
        w(f"""
theorem gen{p}_{ell} : ∀ u0 u1 u2 u3 : ZMod {ell}, GenAt {ell} m{p} W{p}_{ell} g{p}_{ell} u0 u1 u2 u3 := by
  intro u0
  have : {alts} := by revert u0; decide
  rcases this with {pats}
  exacts [{names}]

/-- **The left ideals of `O_0/{ell}O_0`.** -/
def residueData{p}_{ell} : ResidueData {ell} m{p} where
  W := W{p}_{ell}
  g := g{p}_{ell}
  zero_mem := zero_mem{p}_{ell}
  plane := plane{p}_{ell}
  gen := gen{p}_{ell}
  basis := basis{p}_{ell}

theorem localBound{p}_{ell * ell} : localBound {p} {ell * ell} = {ell + 1} := by
  decide +kernel
""")
    w(f"""
theorem localBound{p}_one : localBound {p} 1 = 1 := by
  decide +kernel

/-- **The local counts at level {p}, for `T ≤ 8·{p}/π²`.** -/
theorem hloc{p}{hS.replace(chr(10), chr(10) + "   ") if cond else ""} (T : ℕ) (hT : 0 < T)
    (hTM : (T : ℝ) ≤ 8 * ({p} : ℕ) / Real.pi ^ 2) :
    (overModules (order{p} 0) T).encard ≤ localBound {p} T := by
  have hT9 : T < {M + 1} := by
    have hπ : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hπ2 : (9.869600294464 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h : (T : ℝ) < {M + 1} := by
      calc (T : ℝ) ≤ 8 * ({p} : ℕ) / Real.pi ^ 2 := hTM
        _ < {M + 1} := by
          rw [div_lt_iff₀ (by positivity)]
          push_cast
          nlinarith
    exact_mod_cast h
  have hQ : latt (classList{p}.glue 0 0).b = (order{p} 0).toAddSubgroup :=
    classList{p}.latt_glue_diag 0
  have empty : ∀ ℓ, ℓ.Prime → ℓ < {p} → ℓ ∣ T → ¬ ℓ ^ 2 ∣ T →
      (overModules (order{p} 0) T).encard ≤ localBound {p} T := fun ℓ hp hlt hd hnd ↦ by
    rw [overModules_eq_empty commutator{p} hp (coprime{p} ℓ hp hlt) hd hnd, Set.encard_empty]
    exact zero_le
  interval_cases T""")
    for T in range(1, M + 1):
        meth = method(T)
        if meth[0] == "one":
            w(f"""
  · refine (Set.encard_le_encard overModules_one).trans ?_
    rw [Set.encard_singleton, localBound{p}_one]
    rfl""")
        elif meth[0] == "sq":
            q = meth[1]
            w(f"""
  · refine (encard_overModules_sq (ℓ := {q}) commutator{p} (by norm_num) (coprime{p} {q} (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0) hQ (ordB{p} 0)
      (toAddSubgroup_order{p} 0).symm m{p} mul_ordB{p} residueData{p}_{q}).trans ?_
    rw [localBound{p}_{q * q}]
    norm_num""")
        elif meth[0] == "cube":
            q = meth[1]
            w(f"""
  · have h := overModules_cube (ℓ := {q}) commutator{p} (by norm_num)
      (coprime{p} {q} (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (classList{p}.glue 0 0) hQ
    rw [show ({q} : ℕ) ^ 3 = {T} by norm_num] at h
    rw [h, Set.encard_empty]
    exact zero_le""")
        elif meth[0] == "empty":
            q = meth[1]
            assert q < p
            w(f"""
  · exact empty {q} (by norm_num) (by norm_num) (by norm_num) (by norm_num)""")
        else:
            w(f"""
  · exact hS {T} (by decide)""")
    w(f"""

/-- **The listed classes are all the left ideal classes of `O_0`.** -/
theorem classOf_surjective{p}{suffix}{hS} :
    Function.Surjective classList{p}.classOf :=
  classList{p}.classOf_surjective_minkowski (hloc{p}{hSarg})

/-- **Eichler's mass formula and the class number at level {p}{"" if cond else ", unconditionally"}**. -/
theorem complete{p}{suffix if cond else "_unconditional"}{hS} :
    Nat.card (LeftClass (order{p} 0)) = {hcls} ∧
      ∑ᶠ c : LeftClass (order{p} 0), (1 : ℚ) / c.unitCount = (({p} : ℕ) - 1 : ℚ) / 24 :=
  ⟨classList{p}.natCard_leftClass (classOf_surjective{p}{suffix}{hSarg}),
    classList{p}.mass_all (classOf_surjective{p}{suffix}{hSarg})⟩

end TauTrack.MassFormula.Level{p}
""")
    return "".join(out)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        p = int(arg)
        (OUT / f"Complete{p}.lean").write_text(lean(p))
        print("wrote", OUT / f"Complete{p}.lean")
