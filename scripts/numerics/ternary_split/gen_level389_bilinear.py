"""389: Level389Bilinear.lean, the Böcherer sums over the support of phi (task T016).

Writes $TERNARY_OUT/Level389Bilinear.lean (or out/): the tables of the 22 x 22 lattices I_i^-1 I_j
and gluings for i, j in the support of the 389a1 vector phi (read from Gross389Forms.lean), using
the modules Level389Pair00..22 written by gen_level389_glue.py (pairs i <= j; the swap for i > j),
and the vanishing theorems.  Pure text; no computation.
"""
import os as _os
import re
import sys

HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
forms = open(REPO + '/tau-track/TauTrack/TernarySplit/Gross389Forms.lean').read()
phi = [int(x) for x in re.search(r"def phi389 : Fin 33 → ℤ := !\[([^\]]*)\]", forms).group(1).split(',')]
supp = [i for i in range(33) if phi[i] != 0]
assert supp == [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31]
DOC = """/-!
# 389a1: the Böcherer sums of the genus-2 theta lift vanish

Let `I_0, …, I_32` be the left ideal classes of a maximal order of the quaternion algebra ramified
at `389` and `∞`, `φ` the 389a1 vector (`phi389`, the kernel of `B(2) + 2`), `w_i = |O_i^×|/2`,
and for an even quaternary lattice `L` and `D < 0` let
`S_L(D) = Σ_T r⁽²⁾_L(T)/#Aut⁺(T)` (`PrimeLevelDuality.orbitalSum`), the sum over the reduced even
binary forms of discriminant `D` (Böcherer's class-weighted sum of genus-2 Fourier coefficients).
Indices `s, t : Fin 22` run over the 22 classes `i = supp389 s` with `φ_i ≠ 0`, and
`a_s = φ_i/w_i` (`a389`).

* `bocherer389_row`: **for every class `i` with `φ_i ≠ 0` and every `D < 0`,
  `Σ_j (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`**: each row `Σ_j (φ_j/w_j) θ⁽²⁾_{I_i⁻¹ I_j}` has vanishing
  Böcherer sums.
* `bocherer389_bilinear`: `Σ_{i,j} x_i (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0` for every vector `x`.
* `bocherer389`: **`Σ_{i,j} (φ_i/w_i)(φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0` for every `D < 0`**: the
  Böcherer sums of the genus-2 theta series `Σ_{i,j} (φ_i φ_j / w_i w_j) θ⁽²⁾_{I_i⁻¹ I_j}`
  attached to `(f, f)`, `f` the newform of 389a1, vanish at every negative discriminant.

Proof. The 253 lattices `I_i⁻¹ I_j`, `i ≤ j` in the support, are glued to `(S_i, S_j)`
(`TernarySplit/Level389Pair*.lean`, by `TernaryGlue.ofCert`); for `i > j` the gluing is the swap
of that of `I_j⁻¹ I_i` (`TernaryGlue.swap`, conjugation `x ↦ x̄`). For a fixed row the first
factor `S_i` is shared, and `Σ_j (φ_j/w_j) R_{S_j}(n) = 0` for every `n` (Gross's relation,
`Gross389.grossRelation389_classes`), so `TernaryGlue.sum_orbitalSum_eq_zero` gives the row. The
row form is used rather than `TernaryGlue.sum_sum_orbitalSum_eq_zero` because it is stronger (it
holds for each row separately) and needs the same gluings; the bilinear sums follow by summing.

**The vanishing is arithmetic, not a symmetry.** At the levels 37, 43, 53 and 61 of
`TernarySplit/Level*.lean` the corresponding genus-2 sums vanish because the vector is
anti-invariant under the involution `w : I ↦ I𝔓` of the classes, whose eigenvalue is the sign of
the functional equation (there `−1`), so the terms cancel in pairs `S_L = S_{L𝔓}` (Klein/Hodge
duality). For 389a1 the sign is `+1` and the rank is 2: `φ` is `w`-invariant and no pairing of
terms cancels. The vanishing comes from Gross's relation, i.e. from `L(f, 1) = 0`. Among the cases
treated in this folder it is the first of this kind (sign `+1`, rank 2).

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987);
S. Böcherer and R. Schulze-Pillot, *Siegel modular forms and theta series attached to quaternion
algebras* (Nagoya Math. J. 121, 1991; part II, 1997), where the Böcherer sums of the genus-2 theta
series attached to pairs of eigenvectors are related to central `L`-values; J. Sturm (1987) for the
bound used in Gross's relation.
-/
"""
_out = []
print = _out.append  # noqa: A001
idx=[0]*33
for s,a in enumerate(supp): idx[a]=s
def ent(s,t,kind):
    a,b=supp[s],supp[t]
    if kind=='L':
        return f"L389_{a}_{b}" if s<=t else f"L389_{b}_{a}"
    return f"glue389_{a}_{b}" if s<=t else f"(glue389_{b}_{a}).swap"
def table(kind):
    rows=[]
    for s in range(22):
        items=[ent(s,t,kind) for t in range(22)]
        # wrap rows
        lines=[]; cur="    !["
        for k,it in enumerate(items):
            piece=it+(", " if k<21 else "]")
            if len(cur)+len(piece)>98:
                lines.append(cur.rstrip()); cur="      "
            cur+=piece
        lines.append(cur)
        rows.append("\n".join(lines))
    return "  ![" + (",\n".join(rows)).lstrip() + "]"
imports="\n".join(f"import TauTrack.TernarySplit.Level389Pair{k:02d}" for k in range(23))
print(f"""import TauTrack.TernarySplit.Gross389Relation
{imports}
""")
print(DOC.rstrip("\n"))
print(f"""
open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.Gross389
open TauTrack.GrossZagier.PrimeLevelDuality

/-! ## The support of `φ` -/

/-- The 22 classes with `φ_i ≠ 0`. -/
def supp389 : Fin 22 → Fin 33 := ![{", ".join(map(str,supp))}]

/-- A left inverse of `supp389`. -/
def suppIdx389 : Fin 33 → Fin 22 := ![{", ".join(map(str,idx))}]

theorem supp389_injective : Function.Injective supp389 :=
  Function.LeftInverse.injective (g := suppIdx389) (by decide)

theorem phi389_eq_zero_of_not_mem (i : Fin 33) (hi : i ∉ Finset.univ.image supp389) :
    phi389 i = 0 := by
  revert i
  decide +kernel

/-- Sums over the classes of functions vanishing off the support of `φ`. -/
theorem sum_supp389 (f : Fin 33 → ℚ) (hf : ∀ i, phi389 i = 0 → f i = 0) :
    ∑ s, f (supp389 s) = ∑ i, f i := by
  rw [← Finset.sum_image fun x _ y _ h ↦ supp389_injective h]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i (phi389_eq_zero_of_not_mem i hi)

/-- The weights `a_s = φ_i/w_i`, `i = supp389 s`. -/
def a389 (s : Fin 22) : ℚ := (phi389 (supp389 s) : ℚ) / w389 (supp389 s)

/-- **Gross's relation on the support**: `Σ_s a_s·R_{{S_(supp s)}}(n) = 0` for every `n`. -/
theorem grossRelation389_supp (n : ℕ) : ∑ s, a389 s * R (S389 (supp389 s)) n = 0 := by
  have h := grossRelation389_classes n
  rwa [← sum_supp389 (fun i ↦ (phi389 i : ℚ) / w389 i * R (S389 i) n) (fun i hi ↦ by simp [hi])] at h

/-! ## The lattices `I_i⁻¹ I_j` and their gluings -/

/-- **The lattices `I_i⁻¹ I_j`** for `i = supp s`, `j = supp t`, with the form
`2 nrd / nrd(I_i⁻¹ I_j)`. For `s > t` the entry is `L389_j_i`: the conjugation `x ↦ x̄` carries
`I_j⁻¹ I_i` onto a rational multiple of `I_i⁻¹ I_j` and preserves the normalised form, so in the
conjugate basis the two Gram matrices are equal (checked in the generator). -/
def pairLattice389 : Fin 22 → Fin 22 → EvenQuatGram 389 :=
{table('L')}

/-- Their gluings into `(S_i, S_j)`; for `s > t` the swap (`TernaryGlue.swap`) of the gluing of
`I_j⁻¹ I_i`, which is the gluing in the conjugate basis. -/
def pairGlue389 : Fin 22 → Fin 22 → TernaryGlue 389 :=
{table('G')}

theorem pairGlue389_spec (s t : Fin 22) :
    (pairGlue389 s t).q = 389 ∧ (pairGlue389 s t).S₁ = S389 (supp389 s) ∧
      (pairGlue389 s t).S₂ = S389 (supp389 t) ∧ (pairGlue389 s t).L = pairLattice389 s t := by
  fin_cases s <;> fin_cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Vanishing -/

/-- **Every row vanishes**: for every class `i` with `φ_i ≠ 0` and every `D < 0`,
`Σ_j (φ_j/w_j)·S_{{I_i⁻¹ I_j}}(D) = 0`. -/
theorem bocherer389_row (s : Fin 22) {{D : ℤ}} (hD : D < 0) :
    ∑ t, a389 t * orbitalSum (pairLattice389 s t).G D = 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) := ⟨D.natAbs, by omega, by omega⟩
  have h := TernaryGlue.sum_orbitalSum_eq_zero (pairGlue389 s) a389 (q := 389)
    (fun t ↦ (pairGlue389_spec s t).1) (R (S389 (supp389 s)))
    (fun t n ↦ by rw [(pairGlue389_spec s t).2.1])
    (fun n ↦ by simp_rw [fun t ↦ (pairGlue389_spec s t).2.2.1]; exact grossRelation389_supp n) hm
  simpa only [fun t ↦ (pairGlue389_spec s t).2.2.2] using h

/-- **The bilinear sums vanish**: `Σ_{{s,t}} x_s·a_t·S_{{I_i⁻¹ I_j}}(D) = 0` for every `x` and
every `D < 0`. -/
theorem bocherer389_bilinear (x : Fin 22 → ℚ) {{D : ℤ}} (hD : D < 0) :
    ∑ s, ∑ t, x s * a389 t * orbitalSum (pairLattice389 s t).G D = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, bocherer389_row s hD, mul_zero]

/-- **The Böcherer sums of the genus-2 theta lift of 389a1 vanish**: for every `D < 0`,
`Σ_{{i,j}} (φ_i/w_i)(φ_j/w_j)·S_{{I_i⁻¹ I_j}}(D) = 0`, the sum over the classes with `φ ≠ 0` (the
others contribute nothing). -/
theorem bocherer389 {{D : ℤ}} (hD : D < 0) :
    ∑ s, ∑ t, a389 s * a389 t * orbitalSum (pairLattice389 s t).G D = 0 :=
  bocherer389_bilinear a389 hD

end TauTrack.TernarySplit.Level389""")

open(OUT + '/Level389Bilinear.lean', 'w').write("\n".join(_out) + "\n")
