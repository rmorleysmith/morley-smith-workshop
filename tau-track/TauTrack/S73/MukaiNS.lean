import TauTrack.S73.HermitianNS
import TauTrack.S73.MukaiPairing

/-!
# The algebraic Mukai lattice of `E_i × E_i`

S73 (`docs/S73-PLAN.md` §8.18). `MukaiPairing.lean` gave `Λ^{even}ℤ⁴ = H⁰ ⊕ H² ⊕ H⁴` its Mukai
pairing, `U⁴`; `HermitianNS.lean` cut `H²` of `A = E_i × E_i` into `NS(A) ≅ Herm₂(ℤ[i])` and
`T(A) ≅ (ℤ[i], 2N)`. Here is the part of the Mukai lattice that the algebraic classes see, and
the symmetries that preserve it.

**The lattice.**
* `IsAlgMukai x`: the middle component is a Néron–Severi class. `isAlgMukai_iff`: **the algebraic
  Mukai lattice `Ñ(A) = H⁰ ⊕ NS ⊕ H⁴` is the orthogonal of `T(A)`** (embedded as `(0, t, 0)`,
  `transVec`).
* `mukaiVec r s α β φ = (r, [[α, φ̄], [φ, β]], s)`; `eq_mukaiVec_of_isAlgMukai`: every algebraic
  vector is one. `mukai_mukaiVec`: **`⟨v, v′⟩ = αβ′ + βα′ − 2 Re(φφ̄′) − rs′ − sr′`**, so
  `Ñ(A) ≅ U ⊕ U ⊕ ⟨−2⟩²`: the hyperbolic planes `(H⁰, H⁴)` and `(E × 0, 0 × E)`, and `φ ∈ ℤ[i]`
  with `−2N` (`algBasis_gram`). Rank `6`, discriminant `4` (`det_algBasis_gram`), signature
  `(2, 4)` (`[hand]`, from the Gram matrix). With `T ≅ ⟨2⟩²` (`mukai_transVec_transVec`) this
  fills `U⁴`, of signature `(4, 4)`.

**Line bundles on the curves.**
* `mukai_expB_expB`: for all `B, C ∈ Λ²`, **`⟨e^B, e^C⟩ = −Pf(B − C) = −(B − C)²/2`**.
* `expB_curveClass`: an elliptic curve has `C² = 0`, so `e^C = (1, C, 0)`; it is null, and
  `mukai_expB_curveClass`: **`⟨e^C, e^{C′}⟩ = C · C′ = N(pq′ − qp′)`**. For the four curves
  (`fourCurves_expB_gram`): `⟨e^{C_i}, e^{C_j}⟩` is S51's Gram matrix.

**Symmetries that fix the transcendental lattice.**
* `isAlgMukai_bField`, `bField_transVec`: a B-field `B ∈ NS(A)` preserves `Ñ(A)` and **fixes
  `T(A)` pointwise**; the same for the β-transform (`isAlgMukai_betaField`, `betaField_transVec`).
* `isAlgMukai_actEven_realify`, `actEven_realify_transVec`: `g ∈ M₂(ℤ[i])` preserves `Ñ(A)` and
  acts on `T(A)` by `det g`; `mukai_actEven_realify`: it scales the pairing by `N(det g)`, so
  **`GL₂(ℤ[i])` acts by isometries** (`mukai_actEven_realify_of_isUnit`).
* `twist (r, a, s) = (s, −a, r)` (PaperLib's `mukaiDiagonalTwist`): an involutive isometry that
  preserves `Ñ(A)` and acts on `T(A)` by `−1` (`mukai_twist`, `isAlgMukai_twist`,
  `twist_transVec`).

Reading. On an abelian surface the Mukai vector of a sheaf is `v(F) = ch(F)` (`td(A) = 1`), and
`χ(F, G) = −⟨v(F), v(G)⟩` (Mukai `[memory]`). A line bundle `L` has `v(L) = e^{c₁(L)}`, so
`mukai_expB_expB` is Riemann–Roch `χ(L^∨ ⊗ L′) = (c₁L′ − c₁L)²/2`, and `χ(O(C)^∨ ⊗ O(C′)) = −C · C′`
for two elliptic curves. A symmetry of `H^{even}` that fixes the period `Ω ∈ T ⊗ ℂ` up to a scalar
is a Hodge isometry. Tensoring by a line bundle (the B-field), automorphisms (`GL₂(ℤ[i])`) and
`twist` are of this kind. By Mukai and Orlov, derived equivalences of abelian surfaces act on
`H^{even}` by Hodge isometries `[memory]`; that these maps come from equivalences is not
formalised here. In string language `(r, c₁, ch₂)` are the D4–D2–D0 charges on `T⁴`, the B-field
shift is the action of `NS` on them, and the isometries are T-dualities in `Spin(4, 4; ℤ)` that
keep the complex structure `[memory]` (PHYSICS-LINKS).
-/

open TauTrack.S41.Wedge TauTrack.S73.HermitianNS TauTrack.S73.MukaiPairing

namespace TauTrack.S73.MukaiNS

/-! ## The algebraic Mukai lattice -/

/-- **Algebraic Mukai vectors**: the `H²` part is a Néron–Severi class. -/
def IsAlgMukai (x : EvenForms ℤ) : Prop := IsNS x.2.1

/-- The transcendental lattice inside `H^{even}`: `(0, t, 0)`. -/
def transVec (z : GaussianInt) : EvenForms ℤ := (0, transOf z, 0)

theorem mukai_transVec (x : EvenForms ℤ) (z : GaussianInt) :
    mukai x (transVec z) = pfPair x.2.1 (transOf z) := by
  simp [mukai, transVec]

/-- **`Ñ(A) = T(A)^⊥`** inside the Mukai lattice. -/
theorem isAlgMukai_iff (x : EvenForms ℤ) : IsAlgMukai x ↔ ∀ z, mukai x (transVec z) = 0 := by
  simp only [IsAlgMukai, mukai_transVec]
  exact isNS_iff_orth _

/-- `T(A) ≅ ⟨2⟩²` in the Mukai pairing. -/
theorem mukai_transVec_transVec (z w : GaussianInt) :
    mukai (transVec z) (transVec w) = 2 * (z * star w).re := by
  rw [mukai_transVec, transVec, pfPair_transOf]

/-- `(r, [[α, φ̄], [φ, β]], s)`. -/
def mukaiVec (r s α β : ℤ) (φ : GaussianInt) : EvenForms ℤ := (r, nsClass α β φ, s)

theorem isAlgMukai_mukaiVec (r s α β : ℤ) (φ : GaussianInt) :
    IsAlgMukai (mukaiVec r s α β φ) :=
  isNS_nsClass α β φ

theorem eq_mukaiVec_of_isAlgMukai {x : EvenForms ℤ} (h : IsAlgMukai x) :
    x = mukaiVec x.1 x.2.2 (x.2.1 0) (x.2.1 5) ⟨x.2.1 2, -x.2.1 1⟩ := by
  obtain ⟨r, a, s⟩ := x
  simp only [mukaiVec]
  rw [← eq_nsClass_of_isNS h]

/-- **`Ñ(A) ≅ U ⊕ U ⊕ ⟨−2⟩²`**: `⟨v, v′⟩ = αβ′ + βα′ − 2 Re(φφ̄′) − rs′ − sr′`. -/
theorem mukai_mukaiVec (r s α β r' s' α' β' : ℤ) (φ φ' : GaussianInt) :
    mukai (mukaiVec r s α β φ) (mukaiVec r' s' α' β' φ') =
      α * β' + β * α' - 2 * (φ * star φ').re - r * s' - s * r' := by
  simp only [mukai, mukaiVec, pfPair_nsClass]

/-- A basis of `Ñ(A)`: `H⁰`, `−H⁴`, `E × 0`, `0 × E`, `D₁ = Δ − E × 0 − 0 × E`, `D_i`. -/
def algBasis : Fin 6 → EvenForms ℤ :=
  ![mukaiVec 1 0 0 0 0, mukaiVec 0 (-1) 0 0 0, mukaiVec 0 0 1 0 0, mukaiVec 0 0 0 1 0,
    mukaiVec 0 0 0 0 1, mukaiVec 0 0 0 0 ⟨0, 1⟩]

/-- **The Gram matrix `U ⊕ U ⊕ ⟨−2⟩²`.** -/
theorem algBasis_gram :
    Matrix.of (fun i j => mukai (algBasis i) (algBasis j)) =
      !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0;
        0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algBasis, mukai_mukaiVec]

/-- **Discriminant `4`**, that of `T(A) ≅ ⟨2⟩²` (the two are orthogonal complements in `U⁴`). -/
theorem det_algBasis_gram : (Matrix.of (fun i j => mukai (algBasis i) (algBasis j))).det = 4 := by
  rw [algBasis_gram]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

/-- `⟨v, v⟩ = 2(det H − rs)`. -/
theorem mukai_mukaiVec_self (r s α β : ℤ) (φ : GaussianInt) :
    mukai (mukaiVec r s α β φ) (mukaiVec r s α β φ) = 2 * (α * β - φ.norm - r * s) := by
  rw [mukai_self]
  simp only [mukaiVec, pf_nsClass]

/-! ## Line bundles on the curves -/

/-- **`⟨e^B, e^C⟩ = −Pf(B − C)`**: Riemann–Roch on an abelian surface. -/
theorem mukai_expB_expB {R : Type*} [CommRing R] (B C : Fin 6 → R) :
    mukai (expB B) (expB C) = -pf (B - C) := by
  simp only [mukai, expB, pfPair, pf, Pi.sub_apply]
  ring

/-- An elliptic curve has `e^C = (1, C, 0)`. -/
theorem expB_curveClass (p q : GaussianInt) : expB (curveClass p q) = (1, curveClass p q, 0) := by
  rw [expB, pf_curveClass]

/-- **`⟨e^C, e^{C′}⟩ = C · C′ = N(pq′ − qp′)`.** -/
theorem mukai_expB_curveClass (p q p' q' : GaussianInt) :
    mukai (expB (curveClass p q)) (expB (curveClass p' q')) = (p * q' - q * p').norm := by
  rw [expB_curveClass, expB_curveClass, ← pfPair_curveClass]
  simp [mukai]

/-- For `B, C` with `B² = C² = 0`, `⟨e^B, e^C⟩ = B · C`. -/
theorem mukai_expB_of_pf_eq_zero {B C : Fin 6 → ℤ} (hB : pf B = 0) (hC : pf C = 0) :
    mukai (expB B) (expB C) = pfPair B C := by
  rw [mukai_expB_expB, sub_eq_add_neg, pf_add]
  have h : pf (-C) = pf C := by simp [pf]
  have h' : pfPair B (-C) = -pfPair B C := by simp [pfPair]; ring
  rw [h, hB, hC, h']
  ring

/-- The four curves `(1, 0), (0, 1), (1, 1), (1, i)`. -/
def fourCurves : Fin 4 → Fin 6 → ℤ :=
  ![curveClass 1 0, curveClass 0 1, curveClass 1 1, curveClass 1 ⟨0, 1⟩]

/-- **The line bundles of the four curves have S51's Gram matrix.** -/
theorem fourCurves_expB_gram :
    Matrix.of (fun i j => mukai (expB (fourCurves i)) (expB (fourCurves j))) =
      !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourCurves, mukai_expB_curveClass, Zsqrtd.norm_def]

/-! ## Symmetries that fix the transcendental lattice -/

theorem isNS_add_smul {a B : Fin 6 → ℤ} (ha : IsNS a) (hB : IsNS B) (c : ℤ) :
    IsNS (a + c • B) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨k1, k2⟩ := hB
  simp only [IsNS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rw [h1, k1]
  · linear_combination h2 + c * k2

/-- **A B-field from `NS` preserves `Ñ(A)`.** -/
theorem isAlgMukai_bField {B : Fin 6 → ℤ} (hB : IsNS B) {x : EvenForms ℤ} (hx : IsAlgMukai x) :
    IsAlgMukai (bField B x) :=
  isNS_add_smul hx hB x.1

/-- **A B-field from `NS` fixes `T(A)` pointwise.** -/
theorem bField_transVec {B : Fin 6 → ℤ} (hB : IsNS B) (z : GaussianInt) :
    bField B (transVec z) = transVec z := by
  have h := (isNS_iff_orth B).1 hB z
  simp [bField, transVec, h]

theorem isAlgMukai_betaField {β : Fin 6 → ℤ} (hβ : IsNS β) {x : EvenForms ℤ}
    (hx : IsAlgMukai x) : IsAlgMukai (betaField β x) :=
  isNS_add_smul hx hβ x.2.2

theorem betaField_transVec {β : Fin 6 → ℤ} (hβ : IsNS β) (z : GaussianInt) :
    betaField β (transVec z) = transVec z := by
  have h := (isNS_iff_orth β).1 hβ z
  simp [betaField, transVec, h]

/-- **`End(A)` preserves `Ñ(A)`.** -/
theorem isAlgMukai_actEven_realify (g : Matrix (Fin 2) (Fin 2) GaussianInt) {x : EvenForms ℤ}
    (hx : IsAlgMukai x) : IsAlgMukai (actEven (realify g) x) :=
  isNS_act_realify g hx

/-- **`End(A)` acts on `T(A)` by `det g`.** -/
theorem actEven_realify_transVec (g : Matrix (Fin 2) (Fin 2) GaussianInt) (z : GaussianInt) :
    actEven (realify g) (transVec z) = transVec (g.det * z) := by
  simp [actEven, transVec, act_realify_transOf]

theorem mukai_actEven_realify (g : Matrix (Fin 2) (Fin 2) GaussianInt) (x y : EvenForms ℤ) :
    mukai (actEven (realify g) x) (actEven (realify g) y) = g.det.norm * mukai x y := by
  rw [mukai_actEven, det_realify]

/-- **`GL₂(ℤ[i])` acts by isometries.** -/
theorem mukai_actEven_realify_of_isUnit {g : Matrix (Fin 2) (Fin 2) GaussianInt}
    (hg : IsUnit g.det) (x y : EvenForms ℤ) :
    mukai (actEven (realify g) x) (actEven (realify g) y) = mukai x y :=
  mukai_actEven_of_det_eq_one (det_realify_of_isUnit hg) x y

/-- The diagonal twist `(r, a, s) ↦ (s, −a, r)`. -/
def twist (x : EvenForms ℤ) : EvenForms ℤ := (x.2.2, -x.2.1, x.1)

theorem twist_twist (x : EvenForms ℤ) : twist (twist x) = x := by
  simp [twist]

theorem mukai_twist (x y : EvenForms ℤ) : mukai (twist x) (twist y) = mukai x y := by
  simp only [mukai, twist, pfPair, Pi.neg_apply]
  ring

theorem isAlgMukai_twist {x : EvenForms ℤ} (hx : IsAlgMukai x) : IsAlgMukai (twist x) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨by simp [twist, h1], ?_⟩
  simp only [twist, Pi.neg_apply]
  linear_combination -h2

/-- `twist` is `−1` on `T(A)`. -/
theorem twist_transVec (z : GaussianInt) : twist (transVec z) = transVec (-z) := by
  simp only [twist, transVec, Prod.mk.injEq, true_and, and_true]
  funext k
  fin_cases k <;> simp [transOf]

end TauTrack.S73.MukaiNS
