module

public import TauTrack.MassFormula.LocalCountWit
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.FieldTheory.ChevalleyWarning

/-!
# The residue algebra `O/ℓO` and its matrix units

Let `O` be an order of `B = ℍ[ℚ, c₁, 0, c₃]`, closed under conjugation, with integral reduced
norms (`IntOrder`). `Res O ℓ = O/ℓO` is its reduction modulo `ℓ` (a quotient ring by the
congruence `lCon`). On `O`, the reduced trace and norm are integers (`trdZ`, `nrdZ`), and every
`x` satisfies `x + x̄ = trd x`, `x x̄ = nrd x`.

The main result, `exists_matrixUnits`, constructs **matrix units of `O/ℓO`**: elements `e, u, v`
of `O` whose residues satisfy

  `e² = e,  eu = u,  ue = 0,  ev = 0,  ve = v,  uv = e,  vu = 1 − e`,

that is, the residues of `e, u, v, 1 − e` are `E₁₁, E₁₂, E₂₁, E₂₂`. Its hypotheses are

* `NondegMod`: the reduced trace pairing `(x, y) ↦ trd(x ȳ)` is perfect modulo `ℓ`;
* an element `x ∉ ℓO` with `ℓ ∣ nrd x` (an isotropic vector of the norm form modulo `ℓ`);
* `O/ℓO` is not spanned over `ℤ` by two elements.

The argument is Peirce's decomposition for the idempotent `e` built from the isotropic vector:
for `g = e` or `g = 1 − e`, the corner `g(O/ℓO)g` is the line through `g`, since
`g y g = g (trd y − ȳ) g` and `g ȳ g = 0` for `y ∈ gOg` (`peirce`); the off-diagonal corners are
paired perfectly by the trace form, which gives `u` and `v`.

For a maximal order of `B_{q,∞}` given by a gluing (`QuatGlue`, with `Q.n = 1`) the three
hypotheses hold at every prime `ℓ ≠ q` (`exists_matrixUnits_of_glue`): the Gram matrix `G` of the
trace form satisfies `G A = q I` (`nondegMod_of_glue`); the norm form is a quadratic form in four
variables over `𝔽_ℓ`, so it has a non-trivial zero by the Chevalley–Warning theorem
(`exists_isotropic`, Mathlib's `char_dvd_card_solutions`); and `O/ℓO` has `ℓ⁴ > ℓ²` elements
(`notTwoSpanned_of_glue`).

This is the elementary form of `O/ℓO ≅ M₂(𝔽_ℓ)` for `ℓ` prime to the discriminant (Wedderburn's
theorem for the split quaternion algebra over `𝔽_ℓ`). Classical (recalled): M. Eichler (1938,
1955); M. Deuring (1950); J. H. M. Wedderburn (1905, 1908); C. Chevalley and E. Warning (1935);
J. Voight, *Quaternion Algebras*, ch. 10 (Wedderburn's structure theorem for quaternion algebras),
§15.5 and ch. 42. No novelty is claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ}

namespace Residue

/-! ## The congruence modulo `ℓO` -/

/-- **Congruence modulo `ℓO`** on the ring `O`. -/
def lCon (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : RingCon O where
  r a b := ∃ y : O, a - b = (ℓ : O) * y
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := fun ⟨y, h⟩ ↦ ⟨-y, by rw [mul_neg, ← h, neg_sub]⟩
      trans := fun ⟨y, h⟩ ⟨z, h'⟩ ↦ ⟨y + z, by rw [mul_add, ← h, ← h']; abel⟩ }
  add' := fun ⟨y, h⟩ ⟨z, h'⟩ ↦ ⟨y + z, by rw [mul_add, ← h, ← h']; abel⟩
  mul' := by
    rintro a b c d ⟨y, h⟩ ⟨z, h'⟩
    refine ⟨y * c + b * z, ?_⟩
    have hc : (ℓ : O) * (b * z) = b * ((ℓ : O) * z) := by
      rw [← mul_assoc, ← mul_assoc, Nat.cast_comm]
    rw [mul_add, ← mul_assoc, ← h, hc, ← h']
    noncomm_ring

/-- **The residue ring `O/ℓO`.** -/
abbrev Res (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : Type := (lCon O ℓ).Quotient

/-- The reduction map `O → O/ℓO`. -/
def toRes (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : O →+* Res O ℓ := (lCon O ℓ).mk'

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]} {ℓ : ℕ}

theorem toRes_eq_iff {a b : O} : toRes O ℓ a = toRes O ℓ b ↔ ∃ y : O, a - b = (ℓ : O) * y :=
  RingCon.eq _

theorem toRes_surjective : Function.Surjective (toRes O ℓ) := RingCon.mk'_surjective _

theorem toRes_eq_zero_iff {a : O} : toRes O ℓ a = 0 ↔ ∃ y : O, a = (ℓ : O) * y := by
  rw [← map_zero (toRes O ℓ), toRes_eq_iff, sub_zero]

/-- **`ℓ = 0` in `O/ℓO`.** -/
theorem natCast_self : (ℓ : Res O ℓ) = 0 := by
  rw [← map_natCast (toRes O ℓ), toRes_eq_zero_iff]
  exact ⟨1, (mul_one _).symm⟩

theorem intCast_eq_zero {k : ℤ} (h : (ℓ : ℤ) ∣ k) : (k : Res O ℓ) = 0 := by
  obtain ⟨m, rfl⟩ := h
  push_cast
  rw [natCast_self, zero_mul]

theorem intCast_eq_intCast {a b : ℤ} (h : (ℓ : ℤ) ∣ a - b) : (a : Res O ℓ) = b := by
  have := intCast_eq_zero (O := O) h
  push_cast at this
  exact sub_eq_zero.mp this

theorem intCast_eq_of_zmod {a b : ℤ} (h : (a : ZMod ℓ) = b) : (a : Res O ℓ) = b :=
  intCast_eq_intCast ((ZMod.intCast_eq_intCast_iff_dvd_sub b a ℓ).mp h.symm)

theorem intCast_comm (k : ℤ) (x : Res O ℓ) : (k : Res O ℓ) * x = x * k :=
  (Int.cast_commute k x)

/-- An integer prime to `ℓ` is invertible modulo `ℓ`. -/
theorem exists_inv_mod (hℓ : ℓ.Prime) {t : ℤ} (ht : ¬ (ℓ : ℤ) ∣ t) :
    ∃ s : ℤ, ((s * t : ℤ) : Res O ℓ) = 1 := by
  have := Fact.mk hℓ
  have h0 : (t : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨((t : ZMod ℓ)⁻¹).val, ?_⟩
  have h1 : ((((t : ZMod ℓ)⁻¹).val * t : ℤ) : ZMod ℓ) = ((1 : ℤ) : ZMod ℓ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ h0]
  rw [intCast_eq_of_zmod h1, Int.cast_one]

/-! ## Orders with integral norms -/

/-- **An order with integral norms**: closed under conjugation, with `nrd(O) ⊆ ℤ`. -/
structure IntOrder (O : Subring ℍ[ℚ, c₁, 0, c₃]) : Prop where
  star_mem : ∀ x ∈ O, star x ∈ O
  nrd_int : ∀ x ∈ O, ∃ k : ℤ, qnrd x = k

/-- The reduced norm on `O`, as an integer. -/
noncomputable def nrdZ (x : O) : ℤ := ⌊qnrd (x : ℍ[ℚ, c₁, 0, c₃])⌋

/-- The reduced trace `2 re x` on `O`, as an integer. -/
noncomputable def trdZ (x : O) : ℤ := ⌊2 * (x : ℍ[ℚ, c₁, 0, c₃]).re⌋

theorem coe_intCast (k : ℤ) : ((k : O) : ℍ[ℚ, c₁, 0, c₃]) = (((k : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  rw [QuaternionAlgebra.coe_intCast]
  simp

namespace IntOrder

variable (hO : IntOrder O)
include hO

theorem nrdZ_cast (x : O) : (nrdZ x : ℚ) = qnrd (x : ℍ[ℚ, c₁, 0, c₃]) := by
  obtain ⟨k, hk⟩ := hO.nrd_int x x.2
  rw [nrdZ, hk, Int.floor_intCast]

theorem trdZ_cast (x : O) : (trdZ x : ℚ) = 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re := by
  obtain ⟨k, hk⟩ := hO.nrd_int x x.2
  obtain ⟨k', hk'⟩ := hO.nrd_int _ (O.add_mem x.2 O.one_mem)
  have e : 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re = ((k' - k - 1 : ℤ) : ℚ) := by
    push_cast
    rw [← hk, ← hk']
    simp [qnrd]
    ring
  rw [trdZ, e, Int.floor_intCast]

/-- Conjugation on `O`. -/
def sr (x : O) : O := ⟨star (x : ℍ[ℚ, c₁, 0, c₃]), hO.star_mem x x.2⟩

theorem coe_sr (x : O) : (hO.sr x : ℍ[ℚ, c₁, 0, c₃]) = star (x : ℍ[ℚ, c₁, 0, c₃]) := rfl

theorem sr_mul (x y : O) : hO.sr (x * y) = hO.sr y * hO.sr x :=
  Subtype.ext (by simp [coe_sr])

/-- `x + x̄ = trd x` in `O`. -/
theorem add_sr (x : O) : x + hO.sr x = (trdZ x : O) := by
  apply Subtype.ext
  rw [Subring.coe_add, coe_sr, coe_intCast, hO.trdZ_cast, QuaternionAlgebra.self_add_star']
  simp

/-- `x x̄ = nrd x` in `O`. -/
theorem mul_sr (x : O) : x * hO.sr x = (nrdZ x : O) := by
  apply Subtype.ext
  rw [Subring.coe_mul, coe_sr, coe_intCast, hO.nrdZ_cast, mul_star_eq_qnrd]

theorem nrdZ_mul (x y : O) : nrdZ (x * y) = nrdZ x * nrdZ y := by
  have : ((nrdZ (x * y) : ℤ) : ℚ) = ((nrdZ x * nrdZ y : ℤ) : ℚ) := by
    push_cast
    rw [hO.nrdZ_cast, hO.nrdZ_cast, hO.nrdZ_cast, Subring.coe_mul, qnrd_mul]
  exact_mod_cast this

theorem trdZ_mul_comm (x y : O) : trdZ (x * y) = trdZ (y * x) := by
  have : ((trdZ (x * y) : ℤ) : ℚ) = ((trdZ (y * x) : ℤ) : ℚ) := by
    rw [hO.trdZ_cast, hO.trdZ_cast, Subring.coe_mul, Subring.coe_mul,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.re_mul]
    ring
  exact_mod_cast this

theorem trdZ_sub (x y : O) : trdZ (x - y) = trdZ x - trdZ y := by
  have : ((trdZ (x - y) : ℤ) : ℚ) = ((trdZ x - trdZ y : ℤ) : ℚ) := by
    push_cast
    rw [hO.trdZ_cast, hO.trdZ_cast, hO.trdZ_cast, AddSubgroupClass.coe_sub,
      QuaternionAlgebra.re_sub]
    ring
  exact_mod_cast this

theorem trdZ_intCast_mul (k : ℤ) (x : O) : trdZ ((k : O) * x) = k * trdZ x := by
  have : ((trdZ ((k : O) * x) : ℤ) : ℚ) = ((k * trdZ x : ℤ) : ℚ) := by
    push_cast
    rw [hO.trdZ_cast, hO.trdZ_cast, Subring.coe_mul, coe_intCast, QuaternionAlgebra.coe_mul_eq_smul,
      QuaternionAlgebra.re_smul, smul_eq_mul]
    ring
  exact_mod_cast this

theorem trdZ_one : trdZ (1 : O) = 2 := by
  have : ((trdZ (1 : O) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
    rw [hO.trdZ_cast]
    simp
  exact_mod_cast this

/-- A multiple of `ℓ` has trace divisible by `ℓ`. -/
theorem dvd_trdZ_of_toRes_eq_zero {x : O} (hx : toRes O ℓ x = 0) : (ℓ : ℤ) ∣ trdZ x := by
  obtain ⟨y, rfl⟩ := toRes_eq_zero_iff.mp hx
  have := hO.trdZ_intCast_mul (ℓ : ℤ) y
  rw [Int.cast_natCast] at this
  rw [this]
  exact dvd_mul_right _ _

theorem dvd_trdZ_sub {x y : O} (h : toRes O ℓ x = toRes O ℓ y) :
    (ℓ : ℤ) ∣ trdZ x - trdZ y := by
  rw [← hO.trdZ_sub]
  exact hO.dvd_trdZ_of_toRes_eq_zero (by rw [map_sub, h, sub_self])

/-- The trace modulo `ℓ` depends only on the residue. -/
theorem trdZ_congr {x y : O} (h : toRes O ℓ x = toRes O ℓ y) :
    (trdZ x : Res O ℓ) = trdZ y := by
  refine intCast_eq_intCast ?_
  rw [← hO.trdZ_sub]
  exact hO.dvd_trdZ_of_toRes_eq_zero (by rw [map_sub, h, sub_self])

/-- `x + x̄ = trd x` modulo `ℓ`. -/
theorem toRes_add_sr (x : O) : toRes O ℓ x + toRes O ℓ (hO.sr x) = (trdZ x : Res O ℓ) := by
  rw [← map_add, hO.add_sr, map_intCast]

/-- `x x̄ = nrd x` modulo `ℓ`. -/
theorem toRes_mul_sr (x : O) : toRes O ℓ x * toRes O ℓ (hO.sr x) = (nrdZ x : Res O ℓ) := by
  rw [← map_mul, hO.mul_sr, map_intCast]

/-- `x² = trd(x) x − nrd(x)` modulo `ℓ`. -/
theorem toRes_sq (x : O) : toRes O ℓ x * toRes O ℓ x =
    (trdZ x : Res O ℓ) * toRes O ℓ x - (nrdZ x : Res O ℓ) := by
  have h1 : toRes O ℓ (hO.sr x) = (trdZ x : Res O ℓ) - toRes O ℓ x := by
    rw [← hO.toRes_add_sr x]; abel
  have h2 := hO.toRes_mul_sr (ℓ := ℓ) x
  rw [h1, mul_sub, ← intCast_comm] at h2
  rw [← h2]
  abel

/-! ## Peirce's decomposition -/

/-- **The corner `g(O/ℓO)g` is the line through `g`**, for an idempotent `g` of trace `1`: the
residue of `g z g` is `trd(g z g) · g`. -/
theorem peirce {g : O} (hg : toRes O ℓ g * toRes O ℓ g = toRes O ℓ g)
    (ht : (trdZ g : Res O ℓ) = 1) (z : O) :
    toRes O ℓ (g * z * g) = (trdZ (g * z * g) : Res O ℓ) * toRes O ℓ g := by
  set G := toRes O ℓ g
  set y := g * z * g
  have hsg : toRes O ℓ (hO.sr g) = 1 - G := by
    rw [← ht, ← hO.toRes_add_sr g]
    abel
  have hsy : toRes O ℓ (hO.sr y) = (1 - G) * toRes O ℓ (hO.sr z) * (1 - G) := by
    rw [show hO.sr y = hO.sr g * hO.sr z * hO.sr g by simp only [y, hO.sr_mul, mul_assoc],
      map_mul, map_mul, hsg]
  have h3 : G * toRes O ℓ (hO.sr y) * G = 0 := by
    rw [hsy]
    have hG : G * (1 - G) = 0 := by rw [mul_sub, mul_one, hg, sub_self]
    calc G * ((1 - G) * toRes O ℓ (hO.sr z) * (1 - G)) * G
        = (G * (1 - G)) * toRes O ℓ (hO.sr z) * (1 - G) * G := by noncomm_ring
      _ = 0 := by rw [hG]; noncomm_ring
  have h4 : toRes O ℓ y = G * toRes O ℓ y * G := by
    simp only [y, map_mul]
    calc G * toRes O ℓ z * G = (G * G) * toRes O ℓ z * (G * G) := by rw [hg]
      _ = G * (G * toRes O ℓ z * G) * G := by noncomm_ring
  have h5 := hO.toRes_add_sr (ℓ := ℓ) y
  have h6 : toRes O ℓ y = (trdZ y : Res O ℓ) - toRes O ℓ (hO.sr y) := by
    rw [← h5]; abel
  calc toRes O ℓ y = G * toRes O ℓ y * G := h4
    _ = G * ((trdZ y : Res O ℓ) - toRes O ℓ (hO.sr y)) * G := by rw [← h6]
    _ = (G * (trdZ y : Res O ℓ)) * G - G * toRes O ℓ (hO.sr y) * G := by
        rw [mul_sub, sub_mul]
    _ = (trdZ y : Res O ℓ) * (G * G) - G * toRes O ℓ (hO.sr y) * G := by
        rw [← intCast_comm, mul_assoc]
    _ = (trdZ y : Res O ℓ) * G := by rw [hg, h3, sub_zero]

/-! ## Matrix units -/

/-- **The trace pairing `(x, y) ↦ trd(x ȳ)` is perfect modulo `ℓ`.** -/
def NondegMod (ℓ : ℕ) : Prop :=
  ∀ x : O, (∀ y : O, (ℓ : ℤ) ∣ trdZ (x * hO.sr y)) → toRes O ℓ x = 0

end IntOrder

/-- `O/ℓO` is not spanned over `ℤ` by two residues. -/
def NotTwoSpanned (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : Prop :=
  ∀ a b : Res O ℓ, ∃ z : O, ∀ m n : ℤ, toRes O ℓ z ≠ (m : Res O ℓ) * a + (n : Res O ℓ) * b

/-- **Matrix units of `O/ℓO`**: the residues of `e, u, v, 1 − e` are `E₁₁, E₁₂, E₂₁, E₂₂`. -/
structure MatrixUnits (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) where
  e : O
  u : O
  v : O
  ee : toRes O ℓ (e * e) = toRes O ℓ e
  eu : toRes O ℓ (e * u) = toRes O ℓ u
  ue : toRes O ℓ (u * e) = 0
  ev : toRes O ℓ (e * v) = 0
  ve : toRes O ℓ (v * e) = toRes O ℓ v
  uv : toRes O ℓ (u * v) = toRes O ℓ e
  vu : toRes O ℓ (v * u) = 1 - toRes O ℓ e

theorem zsmul_eq_self {k : ℤ} (h : (k : Res O ℓ) = 1) (a : Res O ℓ) : k • a = a := by
  rw [zsmul_eq_mul, h, one_mul]

/-- **Matrix units exist** when the trace pairing is perfect modulo `ℓ`, the norm form has an
isotropic vector modulo `ℓ`, and `O/ℓO` is not spanned by two elements. -/
theorem exists_matrixUnits (hO : IntOrder O) (hℓ : ℓ.Prime) (hnd : hO.NondegMod ℓ)
    (hiso : ∃ x : O, toRes O ℓ x ≠ 0 ∧ (ℓ : ℤ) ∣ nrdZ x) (hbig : NotTwoSpanned O ℓ) :
    Nonempty (MatrixUnits O ℓ) := by
  set π := toRes O ℓ with hπ
  -- an idempotent `e` of trace `1`
  obtain ⟨x, hx0, hxn⟩ := hiso
  obtain ⟨y, hy⟩ : ∃ y : O, ¬ (ℓ : ℤ) ∣ trdZ (x * hO.sr y) := by
    by_contra h
    push Not at h
    exact hx0 (hnd x h)
  set x' := x * hO.sr y
  have hn' : (ℓ : ℤ) ∣ nrdZ x' := by
    rw [hO.nrdZ_mul]; exact hxn.mul_right _
  obtain ⟨s, hs⟩ := exists_inv_mod (O := O) hℓ hy
  set e : O := s • x'
  have hE : π e = s • π x' := map_zsmul _ _ _
  have hee : π e * π e = π e := by
    have hsq := hO.toRes_sq (ℓ := ℓ) x'
    rw [intCast_eq_zero hn', sub_zero, ← zsmul_eq_mul] at hsq
    rw [hE, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, mul_smul, zsmul_eq_self hs]
  have hte : (trdZ e : Res O ℓ) = 1 := by
    rw [show e = (s : O) * x' from zsmul_eq_mul _ _, hO.trdZ_intCast_mul, hs]
  set f : O := 1 - e
  have hF : π f = 1 - π e := by rw [map_sub, map_one]
  have hff : π f * π f = π f := by
    rw [hF]
    calc (1 - π e) * (1 - π e) = 1 - π e - π e + π e * π e := by noncomm_ring
      _ = 1 - π e := by rw [hee]; abel
  have htf : (trdZ f : Res O ℓ) = 1 := by
    rw [hO.trdZ_sub, hO.trdZ_one]
    push_cast
    rw [hte]
    norm_num
  have hef : π e * π f = 0 := by rw [hF, mul_sub, mul_one, hee, sub_self]
  have hfe : π f * π e = 0 := by rw [hF, sub_mul, one_mul, hee, sub_self]
  -- the corner `e O f` is not `0` modulo `ℓ`
  obtain ⟨w, hw⟩ : ∃ w : O, π (e * w * f) ≠ 0 := by
    by_contra h
    push Not at h
    have hfz : ∀ z : O, π (f * z * e) = 0 := fun z ↦ hnd _ fun y ↦ by
      rw [show f * z * e * hO.sr y = f * (z * e * hO.sr y) by noncomm_ring, hO.trdZ_mul_comm]
      apply hO.dvd_trdZ_of_toRes_eq_zero
      rw [show z * e * hO.sr y * f = z * (e * hO.sr y * f) by noncomm_ring, map_mul, h, mul_zero]
    obtain ⟨z, hz⟩ := hbig (π e) (π f)
    apply hz (trdZ (e * z * e)) (trdZ (f * z * f))
    have h1 : z = e * z * e + e * z * f + f * z * e + f * z * f := by
      simp only [f]; noncomm_ring
    have h2 : π z = π (e * z * e) + π (e * z * f) + π (f * z * e) + π (f * z * f) := by
      rw [← map_add, ← map_add, ← map_add, ← h1]
    rw [← hπ, h2, h, hfz, hO.peirce hee hte, hO.peirce hff htf, add_zero, add_zero]
  -- `u ∈ e O f` and `v ∈ f O e` paired by the trace
  set u : O := e * w * f
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : O, ¬ (ℓ : ℤ) ∣ trdZ (u * hO.sr y₂) := by
    by_contra h
    push Not at h
    exact hw (hnd u h)
  set W : O := w * f * f * hO.sr y₂
  set t₂ := trdZ (e * W * e)
  have huv₀ : π (u * (f * hO.sr y₂ * e)) = (t₂ : Res O ℓ) * π e := by
    rw [show u * (f * hO.sr y₂ * e) = e * W * e by simp only [u, W]; noncomm_ring]
    exact hO.peirce hee hte W
  have ht₂ : ¬ (ℓ : ℤ) ∣ t₂ := by
    intro h
    apply hy₂
    have e1 : t₂ = trdZ (e * (e * W)) := by
      simp only [t₂]; rw [hO.trdZ_mul_comm (e * W) e]
    have e2 : π (e * (e * W)) = π (u * hO.sr y₂) := by
      simp only [W, u, map_mul]
      calc π e * (π e * (π w * π f * π f * π (hO.sr y₂)))
          = (π e * π e) * π w * (π f * π f) * π (hO.sr y₂) := by noncomm_ring
        _ = π e * π w * π f * π (hO.sr y₂) := by rw [hee, hff]
    have := hO.dvd_trdZ_sub e2
    rw [← e1] at this
    have := dvd_sub h this
    rwa [sub_sub_cancel] at this
  obtain ⟨s₂, hs₂⟩ := exists_inv_mod (O := O) hℓ ht₂
  set v : O := s₂ • (f * hO.sr y₂ * e)
  have hV : π v = s₂ • (π f * π (hO.sr y₂) * π e) := by
    simp only [v, map_zsmul, map_mul]
  have hU : π u = π e * π w * π f := by simp only [u, map_mul]
  have huv : π (u * v) = π e := by
    rw [show u * v = s₂ • (u * (f * hO.sr y₂ * e)) from mul_smul_comm _ _ _, map_zsmul, huv₀,
      ← zsmul_eq_mul, smul_smul, zsmul_eq_self hs₂]
  refine ⟨⟨e, u, v, by rw [map_mul, hee], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [map_mul, hU]
    calc π e * (π e * π w * π f) = (π e * π e) * π w * π f := by noncomm_ring
      _ = π e * π w * π f := by rw [hee]
  · rw [map_mul, hU]
    calc π e * π w * π f * π e = π e * π w * (π f * π e) := by noncomm_ring
      _ = 0 := by rw [hfe, mul_zero]
  · rw [map_mul, hV, mul_smul_comm]
    calc s₂ • (π e * (π f * π (hO.sr y₂) * π e)) = s₂ • ((π e * π f) * π (hO.sr y₂) * π e) := by
          noncomm_ring
      _ = 0 := by rw [hef, zero_mul, zero_mul, smul_zero]
  · rw [map_mul, hV, smul_mul_assoc]
    congr 1
    calc π f * π (hO.sr y₂) * π e * π e = π f * π (hO.sr y₂) * (π e * π e) := by noncomm_ring
      _ = π f * π (hO.sr y₂) * π e := by rw [hee]
  · exact huv
  · -- `v u` lies in the corner `f O f`, with trace `trd(u v) = 1`
    set Z : O := s₂ • (hO.sr y₂ * e * e * w)
    have hvu : v * u = f * Z * f := by
      simp only [v, u, Z, smul_mul_assoc, mul_smul_comm]
      noncomm_ring
    have htr : (trdZ (f * Z * f) : Res O ℓ) = 1 := by
      rw [← hvu, hO.trdZ_mul_comm, hO.trdZ_congr huv, hte]
    rw [hvu, hO.peirce hff htf, htr, one_mul, hF]

/-! ## The hypotheses at a maximal order given by a gluing -/

section Glue

open Matrix TauTrack.Siegel.LatticeCholesky

variable {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) (hQ : latt Q.b = O.toAddSubgroup)
include hQ

theorem exists_coord (x : O) : ∃ w, ofCoord Q.b w = (x : ℍ[ℚ, c₁, 0, c₃]) := by
  have hx : (x : ℍ[ℚ, c₁, 0, c₃]) ∈ latt Q.b := by rw [hQ]; exact x.2
  exact hx

theorem ofCoord_mem (w : Fin 4 → ℤ) : ofCoord Q.b w ∈ O := by
  have : ofCoord Q.b w ∈ latt Q.b := ⟨w, rfl⟩
  rw [hQ] at this
  exact this

omit hQ in
theorem ofCoord_natCast_smul (ℓ : ℕ) (w : Fin 4 → ℤ) :
    ofCoord Q.b ((ℓ : ℤ) • w) = (ℓ : ℍ[ℚ, c₁, 0, c₃]) * ofCoord Q.b w := by
  rw [← nsmul_eq_mul, nsmul_eq_smul]
  simp only [ofCoord, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]

/-- **`x ∈ ℓO` iff the coordinates of `x` are divisible by `ℓ`.** -/
theorem toRes_eq_zero_iff_coord {x : O} {w : Fin 4 → ℤ}
    (hw : ofCoord Q.b w = (x : ℍ[ℚ, c₁, 0, c₃])) :
    toRes O ℓ x = 0 ↔ ∀ i, (ℓ : ℤ) ∣ w i := by
  rw [toRes_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩ i
    obtain ⟨w', hw'⟩ := exists_coord Q hQ y
    have h : ofCoord Q.b w = ofCoord Q.b ((ℓ : ℤ) • w') := by
      rw [ofCoord_natCast_smul, hw, hw', hy, Subring.coe_mul, Subring.coe_natCast]
    rw [Q.ofCoord_injective h]
    exact ⟨w' i, rfl⟩
  · intro h
    choose w' hw' using h
    refine ⟨⟨ofCoord Q.b w', ofCoord_mem Q hQ w'⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_natCast, ← hw, ← ofCoord_natCast_smul]
    congr 1
    funext i
    simp [hw' i]

include hn

/-- **An order given by a gluing with `n = 1` has integral norms.** -/
theorem intOrder_of_glue (hstar : ∀ x ∈ O, star x ∈ O) : IntOrder O := by
  refine ⟨hstar, fun x hx ↦ ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, ofCoord Q.b w = x := exists_coord Q hQ ⟨x, hx⟩
  obtain ⟨k, hk⟩ := Q.nrd_nat hn w
  exact ⟨k, by rw [← hw]; exact_mod_cast hk⟩

omit hQ in
theorem two_qpolar_ofCoord (w : Fin 4 → ℤ) (j : Fin 4) :
    2 * qpolar (ofCoord Q.b w) (Q.b j) = ((∑ i, w i * Q.L.G i j : ℤ) : ℚ) := by
  have hg : ∀ i, (Q.L.G i j : ℚ) = 2 * qpolar (Q.b i) (Q.b j) := fun i ↦ by
    rw [Q.gram i j, hn, div_one]
  push_cast
  simp only [hg, ofCoord, qpolar, Fin.sum_univ_four, add_mul, smul_mul_assoc,
    QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul]
  ring

/-- **The trace pairing of a maximal order of `B_{q,∞}` is perfect modulo `ℓ ≠ q`**: the Gram
matrix `G` of `trd(x ȳ)` has `G · (q G⁻¹) = q`. -/
theorem nondegMod_of_glue (hstar : ∀ x ∈ O, star x ∈ O) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) :
    (intOrder_of_glue Q hn hQ hstar).NondegMod ℓ := by
  set hO := intOrder_of_glue Q hn hQ hstar
  intro x hx
  obtain ⟨w, hw⟩ := exists_coord Q hQ x
  rw [toRes_eq_zero_iff_coord Q hQ hw]
  -- `ℓ ∣ (w G)_j` for every `j`
  have hG : ∀ j, (ℓ : ℤ) ∣ (w ᵥ* Q.L.G) j := by
    intro j
    have hbj : Q.b j ∈ O := by
      have := basis_mem_latt Q.b j
      rw [hQ] at this
      exact this
    have h := hx ⟨Q.b j, hbj⟩
    have e : trdZ (x * hO.sr ⟨Q.b j, hbj⟩) = (w ᵥ* Q.L.G) j := by
      have : ((trdZ (x * hO.sr ⟨Q.b j, hbj⟩) : ℤ) : ℚ) = (((w ᵥ* Q.L.G) j : ℤ) : ℚ) := by
        rw [hO.trdZ_cast, Subring.coe_mul, IntOrder.coe_sr, ← hw]
        rw [show 2 * (ofCoord Q.b w * star (Q.b j)).re =
            2 * qpolar (ofCoord Q.b w) (Q.b j) from rfl,
          two_qpolar_ofCoord Q hn]
        simp [Matrix.vecMul, dotProduct]
      exact_mod_cast this
    rw [← e]
    exact h
  -- multiply by `A = q G⁻¹`
  intro i
  have hqw : (ℓ : ℤ) ∣ q * w i := by
    have h1 : (w ᵥ* Q.L.G) ᵥ* Q.L.A = (q : ℤ) • w := by
      rw [Matrix.vecMul_vecMul, Q.L.mul]
      funext k
      simp [Matrix.vecMul_diagonal, mul_comm]
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ (hG j).mul_right _
  have hpℓ : ¬ (ℓ : ℤ) ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hℓ Q.hq).mp (by exact_mod_cast h)
    exact hℓq this
  exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).dvd_or_dvd hqw).resolve_left hpℓ

/-! ### An isotropic vector modulo `ℓ`, by Chevalley–Warning -/

/-- The integer coefficients of `nrd = ½ xᵀ G x` in the monomials `xᵢ xⱼ`, `i ≤ j`. -/
def cq (G : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) : ℤ :=
  if i < j then G i j else if i = j then G i i / 2 else 0

omit hQ hn in
theorem two_sum_cq (w : Fin 4 → ℤ) :
    2 * ∑ i, ∑ j, cq Q.L.G i j * w i * w j = qf Q.L.G (w 0) (w 1) (w 2) (w 3) := by
  have hd : ∀ i, Q.L.G i i / 2 * 2 = Q.L.G i i := fun i ↦
    Int.ediv_mul_cancel (even_iff_two_dvd.mp (Q.L.even i))
  have hs : ∀ i j, Q.L.G j i = Q.L.G i j := fun i j ↦ by
    have := congrFun (congrFun Q.L.symm i) j
    simpa [Matrix.transpose_apply] using this
  simp only [cq, Fin.sum_univ_four, qf]
  simp only [Fin.reduceLT, Fin.reduceEq, ↓reduceIte, lt_self_iff_false]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  linear_combination (w 0 * w 0) * hd 0 + (w 1 * w 1) * hd 1 + (w 2 * w 2) * hd 2 +
    (w 3 * w 3) * hd 3

omit hQ in
theorem nrdZ_ofCoord (hO : IntOrder O) {x : O} {w : Fin 4 → ℤ}
    (hw : ofCoord Q.b w = (x : ℍ[ℚ, c₁, 0, c₃])) :
    nrdZ x = ∑ i, ∑ j, cq Q.L.G i j * w i * w j := by
  have h := Q.two_qnrd w
  rw [hn, div_one, hw, ← hO.nrdZ_cast, ← two_sum_cq Q w] at h
  have : ((nrdZ x : ℤ) : ℚ) = ((∑ i, ∑ j, cq Q.L.G i j * w i * w j : ℤ) : ℚ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast this

/-- **The norm form has an isotropic vector modulo `ℓ`** (Chevalley–Warning: a quadratic form in
four variables over `𝔽_ℓ` has a non-trivial zero). -/
theorem exists_isotropic (hO : IntOrder O) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ x : O, toRes O ℓ x ≠ 0 ∧ (ℓ : ℤ) ∣ nrdZ x := by
  have := Fact.mk hℓ
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  classical
  set P : MvPolynomial (Fin 4) (ZMod ℓ) :=
    ∑ i, ∑ j, MvPolynomial.C ((cq Q.L.G i j : ℤ) : ZMod ℓ) * MvPolynomial.X i * MvPolynomial.X j
  have hdeg : P.totalDegree < Fintype.card (Fin 4) := by
    have : P.totalDegree ≤ 2 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    simp only [Fintype.card_fin]
    omega
  have heval : ∀ c : Fin 4 → ZMod ℓ, MvPolynomial.eval c P =
      ∑ i, ∑ j, ((cq Q.L.G i j : ℤ) : ZMod ℓ) * c i * c j := by
    intro c
    simp [P, map_sum, map_mul]
  have hdvd := char_dvd_card_solutions (K := ZMod ℓ) ℓ hdeg
  set z0 : {c : Fin 4 → ZMod ℓ // MvPolynomial.eval c P = 0} := ⟨0, by rw [heval]; simp⟩
  have hcard : 1 < Fintype.card {c : Fin 4 → ZMod ℓ // MvPolynomial.eval c P = 0} := by
    have hpos : 0 < Fintype.card {c : Fin 4 → ZMod ℓ // MvPolynomial.eval c P = 0} :=
      Fintype.card_pos_iff.mpr ⟨z0⟩
    have := Nat.le_of_dvd hpos hdvd
    have := hℓ.two_le
    omega
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card hcard z0
  set w : Fin 4 → ℤ := fun i ↦ ((c.1 i).val : ℤ)
  refine ⟨⟨ofCoord Q.b w, ofCoord_mem Q hQ w⟩, ?_, ?_⟩
  · rw [Ne, toRes_eq_zero_iff_coord Q hQ rfl]
    intro h
    apply hc
    apply Subtype.ext
    funext i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (h i)
    simp only [z0, Pi.zero_apply]
    simpa [w] using this
  · rw [nrdZ_ofCoord Q hn hO rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 := c.2
    rw [heval] at h0
    push_cast
    simpa [w] using h0

omit hn in
/-- **`O/ℓO` is not spanned by two elements**: it contains the `ℓ⁴` residues of the coordinates
`(ℤ/ℓ)⁴`. -/
theorem notTwoSpanned_of_glue {ℓ : ℕ} (hℓ : ℓ.Prime) : NotTwoSpanned O ℓ := by
  intro a b
  by_contra h
  push Not at h
  have := Fact.mk hℓ
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hsub' : ∀ w w' : Fin 4 → ℤ, ofCoord Q.b (w - w') = ofCoord Q.b w - ofCoord Q.b w' :=
    fun w w' ↦ by rw [sub_eq_add_neg, ofCoord_add, ofCoord_neg, ← sub_eq_add_neg]
  let g : (Fin 4 → ZMod ℓ) → Res O ℓ := fun c ↦
    toRes O ℓ ⟨ofCoord Q.b (fun i ↦ ((c i).val : ℤ)), ofCoord_mem Q hQ _⟩
  have hg : Function.Injective g := by
    intro c c' hcc
    have h0 : toRes O ℓ ⟨ofCoord Q.b ((fun i ↦ ((c i).val : ℤ)) - fun i ↦ ((c' i).val : ℤ)),
        ofCoord_mem Q hQ _⟩ = 0 := by
      have e : (⟨ofCoord Q.b ((fun i ↦ ((c i).val : ℤ)) - fun i ↦ ((c' i).val : ℤ)),
          ofCoord_mem Q hQ _⟩ : O) = ⟨_, ofCoord_mem Q hQ (fun i ↦ ((c i).val : ℤ))⟩ -
          ⟨_, ofCoord_mem Q hQ (fun i ↦ ((c' i).val : ℤ))⟩ :=
        Subtype.ext (hsub' _ _)
      rw [e, map_sub]
      exact sub_eq_zero.mpr hcc
    rw [toRes_eq_zero_iff_coord Q hQ rfl] at h0
    funext i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (h0 i)
    simpa [sub_eq_zero] using this
  let h' : ZMod ℓ × ZMod ℓ → Res O ℓ := fun mn ↦
    (((mn.1.val : ℤ)) : Res O ℓ) * a + (((mn.2.val : ℤ)) : Res O ℓ) * b
  have hsub : ∀ c, ∃ mn, h' mn = g c := by
    intro c
    obtain ⟨m, n, hmn⟩ := h ⟨_, ofCoord_mem Q hQ (fun i ↦ ((c i).val : ℤ))⟩
    refine ⟨((m : ZMod ℓ), (n : ZMod ℓ)), ?_⟩
    simp only [h', g]
    rw [hmn, intCast_eq_of_zmod (a := ((m : ZMod ℓ).val : ℤ)) (b := m) (by simp),
      intCast_eq_of_zmod (a := ((n : ZMod ℓ).val : ℤ)) (b := n) (by simp)]
  choose k hk using hsub
  have hk_inj : Function.Injective k := fun c c' hcc ↦ hg (by rw [← hk, ← hk, hcc])
  have hle := Fintype.card_le_of_injective k hk_inj
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hle
  have : ℓ * ℓ < ℓ ^ 4 := by
    rw [← sq]
    exact Nat.pow_lt_pow_right hℓ.one_lt (by norm_num)
  omega

/-- **Matrix units of `O/ℓO`** for a maximal order of `B_{q,∞}` given by a gluing, at every prime
`ℓ ≠ q`. -/
theorem exists_matrixUnits_of_glue (hstar : ∀ x ∈ O, star x ∈ O) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓq : ℓ ≠ q) : Nonempty (MatrixUnits O ℓ) :=
  exists_matrixUnits (intOrder_of_glue Q hn hQ hstar) hℓ (nondegMod_of_glue Q hn hQ hstar hℓ hℓq)
    (exists_isotropic Q hn hQ (intOrder_of_glue Q hn hQ hstar) hℓ) (notTwoSpanned_of_glue Q hQ hℓ)

end Glue

end Residue

end TauTrack.MassFormula
