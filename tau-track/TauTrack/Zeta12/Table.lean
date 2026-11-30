import TauTrack.Zeta12.MixedProduct

/-!
# The `ℚ(ζ₁₂)` table as a theorem

ZETA12 task 3. `Gal(ℚ(ζ₁₂)/ℚ) ≅ (ℤ/12)^×` has four characters `1, χ₋₄, χ₋₃, χ₁₂` with fixed
fields `ℚ, ℚ(i), ℚ(√−3), ℚ(√3)`. A field `K` in the table is recorded by its split primes
`p ∤ 6`, the primes whose Frobenius lies in `Gal(ℚ(ζ₁₂)/K)` (Chebotarev):

| `K` | `p` (mod 12) |
|---|---|
| `ℚ` | `1, 5, 7, 11` |
| `ℚ(i)` | `1, 5` |
| `ℚ(√−3)` | `1, 7` |
| `ℚ(√3)` | `1, 11` |
| `ℚ(ζ₁₂)` | `1` |

The classes defined over `K` are the classes of `NS` fixed by Frobenius at every split prime of `K`.

## The table

`zeta12_table`: **the rank of the Galois-invariant Néron–Severi classes**

| | `ℚ` | `ℚ(i)` | `ℚ(√−3)` | `ℚ(√3)` | `ℚ(ζ₁₂)` |
|---|---|---|---|---|---|
| `E_i²` | 3 | 4 | 3 | 3 | 4 |
| `E_ρ²` | 3 | 3 | 4 | 3 | 4 |
| `E_i × E_ρ` | 2 | 2 | 2 | 2 | 2 |
| `(E_i × E_ρ)²` | 6 | 7 | 7 | 6 | 8 |

The trace of Frobenius on `NS ⊗ ℚ` is `3 + χ₋₄`, `3 + χ₋₃`, `2` and `6 + χ₋₄ + χ₋₃`
(`charpoly_frobNS`, `charpoly_frobNSRho`). By orthogonality of characters, each entry counts the
characters in that sum that are trivial on `Gal(ℚ(ζ₁₂)/K)`. The `χ₁₂` column gets nothing beyond
`ℚ`: no class in the table lives on the `χ₁₂` row (task 2, `sq_trace_eq_iff`).

For `(E_i × E_ρ)²` the lattice is `NS(E_i²) ⊕ NS(E_ρ²)`, from the classical decomposition
`NS(E₁ × ⋯ × E₄) = ℤ⁴ ⊕ ⨁_{j<k} Hom(E_j, E_k)` together with `Hom(E_i, E_ρ) = 0`
(`finrank_NSiRho`). The decomposition itself is a reading, not formalised here.
-/

namespace TauTrack.Zeta12

open TauTrack.S41 TauTrack.S54 TauTrack.S56 TauTrack.S42 TauTrack.S43 TauTrack.S51 TauTrack.S62
  TauCeti.Hodge TauCeti.Hodge.StandardWeightOne

/-! ### The five fields, by their split primes -/

/-- `ℚ`: every prime `p ∤ 6`. -/
def splitQ : Set ℕ := {p | p.Prime ∧ 5 ≤ p}

/-- `ℚ(i)`: `p ≡ 1 (mod 4)`. -/
def splitGauss : Set ℕ := {p | p.Prime ∧ 5 ≤ p ∧ p % 4 = 1}

/-- `ℚ(√−3)`: `p ≡ 1 (mod 3)`. -/
def splitEis : Set ℕ := {p | p.Prime ∧ 5 ≤ p ∧ p % 3 = 1}

/-- `ℚ(√3)`: `p ≡ ±1 (mod 12)`. -/
def splitSqrt3 : Set ℕ := {p | p.Prime ∧ 5 ≤ p ∧ (p % 12 = 1 ∨ p % 12 = 11)}

/-- `ℚ(ζ₁₂)`: `p ≡ 1 (mod 12)`. -/
def splitZeta12 : Set ℕ := {p | p.Prime ∧ 5 ≤ p ∧ p % 12 = 1}

/-! ### `E_i²`: the row `3 + χ₋₄` -/

/-- One inert prime for `ℚ(i)` in `S` cuts the invariants down to the real classes. -/
theorem galoisInv_of_inert {S : Set ℕ} {q : ℕ} (hq : q ∈ S) (h3 : q % 4 = 3) :
    galoisInv S = fixedHodge := by
  ext x
  rw [mem_galoisInv, fixedHodge, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have hq' := h q hq
    rwa [frobClass, ite_eq_left (ZMod.χ₄_nat_three_mod_four h3)] at hq'
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun p _ ↦ ?_⟩
    unfold frobClass
    split_ifs
    · exact h
    · rfl

/-- If every prime of `S` splits in `ℚ(i)`, every class is invariant. -/
theorem galoisInv_of_split {S : Set ℕ} (hS : ∀ p ∈ S, p % 4 = 1) : galoisInv S = NS := by
  ext x
  rw [mem_galoisInv]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun p hp ↦ ?_⟩⟩
  rw [frobClass, ite_eq_right (by rw [ZMod.χ₄_nat_one_mod_four (hS p hp)]; decide)]
  rfl

/-! ### `E_ρ²`: the row `3 + χ₋₃` -/

theorem galoisInvRho_of_inert {S : Set ℕ} {q : ℕ} (hq : q ∈ S) (h2 : q % 3 = 2) :
    galoisInvRho S = fixedRho := by
  ext x
  rw [mem_galoisInvRho, fixedRho, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have hq' := h q hq
    rwa [frobClassRho, ite_eq_left h2] at hq'
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun p _ ↦ ?_⟩
    unfold frobClassRho
    split_ifs
    · exact h
    · rfl

theorem galoisInvRho_of_split {S : Set ℕ} (hS : ∀ p ∈ S, p % 3 = 1) : galoisInvRho S = NSRho := by
  ext x
  rw [mem_galoisInvRho]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun p hp ↦ ?_⟩⟩
  rw [frobClassRho, ite_eq_right (by rw [hS p hp]; decide)]
  rfl

theorem finrank_fixedRho : Module.finrank ℤ fixedRho = 3 := by
  rw [fixedRhoEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ### `E_i × E_ρ`: the row `2` -/

/-- Frobenius on `NS(E_i × E_ρ)`: the identity, since `E × 0` and `0 × E` are defined over `ℚ`
(`NSiRho_eq_span`). -/
def frobClassMixed (_p : ℕ) : StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  LinearMap.id

/-- The invariant classes of `E_i × E_ρ` over the field with split primes `S`. -/
noncomputable def galoisInvMixed (S : Set ℕ) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSiRho ⊓ ⨅ p ∈ S, LinearMap.ker (frobClassMixed p - LinearMap.id)

theorem galoisInvMixed_eq (S : Set ℕ) : galoisInvMixed S = NSiRho := by
  ext x
  simp [galoisInvMixed, frobClassMixed]

/-! ### The table -/

/-- The rank of the invariant classes of `(E_i × E_ρ)²`: `NS(E_i²) ⊕ NS(E_ρ²)`. -/
noncomputable def rankFourfold (S : Set ℕ) : ℕ :=
  Module.finrank ℤ (galoisInv S × galoisInvRho S)

theorem rankFourfold_eq (S : Set ℕ) :
    rankFourfold S = Module.finrank ℤ (galoisInv S) + Module.finrank ℤ (galoisInvRho S) :=
  Module.finrank_prod

/-- **The `ℚ(ζ₁₂)` table.** Ranks of the Galois-invariant Néron–Severi classes over
`ℚ, ℚ(i), ℚ(√−3), ℚ(√3), ℚ(ζ₁₂)`, for `E_i²`, `E_ρ²`, `E_i × E_ρ`, `(E_i × E_ρ)²`. -/
theorem zeta12_table :
    (Module.finrank ℤ (galoisInv splitQ) = 3 ∧ Module.finrank ℤ (galoisInv splitGauss) = 4 ∧
      Module.finrank ℤ (galoisInv splitEis) = 3 ∧ Module.finrank ℤ (galoisInv splitSqrt3) = 3 ∧
      Module.finrank ℤ (galoisInv splitZeta12) = 4) ∧
    (Module.finrank ℤ (galoisInvRho splitQ) = 3 ∧ Module.finrank ℤ (galoisInvRho splitGauss) = 3 ∧
      Module.finrank ℤ (galoisInvRho splitEis) = 4 ∧
      Module.finrank ℤ (galoisInvRho splitSqrt3) = 3 ∧
      Module.finrank ℤ (galoisInvRho splitZeta12) = 4) ∧
    (Module.finrank ℤ (galoisInvMixed splitQ) = 2 ∧
      Module.finrank ℤ (galoisInvMixed splitGauss) = 2 ∧
      Module.finrank ℤ (galoisInvMixed splitEis) = 2 ∧
      Module.finrank ℤ (galoisInvMixed splitSqrt3) = 2 ∧
      Module.finrank ℤ (galoisInvMixed splitZeta12) = 2) ∧
    (rankFourfold splitQ = 6 ∧ rankFourfold splitGauss = 7 ∧ rankFourfold splitEis = 7 ∧
      rankFourfold splitSqrt3 = 6 ∧ rankFourfold splitZeta12 = 8) := by
  have p5 : (5 : ℕ).Prime := by norm_num
  have p7 : (7 : ℕ).Prime := by norm_num
  have p11 : (11 : ℕ).Prime := by norm_num
  have iQ : galoisInv splitQ = fixedHodge := galoisInv_of_inert (q := 7) ⟨p7, by norm_num⟩ rfl
  have iG : galoisInv splitGauss = NS := galoisInv_of_split fun p hp ↦ hp.2.2
  have iE : galoisInv splitEis = fixedHodge :=
    galoisInv_of_inert (q := 7) ⟨p7, by norm_num, rfl⟩ rfl
  have iS : galoisInv splitSqrt3 = fixedHodge :=
    galoisInv_of_inert (q := 11) ⟨p11, by norm_num, Or.inr rfl⟩ rfl
  have iZ : galoisInv splitZeta12 = NS := galoisInv_of_split fun p hp ↦ by have := hp.2.2; omega
  have rQ : galoisInvRho splitQ = fixedRho := galoisInvRho_of_inert (q := 5) ⟨p5, le_rfl⟩ rfl
  have rG : galoisInvRho splitGauss = fixedRho :=
    galoisInvRho_of_inert (q := 5) ⟨p5, le_rfl, rfl⟩ rfl
  have rE : galoisInvRho splitEis = NSRho := galoisInvRho_of_split fun p hp ↦ hp.2.2
  have rS : galoisInvRho splitSqrt3 = fixedRho :=
    galoisInvRho_of_inert (q := 11) ⟨p11, by norm_num, Or.inr rfl⟩ rfl
  have rZ : galoisInvRho splitZeta12 = NSRho :=
    galoisInvRho_of_split fun p hp ↦ by have := hp.2.2; omega
  have fQ : Module.finrank ℤ (galoisInv splitQ) = 3 := by rw [iQ, finrank_fixedHodge]
  have fG : Module.finrank ℤ (galoisInv splitGauss) = 4 := by rw [iG, finrank_NS]
  have fE : Module.finrank ℤ (galoisInv splitEis) = 3 := by rw [iE, finrank_fixedHodge]
  have fS : Module.finrank ℤ (galoisInv splitSqrt3) = 3 := by rw [iS, finrank_fixedHodge]
  have fZ : Module.finrank ℤ (galoisInv splitZeta12) = 4 := by rw [iZ, finrank_NS]
  have gQ : Module.finrank ℤ (galoisInvRho splitQ) = 3 := by rw [rQ, finrank_fixedRho]
  have gG : Module.finrank ℤ (galoisInvRho splitGauss) = 3 := by rw [rG, finrank_fixedRho]
  have gE : Module.finrank ℤ (galoisInvRho splitEis) = 4 := by rw [rE, finrank_NSRho]
  have gS : Module.finrank ℤ (galoisInvRho splitSqrt3) = 3 := by rw [rS, finrank_fixedRho]
  have gZ : Module.finrank ℤ (galoisInvRho splitZeta12) = 4 := by rw [rZ, finrank_NSRho]
  have m : ∀ S, Module.finrank ℤ (galoisInvMixed S) = 2 := fun S ↦ by
    rw [galoisInvMixed_eq, finrank_NSiRho]
  simp only [rankFourfold_eq, m, fQ, fG, fE, fS, fZ, gQ, gG, gE, gS, gZ]
  norm_num

end TauTrack.Zeta12
