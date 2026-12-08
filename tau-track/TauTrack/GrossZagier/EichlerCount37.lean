import TauTrack.GrossZagier.GrossPoints37
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# The degree of Gross's point at 37 is the class number

For the 23 discriminants of `GrossPoints37.grossTable` (`−120 ≤ D < 0` fundamental, 37 inert in
`ℚ(√D)`), the embedding counts `e₁ = embA D`, `e₂ = embC D` of `O_D` into the three maximal orders
`R₁`, `R₂`, `R₃ ≅ R₂` of `B_{37,∞}` satisfy

`e₁ + 2e₂ = 2·#Pic(O_D)`  (`two_mul_card_pic`),

so Gross's point `c_D = (e₁, e₂, e₂)/2` has degree `h(D)`, the `h` of `grossTheta_grossPoint`.

* `card_primitiveReducedForms_table`: `2·#(primitive reduced forms of discriminant D) = e₁ + 2e₂`,
  row by row, in the kernel (Gauss's class numbers of the 23 discriminants).
* `two_mul_card_pic`: with Tau Ceti's `nat_card_pic`, `#Pic(O_D)` = the number of primitive
  reduced forms (Dedekind–Gauss), this is the statement above.
* `neg_mod_four_of_mem`: every row is a discriminant (`D ≡ 0, 1 mod 4`), so the hypothesis of
  `two_mul_card_pic` holds.

Classical: Eichler's formula `Σᵢ hᵢ(D) = h(D)·∏_{p ∣ N}(1 − (D/p))` for optimal embeddings into
the maximal orders of a definite quaternion algebra of prime discriminant `N` (Eichler 1955;
Gross 1987, §1, from memory), here with `N = 37` inert, `1 − (D/37) = 2`, checked discriminant
by discriminant rather than proved in general.

Lane D, S79 (8 Dec 2026).
-/

namespace TauTrack.GrossZagier.EichlerCount37

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields TauTrack.GrossZagier

/-- **The class numbers of the table**: `2·h(D) = e₁ + 2e₂` with `h(D)` counted by primitive
reduced forms. -/
theorem card_primitiveReducedForms_table :
    ∀ r ∈ grossTable, 2 * (primitiveReducedForms r.1).card = r.2.1 + 2 * r.2.2 := by
  decide +kernel

/-- Every row is a discriminant: `−|D| ≡ 0, 1 (mod 4)`. -/
theorem neg_mod_four_of_mem :
    ∀ r ∈ grossTable, (-(r.1 : ℤ)) % 4 = 0 ∨ (-(r.1 : ℤ)) % 4 = 1 := by
  decide

/-- **Eichler's count at 37, discriminant by discriminant**: `e₁ + 2e₂ = 2·#Pic(O_D)`, i.e.
Gross's point `c_D = (e₁, e₂, e₂)/2` has degree `h(D)`. -/
theorem two_mul_card_pic {m e₁ e₂ : ℕ} (hr : (m, e₁, e₂) ∈ grossTable) [NeZero m]
    (hn : (-(m : ℤ)) % 4 = 0 ∨ (-(m : ℤ)) % 4 = 1) :
    2 * Nat.card (Pic (QuadraticOrder.numberFieldOrder (-(m : ℤ)) hn)) =
      embA (-(m : ℤ)) + 2 * embC (-(m : ℤ)) := by
  have h := card_primitiveReducedForms_table _ hr
  have hA := (grossPoint_table _ hr).1
  have hC := (grossPoint_table _ hr).2
  dsimp only at h hA hC
  rw [nat_card_pic, hA, hC]
  exact h

end TauTrack.GrossZagier.EichlerCount37
