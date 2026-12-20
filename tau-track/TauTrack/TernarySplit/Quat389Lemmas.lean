module

public import TauTrack.TernarySplit.Quat389Basic
public import TauTrack.GrossZagier.QuaternionBrandtSystem

/-!
# Lattices `s Ī J`, conjugate lattices and unit groups

Generic companions of `Quat389Basic.lean` for a quaternion algebra `ℍ[ℚ, c₁, 0, c₃]`:

* `prodLatt_self_eq`: **`s Ī I = O`** when `s Ī I ⊆ O`, `1 ∈ s Ī I` and `I O ⊆ I`.
* `latt_star_eq_prodLatt`: the conjugate of `s Ī J` is `s J̄ I`.
* `leftOrder_star`, `rightOrder_star`: the left order of the conjugate lattice `L̄` is the
  conjugate of the right order of `L`, and conversely.
* `QuatGlue.two_qnrd`: on the basis of a `QuatGlue`, `qf G x = 2 nrd(Σ xᵣ bᵣ)/n`;
  `QuatGlue.ofCoord_injective`.
* `QuatGlue.card_units`: **if `n = 1` and the lattice of `Q` is an order `O` closed under
  conjugation, then `#Oˣ = r_L(2)`**, the number of vectors of norm `2` (the units are the
  elements of reduced norm `1`: `GrossZagier.unitsEquivNrdOne`).
-/

@[expose] public section

open Quaternion Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.QuatZ

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General

variable {c₁ c₃ : ℚ}

/-- **`s Ī I = O`** when `s Ī I ⊆ O`, `1 ∈ s Ī I` and `I O ⊆ I`. -/
theorem prodLatt_self_eq {s : ℚ} {I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hin : ∀ y ∈ I, ∀ y' ∈ I, s • (star y * y') ∈ O) (hone : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt s I I)
    (hIO : ∀ y ∈ I, ∀ x ∈ O, y * x ∈ I) : prodLatt s I I = O := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, y', hy', rfl⟩
    exact hin y hy y' hy'
  · intro x hx
    simpa using prodLatt_mul_mem hIO hx hone

/-- The conjugate of a lattice `s Ī J` is `s J̄ I`. -/
theorem latt_star_eq_prodLatt {s : ℚ} {I J : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    {b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} (h : latt b = prodLatt s I J) :
    latt (fun r ↦ star (b r)) = prodLatt s J I := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [← star_ofCoord]
    exact star_mem_prodLatt (h ▸ (⟨c, rfl⟩ : ofCoord b c ∈ latt b))
  · intro z hz
    have hz' : star z ∈ latt b := h ▸ star_mem_prodLatt hz
    simpa using star_mem_latt_star hz'

/-- **The left order of `L̄`** is the conjugate of the right order of `L`. -/
theorem leftOrder_star {b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {O : Set ℍ[ℚ, c₁, 0, c₃]}
    (hstar : ∀ x ∈ O, star x ∈ O) (h : {x | ∀ y ∈ latt b, y * x ∈ latt b} = O) :
    {x | ∀ y ∈ latt (fun r ↦ star (b r)), x * y ∈ latt (fun r ↦ star (b r))} = O := by
  have key : ∀ x, (∀ y ∈ latt (fun r ↦ star (b r)), x * y ∈ latt (fun r ↦ star (b r))) ↔
      ∀ y ∈ latt b, y * star x ∈ latt b := by
    intro x
    constructor
    · intro hx y hy
      have := hx _ (star_mem_latt_star hy)
      simpa using star_mem_latt_star this
    · intro hx y hy
      have hy' : star y ∈ latt b := by simpa using star_mem_latt_star hy
      have := star_mem_latt_star (hx _ hy')
      simpa using this
  ext x
  rw [Set.mem_ofPred_eq, key, ← Set.mem_ofPred_eq (p := fun x ↦ ∀ y ∈ latt b, y * x ∈ latt b), h]
  exact ⟨fun hx ↦ by simpa using hstar _ hx, hstar x⟩

/-- **The right order of `L̄`** is the conjugate of the left order of `L`. -/
theorem rightOrder_star {b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {O : Set ℍ[ℚ, c₁, 0, c₃]}
    (hstar : ∀ x ∈ O, star x ∈ O) (h : {x | ∀ y ∈ latt b, x * y ∈ latt b} = O) :
    {x | ∀ y ∈ latt (fun r ↦ star (b r)), y * x ∈ latt (fun r ↦ star (b r))} = O := by
  have key : ∀ x, (∀ y ∈ latt (fun r ↦ star (b r)), y * x ∈ latt (fun r ↦ star (b r))) ↔
      ∀ y ∈ latt b, star x * y ∈ latt b := by
    intro x
    constructor
    · intro hx y hy
      have := hx _ (star_mem_latt_star hy)
      simpa using star_mem_latt_star this
    · intro hx y hy
      have hy' : star y ∈ latt b := by simpa using star_mem_latt_star hy
      have := star_mem_latt_star (hx _ hy')
      simpa using this
  ext x
  rw [Set.mem_ofPred_eq, key, ← Set.mem_ofPred_eq (p := fun x ↦ ∀ y ∈ latt b, x * y ∈ latt b), h]
  exact ⟨fun hx ↦ by simpa using hstar _ hx, hstar x⟩

end TauTrack.TernarySplit.QuatZ

namespace TauTrack.TernarySplit.General.QuatGlue

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ} {q : ℕ} (Q : QuatGlue q c₁ c₃)

/-- On the basis of `Q`: `qf G x = 2 nrd(Σ xᵣ bᵣ)/n`. -/
theorem two_qnrd (x : Fin 4 → ℤ) :
    (qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 * qnrd (ofCoord Q.b x) / Q.n := by
  have hn := Q.hn
  have hg : ∀ i j, (Q.L.G i j : ℚ) * Q.n = 2 * qpolar (Q.b i) (Q.b j) := fun i j ↦ by
    rw [Q.gram i j]; field_simp
  have key : 2 * qnrd (ofCoord Q.b x) =
      ∑ i, ∑ j, (x i : ℚ) * x j * (2 * qpolar (Q.b i) (Q.b j)) := by
    simp only [ofCoord, Fin.sum_univ_four, qnrd, qpolar, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      smul_eq_mul]
    ring
  rw [key]
  simp only [← hg, Fin.sum_univ_four, qf]
  push_cast
  field_simp
  have s01 := congrFun (congrFun Q.L.symm 0) 1
  have s02 := congrFun (congrFun Q.L.symm 0) 2
  have s03 := congrFun (congrFun Q.L.symm 0) 3
  have s12 := congrFun (congrFun Q.L.symm 1) 2
  have s13 := congrFun (congrFun Q.L.symm 1) 3
  have s23 := congrFun (congrFun Q.L.symm 2) 3
  simp only [Matrix.transpose_apply] at s01 s02 s03 s12 s13 s23
  rw [s01, s02, s03, s12, s13, s23]
  ring

/-- The coordinates on the basis of `Q` are unique. -/
theorem ofCoord_injective : Function.Injective (ofCoord Q.b) := by
  intro x y hxy
  by_contra hne
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ofCoord Q.b (x - y) = 0 := by
    rw [show x - y = x + -y by abel, ofCoord_add, ofCoord_neg, hxy, add_neg_cancel]
  have hq := Q.two_qnrd (x - y)
  rw [h0] at hq
  simp only [qnrd, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at hq
  have hpos := Q.L.pos (fun i ↦ ((x - y) i : ℚ)) (by
    intro h
    apply hd
    funext i
    have := congrFun h i
    simp only [Pi.sub_apply, Int.cast_sub, Pi.zero_apply] at this
    simp only [Pi.sub_apply, Pi.zero_apply]
    exact_mod_cast this)
  have hqf : ((qf Q.L.G ((x - y) 0) ((x - y) 1) ((x - y) 2) ((x - y) 3) : ℤ) : ℚ) =
      ∑ i, ((x - y) i : ℚ) * ∑ j, ((Q.L.G i j : ℤ) : ℚ) * ((x - y) j : ℚ) := by
    have s01 := congrFun (congrFun Q.L.symm 0) 1
    have s02 := congrFun (congrFun Q.L.symm 0) 2
    have s03 := congrFun (congrFun Q.L.symm 0) 3
    have s12 := congrFun (congrFun Q.L.symm 1) 2
    have s13 := congrFun (congrFun Q.L.symm 1) 3
    have s23 := congrFun (congrFun Q.L.symm 2) 3
    simp only [Matrix.transpose_apply] at s01 s02 s03 s12 s13 s23
    simp only [qf, Fin.sum_univ_four]
    push_cast
    rw [s01, s02, s03, s12, s13, s23]
    ring
  rw [← hqf, hq] at hpos
  simp at hpos

theorem qf_nonneg (x : Fin 4 → ℤ) : 0 ≤ qf Q.L.G (x 0) (x 1) (x 2) (x 3) := by
  by_cases hx : x = 0
  · subst hx; simp [qf]
  have hpos := Q.L.pos (fun i ↦ (x i : ℚ)) (by
    intro h
    apply hx
    funext i
    have := congrFun h i
    simpa using this)
  have hqf : ((qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℤ) : ℚ) =
      ∑ i, (x i : ℚ) * ∑ j, ((Q.L.G i j : ℤ) : ℚ) * (x j : ℚ) := by
    have s01 := congrFun (congrFun Q.L.symm 0) 1
    have s02 := congrFun (congrFun Q.L.symm 0) 2
    have s03 := congrFun (congrFun Q.L.symm 0) 3
    have s12 := congrFun (congrFun Q.L.symm 1) 2
    have s13 := congrFun (congrFun Q.L.symm 1) 3
    have s23 := congrFun (congrFun Q.L.symm 2) 3
    simp only [Matrix.transpose_apply] at s01 s02 s03 s12 s13 s23
    simp only [qf, Fin.sum_univ_four]
    push_cast
    rw [s01, s02, s03, s12, s13, s23]
    ring
  have : (0 : ℚ) < (qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℚ) := by rw [hqf]; exact hpos
  exact_mod_cast this.le

theorem two_dvd_qf (x : Fin 4 → ℤ) : 2 ∣ qf Q.L.G (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨a, ha⟩ := Q.L.even 0
  obtain ⟨b, hb⟩ := Q.L.even 1
  obtain ⟨c, hc⟩ := Q.L.even 2
  obtain ⟨d, hd⟩ := Q.L.even 3
  have s01 := congrFun (congrFun Q.L.symm 0) 1
  have s02 := congrFun (congrFun Q.L.symm 0) 2
  have s03 := congrFun (congrFun Q.L.symm 0) 3
  have s12 := congrFun (congrFun Q.L.symm 1) 2
  have s13 := congrFun (congrFun Q.L.symm 1) 3
  have s23 := congrFun (congrFun Q.L.symm 2) 3
  simp only [Matrix.transpose_apply] at s01 s02 s03 s12 s13 s23
  refine ⟨a * x 0 * x 0 + b * x 1 * x 1 + c * x 2 * x 2 + d * x 3 * x 3 + Q.L.G 0 1 * x 0 * x 1 +
    Q.L.G 0 2 * x 0 * x 2 + Q.L.G 0 3 * x 0 * x 3 + Q.L.G 1 2 * x 1 * x 2 +
    Q.L.G 1 3 * x 1 * x 3 + Q.L.G 2 3 * x 2 * x 3, ?_⟩
  simp only [qf]
  rw [ha, hb, hc, hd, ← s01, ← s02, ← s03, ← s12, ← s13, ← s23]
  ring

/-- `nrd` is a natural number on the lattice of `Q` when `n = 1`. -/
theorem nrd_nat (hn : Q.n = 1) (x : Fin 4 → ℤ) : ∃ k : ℕ, nrd (ofCoord Q.b x) = k := by
  have h := Q.two_qnrd x
  rw [hn, div_one] at h
  obtain ⟨k, hk⟩ := Q.two_dvd_qf x
  have hk0 : 0 ≤ k := by have := Q.qf_nonneg x; omega
  refine ⟨k.toNat, ?_⟩
  have e : nrd (ofCoord Q.b x) = qnrd (ofCoord Q.b x) := rfl
  have : ((qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℤ) : ℚ) = 2 * k := by rw [hk]; push_cast; ring
  have hk' : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  rw [e, hk']
  linarith

/-- **The unit group of an order from the theta series**: if `n = 1` and the lattice of `Q` is the
order `O` (closed under conjugation), then `#Oˣ = r_L(2)`. -/
theorem card_units (hn : Q.n = 1) (O : Subring ℍ[ℚ, c₁, 0, c₃])
    (hO : (O : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord Q.b)) (hstar : ∀ x ∈ O, star x ∈ O) :
    Nat.card Oˣ = Q.L.lattice.representationNumber 2 := by
  have hint : ∀ x ∈ O, ∃ k : ℕ, nrd x = k := by
    intro x hx
    rw [← SetLike.mem_coe, hO] at hx
    obtain ⟨c, rfl⟩ := hx
    exact Q.nrd_nat hn c
  have he := unitsEquivNrdOne O hstar hint
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hscale : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord Q.b x) =
      (qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℚ) := by
    intro x
    rw [Q.two_qnrd x, hn, div_one]
    rfl
  have hrep := representationNumber_two_mul_eq_ncard_nrd Q.L.G Q.L.symm Q.b Q.ofCoord_injective
    O.toAddSubgroup hO hscale 1
  rw [mul_one] at hrep
  rw [EvenQuatGram.lattice, hrep]
  rfl

end TauTrack.TernarySplit.General.QuatGlue
