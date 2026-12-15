import TauTrack.TernarySplit.Brandt@t@SystemCommB
import TauTrack.TernarySplit.BrandtTheta
import TauTrack.TernarySplit.BrandtQuatUnits

/-!
# Level @t@: the Brandt system of the theta series

Let `O_0, …, O_@hm1@` be the maximal orders of `B_{@t@,∞}` of `Quat@t@Orders.lean` (the right orders
of the left `O_0`-ideals `I_0, …, I_@hm1@`), `L_ij = latAll@t@ i j` the lattice `I_i⁻¹ I_j` with the
form `2 nrd / n`, `r_ij(2m)` its representation numbers and `w_j = #O_j^×/2` (`w@t@`).

* `two_w_dvd_r2_@t@`: **`2 w_j ∣ r_ij(2m)` for `m ≠ 0`**: `O_j^×` (of order `2 w_j`,
  `card_units_order@t@`) acts freely by right multiplication on the shells of `I_i⁻¹ I_j`, whose
  right order is `O_j` (`rightOrder_qglueAll@t@`; `QuatGlue.card_units_dvd_rep`).
* `thetaData@t@ : ThetaBrandt.ThetaBrandtData @t@ (Fin @h@)`, with `r_ij = r_ji` from
  `latAll@t@_comm`.
* `rowCheck@t@`: every row `Σ_j θ_ij/(2 w_j)` is `−(1/24)(E₂(z) − @t@ E₂(@t@z))` to Sturm's bound
  (`rowList@t@`: `Σ_j (@c@/w_j) r_ij(2m)` is `@eis0@` at `m = 0` and `@c2@ σ₁(m)` after).
* `commCheck@t@`: `B(@m0@) Θ = Θ B(@m0@)` to Sturm's bound (`commAll@t@`).
* `cyclic@t@`: **`e_@v@` is a cyclic vector of `B(@m0@)`**: the Krylov matrix
  `[e_@v@, B(@m0@) e_@v@, …, B(@m0@)^@hm1@ e_@v@]` (`kry@t@`) has a left inverse modulo @p@ (`kryCert@t@`).
* `brandtTheta@t@ : CauchyDirichlet.BrandtSystem (Fin @h@) ℕ`: **the theta-series Brandt matrices
  at level @t@ form a Brandt system for every `m`**, with weights `w@t@` and degree
  `σ₁⁽@t@⁾(m) = Σ_{d ∣ m, @t@ ∤ d} d`; `brandtTheta@t@_B`: its matrices are `brandt@t@ m` for
  `m ≠ 0` (and `0` at `m = 0`).
* `brandtTheta@t@_mass`: `Σ 1/w_i = @mass@`; `brandtTheta@t@_mem_span`: **every `B(m)` is a
  polynomial in `B(@m0@)`** of degree below @h@.

Classical links (recalled): H. Brandt (1943) and M. Eichler, *Über die Darstellbarkeit von
Modulformen durch Thetareihen* (1955), for Brandt matrices, their theta series, their
commutativity and the mass formula; A. Pizer, *An algorithm for computing modular forms on
`Γ₀(N)`* (1980); B. Gross, *Heights and the special values of L-series* (1987), §1–§2; J. Sturm,
*On the congruence of modular forms* (1987). Here the commutativity is proved from the theta
series: Sturm's bound for `B(@m0@)` and a cyclic vector, not from the ideal theory. No novelty is
claimed.

@hdr@
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Level@t@

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Quat@t@ TauTrack.TernarySplit.Gross@t@
open TauTrack.GrossZagier.QuaternionBrandtSystem TauTrack.BSDLadder TauTrack.BSDLadder.Newform@t@
open TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.BrandtTables
open TauTrack.TernarySplit.BrandtCyclic

/-! ## Units -/

theorem wSys@t@_pos (j : Fin @h@) : 0 < w@t@ j := by
  fin_cases j <;> decide

theorem wSys@t@_ne (j : Fin @h@) : (w@t@ j : ℚ) ≠ 0 := by
  exact_mod_cast (wSys@t@_pos j).ne'

instance finite_units_order@t@ (j : Fin @h@) : Finite (order@t@ j)ˣ :=
  Nat.finite_of_card_ne_zero (by rw [card_units_order@t@]; have := wSys@t@_pos j; omega)

/-- The reduced norm is a natural number on `O_j`. -/
theorem nrd_nat_order@t@ (j : Fin @h@) : ∀ x ∈ order@t@ j, ∃ k : ℕ, nrd x = k := by
  have hl := latt_qglueAll@t@ j j
  rw [min_self, unitOrder@t@_eq] at hl
  have hO : (order@t@ j : Set B@t@) = Set.range (ofCoord (qglueAll@t@ j j).b) := by
    rw [coe_order@t@, ← hl, coe_latt]
  intro x hx
  rw [← SetLike.mem_coe, hO] at hx
  obtain ⟨y, rfl⟩ := hx
  exact (qglueAll@t@ j j).nrd_nat (qglueAll@t@_n_diag j) y

/-- The units of `O_j` have reduced norm 1. -/
theorem nrd_unit_order@t@ (j : Fin @h@) (u : (order@t@ j)ˣ) :
    nrd ((u : order@t@ j) : B@t@) = 1 :=
  (unitsEquivNrdOne (order@t@ j) (fun _ h ↦ star_mem_order@t@ j h) (nrd_nat_order@t@ j) u).2

/-- **`2 w_j ∣ r_ij(2m)` for `m ≠ 0`**: `O_j^×`, of order `2 w_j`, acts freely on the right of the
shells of `I_i⁻¹ I_j`, whose right order is `O_j`. -/
theorem two_w_dvd_r2_@t@ (i j : Fin @h@) {m : ℕ} (hm : m ≠ 0) :
    2 * w@t@ j ∣ r2 (latAll@t@ i j) m := by
  have hright : ∀ y ∈ latt (qglueAll@t@ i j).b, ∀ x ∈ order@t@ j,
      y * x ∈ latt (qglueAll@t@ i j).b := by
    intro y hy x hx
    have hx' : x ∈ {x | ∀ y ∈ latt (qglueAll@t@ i j).b, y * x ∈ latt (qglueAll@t@ i j).b} := by
      rw [rightOrder_qglueAll@t@]
      exact hx
    exact hx' y hy
  have h := (qglueAll@t@ i j).card_units_dvd_rep (order@t@ j) (nrd_unit_order@t@ j) hright hm
  rw [card_units_order@t@, qglueAll@t@_L] at h
  exact h

/-! ## The theta data -/

/-- **The theta data at level @t@**: the lattices `I_i⁻¹ I_j` and the weights `w_j`. -/
noncomputable def thetaData@t@ : ThetaBrandtData @t@ (Fin @h@) where
  L := latAll@t@
  w := w@t@
  w_pos := wSys@t@_pos
  r2_symm i j m := by rw [latAll@t@_comm]
  dvd i j _ hm := two_w_dvd_r2_@t@ i j hm

theorem r2_latAll@t@ (i j : Fin @h@) {m : ℕ} (hm : m ≤ @bound1@) :
    r2 (latAll@t@ i j) m = (shAll@t@ i j).getD m 0 := by
  have e := Gram@t@.representationNumber_eq_rep (latAll@t@ i j) (2 * m)
  push_cast at e
  rw [r2, e, rep_latAll@t@ i j hm]

/-- **The theta Brandt matrices are those of `Brandt@t@.lean`**, for every `m`. -/
theorem bQ_eq_brandt@t@ (m : ℕ) : thetaData@t@.bQ m = brandt@t@ m := by
  ext i j
  have e := Gram@t@.representationNumber_eq_rep (latAll@t@ i j) (2 * m)
  push_cast at e
  show (r2 (latAll@t@ i j) m : ℚ) / (2 * w@t@ j) = _
  rw [r2, e]
  rfl

theorem bQ_two@t@ (i k : Fin @h@) : thetaData@t@.bQ @m0@ i k = sparse (b2sp@t@ i) k := by
  have h := b2Check@t@ i k
  have hw := wSys@t@_ne k
  show (r2 (latAll@t@ i k) @m0@ : ℚ) / (2 * w@t@ k) = _
  rw [r2_latAll@t@ i k (by norm_num), h]
  push_cast
  field_simp

/-! ## Rows -/

/-- **Every row of `Θ` is the Eisenstein series to Sturm's bound.** -/
theorem rowCheck@t@ : thetaData@t@.RowCheck := by
  intro i m hm
  have hm' : m < @bound@ := hm
  have e1 : ∑ j, thetaData@t@.bQ m i j =
      (∑ j, (sparse rowWt@t@ j : ℚ) * ((shAll@t@ i j).getD m 0 : ℚ)) / (2 * @c@) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : ((sparse rowWt@t@ j : ℕ) : ℚ) * w@t@ j = @c@ := by exact_mod_cast rowWtCheck@t@ j
    have hs : (sparse rowWt@t@ j : ℚ) = @c@ / w@t@ j := by rw [eq_div_iff (wSys@t@_ne j), hw]
    show (r2 (latAll@t@ i j) m : ℚ) / (2 * w@t@ j) = _
    rw [r2_latAll@t@ i j (by omega), hs]
    ring
  rw [e1, sum_sparse_mul]
  have h2 := congrArg (fun l ↦ ((l.getD m 0 : ℕ) : ℚ)) (rowList@t@ i)
  simp only [getD_combL, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul] at h2
  rw [h2, sigmaCheck@t@ m hm', eisCoeffN]
  split_ifs with h0
  · norm_num
  · rw [sigmaN_of_lt (by omega)]
    push_cast
    ring

/-! ## Commutation -/

/-- **`B(@m0@) Θ = Θ B(@m0@)` to Sturm's bound.** -/
theorem commCheck@t@ : thetaData@t@.CommCheck @m0@ := by
  intro i j m hm
  have hm' : m ≤ @bound1@ := by have : m < @bound@ := hm; omega
  simp only [bQ_two@t@]
  change ∑ k, (sparse (b2sp@t@ i) k : ℚ) * (r2 (latAll@t@ k j) m : ℚ) =
    ∑ k, (sparse (b2sp@t@ j) k : ℚ) * (r2 (latAll@t@ k i) m : ℚ)
  simp only [r2_latAll@t@ _ _ hm']
  rw [sum_sparse_mul, sum_sparse_mul]
  have h := congrArg (fun l ↦ ((l.getD m 0 : ℕ) : ℚ)) (commAll@t@ i j)
  simp only [getD_combL, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul] at h
  exact h

/-! ## The cyclic vector -/

/-- `B(@m0@)` as an integer matrix. -/
def b2Z@t@ : Matrix (Fin @h@) (Fin @h@) ℤ := fun i k ↦ (sparse (b2sp@t@ i) k : ℤ)

/-- The cyclic vector `e_@v@`. -/
def cycVec@t@ : Fin @h@ → ℚ := fun i ↦ if i = @v@ then 1 else 0

theorem kry_eq@t@ (k i : Fin @h@) :
    kry@t@ i k = ((b2Z@t@ ^ (k : ℕ)) *ᵥ fun l ↦ if l = (@v@ : Fin @h@) then (1 : ℤ) else 0) i :=
  krylov_eq_of_succ (n := @hm1@) kry0_@t@ (fun k i ↦ by
    rw [krySucc@t@ k i]
    simp only [b2Z@t@]
    rw [sum_sparse_mul]) k i

instance : Fact (1 < @p@) := ⟨by norm_num⟩

/-- **The Krylov matrix is invertible**: `kryC@t@ · kry@t@ ≡ 1 (mod @p@)`. -/
theorem kry_det@t@ : kry@t@.det ≠ 0 :=
  det_ne_zero_of_mul_eq_one_zmod @p@ (C := kryC@t@)
    (mul_eq_one_zmod_of_forall @p@ fun i j ↦ by
      have := Int.dvd_of_emod_eq_zero (kryCert@t@ i j)
      exact_mod_cast this)

/-- **`e_@v@` is a cyclic vector of `B(@m0@)`.** -/
theorem cyclic@t@ : thetaData@t@.Cyclic @m0@ (fun k : Fin @h@ ↦ (k : ℕ)) cycVec@t@ := by
  apply span_eq_top_of_det_ne_zero
  have hb : thetaData@t@.bQ @m0@ = b2Z@t@.map (Int.cast : ℤ → ℚ) := by
    ext i k
    rw [bQ_two@t@]
    simp [b2Z@t@]
  have hv : cycVec@t@ =
      (Int.castRingHom ℚ) ∘ fun l ↦ if l = (@v@ : Fin @h@) then (1 : ℤ) else 0 := by
    funext l
    simp only [cycVec@t@, Function.comp_apply]
    split_ifs <;> simp
  have hK : (Matrix.of fun i k : Fin @h@ ↦ ((thetaData@t@.bQ @m0@ ^ (k : ℕ)) *ᵥ cycVec@t@) i) =
      kry@t@.map (Int.cast : ℤ → ℚ) := by
    ext i k
    rw [Matrix.of_apply, Matrix.map_apply, kry_eq@t@ k i, hb, hv]
    have hp : (b2Z@t@.map (Int.cast : ℤ → ℚ)) ^ (k : ℕ) =
        (b2Z@t@ ^ (k : ℕ)).map (Int.castRingHom ℚ) :=
      (map_pow (Int.castRingHom ℚ).mapMatrix b2Z@t@ k).symm
    rw [hp, ← RingHom.map_mulVec]
    rfl
  have hd : (kry@t@.map (Int.cast : ℤ → ℚ)).det = ((kry@t@.det : ℤ) : ℚ) :=
    ((Int.castRingHom ℚ).map_det kry@t@).symm
  rw [hK, hd]
  exact_mod_cast kry_det@t@

/-! ## The Brandt system -/

/-- **The Brandt system of level @t@**: the theta-series Brandt matrices
`B(m)_ij = r_ij(2m)/(2 w_j)` of the @h@ ideal classes, for every `m`, with weights `w@t@` and degree
`σ₁⁽@t@⁾(m)`. -/
noncomputable def brandtTheta@t@ : CauchyDirichlet.BrandtSystem (Fin @h@) ℕ :=
  thetaData@t@.toBrandtSystem (by norm_num) rowCheck@t@ commCheck@t@ cyclic@t@

/-- **The matrices of `brandtTheta@t@` are the Brandt matrices `brandt@t@ m`** for `m ≠ 0`. -/
theorem brandtTheta@t@_B {m : ℕ} (hm : m ≠ 0) :
    (brandtTheta@t@.B m).map (Int.cast : ℤ → ℚ) = brandt@t@ m := by
  rw [brandtTheta@t@, ThetaBrandtData.toBrandtSystem_B_map _ hm, bQ_eq_brandt@t@]

theorem brandtTheta@t@_B_zero : brandtTheta@t@.B 0 = 0 :=
  ThetaBrandtData.toBrandtSystem_B_zero _

theorem brandtTheta@t@_w : brandtTheta@t@.w = w@t@ := rfl

theorem brandtTheta@t@_deg (m : ℕ) : brandtTheta@t@.deg m = sigmaN @t@ m := rfl

/-- **The mass of the listed classes**: `Σ_i 1/w_i = @mass@`, the value of Eichler's mass formula
(completeness of the classes is not proved here). -/
theorem brandtTheta@t@_mass : brandtTheta@t@.mass = @mass@ := by
  rw [brandtTheta@t@, ThetaBrandtData.toBrandtSystem_mass _ 0]
  norm_num

/-- **Every Brandt matrix is a polynomial in `B(@m0@)`**: `B(m) = Σ_{k < @h@} c_k B(@m0@)^k`. -/
theorem brandtTheta@t@_mem_span (m : ℕ) :
    ∃ c : Fin @h@ → ℚ, (brandtTheta@t@.B m).map (Int.cast : ℤ → ℚ) =
      ∑ k, c k • brandt@t@ @m0@ ^ (k : ℕ) := by
  obtain ⟨c, hc⟩ := ThetaBrandtData.toBrandtSystem_mem_span thetaData@t@ (hN := by norm_num)
    (hrow := rowCheck@t@) (hcomm := commCheck@t@) (hcyc := cyclic@t@) m
  exact ⟨c, by rw [brandtTheta@t@, hc, bQ_eq_brandt@t@]⟩

end TauTrack.TernarySplit.Level@t@
