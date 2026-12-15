import TauTrack.BSDLadder.KroneckerTheta
import TauTrack.GrossZagier.PrimeLevelDuality.Level@t@
import TauTrack.GrossZagier.Brandt37
import TauTrack.TernarySplit.BrandtTheta
import TauTrack.TernarySplit.BrandtTables

/-!
# Level @t@: the Brandt system of the theta series

`@t@ ≡ 1 (mod 12)`, so the @h@ classes of left ideals `I_0, …, I_@hm1@` of a maximal order of
`B_{@t@,∞}` all have unit groups `{±1}` (`w_j = 1`, `Σ 1/w_j = @mass@`). The lattices are the
corpus Gram matrices `PrimeLevelDuality.Level@t@.g i j` of `I_i⁻¹ I_j`; `lat@t@ i j` takes
`g (min i j) (max i j)`, so `r_ij = r_ji` holds by definition.

* `agree@t@_i_j`: the theta series of `g i j` to `q^@M@` (Sturm's bound is `@bound@`), from one
  packed histogram each (`Kronecker.agree_thetaZ_of_boxPow`).
* `two_dvd_r2_@t@`: **`2 ∣ r_ij(2m)` for `m ≠ 0`**, the parity of the shells under `x ↦ −x`
  (`GrossZagier.even_representationNumber`): integrality needs no quaternion orders here.
* `rowCheck@t@`, `commCheck@t@`: every row of `Θ` is `−(1/24)(E₂(z) − @t@ E₂(@t@z))`, and
  `B(@m0@) Θ = Θ B(@m0@)`, to Sturm's bound.
* `cyclic@t@`: `e_@v@` is a cyclic vector of `B(@m0@)` (Krylov certificate modulo @p@).
* `brandtTheta@t@ : CauchyDirichlet.BrandtSystem (Fin @h@) ℕ`: **the theta-series Brandt matrices
  `B(m)_ij = r_ij(2m)/2` of level @t@ form a Brandt system for every `m`**, with degree
  `σ₁⁽@t@⁾(m)`; `brandtTheta@t@_B_two`: `B(@m0@) = @mat@`; `brandtTheta@t@_mem_span`: every `B(m)`
  is a polynomial in `B(@m0@)`; `brandtTheta@t@_mass`: `Σ 1/w_i = @mass@`.

Classical links (recalled): H. Brandt (1943); M. Eichler, *Über die Darstellbarkeit von
Modulformen durch Thetareihen* (1955); A. Pizer, *An algorithm for computing modular forms on
`Γ₀(N)`* (1980); B. Gross, *Heights and the special values of L-series* (1987), §1–§2;
J. Sturm, *On the congruence of modular forms* (1987). The construction is
`ThetaBrandt.ThetaBrandtData.toBrandtSystem`, as at level 389. No novelty is claimed.

@hdr@
-/

open Matrix
open scoped ArithmeticFunction.sigma

namespace TauTrack.TernarySplit.Brandt@t@

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.BSDLadder.Kronecker
open TauTrack.GrossZagier.PrimeLevelDuality.Level@t@ (g @gnames@)
open TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.BrandtTables
open TauTrack.TernarySplit.BrandtCyclic

/-! ## Theta series to Sturm's bound -/
@tables@
/-! ## The lattices -/

/-- The lattice of the pair `(i, j)`: `I_i⁻¹ I_j` for `i ≤ j`, `I_j⁻¹ I_i` otherwise. -/
def lat@t@ (i j : Fin @h@) : EvenQuatGram @t@ := if i ≤ j then g i j else g j i

theorem lat@t@_comm (i j : Fin @h@) : lat@t@ i j = lat@t@ j i := by
  unfold lat@t@
  split_ifs with h₁ h₂ h₂
  · rw [le_antisymm h₁ h₂]
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

def shUp@t@ : Fin @h@ → Fin @h@ → List ℕ :=
  @shUp@

def shAll@t@ (i j : Fin @h@) : List ℕ := if i ≤ j then shUp@t@ i j else shUp@t@ j i

theorem agreeUp@t@ (i j : Fin @h@) (h : i ≤ j) : AgreeTo @M@ (thetaZ (g i j)) (zN (shUp@t@ i j)) := by
  fin_cases i <;> fin_cases j
@cases@
theorem agreeAll@t@ (i j : Fin @h@) : AgreeTo @M@ (thetaZ (lat@t@ i j)) (zN (shAll@t@ i j)) := by
  unfold lat@t@ shAll@t@
  split_ifs with h
  · exact agreeUp@t@ i j h
  · exact agreeUp@t@ j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ @M@`**, from the theta tables. -/
theorem r2_lat@t@ (i j : Fin @h@) {m : ℕ} (hm : m ≤ @M@) : r2 (lat@t@ i j) m = (shAll@t@ i j).getD m 0 := by
  have h := agreeAll@t@ i j m hm
  rw [coeff_thetaZ, zN] at h
  unfold r2
  exact_mod_cast h

/-! ## The theta data -/

/-- The weights: every unit group is `{±1}`. -/
def w@t@ : Fin @h@ → ℕ := fun _ ↦ 1

theorem wSys@t@_ne (j : Fin @h@) : (w@t@ j : ℚ) ≠ 0 := by simp [w@t@]

/-- **`2 ∣ r_ij(2m)` for `m ≠ 0`**: `x ↦ −x` is a fixed-point-free involution of the shell. -/
theorem two_dvd_r2_@t@ (i j : Fin @h@) {m : ℕ} (hm : m ≠ 0) : 2 ∣ r2 (lat@t@ i j) m :=
  even_iff_two_dvd.mp (TauTrack.GrossZagier.even_representationNumber (lat@t@ i j).lattice
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm)))

/-- **The theta data at level @t@.** -/
noncomputable def thetaData@t@ : ThetaBrandtData @t@ (Fin @h@) where
  L := lat@t@
  w := w@t@
  w_pos _ := Nat.one_pos
  r2_symm i j m := by rw [lat@t@_comm]
  dvd i j _ hm := by simpa [w@t@] using two_dvd_r2_@t@ i j hm

/-! ## The finite data -/

/-- The sparse rows of `B(@m0@)`. -/
def b2sp@t@ : Fin @h@ → List (Fin @h@ × ℕ) := @b2sp@

theorem b2Check@t@ : ∀ i k : Fin @h@, (shAll@t@ i k).getD @m0@ 0 = 2 * w@t@ k * sparse (b2sp@t@ i) k := by
  decide +kernel

def rowWt@t@ : List (Fin @h@ × ℕ) := @rowWt@

theorem rowWtCheck@t@ : ∀ j : Fin @h@, sparse rowWt@t@ j * w@t@ j = 1 := by
  decide +kernel

def rowRhs@t@ : List ℕ := @rowRhs@

theorem sigmaCheck@t@ : ∀ m < @bound@, rowRhs@t@.getD m 0 = if m = 0 then @eis0@ else 2 * σ 1 m := by
  decide +kernel

theorem rowList@t@ : ∀ i : Fin @h@, combL rowWt@t@ (fun j ↦ shAll@t@ i j) = rowRhs@t@ := by
  decide +kernel

theorem commAll@t@ : ∀ i j : Fin @h@,
    combL (b2sp@t@ i) (fun k ↦ shAll@t@ k j) = combL (b2sp@t@ j) (fun k ↦ shAll@t@ k i) := by
  decide +kernel

def kry@t@ : Matrix (Fin @h@) (Fin @h@) ℤ := @kry@

theorem kry0_@t@ : ∀ i : Fin @h@, kry@t@ i 0 = if i = @v@ then 1 else 0 := by
  decide +kernel

theorem krySucc@t@ : ∀ k : Fin @hm1@, ∀ i : Fin @h@,
    kry@t@ i k.succ = ((b2sp@t@ i).map fun q ↦ (q.2 : ℤ) * kry@t@ q.1 k.castSucc).sum := by
  decide +kernel

def kryC@t@ : Fin @h@ → Fin @h@ → ℤ := @kryC@

theorem kryCert@t@ : ∀ a j : Fin @h@,
    (∑ l : Fin @h@, kryC@t@ a l * kry@t@ l j - if a = j then 1 else 0) % @p@ = 0 := by
  decide +kernel

/-! ## The checks -/

theorem bQ_two@t@ (i k : Fin @h@) : thetaData@t@.bQ @m0@ i k = sparse (b2sp@t@ i) k := by
  have h := b2Check@t@ i k
  have hw := wSys@t@_ne k
  show (r2 (lat@t@ i k) @m0@ : ℚ) / (2 * w@t@ k) = _
  rw [r2_lat@t@ i k (by norm_num), h]
  push_cast
  field_simp

/-- **Every row of `Θ` is the Eisenstein series to Sturm's bound.** -/
theorem rowCheck@t@ : thetaData@t@.RowCheck := by
  intro i m hm
  have hm' : m < @bound@ := hm
  have e1 : ∑ j, thetaData@t@.bQ m i j =
      (∑ j, (sparse rowWt@t@ j : ℚ) * ((shAll@t@ i j).getD m 0 : ℚ)) / (2 * 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : ((sparse rowWt@t@ j : ℕ) : ℚ) * w@t@ j = 1 := by exact_mod_cast rowWtCheck@t@ j
    have hs : (sparse rowWt@t@ j : ℚ) = 1 / w@t@ j := by rw [eq_div_iff (wSys@t@_ne j), hw]
    show (r2 (lat@t@ i j) m : ℚ) / (2 * w@t@ j) = _
    rw [r2_lat@t@ i j (by omega), hs]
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

/-- **`B(@m0@) Θ = Θ B(@m0@)` to Sturm's bound.** -/
theorem commCheck@t@ : thetaData@t@.CommCheck @m0@ := by
  intro i j m hm
  have hm' : m ≤ @M@ := by have : m < @bound@ := hm; omega
  simp only [bQ_two@t@]
  change ∑ k, (sparse (b2sp@t@ i) k : ℚ) * (r2 (lat@t@ k j) m : ℚ) =
    ∑ k, (sparse (b2sp@t@ j) k : ℚ) * (r2 (lat@t@ k i) m : ℚ)
  simp only [r2_lat@t@ _ _ hm']
  rw [sum_sparse_mul, sum_sparse_mul]
  have h := congrArg (fun l ↦ ((l.getD m 0 : ℕ) : ℚ)) (commAll@t@ i j)
  simp only [getD_combL, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul] at h
  exact h

/-- `B(@m0@)` as an integer matrix. -/
def b2Z@t@ : Matrix (Fin @h@) (Fin @h@) ℤ := fun i k ↦ (sparse (b2sp@t@ i) k : ℤ)

theorem b2Z@t@_eq : b2Z@t@ = @mat@ := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

/-- The cyclic vector `e_@v@`. -/
def cycVec@t@ : Fin @h@ → ℚ := fun i ↦ if i = @v@ then 1 else 0

theorem kry_eq@t@ (k i : Fin @h@) :
    kry@t@ i k = ((b2Z@t@ ^ (k : ℕ)) *ᵥ fun l ↦ if l = (@v@ : Fin @h@) then (1 : ℤ) else 0) i :=
  krylov_eq_of_succ (n := @hm1@) kry0_@t@ (fun k i ↦ by
    rw [krySucc@t@ k i]
    simp only [b2Z@t@]
    rw [sum_sparse_mul]) k i

instance : Fact (1 < @p@) := ⟨by norm_num⟩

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

/-- **The Brandt system of level @t@**: the theta-series Brandt matrices `B(m)_ij = r_ij(2m)/2` of
the @h@ ideal classes, for every `m`, with degree `σ₁⁽@t@⁾(m)`. -/
noncomputable def brandtTheta@t@ : CauchyDirichlet.BrandtSystem (Fin @h@) ℕ :=
  thetaData@t@.toBrandtSystem (by norm_num) rowCheck@t@ commCheck@t@ cyclic@t@

/-- **The matrices of `brandtTheta@t@` are the theta-series Brandt matrices** `r_ij(2m)/2`. -/
theorem brandtTheta@t@_B {m : ℕ} (hm : m ≠ 0) :
    (brandtTheta@t@.B m).map (Int.cast : ℤ → ℚ) =
      Matrix.of fun i j ↦ ((lat@t@ i j).lattice.representationNumber (2 * m) : ℚ) / 2 := by
  rw [brandtTheta@t@, ThetaBrandtData.toBrandtSystem_B_map _ hm]
  ext i j
  simp [ThetaBrandtData.bQ, thetaData@t@, w@t@, r2]

theorem brandtTheta@t@_B_zero : brandtTheta@t@.B 0 = 0 :=
  ThetaBrandtData.toBrandtSystem_B_zero _

/-- **`B(@m0@)`, explicitly.** -/
theorem brandtTheta@t@_B_two : brandtTheta@t@.B @m0@ = @mat@ := by
  rw [← b2Z@t@_eq]
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  show (brandtTheta@t@.B @m0@).map (Int.cast : ℤ → ℚ) = b2Z@t@.map Int.cast
  rw [brandtTheta@t@, ThetaBrandtData.toBrandtSystem_B_map _ (by norm_num)]
  ext i k
  rw [bQ_two@t@]
  simp [b2Z@t@]

theorem brandtTheta@t@_deg (m : ℕ) : brandtTheta@t@.deg m = sigmaN @t@ m := rfl

/-- **The mass of the listed classes**: `Σ_i 1/w_i = @mass@`, the value of Eichler's mass formula
(completeness of the classes is not proved here). -/
theorem brandtTheta@t@_mass : brandtTheta@t@.mass = @mass@ := by
  rw [brandtTheta@t@, ThetaBrandtData.toBrandtSystem_mass _ 0]
  norm_num

/-- **Every Brandt matrix is a polynomial in `B(@m0@)`** of degree below @h@. -/
theorem brandtTheta@t@_mem_span (m : ℕ) :
    ∃ c : Fin @h@ → ℚ, (brandtTheta@t@.B m).map (Int.cast : ℤ → ℚ) =
      ∑ k, c k • (b2Z@t@.map (Int.cast : ℤ → ℚ)) ^ (k : ℕ) := by
  obtain ⟨c, hc⟩ := ThetaBrandtData.toBrandtSystem_mem_span thetaData@t@ (hN := by norm_num)
    (hrow := rowCheck@t@) (hcomm := commCheck@t@) (hcyc := cyclic@t@) m
  have hb : thetaData@t@.bQ @m0@ = b2Z@t@.map (Int.cast : ℤ → ℚ) := by
    ext i k
    rw [bQ_two@t@]
    simp [b2Z@t@]
  exact ⟨c, by rw [brandtTheta@t@, hc, hb]⟩

end TauTrack.TernarySplit.Brandt@t@
