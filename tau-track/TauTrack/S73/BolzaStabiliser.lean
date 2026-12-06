import TauTrack.S73.BolzaPeriod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The stabiliser of Bolza's period matrix is `GL₂(𝔽₃)`

S73 (`docs/S73-PLAN.md` §8.21). `BolzaPeriod.lean` found the period matrix `Ω` of
`(E × E, L₂)`, `E = ℂ/ℤ[√−2]`, fixed by `bolzaSymp` of order eight. Here the whole stabiliser.

**The unitary group.** `unitaryH₂ = {g ∈ GL₂(ℤ[√−2]) | g H₂ gᴴ = H₂}`: the automorphisms of
`E × E` fixing the class `L₂` (`act_realifyD_nsClassD`). `mul_H₂_iff`: equivalently
`gᴴ K g = K` for `K = H₂⁻¹`, the form on `H₁`.

**Reduction at the split prime `3 = (1 + √−2)(1 − √−2)`.** `redP : ℤ[√−2] → 𝔽₃`, `√−2 ↦ −1`.
* `reduce_injective`: if `k ≡ 1 (mod 𝔭)`, unitarity gives `k ≡ 1 (mod 𝔭̄)`, so `k ≡ 1 (mod 3)`;
  the rows of `k` are roots of `D₄` (§8.19), with coordinates in `{−1, 0, 1}` (`toD4Z_bound`),
  so `k = 1`.
* `reduce_surjective`: Mathlib writes a matrix over a field as transvections, a diagonal, and
  transvections (`Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`); each factor
  lifts (`liftT01`, …, `liftD12`).
* **`unitaryEquiv : U(H₂) ≃* GL₂(𝔽₃)`**, `card_unitaryH₂ : |U(H₂)| = 48`.

**The symplectic side.** `toSymp g = −J (Q · realify g · P) J` is the symplectic matrix whose
lattice action `M⁻ᵀ` is `g` in the basis `basisP` of §8.20 (`toSymp_gBolza = bolzaSymp`).
* `gram_realifyD`: the Riemann form pulled back by `g` is the form of `gᴴ K g`; so
  `toSymp_mem_iff`: `toSymp g ∈ Sp₄(ℤ)` iff `gᴴ K g = K`.
* `siegelNumerator_sympOf`: every `toSymp g` satisfies `AΩ + B = Ω(CΩ + D)`.
* `commute_Ws_of_fixed`, `toSymp_gOf`: conversely, `AΩ + B = Ω(CΩ + D)` is eight integer
  equations, which say that `M` commutes with `Ws = toSymp (√−2)`, and then `M = toSymp g`.
* **`mem_stabΩ_iff`: `Stab_{Sp₄(ℤ)}(Ω)` is the centraliser of `Ws`.**
* **`stabEquiv : Stab_{Sp₄(ℤ)}(Ω) ≃* GL₂(𝔽₃)`**, `card_stabΩ : |Stab(Ω)| = 48`.

Reading. By Torelli, `Aut(C) = Aut(Jac C, Θ) = Stab_{Sp₄(ℤ)}(Ω)` `[memory]`, so this is the
automorphism group of Bolza's curve `y² = x⁵ − x`, which Bolza (1887) found to be of order `48`,
`GL₂(𝔽₃)` `[memory]`; `−1` is the hyperelliptic involution and the quotient
`PGL₂(𝔽₃) ≅ S₄` is the octahedral group on the six branch points `0, ∞, ±1, ±i` `[memory]`.
`GL₂(𝔽₃)` appears because `3` splits in `ℚ(√−2)`: modulo a split prime a unitary group becomes a
general linear group. The injectivity argument is Minkowski's (finite groups of integral
matrices inject modulo `3`) `[memory]`, made explicit by the `D₄` roots.
-/

open TauTrack.S41.Wedge TauTrack.S73.GenusTwoCurve TauTrack.S73.BolzaPeriod Matrix Complex

namespace TauTrack.S73.BolzaStabiliser

local notation "𝒪" => Zsqrtd (-2)

/-! ## The unitary group of `H₂` -/

/-- `K = H₂⁻¹ = [[2, −1 + √−2], [−1 − √−2, 2]]`. -/
def K : Matrix (Fin 2) (Fin 2) 𝒪 := !![2, ⟨-1, 1⟩; ⟨-1, -1⟩, 2]

theorem H₂_mul_K : H₂ * K = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [H₂, K, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem K_mul_H₂ : K * H₂ = 1 := mul_eq_one_comm.1 H₂_mul_K

theorem det_H₂_eq_one : H₂.det = 1 := by
  ext <;> simp [H₂, hermD, φ₂, det_fin_two]

/-- **`g` preserves `H₂` (on classes) iff it preserves `K = H₂⁻¹` (on `H₁`).** -/
theorem mul_H₂_iff (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    g * H₂ * gᴴ = H₂ ↔ gᴴ * K * g = K := by
  constructor
  · intro h
    have h1 : gᴴ * (K * g * H₂) = 1 := mul_eq_one_comm.1 (by
      rw [show K * g * H₂ * gᴴ = K * (g * H₂ * gᴴ) by simp only [Matrix.mul_assoc], h,
        K_mul_H₂])
    calc gᴴ * K * g = gᴴ * (K * g * H₂) * K := by
          rw [show gᴴ * (K * g * H₂) * K = gᴴ * K * g * (H₂ * K) by
            simp only [Matrix.mul_assoc], H₂_mul_K, Matrix.mul_one]
      _ = K := by rw [h1, Matrix.one_mul]
  · intro h
    have h1 : g * (H₂ * gᴴ * K) = 1 := mul_eq_one_comm.1 (by
      rw [show H₂ * gᴴ * K * g = H₂ * (gᴴ * K * g) by simp only [Matrix.mul_assoc], h,
        H₂_mul_K])
    calc g * H₂ * gᴴ = g * (H₂ * gᴴ * K) * H₂ := by
          rw [show g * (H₂ * gᴴ * K) * H₂ = g * H₂ * gᴴ * (K * H₂) by
            simp only [Matrix.mul_assoc], K_mul_H₂, Matrix.mul_one]
      _ = H₂ := by rw [h1, Matrix.one_mul]

/-- A matrix preserving `H₂` is invertible: `N(det g) = 1`. -/
theorem isUnit_det_of_mul_H₂ {g : Matrix (Fin 2) (Fin 2) 𝒪} (h : g * H₂ * gᴴ = H₂) :
    IsUnit g.det := by
  have e := congrArg Matrix.det h
  rw [det_mul, det_mul, det_conjTranspose, det_H₂_eq_one, mul_one] at e
  exact IsUnit.of_mul_eq_one _ e

/-- **The unitary group `U(H₂)`**: automorphisms of `E × E` fixing the class `L₂`. -/
def unitaryH₂ : Subgroup (GL (Fin 2) 𝒪) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂}
  mul_mem' {g h} hg hh := by
    have hg' : (g : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂ := hg
    have hh' : (h : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (h : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂ := hh
    show ((g * h : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ *
      ((g * h : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂
    rw [Units.val_mul, conjTranspose_mul,
      show (g : Matrix (Fin 2) (Fin 2) 𝒪) * h * H₂ * ((h : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ * (g :
        Matrix (Fin 2) (Fin 2) 𝒪)ᴴ) = g * (h * H₂ * (h : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ) *
          (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ by simp only [Matrix.mul_assoc], hh', hg']
  one_mem' := by
    show ((1 : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ *
      ((1 : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂
    simp
  inv_mem' {g} hg := by
    have hg' : (g : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂ := hg
    show ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ *
      ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂
    have e : ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * (g : Matrix (Fin 2) (Fin 2) 𝒪) =
        1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ *
          ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ =
          ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) *
            ((g : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ) *
              ((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ := by rw [hg']
      _ = (((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) * (g : Matrix (Fin 2) (Fin 2) 𝒪)) *
            H₂ * (((g⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) *
              (g : Matrix (Fin 2) (Fin 2) 𝒪))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = H₂ := by rw [e]; simp

theorem mem_unitaryH₂ (g : GL (Fin 2) 𝒪) :
    g ∈ unitaryH₂ ↔
      (g : Matrix (Fin 2) (Fin 2) 𝒪) * H₂ * (g : Matrix (Fin 2) (Fin 2) 𝒪)ᴴ = H₂ := Iff.rfl

/-- `gBolza`, of order eight, lies in `U(H₂)`. -/
theorem gBolza_mem : ∃ g ∈ unitaryH₂, (g : Matrix (Fin 2) (Fin 2) 𝒪) = gBolza :=
  ⟨nonsingInvUnit gBolza (isUnit_det_of_mul_H₂ gBolza_H₂), gBolza_H₂, rfl⟩

/-! ## Reduction at the split prime `3 = (1 + √−2)(1 − √−2)` -/

/-- Reduction modulo `𝔭 = (1 + √−2)`: `√−2 ↦ −1` in `𝔽₃`. -/
def redP : 𝒪 →+* ZMod 3 := Zsqrtd.lift ⟨-1, by decide⟩

/-- Reduction modulo `𝔭̄ = (1 − √−2)`: `√−2 ↦ 1` in `𝔽₃`. -/
def redPbar : 𝒪 →+* ZMod 3 := Zsqrtd.lift ⟨1, by decide⟩

theorem redP_apply (x : 𝒪) : redP x = ((x.re - x.im : ℤ) : ZMod 3) := by
  simp [redP]
  ring

theorem redPbar_apply (x : 𝒪) : redPbar x = ((x.re + x.im : ℤ) : ZMod 3) := by
  simp [redPbar]

theorem redPbar_star (x : 𝒪) : redPbar (star x) = redP x := by
  rw [redPbar_apply, redP_apply]
  simp
  ring

theorem map_redPbar_conjTranspose (k : Matrix (Fin 2) (Fin 2) 𝒪) :
    kᴴ.map redPbar = (k.map redP)ᵀ := by
  ext i j
  simp [conjTranspose_apply, redPbar_star]

theorem dvd_of_redP {x : 𝒪} {n : ℤ} (h : redP x = (n : ZMod 3)) : (3 : ℤ) ∣ x.re - x.im - n := by
  rw [redP_apply] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub n (x.re - x.im) 3).1 h.symm

theorem dvd_of_redPbar {x : 𝒪} {n : ℤ} (h : redPbar x = (n : ZMod 3)) :
    (3 : ℤ) ∣ x.re + x.im - n := by
  rw [redPbar_apply] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub n (x.re + x.im) 3).1 h.symm

/-- **Reduction `U(H₂) → GL₂(𝔽₃)` at `𝔭`.** -/
def reduce : unitaryH₂ →* GL (Fin 2) (ZMod 3) :=
  (Units.map (redP.mapMatrix : Matrix (Fin 2) (Fin 2) 𝒪 →+* Matrix (Fin 2) (Fin 2) (ZMod 3)
    ).toMonoidHom).comp unitaryH₂.subtype

theorem coe_reduce (k : unitaryH₂) :
    (reduce k : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      ((k : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪).map redP := rfl

/-! ## Injectivity: a Minkowski argument at `3` -/

/-- `L₂ · C` as a sum of four squares (the `D₄` coordinates of §8.19). -/
theorem sum_sq_toD4Z (x : 𝒪 × 𝒪) : ∑ i, toD4Z x i ^ 2 = qL x := by
  rw [qL, pfPair_L₂_curveClassD]
  simp [Fin.sum_univ_four, toD4Z, φ₂, Zsqrtd.norm_def]
  ring

/-- A root of `D₄` has coordinates in `{−1, 0, 1}`. -/
theorem toD4Z_bound {x : 𝒪 × 𝒪} (h : qL x = 2) (i : Fin 4) :
    -1 ≤ toD4Z x i ∧ toD4Z x i ≤ 1 := by
  rw [← sum_sq_toD4Z, Fin.sum_univ_four] at h
  have h2 : toD4Z x i ^ 2 ≤ 2 := by
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (toD4Z x 0), sq_nonneg (toD4Z x 1), sq_nonneg (toD4Z x 2),
        sq_nonneg (toD4Z x 3)]
  constructor <;> nlinarith

/-- The bounds of `toD4Z_bound`, written out. -/
theorem root_bounds {p q : 𝒪} (h : qL (p, q) = 2) :
    (-1 ≤ q.im - p.im ∧ q.im - p.im ≤ 1) ∧ (-1 ≤ p.re + p.im - q.im ∧ p.re + p.im - q.im ≤ 1) ∧
      (-1 ≤ -p.re + p.im + q.re + q.im ∧ -p.re + p.im + q.re + q.im ≤ 1) ∧
        (-1 ≤ -p.im - q.re + q.im ∧ -p.im - q.re + q.im ≤ 1) :=
  ⟨toD4Z_bound h 0, toD4Z_bound h 1, toD4Z_bound h 2, toD4Z_bound h 3⟩

/-- The diagonal of `k H₂ kᴴ`: the row `(a, b)` has `L₂`-degree `qL (b, −a)`. -/
theorem re_diag (k : Matrix (Fin 2) (Fin 2) 𝒪) (i : Fin 2) :
    ((k * H₂ * kᴴ) i i).re = qL (k i 1, -k i 0) := by
  rw [qL, pfPair_L₂_curveClassD]
  fin_cases i <;>
    simp [H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Zsqrtd.norm_def] <;> ring

/-- **The kernel of reduction is trivial**: if `k ∈ U(H₂)` and `k ≡ 1 (mod 𝔭)`, then also
`k ≡ 1 (mod 𝔭̄)`, so `k ≡ 1 (mod 3)`; its rows are roots of `D₄` (coordinates in `{−1, 0, 1}`)
congruent to the unit rows, hence equal to them. -/
theorem eq_one_of_map_redP {k : Matrix (Fin 2) (Fin 2) 𝒪} (hk : k * H₂ * kᴴ = H₂)
    (h1 : k.map redP = 1) : k = 1 := by
  -- the reduction at `𝔭̄` is also trivial
  have h2 : k.map redPbar = 1 := by
    have e : (k * H₂ * kᴴ).map redPbar = H₂.map redPbar := by rw [hk]
    rw [Matrix.map_mul, Matrix.map_mul, map_redPbar_conjTranspose, h1, transpose_one,
      Matrix.mul_one] at e
    have hb : H₂.map redPbar * !![2, 0; 1, 2] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H₂, hermD, φ₂, redPbar_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
    calc k.map redPbar = k.map redPbar * H₂.map redPbar * !![2, 0; 1, 2] := by
          rw [Matrix.mul_assoc, hb, Matrix.mul_one]
      _ = 1 := by rw [e, hb]
  have p : ∀ i j, redP (k i j) = ((if i = j then 1 else 0 : ℤ) : ZMod 3) := fun i j => by
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply] at this
    rw [this]
    fin_cases i <;> fin_cases j <;> simp
  have q : ∀ i j, redPbar (k i j) = ((if i = j then 1 else 0 : ℤ) : ZMod 3) := fun i j => by
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.map_apply] at this
    rw [this]
    fin_cases i <;> fin_cases j <;> simp
  have p00 := dvd_of_redP (p 0 0)
  have p01 := dvd_of_redP (p 0 1)
  have p10 := dvd_of_redP (p 1 0)
  have p11 := dvd_of_redP (p 1 1)
  have q00 := dvd_of_redPbar (q 0 0)
  have q01 := dvd_of_redPbar (q 0 1)
  have q10 := dvd_of_redPbar (q 1 0)
  have q11 := dvd_of_redPbar (q 1 1)
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    sub_zero] at p00 p01 p10 p11 q00 q01 q10 q11
  -- the rows are roots of `D₄`
  have r0 : qL (k 0 1, -k 0 0) = 2 := by
    rw [← re_diag, hk]
    simp [H₂, hermD]
  have r1 : qL (k 1 1, -k 1 0) = 2 := by
    rw [← re_diag, hk]
    simp [H₂, hermD]
  have b0 := root_bounds r0
  have b1 := root_bounds r1
  simp only [Zsqrtd.re_neg, Zsqrtd.im_neg] at b0 b1
  ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> omega

theorem reduce_injective : Function.Injective reduce := by
  rw [injective_iff_map_eq_one]
  intro k hk
  have h1 : ((k : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪).map redP = 1 := by
    rw [← coe_reduce, hk, Units.val_one]
  exact Subtype.ext (Units.ext (eq_one_of_map_redP k.2 h1))

/-! ## Surjectivity: transvections and diagonals lift -/

/-- Reductions at `𝔭` of matrices preserving `H₂`. -/
def imgSet : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  {m | ∃ g : Matrix (Fin 2) (Fin 2) 𝒪, g * H₂ * gᴴ = H₂ ∧ g.map redP = m}

theorem one_mem_imgSet : (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ imgSet :=
  ⟨1, by simp, by simp⟩

theorem mul_mem_imgSet {m n : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hm : m ∈ imgSet)
    (hn : n ∈ imgSet) : m * n ∈ imgSet := by
  obtain ⟨g, hg, rfl⟩ := hm
  obtain ⟨h, hh, rfl⟩ := hn
  refine ⟨g * h, ?_, by rw [Matrix.map_mul]⟩
  rw [conjTranspose_mul, show g * h * H₂ * (hᴴ * gᴴ) = g * (h * H₂ * hᴴ) * gᴴ by
    simp only [Matrix.mul_assoc], hh, hg]

theorem prod_mem_imgSet (l : List (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (h : ∀ m ∈ l, m ∈ imgSet) : l.prod ∈ imgSet := by
  induction l with
  | nil => simpa using one_mem_imgSet
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_mem_imgSet (h a (by simp)) (ih fun m hm => h m (by simp [hm]))

theorem mem_imgSet_of (g : Matrix (Fin 2) (Fin 2) 𝒪) (hg : g * H₂ * gᴴ = H₂)
    {m : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hm : g.map redP = m) : m ∈ imgSet :=
  ⟨g, hg, hm⟩

/-- Lifts of `[[1, 1], [0, 1]]`, `[[1, 2], [0, 1]]`, `[[1, 0], [1, 1]]`, `[[1, 0], [2, 1]]`,
`diag(2, 1)`, `diag(1, 2)`. -/
def liftT01 : Matrix (Fin 2) (Fin 2) 𝒪 := !![⟨1, 0⟩, ⟨-1, 1⟩; ⟨1, 1⟩, ⟨-2, 0⟩]
def liftT01' : Matrix (Fin 2) (Fin 2) 𝒪 := !![⟨-2, 0⟩, ⟨1, -1⟩; ⟨-1, -1⟩, ⟨1, 0⟩]
def liftT10 : Matrix (Fin 2) (Fin 2) 𝒪 := !![⟨0, -1⟩, ⟨1, 1⟩; ⟨1, 0⟩, ⟨-1, 1⟩]
def liftT10' : Matrix (Fin 2) (Fin 2) 𝒪 := !![⟨-1, 1⟩, ⟨-1, -1⟩; ⟨-1, 0⟩, ⟨0, -1⟩]
def liftD21 : Matrix (Fin 2) (Fin 2) 𝒪 := !![⟨-1, 0⟩, 0; ⟨-1, -1⟩, ⟨1, 0⟩]
def liftD12 : Matrix (Fin 2) (Fin 2) 𝒪 := !![1, 0; ⟨1, 1⟩, ⟨-1, 0⟩]

theorem transvection_zero_one (c : ZMod 3) :
    transvection (0 : Fin 2) 1 c = !![1, c; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]

theorem transvection_one_zero (c : ZMod 3) :
    transvection (1 : Fin 2) 0 c = !![1, 0; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]

theorem toMatrix_mem_imgSet (t : TransvectionStruct (Fin 2) (ZMod 3)) :
    t.toMatrix ∈ imgSet := by
  obtain ⟨i, j, hij, c⟩ := t
  have hc : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  simp only [TransvectionStruct.toMatrix]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · show transvection (0 : Fin 2) 1 c ∈ imgSet
    rw [transvection_zero_one]
    rcases hc c with rfl | rfl | rfl
    · rw [← Matrix.one_fin_two]
      exact one_mem_imgSet
    · refine mem_imgSet_of liftT01 ?_ ?_
      · ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [liftT01, H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [liftT01, redP_apply] <;> decide
    · refine mem_imgSet_of liftT01' ?_ ?_
      · ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [liftT01', H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [liftT01', redP_apply]
        decide
  · show transvection (1 : Fin 2) 0 c ∈ imgSet
    rw [transvection_one_zero]
    rcases hc c with rfl | rfl | rfl
    · rw [← Matrix.one_fin_two]
      exact one_mem_imgSet
    · refine mem_imgSet_of liftT10 ?_ ?_
      · ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [liftT10, H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [liftT10, redP_apply]
        decide
    · refine mem_imgSet_of liftT10' ?_ ?_
      · ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [liftT10', H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [liftT10', redP_apply] <;> decide
  · exact absurd rfl hij

theorem diagonal_mem_imgSet (D : Fin 2 → ZMod 3) (hD : ∀ i, D i ≠ 0) : diagonal D ∈ imgSet := by
  have hx : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  have e : diagonal D = !![D 0, 0; 0, D 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e]
  rcases hx _ (hD 0) with h0 | h0 <;> rcases hx _ (hD 1) with h1 | h1 <;> rw [h0, h1]
  · rw [← Matrix.one_fin_two]
    exact one_mem_imgSet
  · refine mem_imgSet_of liftD12 ?_ ?_
    · ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [liftD12, H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [liftD12, redP_apply]
      decide
  · refine mem_imgSet_of liftD21 ?_ ?_
    · ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [liftD21, H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [liftD21, redP_apply]
      decide
  · refine mem_imgSet_of (-1) (by simp) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> decide

/-- **Every element of `GL₂(𝔽₃)` lifts**: write it as transvections times a diagonal
(Mathlib's `Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`) and lift each factor. -/
theorem coe_mem_imgSet (M : GL (Fin 2) (ZMod 3)) :
    (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ imgSet := by
  obtain ⟨L, L', D, hM⟩ :=
    Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (M : Matrix (Fin 2) (Fin 2) (ZMod 3))
  have hdet : (diagonal D).det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
    rw [hM, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at h
    exact h.ne_zero
  have hD : ∀ i, D i ≠ 0 := by
    rw [det_diagonal, Fin.prod_univ_two] at hdet
    intro i
    fin_cases i
    · exact left_ne_zero_of_mul hdet
    · exact right_ne_zero_of_mul hdet
  have hL : ∀ l : List (TransvectionStruct (Fin 2) (ZMod 3)),
      (l.map TransvectionStruct.toMatrix).prod ∈ imgSet := fun l =>
    prod_mem_imgSet _ fun m hm => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
      exact toMatrix_mem_imgSet t
  rw [hM]
  exact mul_mem_imgSet (mul_mem_imgSet (hL L) (diagonal_mem_imgSet D hD)) (hL L')

theorem reduce_surjective : Function.Surjective reduce := by
  intro M
  obtain ⟨g, hg, hgM⟩ := coe_mem_imgSet M
  exact ⟨⟨nonsingInvUnit g (isUnit_det_of_mul_H₂ hg), hg⟩, Units.ext hgM⟩

/-- **`U(H₂) ≅ GL₂(𝔽₃)`**, by reduction at the split prime `𝔭 = (1 + √−2)` above `3`. -/
noncomputable def unitaryEquiv : unitaryH₂ ≃* GL (Fin 2) (ZMod 3) :=
  MulEquiv.ofBijective reduce ⟨reduce_injective, reduce_surjective⟩

theorem card_GL_two_three : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  rw [card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

/-- **`|U(H₂)| = 48`.** -/
theorem card_unitaryH₂ : Nat.card unitaryH₂ = 48 := by
  rw [Nat.card_congr unitaryEquiv.toEquiv, card_GL_two_three]

/-! ## The symplectic side -/

theorem realifyD_mul {d : ℤ} (g h : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) :
    realifyD (g * h) = realifyD g * realifyD h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realifyD, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

theorem realifyD_one {d : ℤ} : realifyD (1 : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realifyD]

/-- `g` in the symplectic basis `basisP`. -/
def latt (g : Matrix (Fin 2) (Fin 2) 𝒪) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  basisQ * realifyD g * basisP

/-- **The symplectic matrix of `g`**: `M = −J (latt g) J`, so that `M⁻ᵀ = latt g` when `latt g`
is symplectic (TauCeti's lattice action, as for `bolzaSymp`). -/
def toSymp (g : Matrix (Fin 2) (Fin 2) 𝒪) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  -(J (Fin 2) ℤ * latt g * J (Fin 2) ℤ)

theorem J_mul_J_mul {β : Type*} (X : Matrix (Fin 2 ⊕ Fin 2) β ℤ) :
    J (Fin 2) ℤ * (J (Fin 2) ℤ * X) = -X := by
  rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]

theorem basisP_mul_basisQ_mul {β : Type*} (X : Matrix (Fin 4) β ℤ) :
    basisP * (basisQ * X) = X := by
  rw [← Matrix.mul_assoc, basisP_mul_basisQ, Matrix.one_mul]

theorem basisQ_mul_basisP_mul {β : Type*} (X : Matrix (Fin 2 ⊕ Fin 2) β ℤ) :
    basisQ * (basisP * X) = X := by
  rw [← Matrix.mul_assoc, basisQ_mul_basisP, Matrix.one_mul]

theorem toSymp_mul (g h : Matrix (Fin 2) (Fin 2) 𝒪) : toSymp (g * h) = toSymp g * toSymp h := by
  simp only [toSymp, latt, realifyD_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc, J_mul_J_mul, basisP_mul_basisQ_mul]

theorem toSymp_one : toSymp 1 = 1 := by
  simp only [toSymp, latt, realifyD_one, Matrix.mul_one, basisQ_mul_basisP, J_squared, neg_neg]

theorem latt_toSymp (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    -(J (Fin 2) ℤ * toSymp g * J (Fin 2) ℤ) = latt g := by
  simp only [toSymp, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, J_mul_J_mul, J_squared,
    Matrix.mul_one]

theorem basisQ_J_basisQ : basisQᵀ * J (Fin 2) ℤ * basisQ = gramE := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisQ, J, gramE, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `latt g` is symplectic iff `realify g` preserves the Riemann form. -/
theorem latt_symplectic_iff (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    (latt g)ᵀ * J (Fin 2) ℤ * latt g = J (Fin 2) ℤ ↔
      (realifyD g)ᵀ * gramE * realifyD g = gramE := by
  have e : (latt g)ᵀ * J (Fin 2) ℤ * latt g =
      basisPᵀ * ((realifyD g)ᵀ * gramE * realifyD g) * basisP := by
    rw [latt, transpose_mul, transpose_mul, ← basisQ_J_basisQ]
    simp only [Matrix.mul_assoc]
  have back : ∀ X : Matrix (Fin 4) (Fin 4) ℤ, basisQᵀ * (basisPᵀ * X * basisP) * basisQ = X :=
    fun X => by
      rw [show basisQᵀ * (basisPᵀ * X * basisP) * basisQ =
          (basisP * basisQ)ᵀ * X * (basisP * basisQ) by simp only [transpose_mul, Matrix.mul_assoc],
        basisP_mul_basisQ, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [e]
  constructor
  · intro h
    calc (realifyD g)ᵀ * gramE * realifyD g =
          basisQᵀ * (basisPᵀ * ((realifyD g)ᵀ * gramE * realifyD g) * basisP) * basisQ :=
          (back _).symm
      _ = gramE := by rw [h, basisQ_J_basisQ]
  · intro h
    rw [h, basisP_symplectic]

/-- The alternating form of a Hermitian matrix `Y` on `ℤ[√−2]² = ℤ⁴`. -/
def gramOf (Y : Matrix (Fin 2) (Fin 2) 𝒪) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, (Y 0 0).re, -(Y 1 0).im, (Y 1 0).re;
    -(Y 0 0).re, 0, -(Y 1 0).re, -2 * (Y 1 0).im;
    (Y 1 0).im, (Y 1 0).re, 0, (Y 1 1).re;
    -(Y 1 0).re, 2 * (Y 1 0).im, -(Y 1 1).re, 0]

/-- **The Riemann form pulled back by `g` is the form of `gᴴ K g`.** -/
theorem gram_realifyD (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    (realifyD g)ᵀ * gramE * realifyD g = gramOf (gᴴ * K * g) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realifyD, gramE, gramOf, K, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      conjTranspose_apply] <;> ring

theorem gramOf_K : gramOf K = gramE := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramOf, K, gramE]

theorem K_conjTranspose : Kᴴ = K := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [K, conjTranspose_apply]

theorem conjTranspose_mul_K_mul (g : Matrix (Fin 2) (Fin 2) 𝒪) : (gᴴ * K * g)ᴴ = gᴴ * K * g := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, K_conjTranspose,
    Matrix.mul_assoc]

/-- `gramOf` is injective on Hermitian matrices. -/
theorem eq_of_gramOf_eq {Y Y' : Matrix (Fin 2) (Fin 2) 𝒪} (hY : Yᴴ = Y) (hY' : Y'ᴴ = Y')
    (h : gramOf Y = gramOf Y') : Y = Y' := by
  have e1 := congrFun (congrFun h 0) 1
  have e2 := congrFun (congrFun h 2) 3
  have e3 := congrFun (congrFun h 0) 3
  have e4 := congrFun (congrFun h 2) 0
  simp [gramOf] at e1 e2 e3 e4
  have s00 := congrArg Zsqrtd.im (congrFun (congrFun hY 0) 0)
  have s11 := congrArg Zsqrtd.im (congrFun (congrFun hY 1) 1)
  have s01 := congrFun (congrFun hY 0) 1
  have t00 := congrArg Zsqrtd.im (congrFun (congrFun hY' 0) 0)
  have t11 := congrArg Zsqrtd.im (congrFun (congrFun hY' 1) 1)
  have t01 := congrFun (congrFun hY' 0) 1
  simp [conjTranspose_apply] at s00 s11 t00 t11
  simp only [conjTranspose_apply] at s01 t01
  have h00 : Y 0 0 = Y' 0 0 := Zsqrtd.ext e1 (by omega)
  have h11 : Y 1 1 = Y' 1 1 := Zsqrtd.ext e2 (by omega)
  have h10 : Y 1 0 = Y' 1 0 := Zsqrtd.ext e3 e4
  have h01 : Y 0 1 = Y' 0 1 := by rw [← s01, ← t01, h10]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> assumption

theorem latt_mem_iff (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    latt g ∈ symplecticGroup (Fin 2) ℤ ↔ gᴴ * K * g = K := by
  rw [SymplecticGroup.mem_iff', latt_symplectic_iff, gram_realifyD, ← gramOf_K]
  exact ⟨eq_of_gramOf_eq (conjTranspose_mul_K_mul g) K_conjTranspose, fun h => by rw [h]⟩

/-- **`toSymp g` is symplectic iff `g` preserves `K`, i.e. `g ∈ U(H₂)`.** -/
theorem toSymp_mem_iff (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    toSymp g ∈ symplecticGroup (Fin 2) ℤ ↔ gᴴ * K * g = K := by
  rw [← latt_mem_iff]
  have hJ := SymplecticGroup.J_mem (Fin 2) ℤ
  constructor
  · intro h
    rw [← latt_toSymp]
    exact SymplecticGroup.neg_mem (mul_mem (mul_mem hJ h) hJ)
  · intro h
    exact SymplecticGroup.neg_mem (mul_mem (mul_mem hJ h) hJ)

/-! ## The fixed-point equation -/

/-- `toSymp g` in coordinates `g = [[a₁ + a₂√−2, b₁ + b₂√−2], [c₁ + c₂√−2, d₁ + d₂√−2]]`. -/
def sympOf (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks
    !![a₁ + b₁ - c₂ - d₂, 2 * a₂ + b₁ + c₁ - d₂;
      -a₁ - b₁ + c₁ + c₂ + d₁ + d₂, -2 * a₂ - b₁ - c₁ + 2 * c₂ + d₁ + d₂]
    !![-a₁ + 2 * a₂ + 2 * b₂ + c₁ + c₂ + d₁, -a₁ + 2 * b₂ + c₂ + d₁;
      a₁ - 2 * a₂ - 2 * b₂ - 2 * c₁ + c₂ - d₁ + 2 * d₂, a₁ - 2 * b₂ - c₁ - c₂ - d₁ + 2 * d₂]
    !![a₁ - a₂ + b₁ - b₂ - c₁ - c₂ - d₁ - d₂, a₁ + 2 * a₂ + b₁ - b₂ + c₁ - 2 * c₂ - d₁ - d₂;
      -a₁ + a₂ - b₁ + b₂ + c₁ + d₁, -a₁ - 2 * a₂ - b₁ + b₂ + 2 * c₂ + d₁]
    !![3 * a₂ + b₁ + 2 * b₂ + 2 * c₁ - c₂ + d₁ - 2 * d₂,
        -a₁ + a₂ + b₁ + 2 * b₂ + c₁ + c₂ + d₁ - 2 * d₂;
      -3 * a₂ - b₁ - 2 * b₂ - c₁ + 2 * c₂ + 2 * d₂, a₁ - a₂ - b₁ - 2 * b₂ - c₁ + 2 * d₂]

theorem toSymp_eq (g : Matrix (Fin 2) (Fin 2) 𝒪) :
    toSymp g = sympOf (g 0 0).re (g 0 0).im (g 0 1).re (g 0 1).im (g 1 0).re (g 1 0).im
      (g 1 1).re (g 1 1).im := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [toSymp, latt, sympOf, basisQ, basisP, realifyD, J, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

theorem toSymp_gBolza : toSymp gBolza = bolzaSymp := by
  rw [toSymp_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sympOf, gBolza, bolzaSymp]

/-- **Every `toSymp g` satisfies `AΩ + B = Ω(CΩ + D)`**: `√−2` acts on `ℂ²` as the scalar `ω`. -/
theorem siegelNumerator_sympOf (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ) :
    TauCeti.siegelNumerator (sympOf a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) Ω =
      Ω * TauCeti.siegelFactor (sympOf a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.siegelNumerator, TauCeti.siegelFactor, sympOf, Ω, Matrix.mul_apply,
      Fin.sum_univ_two]
  · linear_combination
      (-(a₁ : ℂ) - b₁ + b₂ + 2 * c₂ + d₁ + 2 * d₂) / 3 * ω_sq
  · linear_combination
      (-(a₁ : ℂ) - a₂ - b₁ + b₂ - c₁ + 2 * c₂ + d₁ + 2 * d₂) / 3 * ω_sq
  · linear_combination ((a₁ : ℂ) + b₁ - b₂ - c₁ - d₁ + d₂) / 3 * ω_sq
  · linear_combination ((a₁ : ℂ) + a₂ + b₁ - b₂ - c₁ - c₂ - d₁ + d₂) / 3 * ω_sq

/-- **`toSymp g` fixes `Ω` whenever it is symplectic.** -/
theorem siegelAction_toSymp {g : Matrix (Fin 2) (Fin 2) 𝒪}
    (hg : toSymp g ∈ symplecticGroup (Fin 2) ℤ) : TauCeti.siegelAction (toSymp g) Ω = Ω := by
  rw [TauCeti.siegelAction, toSymp_eq, siegelNumerator_sympOf, ← toSymp_eq]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ (TauCeti.isUnit_det_siegelFactor hg Ω_mem)

/-- `x + ωy = 0` with `x, y ∈ ℤ` forces `x = y = 0`. -/
theorem eq_zero_of_add_ω_mul {x y : ℤ} (h : (x : ℂ) + ω * y = 0) : x = 0 ∧ y = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [ω_re, ω_im] at h1 h2
  exact ⟨h1, h2⟩

/-- **The matrix over `ℤ[√−2]` of an integral block matrix**: the coordinates of its lattice
map `P (−J M J) Q`. A left inverse of `toSymp` (`gOf_toSymp`). -/
def gOf (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) 𝒪 :=
  !![⟨M (.inl 0) (.inl 0) - M (.inl 0) (.inl 1) + M (.inl 0) (.inr 0) - M (.inl 0) (.inr 1) -
      M (.inr 0) (.inl 0) + M (.inr 0) (.inl 1) - M (.inr 0) (.inr 0) + M (.inr 0) (.inr 1) -
      M (.inr 1) (.inl 0) + M (.inr 1) (.inl 1) - M (.inr 1) (.inr 0) + M (.inr 1) (.inr 1),
      -M (.inl 1) (.inl 0) + M (.inl 1) (.inl 1) - M (.inl 1) (.inr 0) + M (.inl 1) (.inr 1) -
      M (.inr 0) (.inl 0) + M (.inr 0) (.inl 1) - M (.inr 0) (.inr 0) + M (.inr 0) (.inr 1)⟩,
    ⟨M (.inl 0) (.inl 1) - M (.inl 0) (.inr 0) + M (.inl 0) (.inr 1) - M (.inr 0) (.inl 1) +
      M (.inr 0) (.inr 0) - M (.inr 0) (.inr 1) - M (.inr 1) (.inl 1) + M (.inr 1) (.inr 0) -
      M (.inr 1) (.inr 1),
      -M (.inl 1) (.inl 1) + M (.inl 1) (.inr 0) - M (.inl 1) (.inr 1) - M (.inr 0) (.inl 1) +
      M (.inr 0) (.inr 0) - M (.inr 0) (.inr 1)⟩;
    ⟨M (.inl 0) (.inl 0) - M (.inl 0) (.inl 1) + M (.inl 0) (.inr 0) - M (.inl 0) (.inr 1) +
      M (.inl 1) (.inl 0) - M (.inl 1) (.inl 1) + M (.inl 1) (.inr 0) - M (.inl 1) (.inr 1),
      -M (.inr 0) (.inl 0) + M (.inr 0) (.inl 1) - M (.inr 0) (.inr 0) + M (.inr 0) (.inr 1) -
      M (.inr 1) (.inl 0) + M (.inr 1) (.inl 1) - M (.inr 1) (.inr 0) + M (.inr 1) (.inr 1)⟩,
    ⟨M (.inl 0) (.inl 1) - M (.inl 0) (.inr 0) + M (.inl 0) (.inr 1) + M (.inl 1) (.inl 1) -
      M (.inl 1) (.inr 0) + M (.inl 1) (.inr 1),
      -M (.inr 0) (.inl 1) + M (.inr 0) (.inr 0) - M (.inr 0) (.inr 1) - M (.inr 1) (.inl 1) +
      M (.inr 1) (.inr 0) - M (.inr 1) (.inr 1)⟩]

theorem gOf_toSymp (g : Matrix (Fin 2) (Fin 2) 𝒪) : gOf (toSymp g) = g := by
  rw [toSymp_eq]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [gOf, sympOf] <;> ring

/-- **`√−2` in the symplectic basis**: `Ws = toSymp (√−2 · 1)`. -/
def Ws : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := toSymp omegaD

theorem Ws_eq :
    Ws = fromBlocks !![-1, 1; 1, -1] !![2, 0; 0, 2] !![-2, 1; 1, -2] !![1, -1; -1, 1] := by
  rw [Ws, toSymp_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sympOf, omegaD]

theorem Ws_mul_Ws : Ws * Ws = -2 := by
  rw [Ws_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, ofNat_apply]

/-- `toSymp g` commutes with `Ws`: `g` is `ℤ[√−2]`-linear. -/
theorem toSymp_mul_Ws (g : Matrix (Fin 2) (Fin 2) 𝒪) : toSymp g * Ws = Ws * toSymp g := by
  rw [Ws, ← toSymp_mul, ← toSymp_mul]
  congr 1
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [omegaD, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **If `AΩ + B = Ω(CΩ + D)`, then `M` commutes with `Ws`**: the four complex equations are
eight integer ones (`1` and `ω` are independent over `ℚ`). -/
theorem commute_Ws_of_fixed {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (h : TauCeti.siegelNumerator M Ω = Ω * TauCeti.siegelFactor M Ω) : M * Ws = Ws * M := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [TauCeti.siegelNumerator, TauCeti.siegelFactor, Ω, Matrix.mul_apply, Fin.sum_univ_two,
    toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] at e00 e01 e10 e11
  obtain ⟨k1, k2⟩ := eq_zero_of_add_ω_mul
    (x := 3 * M (.inl 0) (.inl 0) - 3 * M (.inl 0) (.inl 1) + 9 * M (.inl 0) (.inr 0) +
      7 * M (.inr 0) (.inl 0) + 5 * M (.inr 0) (.inl 1) - 3 * M (.inr 0) (.inr 0) +
      5 * M (.inr 1) (.inl 0) + M (.inr 1) (.inl 1) + 3 * M (.inr 1) (.inr 0))
    (y := 6 * M (.inl 0) (.inl 0) + 3 * M (.inl 0) (.inl 1) - 4 * M (.inr 0) (.inl 0) +
      M (.inr 0) (.inl 1) - 6 * M (.inr 0) (.inr 0) + M (.inr 1) (.inl 0) +
      2 * M (.inr 1) (.inl 1) - 3 * M (.inr 1) (.inr 0))
    (by push_cast; linear_combination 9 * e00 - (-4 * (M (.inr 0) (.inl 0) : ℂ) -
      2 * (M (.inr 0) (.inl 1) : ℂ) - 2 * (M (.inr 1) (.inl 0) : ℂ) -
      (M (.inr 1) (.inl 1) : ℂ)) * ω_sq)
  obtain ⟨k3, k4⟩ := eq_zero_of_add_ω_mul
    (x := -3 * M (.inl 0) (.inl 0) + 3 * M (.inl 0) (.inl 1) + 9 * M (.inl 0) (.inr 1) +
      5 * M (.inr 0) (.inl 0) + 7 * M (.inr 0) (.inl 1) - 3 * M (.inr 0) (.inr 1) +
      M (.inr 1) (.inl 0) + 5 * M (.inr 1) (.inl 1) + 3 * M (.inr 1) (.inr 1))
    (y := 3 * M (.inl 0) (.inl 0) + 6 * M (.inl 0) (.inl 1) + M (.inr 0) (.inl 0) -
      4 * M (.inr 0) (.inl 1) - 6 * M (.inr 0) (.inr 1) + 2 * M (.inr 1) (.inl 0) +
      M (.inr 1) (.inl 1) - 3 * M (.inr 1) (.inr 1))
    (by push_cast; linear_combination 9 * e01 - (-2 * (M (.inr 0) (.inl 0) : ℂ) -
      4 * (M (.inr 0) (.inl 1) : ℂ) - (M (.inr 1) (.inl 0) : ℂ) -
      2 * (M (.inr 1) (.inl 1) : ℂ)) * ω_sq)
  obtain ⟨k5, k6⟩ := eq_zero_of_add_ω_mul
    (x := 3 * M (.inl 1) (.inl 0) - 3 * M (.inl 1) (.inl 1) + 9 * M (.inl 1) (.inr 0) +
      5 * M (.inr 0) (.inl 0) + M (.inr 0) (.inl 1) + 3 * M (.inr 0) (.inr 0) +
      7 * M (.inr 1) (.inl 0) + 5 * M (.inr 1) (.inl 1) - 3 * M (.inr 1) (.inr 0))
    (y := 6 * M (.inl 1) (.inl 0) + 3 * M (.inl 1) (.inl 1) + M (.inr 0) (.inl 0) +
      2 * M (.inr 0) (.inl 1) - 3 * M (.inr 0) (.inr 0) - 4 * M (.inr 1) (.inl 0) +
      M (.inr 1) (.inl 1) - 6 * M (.inr 1) (.inr 0))
    (by push_cast; linear_combination 9 * e10 - (-2 * (M (.inr 0) (.inl 0) : ℂ) -
      (M (.inr 0) (.inl 1) : ℂ) - 4 * (M (.inr 1) (.inl 0) : ℂ) -
      2 * (M (.inr 1) (.inl 1) : ℂ)) * ω_sq)
  obtain ⟨k7, k8⟩ := eq_zero_of_add_ω_mul
    (x := -3 * M (.inl 1) (.inl 0) + 3 * M (.inl 1) (.inl 1) + 9 * M (.inl 1) (.inr 1) +
      M (.inr 0) (.inl 0) + 5 * M (.inr 0) (.inl 1) + 3 * M (.inr 0) (.inr 1) +
      5 * M (.inr 1) (.inl 0) + 7 * M (.inr 1) (.inl 1) - 3 * M (.inr 1) (.inr 1))
    (y := 3 * M (.inl 1) (.inl 0) + 6 * M (.inl 1) (.inl 1) + 2 * M (.inr 0) (.inl 0) +
      M (.inr 0) (.inl 1) - 3 * M (.inr 0) (.inr 1) + M (.inr 1) (.inl 0) -
      4 * M (.inr 1) (.inl 1) - 6 * M (.inr 1) (.inr 1))
    (by push_cast; linear_combination 9 * e11 - (-(M (.inr 0) (.inl 0) : ℂ) -
      2 * (M (.inr 0) (.inl 1) : ℂ) - 2 * (M (.inr 1) (.inl 0) : ℂ) -
      4 * (M (.inr 1) (.inl 1) : ℂ)) * ω_sq)
  clear e00 e01 e10 e11 h
  rw [Ws_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    apply mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0)
  · linear_combination -2 * k1 + 2 * k2 + k3 - k4 - 2 * k6 + k8
  · linear_combination k1 - k2 - 2 * k3 + 2 * k4 + k6 - 2 * k8
  · linear_combination -2 * k2 + k4 - 2 * k5 + 2 * k6 + k7 - k8
  · linear_combination k2 - 2 * k4 + k5 - k6 - 2 * k7 + 2 * k8
  · linear_combination 2 * k1 + k2 - k3 + k4 - k5 + k6 - k8
  · linear_combination -k1 + k2 + 2 * k3 + k4 - k6 - k7 + k8
  · linear_combination -k1 + k2 - k4 + 2 * k5 + k6 - k7 + k8
  · linear_combination -k2 - k3 + k4 - k5 + k6 + 2 * k7 + k8
  · linear_combination 4 * k2 - 2 * k4 - 2 * k6 + k8
  · linear_combination -2 * k2 + 4 * k4 + k6 - 2 * k8
  · linear_combination -2 * k2 + k4 + 4 * k6 - 2 * k8
  · linear_combination k2 - 2 * k4 - 2 * k6 + 4 * k8
  · linear_combination 2 * k1 - 2 * k2 + 2 * k4 - k5 + k6 - k8
  · linear_combination 2 * k2 + 2 * k3 - 2 * k4 - k6 - k7 + k8
  · linear_combination -k1 + k2 - k4 + 2 * k5 - 2 * k6 + 2 * k8
  · linear_combination -k2 - k3 + k4 + 2 * k6 + 2 * k7 - 2 * k8

/-- **A matrix commuting with `Ws` is `toSymp` of a matrix over `ℤ[√−2]`.** -/
theorem toSymp_gOf {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ} (h : M * Ws = Ws * M) :
    toSymp (gOf M) = M := by
  rw [Ws_eq] at h
  have c := fun i j => congrFun (congrFun h i) j
  have c00 := c (.inl 0) (.inl 0)
  have c01 := c (.inl 0) (.inl 1)
  have c02 := c (.inl 0) (.inr 0)
  have c03 := c (.inl 0) (.inr 1)
  have c10 := c (.inl 1) (.inl 0)
  have c11 := c (.inl 1) (.inl 1)
  have c12 := c (.inl 1) (.inr 0)
  have c13 := c (.inl 1) (.inr 1)
  have c20 := c (.inr 0) (.inl 0)
  have c21 := c (.inr 0) (.inl 1)
  have c22 := c (.inr 0) (.inr 0)
  have c23 := c (.inr 0) (.inr 1)
  have c30 := c (.inr 1) (.inl 0)
  have c31 := c (.inr 1) (.inl 1)
  have c32 := c (.inr 1) (.inr 0)
  have c33 := c (.inr 1) (.inr 1)
  clear c h
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one] at *
  rw [toSymp_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [gOf, sympOf] <;> omega

/-! ## The stabiliser of `Ω` in `Sp₄(ℤ)` -/

/-- **The stabiliser of `Ω`** in `Sp₄(ℤ)`. -/
def stabΩ : Subgroup (symplecticGroup (Fin 2) ℤ) where
  carrier := {M | TauCeti.siegelAction (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω}
  mul_mem' {M N} hM hN := by
    have hM' : TauCeti.siegelAction (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω := hM
    have hN' : TauCeti.siegelAction (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω := hN
    show TauCeti.siegelAction ((M * N : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω
    rw [Submonoid.coe_mul, TauCeti.siegelAction_mul N.2 Ω_mem, hN', hM']
  one_mem' := by
    show TauCeti.siegelAction ((1 : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω
    rw [OneMemClass.coe_one]
    exact TauCeti.siegelAction_one Ω
  inv_mem' {M} hM := by
    have hM' : TauCeti.siegelAction (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω := hM
    show TauCeti.siegelAction ((M⁻¹ : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω = Ω
    calc TauCeti.siegelAction ((M⁻¹ : symplecticGroup (Fin 2) ℤ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω =
          TauCeti.siegelAction ((M⁻¹ : symplecticGroup (Fin 2) ℤ) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
            (TauCeti.siegelAction (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω) := by
          rw [hM']
      _ = TauCeti.siegelAction ((M⁻¹ * M : symplecticGroup (Fin 2) ℤ) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) Ω := by
          rw [Submonoid.coe_mul, TauCeti.siegelAction_mul M.2 Ω_mem]
      _ = Ω := by
          rw [inv_mul_cancel, OneMemClass.coe_one]
          exact TauCeti.siegelAction_one Ω

/-- A fixed matrix satisfies `AΩ + B = Ω(CΩ + D)`. -/
theorem siegelNumerator_eq_of_fixed {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (hM : M ∈ symplecticGroup (Fin 2) ℤ) (h : TauCeti.siegelAction M Ω = Ω) :
    TauCeti.siegelNumerator M Ω = Ω * TauCeti.siegelFactor M Ω := by
  have hu := TauCeti.isUnit_det_siegelFactor hM Ω_mem
  calc TauCeti.siegelNumerator M Ω =
        TauCeti.siegelNumerator M Ω * (TauCeti.siegelFactor M Ω)⁻¹ * TauCeti.siegelFactor M Ω :=
        (Matrix.nonsing_inv_mul_cancel_right _ _ hu).symm
    _ = Ω * TauCeti.siegelFactor M Ω := by rw [← TauCeti.siegelAction_def, h]

/-- **`Stab(Ω)` is the centraliser of `√−2`**: a symplectic `M` fixes `Ω` iff it commutes
with `Ws`. -/
theorem mem_stabΩ_iff (M : symplecticGroup (Fin 2) ℤ) :
    M ∈ stabΩ ↔ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * Ws = Ws * M := by
  constructor
  · intro h
    exact commute_Ws_of_fixed (siegelNumerator_eq_of_fixed M.2 h)
  · intro h
    have e := toSymp_gOf h
    have hM : toSymp (gOf (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)) ∈
        symplecticGroup (Fin 2) ℤ := by
      rw [e]
      exact M.2
    have hfix := siegelAction_toSymp hM
    rw [e] at hfix
    exact hfix

/-- `U(H₂) → Sp₄(ℤ)`, `g ↦ toSymp g`. -/
def toSympHom : unitaryH₂ →* symplecticGroup (Fin 2) ℤ where
  toFun g := ⟨toSymp ((g : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪),
    (toSymp_mem_iff _).2 ((mul_H₂_iff _).1 g.2)⟩
  map_one' := Subtype.ext (by simp [toSymp_one])
  map_mul' g h := Subtype.ext (by simp [toSymp_mul])

/-- **`U(H₂) → Stab(Ω)`.** -/
def toStab : unitaryH₂ →* stabΩ :=
  toSympHom.codRestrict stabΩ fun g => siegelAction_toSymp (toSympHom g).2

theorem toStab_injective : Function.Injective toStab := by
  intro g h hgh
  have e : toSymp ((g : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) =
      toSymp ((h : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪) :=
    congrArg (fun x : stabΩ => ((x : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)) hgh
  have e' := congrArg gOf e
  rw [gOf_toSymp, gOf_toSymp] at e'
  exact Subtype.ext (Units.ext e')

theorem toStab_surjective : Function.Surjective toStab := by
  rintro ⟨⟨M, hM⟩, hfix⟩
  have hc := (mem_stabΩ_iff ⟨M, hM⟩).1 hfix
  have hg : toSymp (gOf M) = M := toSymp_gOf hc
  have hK : (gOf M)ᴴ * K * gOf M = K := (toSymp_mem_iff _).1 (by rw [hg]; exact hM)
  have hH := (mul_H₂_iff _).2 hK
  exact ⟨⟨nonsingInvUnit (gOf M) (isUnit_det_of_mul_H₂ hH), hH⟩, Subtype.ext (Subtype.ext hg)⟩

/-- **`U(H₂) ≅ Stab(Ω)`.** -/
noncomputable def unitaryEquivStab : unitaryH₂ ≃* stabΩ :=
  MulEquiv.ofBijective toStab ⟨toStab_injective, toStab_surjective⟩

/-- **The stabiliser of Bolza's period matrix in `Sp₄(ℤ)` is `GL₂(𝔽₃)`.** -/
noncomputable def stabEquiv : stabΩ ≃* GL (Fin 2) (ZMod 3) :=
  unitaryEquivStab.symm.trans unitaryEquiv

/-- **`|Stab_{Sp₄(ℤ)}(Ω)| = 48`.** -/
theorem card_stabΩ : Nat.card stabΩ = 48 := by
  rw [Nat.card_congr stabEquiv.toEquiv, card_GL_two_three]

/-- `bolzaSymp` (§8.20) is the image of `gBolza`. -/
theorem bolzaSymp_mem_stabΩ : ⟨bolzaSymp, bolzaSymp_mem⟩ ∈ stabΩ := siegelAction_bolzaSymp

end TauTrack.S73.BolzaStabiliser
