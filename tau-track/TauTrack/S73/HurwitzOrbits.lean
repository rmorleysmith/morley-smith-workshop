import TauTrack.S73.HurwitzClassOne

/-!
# Orbits of `Pic(R)` on optimal embeddings into the Hurwitz order (S73 route B, B5)

The Hurwitz specialisation of `S73/OptimalEmbeddingsPic.lean`. Let `𝒪` be the Hurwitz order
(`HurwitzClassOne.hurwitz`) and `π = 1 + i`, of reduced norm `2`.

* `det_mulRight`: `det(x ↦ xy) = nrd(y)²` on any `ℍ[ℚ, c₁, 0, c₃]`.
* `star_mem`, `piH`, `mem_hurwitz_iff_conj_piU`: `𝒪` is closed under conjugation, and `π`
  normalises `𝒪`.
* `exists_piH_mul`: an element of `𝒪` of even norm is `π·u` with `u ∈ 𝒪`.
* **`relIndex_om_mul_span`**: `[𝒪 : 𝒪y] = nrd(y)²` for `y ∈ 𝒪`, `y ≠ 0`, by
  `AddSubgroup.relIndex_eq_abs_det` on the `ℚ`-basis `1, i, j, ζ`.
* `RankTwo R K`: `[R : mR] = m²` for all `m > 0` (true for every quadratic order).
* **`nrd_inv_eq_one_or_two`** (the char-2 bound): for the `γ` of the generic reduction
  (`OptimalEmbeddingsPic.exists_reduce`), `m = nrd(γ⁻¹)` is `1` or `2`. Put `L = m·𝒪γ = 𝒪γ̄⁻¹`.
  Then `[𝒪 : L] = m² = [φ(R) : L ∩ φ(R)]`, so `𝒪 = φ(R) + L`, and `𝒪 → R/mR` is multiplicative.
  From `ij = −ji` and `(ij)² = −1` one gets `2 ∈ mR`, so `2/m ∈ R ⊆ 𝒪` and `m² ∣ 4`.
* **`orbit_cover`**: if `ψ = εφε⁻¹` for some `ε ∈ ℍˣ`, then `[ψ] = 𝔞·[φ]` or `[ψ] = 𝔞·[π⁻¹φπ]`
  for an invertible `𝔞`. At `m = 1`, `γ ∈ 𝒪ˣ`; at `m = 2`, `γ⁻¹ = πu` with `u ∈ 𝒪ˣ`.

This is Eichler's count of optimal embeddings at the ramified prime `2` of the Hurwitz order
(Eichler 1955; Vignéras 1980, Ch. III §5), proved here globally from class number one, the
index formula, and a computation modulo `L`.
-/

set_option linter.unusedSectionVars false

open Quaternion Submodule
open scoped nonZeroDivisors

namespace TauTrack.S73.HurwitzOrbits

open TauTrack.GrossZagier TauTrack.S73.HurwitzEmbeddings TauTrack.S73.QuaternionOrders
  TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzClassOne

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-! ## The determinant of right multiplication -/

/-- **`det(x ↦ xy) = nrd(y)²`.** -/
theorem det_mulRight {c₁ c₃ : ℚ} (y : ℍ[ℚ, c₁, 0, c₃]) :
    LinearMap.det (LinearMap.mulRight ℚ y) = nrd y ^ 2 := by
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₃)]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, LinearMap.toMatrix_apply, Matrix.submatrix,
    QuaternionAlgebra.basisOneIJK, nrd]
  have h1 : (Fin.succAbove 1 2 : Fin 4) = 3 := by decide
  have h2 : (Fin.succAbove 2 2 : Fin 4) = 3 := by decide
  have h3 : (Fin.succAbove 3 2 : Fin 4) = 2 := by decide
  simp only [h1, h2, h3, Pi.single_eq_same]
  ring

/-- The inverse of a unit is `nrd(u)⁻¹·ū`. -/
theorem coe_inv_eq {c₁ c₃ : ℚ} (u : ℍ[ℚ, c₁, 0, c₃]ˣ) :
    ((u⁻¹ : ℍ[ℚ, c₁, 0, c₃]ˣ) : ℍ[ℚ, c₁, 0, c₃]) = (nrd (u : ℍ[ℚ, c₁, 0, c₃]))⁻¹ • star ↑u := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hn := nrd_ne_zero_of_unit u
  rw [mul_smul_comm, mul_star_eq_nrd]
  ext <;> simp [hn]

/-! ## Coordinates on `𝒪` -/

theorem star_ofCoord (c : Fin 4 → ℤ) :
    star (ofCoord hurB c) = ofCoord hurB ![c 0 + c 3, -c 1, -c 2, -c 3] := by
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp <;> ring

/-- `𝒪` is closed under quaternion conjugation. -/
theorem star_mem {x : 𝐇} (hx : x ∈ hurwitz) : star x ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨_, (star_ofCoord c).symm⟩

/-- A unit of `𝒪` of norm one has its inverse in `𝒪`. -/
theorem inv_mem_of_nrd_eq_one {u : 𝐇ˣ} (hu : (u : 𝐇) ∈ hurwitz) (h1 : nrd (u : 𝐇) = 1) :
    ((u⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz := by
  rw [coe_inv_eq, h1, inv_one, one_smul]
  exact star_mem hu

/-- `π = 1 + i`. -/
def piH : 𝐇 := ⟨1, 1, 0, 0⟩

theorem piH_mem : piH ∈ hurwitz := by
  simpa [piH] using mem_hurwitz_of_int 1 1 0 0

theorem nrd_piH : nrd piH = 2 := by norm_num [nrd, piH]

/-- `π` as a unit of `ℍ`. -/
noncomputable def piU : 𝐇ˣ := mkUnit piH (by rw [nrd_piH]; norm_num)

@[simp] theorem coe_piU : (piU : 𝐇) = piH := rfl

theorem coe_piU_inv : ((piU⁻¹ : 𝐇ˣ) : 𝐇) = ⟨1 / 2, -1 / 2, 0, 0⟩ := by
  rw [coe_inv_eq, coe_piU, nrd_piH]
  ext <;> norm_num [piH]

theorem piU_inv_mul_ofCoord_mul (c : Fin 4 → ℤ) :
    ((piU⁻¹ : 𝐇ˣ) : 𝐇) * ofCoord hurB c * piH =
      ofCoord hurB ![c 0 + c 2 + c 3, c 1 + c 2 + c 3, c 2 + c 3, -2 * c 2 - c 3] := by
  rw [coe_piU_inv, ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH] <;> ring

theorem piH_mul_ofCoord_mul_inv (c : Fin 4 → ℤ) :
    piH * ofCoord hurB c * ((piU⁻¹ : 𝐇ˣ) : 𝐇) =
      ofCoord hurB ![c 0 - c 2, c 1 - c 2, -c 2 - c 3, 2 * c 2 + c 3] := by
  rw [coe_piU_inv, ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH] <;> ring

/-- **`π` normalises `𝒪`**: `x ∈ 𝒪 ↔ π⁻¹xπ ∈ 𝒪`. -/
theorem mem_hurwitz_iff_conj_piU (x : 𝐇) :
    x ∈ hurwitz ↔ ((piU⁻¹ : 𝐇ˣ) : 𝐇) * x * piH ∈ hurwitz := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (piU_inv_mul_ofCoord_mul c).symm⟩
  · rintro ⟨c, hc⟩
    have hx : x = piH * ofCoord hurB c * ((piU⁻¹ : 𝐇ˣ) : 𝐇) := by
      rw [hc, ← coe_piU]
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [hx, piH_mul_ofCoord_mul_inv]
    exact ⟨_, rfl⟩

/-- The norm on coordinates. -/
theorem nrd_ofCoord (c : Fin 4 → ℤ) :
    nrd (ofCoord hurB c) = ((c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 +
      c 3 ^ 2 : ℤ) : ℚ) := by
  rw [ofCoord_hurB, nrd]
  push_cast
  ring

theorem parity_of_even (a b c d : ZMod 2)
    (h : a ^ 2 + a * d + b ^ 2 + b * d + c ^ 2 + c * d + d ^ 2 = 0) : d = 0 ∧ a + b + c = 0 := by
  revert a b c d
  decide

/-- **An element of even norm is `π·u` with `u ∈ 𝒪`.** -/
theorem exists_piH_mul {x : 𝐇} (hx : x ∈ hurwitz) {n : ℤ} (hn : nrd x = 2 * n) :
    ∃ u ∈ hurwitz, x = piH * u := by
  obtain ⟨c, rfl⟩ := hx
  rw [nrd_ofCoord] at hn
  have hn' : c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 + c 3 ^ 2 = 2 * n := by
    exact_mod_cast hn
  have h2 := congrArg (fun t : ℤ => (t : ZMod 2)) hn'
  push_cast at h2
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h2
  obtain ⟨hd, habc⟩ := parity_of_even _ _ _ _ h2
  have hd' : (2 : ℤ) ∣ c 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hd
  have habc' : (2 : ℤ) ∣ c 0 + c 1 + c 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact habc)
  obtain ⟨k, hk⟩ := hd'
  obtain ⟨l, hl⟩ := habc'
  refine ⟨ofCoord hurB ![l + k, l - c 0, c 2 + k, -c 2], ⟨_, rfl⟩, ?_⟩
  have hk' : (c 3 : ℚ) = 2 * k := by exact_mod_cast hk
  have hl' : (c 0 : ℚ) = 2 * l - c 1 - c 2 := by
    have : c 0 = 2 * l - c 1 - c 2 := by omega
    exact_mod_cast this
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH, hk', hl'] <;> ring

/-! ## The index `[𝒪 : 𝒪y] = nrd(y)²` -/

/-- Coordinates in the basis `1, i, j, ζ`, as a `ℚ`-linear equivalence `ℚ⁴ ≃ ℍ`. -/
def hurEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] 𝐇 where
  toFun v := ⟨v 0 + v 3 / 2, v 1 + v 3 / 2, v 2 + v 3 / 2, v 3 / 2⟩
  invFun q := ![q.re - q.imK, q.imI - q.imK, q.imJ - q.imK, 2 * q.imK]
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp
    ring
  right_inv q := by ext <;> simp

/-- The `ℚ`-basis `1, i, j, ζ` of `ℍ`. -/
noncomputable def hurBasis : Module.Basis (Fin 4) ℚ 𝐇 := (Pi.basisFun ℚ (Fin 4)).map hurEquiv

theorem hurBasis_apply (i : Fin 4) : hurBasis i = hurB i := by
  fin_cases i <;> ext <;> simp [hurBasis, hurEquiv, hurB]

theorem ofCoord_eq_sum (c : Fin 4 → ℤ) : ofCoord hurB c = ∑ i, c i • hurB i := by
  simp only [ofCoord, Int.cast_smul_eq_zsmul]

theorem hurB_mem (i : Fin 4) : hurB i ∈ hurwitz := by
  refine ⟨Pi.single i 1, ?_⟩
  rw [ofCoord_eq_sum, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (by simp)]
  simp

/-- `𝒪y` as the additive span of `ζ_i·y`, for any basis `b` with `b i = ζ_i·y`. -/
theorem toAddSubgroup_om_mul_span (y : 𝐇) (b : Module.Basis (Fin 4) ℚ 𝐇)
    (hb : ∀ i, b i = hurB i * y) :
    (om hurwitz * span ℤ {y}).toAddSubgroup = AddSubgroup.closure (Set.range b) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_toAddSubgroup, mem_om_mul_span] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := mem_hurwitz.mp ho
    rw [ofCoord_eq_sum, Finset.sum_mul]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc, ← hb]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  · refine (AddSubgroup.closure_le _).mpr (Set.range_subset_iff.mpr fun i => ?_)
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, mem_om_mul_span, hb]
    exact ⟨hurB i, hurB_mem i, rfl⟩

theorem toAddSubgroup_om :
    (om hurwitz).toAddSubgroup = AddSubgroup.closure (Set.range hurBasis) := by
  rw [← toAddSubgroup_om_mul_span 1 hurBasis (fun i => by rw [mul_one, hurBasis_apply]),
    ← Submodule.one_eq_span, mul_one]

/-- Right multiplication by a unit, as a `ℚ`-linear equivalence. -/
noncomputable def mulRightEquiv (u : 𝐇ˣ) : 𝐇 ≃ₗ[ℚ] 𝐇 :=
  LinearEquiv.ofLinearMap (f := LinearMap.mulRight ℚ (u : 𝐇))
    (g := LinearMap.mulRight ℚ ((u⁻¹ : 𝐇ˣ) : 𝐇)) (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

theorem om_mul_span_le {y : 𝐇} (hy : y ∈ hurwitz) :
    (om hurwitz * span ℤ {y}).toAddSubgroup ≤ (om hurwitz).toAddSubgroup := by
  intro x hx
  rw [Submodule.mem_toAddSubgroup, mem_om_mul_span] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  exact hurwitz.mul_mem ho hy

/-- **`[𝒪 : 𝒪y] = nrd(y)²`** for a unit `y` of `ℍ` lying in `𝒪`. -/
theorem relIndex_om_mul_span (u : 𝐇ˣ) (hu : (u : 𝐇) ∈ hurwitz) :
    ((om hurwitz * span ℤ {(u : 𝐇)}).toAddSubgroup.relIndex (om hurwitz).toAddSubgroup : ℚ) =
      nrd (u : 𝐇) ^ 2 := by
  rw [AddSubgroup.relIndex_eq_abs_det _ _ (om_mul_span_le hu) (hurBasis.map (mulRightEquiv u))
    hurBasis (toAddSubgroup_om_mul_span _ _ fun i => by
      rw [Module.Basis.map_apply, hurBasis_apply]; rfl) toAddSubgroup_om]
  rw [Module.Basis.coe_map]
  change |hurBasis.det ((mulRightEquiv u : 𝐇 →ₗ[ℚ] 𝐇) ∘ hurBasis)| = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  change |LinearMap.det (LinearMap.mulRight ℚ (u : 𝐇))| = _
  rw [det_mulRight, abs_of_nonneg (sq_nonneg _)]

/-! ## Small facts about `ℍ` -/

theorem nrd_star (q : 𝐇) : nrd (star q) = nrd q := by simp [nrd]

theorem nrd_natCast (m : ℕ) : nrd (m : 𝐇) = (m : ℚ) ^ 2 := by simp [nrd]

theorem natCast_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : 𝐇) ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_natCast, QuaternionAlgebra.re_zero, Nat.cast_eq_zero] at this
  exact hm this

/-- Clearing denominators: some `N > 0` has `N·q ∈ 𝒪`. -/
theorem exists_nat_mul_mem (q : 𝐇) : ∃ N : ℕ, 0 < N ∧ (N : 𝐇) * q ∈ hurwitz := by
  have key : ∀ (t : ℚ) (M : ℕ), t.den ∣ M → ∃ z : ℤ, (M : ℚ) * t = z := by
    rintro t M ⟨k, rfl⟩
    refine ⟨k * t.num, ?_⟩
    push_cast
    rw [mul_comm (t.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  set N := q.re.den * q.imI.den * q.imJ.den * q.imK.den
  obtain ⟨a, ha⟩ := key q.re N ⟨q.imI.den * q.imJ.den * q.imK.den, by ring⟩
  obtain ⟨b, hb⟩ := key q.imI N ⟨q.re.den * q.imJ.den * q.imK.den, by ring⟩
  obtain ⟨c, hc⟩ := key q.imJ N ⟨q.re.den * q.imI.den * q.imK.den, by ring⟩
  obtain ⟨d, hd⟩ := key q.imK N ⟨q.re.den * q.imI.den * q.imJ.den, by ring⟩
  refine ⟨N, by positivity, ?_⟩
  have hq : (N : 𝐇) * q = ⟨a, b, c, d⟩ := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    ext <;> simp [ha, hb, hc, hd]
  rw [hq]
  exact mem_hurwitz_of_int a b c d

/-- A nonzero natural number, as a unit of `ℍ`. -/
noncomputable def natUnit {N : ℕ} (hN : N ≠ 0) : 𝐇ˣ :=
  mkUnit (N : 𝐇) (by rw [nrd_natCast]; positivity)

theorem conj_natUnit {K : Type*} [Ring K] {N : ℕ} (hN : N ≠ 0) (φ : K →+* 𝐇) :
    conj (natUnit hN) φ = φ := by
  refine RingHom.ext fun x => ?_
  rw [conj_apply, show ((natUnit hN : 𝐇ˣ) : 𝐇) = N from rfl, (Nat.cast_commute N (φ x)).eq,
    mul_assoc, show (N : 𝐇) = ((natUnit hN : 𝐇ˣ) : 𝐇) from rfl, Units.mul_inv, mul_one]

/-! ## The char-2 bound -/

section Orbits

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (R K) in
/-- `R ⊆ K` as an additive subgroup. -/
def rSub : AddSubgroup K := ((1 : FractionalIdeal R⁰ K) : Submodule R K).toAddSubgroup

theorem mem_rSub {x : K} : x ∈ rSub R K ↔ x ∈ (1 : FractionalIdeal R⁰ K) := Iff.rfl

variable (R K) in
/-- **`[R : mR] = m²`** for every `m > 0`: `R` is a lattice of rank two. -/
def RankTwo : Prop :=
  ∀ m : ℕ, 0 < m → ((rSub R K).map (AddMonoidHom.mulLeft (m : K))).relIndex (rSub R K) = m ^ 2

theorem one_mul_mem {a b : K} (ha : a ∈ (1 : FractionalIdeal R⁰ K))
    (hb : b ∈ (1 : FractionalIdeal R⁰ K)) : a * b ∈ (1 : FractionalIdeal R⁰ K) := by
  obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp ha
  obtain ⟨b', rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hb
  exact (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a' * b', map_mul _ _ _⟩

/-- **The char-2 bound.** Let `γ` come from the reduction (`exists_reduce`): `γ⁻¹ ∈ 𝒪`,
`𝒪γ ∩ φ(K) = φ(R)`, `𝒪γ·φ(R) ⊆ 𝒪γ`. Then `m = nrd(γ⁻¹)` is `1` or `2`. With `L = 𝒪γ̄⁻¹ = m·𝒪γ`,
`[𝒪 : L] = m² = [R : mR]` forces `𝒪 = φ(R) + L`; reducing `i`, `j`, `ij` modulo `L` gives
`2 ∈ L`, so `2/m ∈ R ⊆ 𝒪` and `m² ∣ 4`. -/
theorem nrd_inv_eq_one_or_two (hR : RankTwo R K) {φ : K →+* 𝐇}
    (hφ : IsOptimal R hurwitz φ) (γ : 𝐇ˣ) (hγ1 : ((γ⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz)
    (hγ2 : ∀ y : K, φ y ∈ om hurwitz * span ℤ {(γ : 𝐇)} ↔ y ∈ (1 : FractionalIdeal R⁰ K))
    (hγ3 : om hurwitz * span ℤ {(γ : 𝐇)} * imI φ (1 : FractionalIdeal R⁰ K) =
      om hurwitz * span ℤ {(γ : 𝐇)}) :
    nrd ((γ⁻¹ : 𝐇ˣ) : 𝐇) = 1 ∨ nrd ((γ⁻¹ : 𝐇ˣ) : 𝐇) = 2 := by
  set δ : 𝐇 := ((γ⁻¹ : 𝐇ˣ) : 𝐇) with hδ
  obtain ⟨m, hm⟩ := exists_nrd_eq_nat hγ1
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact nrd_ne_zero_of_unit γ⁻¹ (by rw [← hδ, hm]; simp)
  have hmK : (m : K) ≠ 0 := by
    intro h
    have := congrArg φ h
    rw [map_natCast, map_zero] at this
    exact natCast_ne_zero hm0 this
  have hφm : φ (m : K) = (m : 𝐇) := map_natCast φ m
  set ℓ : 𝐇 := star δ with hℓdef
  have hℓ : ℓ = (m : 𝐇) * γ := by
    have h1 : δ * (γ : 𝐇) = 1 := Units.inv_mul γ
    calc ℓ = star δ * δ * γ := by rw [mul_assoc, h1, mul_one]
      _ = (m : 𝐇) * γ := by rw [star_mul_eq_nrd, hm, QuaternionAlgebra.coe_natCast]
  have hℓmem : ℓ ∈ hurwitz := star_mem hγ1
  have hnℓ : nrd ℓ ≠ 0 := by rw [hℓdef, nrd_star, hm]; exact_mod_cast hm0
  set L := om hurwitz * span ℤ {ℓ} with hL
  -- `L ∩ φ(K) = m·φ(R)`
  have hcapL : ∀ y : K, φ y ∈ L ↔ ∃ r ∈ (1 : FractionalIdeal R⁰ K), y = m * r := by
    intro y
    constructor
    · intro hy
      obtain ⟨o, ho, hoy⟩ := mem_om_mul_span.mp hy
      refine ⟨y * (m : K)⁻¹, (hγ2 _).mp (mem_om_mul_span.mpr ⟨o, ho, ?_⟩), ?_⟩
      · rw [map_mul, ← hoy, hℓ, (Nat.cast_commute m (γ : 𝐇)).eq, mul_assoc, mul_assoc,
          ← hφm, ← map_mul, mul_inv_cancel₀ hmK, map_one, mul_one]
      · rw [mul_comm, mul_assoc, inv_mul_cancel₀ hmK, mul_one]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨o, ho, hor⟩ := mem_om_mul_span.mp ((hγ2 r).mpr hr)
      refine mem_om_mul_span.mpr ⟨o, ho, ?_⟩
      rw [map_mul, hφm, ← hor, hℓ, ← mul_assoc, ← mul_assoc, (Nat.cast_commute m o).eq]
  -- `L` is a left `𝒪`-module and a right `φ(R)`-module
  have hLl : ∀ o ∈ hurwitz, ∀ x ∈ L, o * x ∈ L := by
    intro o ho x hx
    obtain ⟨o₁, ho₁, rfl⟩ := mem_om_mul_span.mp hx
    exact mem_om_mul_span.mpr ⟨o * o₁, hurwitz.mul_mem ho ho₁, (mul_assoc _ _ _)⟩
  have hLr : ∀ x ∈ L, ∀ r ∈ (1 : FractionalIdeal R⁰ K), x * φ r ∈ L := by
    intro x hx r hr
    obtain ⟨o, ho, rfl⟩ := mem_om_mul_span.mp hx
    have h := Submodule.mul_mem_mul
      (mem_om_mul_span.mpr ⟨o, ho, rfl⟩ : o * (γ : 𝐇) ∈ om hurwitz * span ℤ {(γ : 𝐇)})
      (apply_mem_imI φ hr)
    rw [hγ3] at h
    obtain ⟨o', ho', ho'γ⟩ := mem_om_mul_span.mp h
    refine mem_om_mul_span.mpr ⟨o', ho', ?_⟩
    have e1 : o' * ℓ = (m : 𝐇) * (o' * γ) := by
      rw [hℓ]
      simp only [← mul_assoc]
      rw [(Nat.cast_commute m o').eq]
    have e2 : o * ℓ * φ r = (m : 𝐇) * (o * γ * φ r) := by
      rw [hℓ]
      simp only [← mul_assoc]
      rw [(Nat.cast_commute m o).eq]
    rw [e1, e2, ho'γ]
  -- the indices
  set O := (om hurwitz).toAddSubgroup with hO
  set Lg := L.toAddSubgroup with hLg
  set P := (rSub R K).map φ.toAddMonoidHom with hP
  have hPO : P ≤ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hφ x).mpr hx
  have hLO : Lg ≤ O := om_mul_span_le hℓmem
  have hidx1 : Lg.relIndex O = m ^ 2 := by
    have h := relIndex_om_mul_span (mkUnit ℓ hnℓ) hℓmem
    rw [coe_mkUnit, hℓdef, nrd_star, hm] at h
    exact_mod_cast h
  have hcapP : P ⊓ Lg = ((rSub R K).map (AddMonoidHom.mulLeft (m : K))).map φ.toAddMonoidHom := by
    ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      obtain ⟨r, hr, rfl⟩ := (hcapL a).mp hx
      exact ⟨m * r, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨⟨m * r, ?_, rfl⟩, (hcapL _).mpr ⟨r, hr, rfl⟩⟩
      rw [← nsmul_eq_mul]
      exact AddSubgroup.nsmul_mem _ hr m
  have hidx2 : Lg.relIndex (P ⊔ Lg) = m ^ 2 := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_left, hcapP,
      AddSubgroup.relIndex_map_map_of_injective _ _ φ.injective]
    exact hR m (Nat.pos_of_ne_zero hm0)
  have hmul := AddSubgroup.relIndex_mul_relIndex Lg (P ⊔ Lg) O le_sup_right (sup_le hPO hLO)
  rw [hidx2, hidx1] at hmul
  have hA : (P ⊔ Lg).relIndex O = 1 :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans (mul_one _).symm)
  have hOA : O ≤ P ⊔ Lg := AddSubgroup.relIndex_eq_one.mp hA
  -- reduction modulo `L`
  have cong : ∀ x ∈ hurwitz, ∃ a ∈ (1 : FractionalIdeal R⁰ K), x - φ a ∈ L := by
    intro x hx
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, hxz⟩ := AddSubgroup.mem_sup.mp (hOA hx)
    refine ⟨a, ha, ?_⟩
    rw [← hxz, show φ.toAddMonoidHom a = φ a from rfl, add_sub_cancel_left]
    exact hz
  have congMul : ∀ x y : 𝐇, ∀ a b : K, x ∈ hurwitz → b ∈ (1 : FractionalIdeal R⁰ K) →
      x - φ a ∈ L → y - φ b ∈ L → x * y - φ (a * b) ∈ L := by
    intro x y a b hx hb hxa hyb
    have e : x * y - φ (a * b) = x * (y - φ b) + (x - φ a) * φ b := by
      rw [map_mul]
      noncomm_ring
    rw [e]
    exact L.add_mem (hLl x hx _ hyb) (hLr _ hxa b hb)
  set qi : 𝐇 := ⟨0, 1, 0, 0⟩
  set qj : 𝐇 := ⟨0, 0, 1, 0⟩
  have hqi : qi ∈ hurwitz := by simpa using mem_hurwitz_of_int 0 1 0 0
  have hqj : qj ∈ hurwitz := by simpa using mem_hurwitz_of_int 0 0 1 0
  obtain ⟨a, ha, hia⟩ := cong qi hqi
  obtain ⟨b, hb, hjb⟩ := cong qj hqj
  have h1 := congMul qi qj a b hqi hb hia hjb
  have h2 := congMul qj qi b a hqj ha hjb hia
  have hab : a * b ∈ (1 : FractionalIdeal R⁰ K) := one_mul_mem ha hb
  have h3 := congMul _ _ _ _ (hurwitz.mul_mem hqi hqj) hab h1 h1
  have hji : qj * qi = -(qi * qj) := by ext <;> simp [qi, qj]
  have hsq : qi * qj * (qi * qj) = -1 := by ext <;> simp [qi, qj]
  have h2c : φ (2 * (a * b)) ∈ L := by
    have e : φ (2 * (a * b)) = -((qi * qj - φ (a * b)) + (qj * qi - φ (b * a))) := by
      rw [hji, mul_comm b a, map_mul, map_ofNat]
      noncomm_ring
    rw [e]
    exact L.neg_mem (L.add_mem h1 h2)
  have h1c : φ (1 + a * b * (a * b)) ∈ L := by
    have e : φ (1 + a * b * (a * b)) = -(qi * qj * (qi * qj) - φ (a * b * (a * b))) := by
      rw [hsq, map_add, map_one]
      noncomm_ring
    rw [e]
    exact L.neg_mem h3
  have h2L : φ 2 ∈ L := by
    have e : φ 2 = φ (1 + a * b * (a * b)) + φ (1 + a * b * (a * b)) -
        φ (2 * (a * b)) * φ (a * b) := by
      rw [← map_add, ← map_mul, ← map_sub]
      congr 1
      ring
    rw [e]
    exact L.sub_mem (L.add_mem h1c h1c) (hLr _ h2c _ hab)
  obtain ⟨r, hr, h2r⟩ := (hcapL 2).mp h2L
  obtain ⟨n, hn⟩ := exists_nrd_eq_nat ((hφ r).mpr hr)
  have h4 : ((m ^ 2 * n : ℕ) : ℚ) = 4 := by
    have e := congrArg (fun y => nrd (φ y)) h2r
    simp only [map_mul, hφm, nrd_mul, nrd_natCast, hn, map_ofNat] at e
    push_cast
    rw [← e, show (2 : 𝐇) = ((2 : ℕ) : 𝐇) by norm_num, nrd_natCast]
    norm_num
  have h4' : m ^ 2 * n = 4 := by exact_mod_cast h4
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · simp at h4'
    · omega
  have hm2 : m ≤ 2 := by nlinarith
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  interval_cases m
  · exact Or.inl (by rw [hm]; norm_num)
  · exact Or.inr (by rw [hm]; norm_num)

/-! ## Every class is `[𝔞]φ` or `[𝔞](π⁻¹φπ)` -/

/-- **`π⁻¹φπ`**, optimal since `π` normalises `𝒪`. -/
noncomputable def piConj (φ : Emb R K hurwitz) : Emb R K hurwitz :=
  ⟨conj piU⁻¹ φ.1, fun x => by
    rw [conj_apply, inv_inv, coe_piU, ← mem_hurwitz_iff_conj_piU]
    exact φ.2 x⟩

theorem piConj_val (φ : Emb R K hurwitz) : (piConj φ).1 = conj piU⁻¹ φ.1 := rfl

/-- A unit of `ℍ` in `𝒪` of norm one is a unit of `𝒪`. -/
theorem mem_units_of_nrd_eq_one {u : 𝐇ˣ} (hu : (u : 𝐇) ∈ hurwitz) (h1 : nrd (u : 𝐇) = 1) :
    u ∈ hurwitz.toSubmonoid.units :=
  (Submonoid.mem_units_iff _ _).mpr ⟨hu, inv_mem_of_nrd_eq_one hu h1⟩

/-- **The orbit cover (B5).** If `ψ = εφε⁻¹` for some `ε ∈ ℍˣ`, then `[ψ] = 𝔞·[φ]` or
`[ψ] = 𝔞·[π⁻¹φπ]` for some invertible `𝔞`. -/
theorem orbit_cover (hR : RankTwo R K) (φ ψ : Emb R K hurwitz) (ε : 𝐇ˣ)
    (hε : ψ.1 = conj ε φ.1) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ, (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦φ⟧ ∨
      (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦piConj φ⟧ := by
  -- an intertwiner in `𝒪`
  obtain ⟨N, hN, hNε⟩ := exists_nat_mul_mem (ε : 𝐇)
  set ε' : 𝐇ˣ := natUnit hN.ne' * ε with hε'
  have hε'mem : (ε' : 𝐇) ∈ hurwitz := hNε
  have hψε' : ψ.1 = conj ε' φ.1 := by
    rw [hε', OptimalEmbeddingsPic.conj_mul, conj_natUnit, hε]
  obtain ⟨k, hk⟩ := exists_nrd_eq_nat hε'mem
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact nrd_ne_zero_of_unit ε' (by rw [hk]; simp)
  have hz0 : (k : K) ≠ 0 := by
    intro h
    have := congrArg φ.1 h
    rw [map_natCast, map_zero] at this
    exact natCast_ne_zero hk0 this
  have hz : φ.1 (k : K) ∈ om hurwitz * span ℤ {(ε' : 𝐇)} := by
    refine mem_om_mul_span.mpr ⟨star (ε' : 𝐇), star_mem hε'mem, ?_⟩
    rw [star_mul_eq_nrd, hk, map_natCast, QuaternionAlgebra.coe_natCast]
  obtain ⟨I, γ, hγ1, hγ2, hγ3, hγopt, hacts⟩ :=
    exists_reduce classNumberOne φ.2 ψ.2 ε' hε'mem hψε' hz0 hz
  have hI : I • (⟦⟨conj γ φ.1, hγopt⟩⟧ : EmbClass R K hurwitz) = ⟦ψ⟧ :=
    smul_mk_eq_of_acts (φ := ⟨conj γ φ.1, hγopt⟩) hacts
  refine ⟨I, ?_⟩
  rcases nrd_inv_eq_one_or_two hR φ.2 γ hγ1 hγ2 hγ3 with h1 | h2
  · -- `γ ∈ 𝒪ˣ`
    left
    have hγu : γ⁻¹ ∈ hurwitz.toSubmonoid.units := mem_units_of_nrd_eq_one hγ1 h1
    rw [← hI]
    congr 1
    exact (Quotient.sound (emb_equiv_iff.mpr ⟨γ, inv_mem_iff.mp hγu, rfl⟩ :
      φ ≈ ⟨conj γ φ.1, hγopt⟩)).symm
  · -- `γ⁻¹ = πu` with `u ∈ 𝒪ˣ`
    right
    obtain ⟨u, hu, hδ⟩ := exists_piH_mul hγ1 (n := 1) (by rw [h2]; norm_num)
    have hnu : nrd u = 1 := by
      have := congrArg nrd hδ
      rw [nrd_mul, nrd_piH, h2] at this
      linarith
    set uU : 𝐇ˣ := mkUnit u (by rw [hnu]; norm_num) with huU
    have huUm : uU ∈ hurwitz.toSubmonoid.units := mem_units_of_nrd_eq_one hu hnu
    have hγinv : γ⁻¹ = piU * uU := Units.ext (by rw [Units.val_mul]; exact hδ)
    have hγeq : γ = uU⁻¹ * piU⁻¹ := by rw [← mul_inv_rev, ← hγinv, inv_inv]
    rw [← hI]
    congr 1
    refine (Quotient.sound (emb_equiv_iff.mpr ⟨uU⁻¹, inv_mem huUm, ?_⟩ :
      piConj φ ≈ ⟨conj γ φ.1, hγopt⟩)).symm
    show conj γ φ.1 = conj uU⁻¹ (piConj φ).1
    rw [piConj_val, ← OptimalEmbeddingsPic.conj_mul, ← hγeq]

end Orbits

end TauTrack.S73.HurwitzOrbits
