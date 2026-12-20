module

public import TauTrack.MassFormula.ClassList

/-!
# All left ideal classes: completeness of a class list from the local count

**The model of "all ideal classes".** A *left `O`-lattice* is an additive subgroup `I` of
`B = ℍ[ℚ, c₁, 0, c₃]` with `O I ⊆ I` and `d O ⊆ I ⊆ d⁻¹ O` for some integer `d ≥ 1`
(`IsLeftLattice`): a lattice of `B` whose left order contains `O`. Two are in the same class when
one is a right translate `I α` (`nrd α ≠ 0`) of the other (`classSetoid`); `LeftClass O` is the set
of classes. For a maximal order `O` every such lattice is invertible (Voight, *Quaternion
Algebras*, 16.6.15), so `LeftClass O` is the left class set `Cls_L O` of Voight, §17.4. The right
order `O_R(I) = {x : I x ⊆ I}` (`rightOrder`) is conjugate to `O_R(I α)` (`rightOrderEquiv`), so
`#O_R(I)^×` is a function of the class (`LeftClass.unitCount`).

**The co-integral representatives.** Every class contains a lattice `K ⊇ O` of finite index
(`exists_overModule`: `K = I/d`). `overModules O T` is the set of left `O`-modules `K ⊇ O` with
`[K : O] = T`.

**The local count** (Eichler; Voight, §41.2): for the maximal order `O` of `B_{p,∞}`,

  `#{K ⊇ O : O K ⊆ K, [K : O] = T} = σ₁⁽ᵖ⁾(m)` if `T = m²`, and `0` if `T` is not a square

(`localBound`): at `ℓ ≠ p`, `O_ℓ ≅ M₂(ℤ_ℓ)` and the modules correspond to the lattices
`U ⊇ ℤ_ℓ²` of index `ℓ^k`, `σ(ℓ^k)` of them; at `p` the only ones are the powers of the inverse
of the maximal ideal. This is a hypothesis here (`hloc`), a true classical statement, not the
conclusion.

**The listed classes** (`ClassList`): `overIdeals j T` is the set of `K ⊇ O_0` of index `T` in the
class of `I_j`. Such `K` are `I_j y⁻¹` with `y ∈ I_j`, `[K : O_0] = (nrd y / nrd I_j)²`
(`relIndex_rmul_qinv`), and `K ↦ m K` identifies `overIdeals j (m²)` with the integral ideals of
norm `m` in the class (`overIdealsEquiv`); so the listed classes contain `σ₁⁽ᵖ⁾(m)` modules of
index `m²` (shared lemma, `ClassList.natCard_idealsOfNorm`) and none of non-square index.

* `ClassList.exists_eq_rmul_of_mem_overModules`: **if the local count holds at `T`, every module
  of `overModules O_0 T` lies in a listed class**: otherwise `overModules O_0 T` would contain the
  `σ₁⁽ᵖ⁾(m)` listed modules and one more.
* `ClassList.classOf_surjective`: **completeness**: under the local count, every left
  `O_0`-lattice is in the class of some `I_j`; with distinctness, `ClassList.classEquiv :
  Fin h ≃ LeftClass O_0`.
* `ClassList.classOf_surjective_of_bounded`: the same from the local count for `T ≤ M` only, when
  every class has a representative of index `≤ M` (Minkowski's bound gives `M = ⌊8p/π²⌋`).
* `ClassList.mass_all`: **Eichler's mass formula over all classes**:
  `∑ᶠ [I] ∈ Cls_L O_0, 1/#O_R(I)^× = (p − 1)/24`.

The hypothesis `hloc` is discharged level by level in later files: `Minkowski.lean` proves the
bound `M = 8p/π²` (`ClassList.classOf_surjective_minkowski`); `LocalCount.lean` proves the local
count at every `T` with a prime `ℓ ∥ T`, at `T = 1`, `ℓ³` and (with finite residue checks) `ℓ²`;
`LocalCountFour.lean` at `ℓ^(2a+1)` (no modules) and `ℓ⁴` (at most `ℓ² + ℓ + 1`);
`LocalCountSix.lean` at `ℓ⁶` (at most `ℓ³ + ℓ² + ℓ + 1`); `LocalCountWit.lean` proves that the
count is submultiplicative in coprime factors of `T` and supplies witness tables for the residue
checks at `ℓ ≥ 5`. `Complete{p}.lean` assembles these with no remaining hypothesis at the thirteen
levels `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`. For general `p` the local
count stays the hypothesis `hloc` here.

Classical (recalled): M. Eichler, *Über die Idealklassenzahl total definiter
Quaternionenalgebren*, Math. Z. 43 (1938), and *Zur Zahlentheorie der Quaternionen-Algebren*,
J. reine angew. Math. 195 (1955); M. Deuring (1950); A. Pizer (1980); B. Gross, *Heights and the
special values of L-series* (1987), §1; J. Voight, *Quaternion Algebras*, ch. 17, 25 and 41.
A parallel on the curve side: the formalisation of Fermat's Last Theorem
(`anthropics/fermats-last-theorem`, `ModularCurve.sum_inv_placeWidth_eq_eichlerMass_of_ssPlaces`)
proves `Σ_{supersingular} 1/width = (q − 1)ψ(N)/12`; not used here. No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.TernarySplit.ThetaBrandt

variable {c₁ c₃ : ℚ}

/-! ## The model -/

/-- **A left `O`-lattice**: `O I ⊆ I` and `d O ⊆ I ⊆ d⁻¹ O` for some `d ≥ 1`. -/
def IsLeftLattice (O : Subring ℍ[ℚ, c₁, 0, c₃]) (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : Prop :=
  (∀ o ∈ O, ∀ y ∈ I, o * y ∈ I) ∧
    ∃ d : ℕ, 0 < d ∧ (∀ x ∈ O, (d : ℚ) • x ∈ I) ∧ ∀ y ∈ I, (d : ℚ) • y ∈ O

/-- **Same class**: `J = I α` with `nrd α ≠ 0`. -/
def classSetoid (O : Subring ℍ[ℚ, c₁, 0, c₃]) : Setoid {I // IsLeftLattice O I} where
  r I J := ∃ α, qnrd α ≠ 0 ∧ J.1 = rmul I.1 α
  iseqv := by
    refine ⟨fun I ↦ ⟨1, by simp [qnrd], (rmul_one _).symm⟩, ?_, ?_⟩
    · rintro I J ⟨α, hα, h⟩
      refine ⟨qinv α, by rw [qnrd_qinv]; exact inv_ne_zero hα, ?_⟩
      rw [h, rmul_rmul, mul_qinv hα, rmul_one]
    · rintro I J K ⟨α, hα, h⟩ ⟨β, hβ, h'⟩
      exact ⟨α * β, by rw [qnrd_mul]; exact mul_ne_zero hα hβ, by rw [h', h, rmul_rmul]⟩

/-- **The left class set** `Cls_L O`. -/
def LeftClass (O : Subring ℍ[ℚ, c₁, 0, c₃]) : Type :=
  Quotient (classSetoid O)

/-! ## The right order and its units -/

/-- **The right order** `O_R(I) = {x : I x ⊆ I}`. -/
def rightOrder (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : Subring ℍ[ℚ, c₁, 0, c₃] where
  carrier := {x | ∀ y ∈ I, y * x ∈ I}
  mul_mem' {a b} ha hb y hy := by rw [← mul_assoc]; exact hb _ (ha y hy)
  one_mem' y hy := by rwa [mul_one]
  add_mem' {a b} ha hb y hy := by rw [mul_add]; exact I.add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by rw [mul_zero]; exact I.zero_mem
  neg_mem' {a} ha y hy := by rw [mul_neg]; exact I.neg_mem (ha y hy)

theorem mem_rightOrder {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {x : ℍ[ℚ, c₁, 0, c₃]} :
    x ∈ rightOrder I ↔ ∀ y ∈ I, y * x ∈ I := Iff.rfl

/-- **`O_R(I α) = α⁻¹ O_R(I) α`.** -/
def rightOrderEquiv (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) {α : ℍ[ℚ, c₁, 0, c₃]} (hα : qnrd α ≠ 0) :
    rightOrder I ≃+* rightOrder (rmul I α) where
  toFun x := ⟨qinv α * x * α, by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    have e : y * α * (qinv α * x * α) = (y * x) * α := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc y α, mul_qinv hα, mul_one]
    rw [e]
    exact mul_mem_rmul (x.2 y hy) α⟩
  invFun x := ⟨α * x * qinv α, by
    intro y hy
    obtain ⟨y', hy', e⟩ := mem_rmul.mp (x.2 (y * α) (mul_mem_rmul hy α))
    have e' : y * (α * x * qinv α) = y' := by
      rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc y', mul_qinv hα, mul_one]
    rw [e']
    exact hy'⟩
  left_inv x := by
    apply Subtype.ext
    show α * (qinv α * x * α) * qinv α = x
    rw [← mul_assoc, ← mul_assoc, mul_qinv hα, one_mul, mul_assoc, mul_qinv hα, mul_one]
  right_inv x := by
    apply Subtype.ext
    show qinv α * (α * x * qinv α) * α = x
    rw [← mul_assoc, ← mul_assoc, qinv_mul hα, one_mul, mul_assoc, qinv_mul hα, mul_one]
  map_mul' x y := by
    apply Subtype.ext
    show qinv α * (x * y) * α = qinv α * x * α * (qinv α * y * α)
    rw [show qinv α * (x : ℍ[ℚ, c₁, 0, c₃]) * α * (qinv α * y * α) =
        qinv α * x * (α * qinv α) * y * α by simp only [mul_assoc], mul_qinv hα, mul_one]
    simp only [mul_assoc]
  map_add' x y := by
    apply Subtype.ext
    show qinv α * (x + y) * α = qinv α * x * α + qinv α * y * α
    rw [mul_add, add_mul]

theorem natCard_units_rightOrder_rmul (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) {α : ℍ[ℚ, c₁, 0, c₃]}
    (hα : qnrd α ≠ 0) : Nat.card (rightOrder (rmul I α))ˣ = Nat.card (rightOrder I)ˣ :=
  (Nat.card_congr (Units.mapEquiv (rightOrderEquiv I hα).toMulEquiv)).symm

/-- **`#O_R(I)^×` as a function of the class.** -/
noncomputable def LeftClass.unitCount {O : Subring ℍ[ℚ, c₁, 0, c₃]} : LeftClass O → ℕ :=
  Quotient.lift (s := classSetoid O) (fun I ↦ Nat.card (rightOrder I.1)ˣ) (by
    rintro I J ⟨α, hα, h⟩
    show Nat.card (rightOrder I.1)ˣ = Nat.card (rightOrder J.1)ˣ
    rw [h, natCard_units_rightOrder_rmul _ hα])

/-! ## Co-integral representatives -/

/-- **The left `O`-modules `K ⊇ O` of index `T`.** -/
def overModules (O : Subring ℍ[ℚ, c₁, 0, c₃]) (T : ℕ) : Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {K | O.toAddSubgroup ≤ K ∧ (∀ o ∈ O, ∀ y ∈ K, o * y ∈ K) ∧ O.toAddSubgroup.relIndex K = T}

/-- **The local count**: `σ₁⁽ᵖ⁾(m)` at `T = m²`, `0` at non-squares. -/
def localBound (p T : ℕ) : ℕ :=
  if IsSquare T then (sigmaN p (Nat.sqrt T)).toNat else 0

theorem localBound_sq (p m : ℕ) : localBound p (m ^ 2) = (sigmaN p m).toNat := by
  have h : IsSquare (m * m) := ⟨m, rfl⟩
  simp only [localBound, sq, h, ↓reduceIte, Nat.sqrt_eq]

theorem localBound_of_not_isSquare {p T : ℕ} (h : ¬ IsSquare T) : localBound p T = 0 := by
  simp only [localBound, h, ↓reduceIte]

theorem rmul_left_mul {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {O : Subring ℍ[ℚ, c₁, 0, c₃]}
    (hI : ∀ o ∈ O, ∀ y ∈ I, o * y ∈ I) (α : ℍ[ℚ, c₁, 0, c₃]) :
    ∀ o ∈ O, ∀ y ∈ rmul I α, o * y ∈ rmul I α := by
  intro o ho z hz
  obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
  rw [← mul_assoc]
  exact mul_mem_rmul (hI o ho y hy) α

theorem mulRight_injective {α : ℍ[ℚ, c₁, 0, c₃]} (hα : qnrd α ≠ 0) :
    Function.Injective (AddMonoidHom.mulRight α) := by
  intro x y h
  have := congrArg (· * qinv α) h
  simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_qinv hα, mul_one] using this

/-- **Every class has a co-integral representative**: `K = I/d ⊇ O` with `[K : O]` finite. -/
theorem exists_overModule {q : ℕ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {O : Subring ℍ[ℚ, c₁, 0, c₃]}
    (hO : ∃ Q : QuatGlue q c₁ c₃, latt Q.b = O.toAddSubgroup)
    {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hI : IsLeftLattice O I) :
    ∃ α, qnrd α ≠ 0 ∧ ∃ T, 0 < T ∧ rmul I α ∈ overModules O T := by
  obtain ⟨hIO, d, hd, hdO, hdI⟩ := hI
  obtain ⟨Q, hQ⟩ := hO
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  set α : ℍ[ℚ, c₁, 0, c₃] := (↑((d : ℚ)⁻¹) : ℍ[ℚ, c₁, 0, c₃])
  have hα : qnrd α ≠ 0 := by
    simp only [α, qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
      QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe]
    simp [hdq]
  have hsmul : ∀ x : ℍ[ℚ, c₁, 0, c₃], x * α = (d : ℚ)⁻¹ • x := fun x ↦
    QuaternionAlgebra.mul_coe_eq_smul _ _
  set K := rmul I α
  have hOK : O.toAddSubgroup ≤ K := by
    intro x hx
    refine mem_rmul.mpr ⟨(d : ℚ) • x, hdO x hx, ?_⟩
    rw [hsmul, smul_smul, inv_mul_cancel₀ hdq, one_smul]
  -- `K ⊆ d⁻² O`
  set β : ℍ[ℚ, c₁, 0, c₃] := (↑(((d : ℚ) ^ 2)⁻¹) : ℍ[ℚ, c₁, 0, c₃])
  have hβ : qnrd β ≠ 0 := by
    simp only [β, qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
      QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe]
    simp [hdq]
  have hKβ : K ≤ rmul O.toAddSubgroup β := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    refine mem_rmul.mpr ⟨(d : ℚ) • y, hdI y hy, ?_⟩
    rw [hsmul, QuaternionAlgebra.mul_coe_eq_smul, smul_smul]
    congr 1
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hdq, mul_one]
  -- `[d⁻² O : O]` is finite: it is `[O : d² O] = (d²)⁴`
  set γ : ℍ[ℚ, c₁, 0, c₃] := (↑((d : ℚ) ^ 2) : ℍ[ℚ, c₁, 0, c₃])
  have hγ : qnrd γ ≠ 0 := by
    simp only [γ, qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
      QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe]
    simp [hdq]
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (by rw [h0]; simp [qnrd])
  have hγβ : γ * β = 1 := by
    rw [← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ (by positivity), QuaternionAlgebra.coe_one]
  have hγO : γ ∈ O := by
    have : γ = ((d ^ 2 : ℕ) : ℍ[ℚ, c₁, 0, c₃]) := by
      simp only [γ]; push_cast; rfl
    rw [this]
    exact natCast_mem O _
  have hle : rmul O.toAddSubgroup γ ≤ O.toAddSubgroup := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
    exact O.mul_mem hx hγO
  have hidx := relIndex_rmul_glue hc₁ hc₃ Q Q hγ0 (by rw [hQ]; exact hle)
  rw [hQ] at hidx
  have hmap := AddSubgroup.relIndex_map_map_of_injective
    (rmul O.toAddSubgroup γ) O.toAddSubgroup (mulRight_injective hβ)
  have e1 : (rmul O.toAddSubgroup γ).map (AddMonoidHom.mulRight β) = O.toAddSubgroup := by
    rw [← rmul, rmul_rmul, hγβ, rmul_one]
  rw [e1, ← rmul] at hmap
  have hfin : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup β) ≠ 0 := by
    rw [hmap]
    intro h0
    have h1 : (((O.toAddSubgroup.map (AddMonoidHom.mulRight γ)).relIndex O.toAddSubgroup : ℕ) :
        ℚ) = 0 := by
      exact_mod_cast h0
    rw [h1] at hidx
    have : qnrd γ * Q.n / Q.n ≠ 0 := div_ne_zero (mul_ne_zero hγ Q.n_pos.ne') Q.n_pos.ne'
    exact this ((pow_eq_zero_iff two_ne_zero).mp hidx.symm)
  have hT : O.toAddSubgroup.relIndex K ≠ 0 := by
    intro h0
    have := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup K (rmul O.toAddSubgroup β) hOK hKβ
    rw [h0, zero_mul] at this
    exact hfin this.symm
  exact ⟨α, hα, _, Nat.pos_of_ne_zero hT, hOK, rmul_left_mul hIO α, rfl⟩

/-! ## The listed classes -/

namespace ClassList

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

theorem basis_ne_zero (j : Fin h) : (C.glue 0 j).b 0 ≠ 0 := by
  intro h0
  have hdet := det_gramOf_glue (C.glue 0 j)
  have hrow : gramOf (C.glue 0 j).b 0 = 0 := by
    ext k
    simp [gramOf, h0, qpolar]
  rw [Matrix.det_eq_zero_of_row_eq_zero 0 (fun k ↦ by rw [hrow]; rfl)] at hdet
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast (C.glue 0 j).hq.ne_zero
  have hn := (C.glue 0 j).n_pos
  have : ((C.glue 0 j).n / 2) ^ 4 * (p : ℚ) ^ 2 ≠ 0 := by positivity
  exact this hdet.symm

/-- **The listed ideals are left `O_0`-lattices**: `nrd(y₀) O_0 ⊆ O_0 y₀ ⊆ I_j ⊆ O_0`. -/
theorem isLeftLattice (j : Fin h) : IsLeftLattice (C.O 0) (C.I j) := by
  refine ⟨C.left_mul j, ?_⟩
  set y₀ := (C.glue 0 j).b 0
  have hy₀ : y₀ ∈ C.I j := by rw [← C.latt_glue_zero]; exact basis_mem_latt _ 0
  have hy₀O : y₀ ∈ C.O 0 := C.integral j hy₀
  obtain ⟨k, hk⟩ := C.nrd_nat 0 y₀ hy₀O
  have hk0 : (k : ℚ) ≠ 0 := by
    rw [← hk]
    exact qnrd_ne_zero C.hc₁ C.hc₃ (C.basis_ne_zero j)
  refine ⟨k, Nat.pos_of_ne_zero (by exact_mod_cast hk0), fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have e : (k : ℚ) • x = (x * star y₀) * y₀ := by
      rw [mul_assoc, star_mul_eq_qnrd, QuaternionAlgebra.mul_coe_eq_smul, ← nrd_eq_qnrd, hk]
    rw [e]
    exact C.left_mul j _ ((C.O 0).mul_mem hx (C.star_mem 0 _ hy₀O)) y₀ hy₀
  · rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (C.integral j hy) k

/-- The class of `I_j`. -/
def classOf (j : Fin h) : LeftClass (C.O 0) :=
  Quotient.mk (classSetoid (C.O 0)) ⟨C.I j, C.isLeftLattice j⟩

/-- **The listed classes are distinct.** -/
theorem classOf_injective : Function.Injective C.classOf := by
  intro i j hij
  obtain ⟨α, hα, e⟩ := Quotient.exact hij
  have hα0 : α ≠ 0 := fun h0 ↦ hα (by rw [h0]; simp [qnrd])
  exact C.eq_of_rmul_eq hα0 one_ne_zero (by rw [rmul_one]; exact e.symm)

/-- **The co-integral modules of index `T` in the class of `I_j`.** -/
def overIdeals (j : Fin h) (T : ℕ) : Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {K | (C.O 0).toAddSubgroup ≤ K ∧ (C.O 0).toAddSubgroup.relIndex K = T ∧
    ∃ α, α ≠ 0 ∧ K = rmul (C.I j) α}

/-- **`[I_j y⁻¹ : O_0] = (nrd y / nrd I_j)²`** for `y ∈ I_j`. -/
theorem relIndex_rmul_qinv (j : Fin h) {y : ℍ[ℚ, c₁, 0, c₃]} (hy : y ∈ C.I j) (hy0 : y ≠ 0) :
    (((C.O 0).toAddSubgroup.relIndex (rmul (C.I j) (qinv y)) : ℕ) : ℚ) =
      (qnrd y / C.nI j) ^ 2 := by
  have hyn := qnrd_ne_zero C.hc₁ C.hc₃ hy0
  have hmap := AddSubgroup.relIndex_map_map_of_injective (C.O 0).toAddSubgroup
    (rmul (C.I j) (qinv y)) (mulRight_injective hyn)
  have e1 : (rmul (C.I j) (qinv y)).map (AddMonoidHom.mulRight y) = C.I j := by
    rw [← rmul, rmul_rmul, qinv_mul hyn, rmul_one]
  rw [e1] at hmap
  rw [← hmap]
  have hle : (latt (C.glue 0 0).b).map (AddMonoidHom.mulRight y) ≤ latt (C.glue 0 j).b := by
    rw [C.latt_glue_zero 0, C.latt_glue_zero j, C.I_zero]
    rintro _ ⟨x, hx, rfl⟩
    exact C.left_mul j x hx y hy
  have hidx := relIndex_rmul_glue C.hc₁ C.hc₃ (C.glue 0 j) (C.glue 0 0) hy0 hle
  rw [C.latt_glue_zero 0, C.latt_glue_zero j, C.I_zero, C.n_glue_zero 0, C.n_glue_zero j,
    C.nI_zero, Nat.cast_one, mul_one] at hidx
  exact hidx

theorem mem_overIdeals_iff (j : Fin h) (T : ℕ) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    K ∈ C.overIdeals j T ↔
      ∃ y ∈ C.I j, y ≠ 0 ∧ K = rmul (C.I j) (qinv y) ∧ (qnrd y / C.nI j) ^ 2 = T := by
  constructor
  · rintro ⟨hle, hidx, α, hα, rfl⟩
    obtain ⟨y, hy, hyα⟩ := mem_rmul.mp (hle (C.O 0).one_mem)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hyα
      exact zero_ne_one hyα
    have hyn := qnrd_ne_zero C.hc₁ C.hc₃ hy0
    have hα' : α = qinv y := by
      have := congrArg (qinv y * ·) hyα
      simpa only [← mul_assoc, qinv_mul hyn, one_mul, mul_one] using this
    subst hα'
    refine ⟨y, hy, hy0, rfl, ?_⟩
    rw [← C.relIndex_rmul_qinv j hy hy0, hidx]
  · rintro ⟨y, hy, hy0, rfl, hT⟩
    have hyn := qnrd_ne_zero C.hc₁ C.hc₃ hy0
    refine ⟨fun x hx ↦ mem_rmul.mpr ⟨x * y, C.left_mul j x hx y hy, ?_⟩, ?_, qinv y, ?_, rfl⟩
    · rw [mul_assoc, mul_qinv hyn, mul_one]
    · have := C.relIndex_rmul_qinv j hy hy0
      rw [hT] at this
      exact_mod_cast this
    · intro h0
      have := congrArg qnrd h0
      rw [qnrd_qinv, show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at this
      exact inv_ne_zero hyn this

theorem left_mul_of_mem_overIdeals {j : Fin h} {T : ℕ} {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hK : K ∈ C.overIdeals j T) : K ∈ overModules (C.O 0) T := by
  obtain ⟨hle, hidx, α, _, rfl⟩ := hK
  exact ⟨hle, rmul_left_mul (C.left_mul j) α, hidx⟩

theorem qinv_mul_coe {y : ℍ[ℚ, c₁, 0, c₃]} {r : ℚ} :
    qinv y * (r : ℍ[ℚ, c₁, 0, c₃]) = (r / qnrd y) • star y := by
  rw [qinv, QuaternionAlgebra.mul_coe_eq_smul, smul_smul, div_eq_mul_inv]

/-- **`K ↦ m K` identifies the co-integral modules of index `m²` with the integral ideals of norm
`m`** in the class of `I_j`. -/
noncomputable def overIdealsEquiv (j : Fin h) {m : ℕ} (hm : 0 < m) :
    C.overIdeals j (m ^ 2) ≃ C.idealsOfNorm j m where
  toFun K := ⟨rmul K.1 (m : ℚ), by
    obtain ⟨y, hy, hy0, hK, hT⟩ := (C.mem_overIdeals_iff j _ K.1).mp K.2
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have hn := C.nI_pos j
    have hyn := qnrd_pos C.hc₁ C.hc₃ hy0
    have hym : qnrd y = m * C.nI j := by
      have h1 : (qnrd y / C.nI j) ^ 2 = (m : ℚ) ^ 2 := by exact_mod_cast hT
      have h2 := (pow_left_inj₀ (by positivity) hmq.le two_ne_zero).mp h1
      field_simp at h2
      linarith
    rw [C.idealsOfNorm_eq_translates j hm, hK, rmul_rmul]
    have hs : C.s j = 1 / C.nI j := by
      rw [eq_div_iff (C.nI_ne j)]; exact C.s_mul j
    refine ⟨_, ⟨fun y' hy' ↦ ?_, ?_⟩, rfl⟩
    · rw [qinv_mul_coe, mul_smul_comm, hym]
      have e : (m : ℚ) / (m * C.nI j) = C.s j := by
        rw [hs]; field_simp
      rw [e]
      exact C.mul_star j y' hy' y hy
    · rw [qnrd_mul, qnrd_qinv, hym]
      simp only [qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
        QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe]
      field_simp
      ring⟩
  invFun J := ⟨rmul J.1 ((m : ℚ)⁻¹ : ℚ), by
    have hJ : J.1 ∈ translates (C.I j) (C.O 0).toAddSubgroup (m / C.nI j) := by
      rw [← C.idealsOfNorm_eq_translates j hm]; exact J.2
    obtain ⟨β, ⟨hβO, hβn⟩, hJβ⟩ := hJ
    obtain ⟨y, hy, rfl⟩ := (inv_eq_image_star (C.star_mem 0) (C.left_mul j) (C.mul_star j)
      (C.one_mem j) β).mp hβO
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have hn := C.nI_pos j
    have hs : C.s j = 1 / C.nI j := by
      rw [eq_div_iff (C.nI_ne j)]; exact C.s_mul j
    have hym : qnrd y = m * C.nI j := by
      rw [qnrd_smul, qnrd_star, hs] at hβn
      field_simp at hβn
      linarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at hym
      exact (mul_ne_zero hmq.ne' hn.ne') hym.symm
    rw [C.mem_overIdeals_iff]
    refine ⟨y, hy, hy0, ?_, ?_⟩
    · rw [hJβ, rmul_rmul]
      congr 1
      rw [qinv, smul_mul_assoc, QuaternionAlgebra.mul_coe_eq_smul, smul_smul, hym, hs]
      congr 1
      field_simp
    · rw [hym]
      push_cast
      field_simp⟩
  left_inv K := by
    apply Subtype.ext
    show rmul (rmul K.1 (m : ℚ)) ((m : ℚ)⁻¹ : ℚ) = K.1
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [rmul_rmul, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hmq, QuaternionAlgebra.coe_one,
      rmul_one]
  right_inv J := by
    apply Subtype.ext
    show rmul (rmul J.1 ((m : ℚ)⁻¹ : ℚ)) (m : ℚ) = J.1
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [rmul_rmul, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hmq, QuaternionAlgebra.coe_one,
      rmul_one]

/-- **Under the local count at `T`, every co-integral module of index `T` lies in a listed
class.** -/
theorem exists_eq_rmul_of_mem_overModules {T : ℕ} (hT : 0 < T)
    (hloc : (overModules (C.O 0) T).encard ≤ localBound p T)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : K ∈ overModules (C.O 0) T) :
    ∃ j α, α ≠ 0 ∧ K = rmul (C.I j) α := by
  by_contra hne
  push Not at hne
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hloc
  have : Finite (overModules (C.O 0) T) := hfin.to_subtype
  by_cases hsq : IsSquare T
  · obtain ⟨m, rfl⟩ := hsq
    have hm : 0 < m := Nat.pos_of_mul_pos_left hT
    rw [← sq] at hK hcard hfin this
    rw [localBound_sq] at hcard
    -- the listed modules and `K`
    let F : Option (Σ j, C.overIdeals j (m ^ 2)) → overModules (C.O 0) (m ^ 2) :=
      fun o ↦ match o with
        | none => ⟨K, hK⟩
        | some x => ⟨x.2.1, C.left_mul_of_mem_overIdeals x.2.2⟩
    have hF : Function.Injective F := by
      rintro (_ | ⟨j, K₁, hK₁⟩) (_ | ⟨j', K₂, hK₂⟩) h12
      · rfl
      · obtain ⟨_, _, α, hα, e⟩ := hK₂
        exact absurd (congrArg Subtype.val h12 |>.trans e) (hne j' α hα)
      · obtain ⟨_, _, α, hα, e⟩ := hK₁
        exact absurd ((congrArg Subtype.val h12).symm.trans e) (hne j α hα)
      · have e : K₁ = K₂ := congrArg Subtype.val h12
        obtain ⟨_, _, α, hα, e₁⟩ := hK₁
        obtain ⟨_, _, β, hβ, e₂⟩ := hK₂
        have hj : j = j' := C.eq_of_rmul_eq hα hβ (e₁.symm.trans (e.trans e₂))
        subst hj
        exact congrArg some (Sigma.subtype_ext rfl e)
    have hfinO : Finite (Option (Σ j, C.overIdeals j (m ^ 2))) := Finite.of_injective F hF
    have hfinS : Finite (Σ j, C.overIdeals j (m ^ 2)) :=
      Finite.of_injective (some : _ → Option _) (Option.some_injective _)
    have hfinj : ∀ j, Finite (C.overIdeals j (m ^ 2)) := fun j ↦
      Finite.of_injective (fun x ↦ (⟨j, x⟩ : Σ j, C.overIdeals j (m ^ 2)))
        (fun x y hxy ↦ by simpa using hxy)
    have hle := Nat.card_le_card_of_injective F hF
    rw [Finite.card_option, Nat.card_sigma, Nat.card_coe_set_eq] at hle
    have hsum : ∑ j, (Nat.card (C.overIdeals j (m ^ 2)) : ℚ) = sigmaN p m := by
      rw [← C.sum_natCard_idealsOfNorm hm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.card_congr (C.overIdealsEquiv j hm)]
    have hpos : (0 : ℤ) ≤ sigmaN p m := by
      have : (0 : ℚ) ≤ sigmaN p m := by
        rw [← hsum]; exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
      exact_mod_cast this
    have h1 : ((∑ j, Nat.card (C.overIdeals j (m ^ 2)) + 1 : ℕ) : ℚ) ≤
        ((sigmaN p m).toNat : ℚ) := by exact_mod_cast hle.trans hcard
    push_cast at h1
    rw [hsum] at h1
    have h2 : (((sigmaN p m).toNat : ℤ) : ℚ) = (sigmaN p m : ℚ) := by
      rw [Int.toNat_of_nonneg hpos]
    rw [← h2] at h1
    push_cast at h1
    linarith
  · rw [localBound_of_not_isSquare hsq, nonpos_iff_eq_zero, Set.ncard_eq_zero hfin] at hcard
    rw [hcard] at hK
    exact hK

/-- **Completeness from the local count**: every left `O_0`-lattice is in the class of some
`I_j`. -/
theorem classOf_surjective
    (hloc : ∀ T, 0 < T → (overModules (C.O 0) T).encard ≤ localBound p T) :
    Function.Surjective C.classOf := by
  intro c
  induction c using Quotient.inductionOn with
  | h I =>
    obtain ⟨α, hα, T, hT, hK⟩ := exists_overModule C.hc₁ C.hc₃
      ⟨C.glue 0 0, by rw [C.latt_glue_zero, C.I_zero]⟩ I.2
    obtain ⟨j, β, hβ, e⟩ := C.exists_eq_rmul_of_mem_overModules hT (hloc T hT) hK
    refine ⟨j, Quotient.sound ⟨β * qinv α, ?_, ?_⟩⟩
    · rw [qnrd_mul, qnrd_qinv]
      exact mul_ne_zero (qnrd_ne_zero C.hc₁ C.hc₃ hβ) (inv_ne_zero hα)
    · show I.1 = rmul (C.I j) (β * qinv α)
      rw [← rmul_rmul, ← e, rmul_rmul, mul_qinv hα, rmul_one]

/-- **Completeness from a bound on representatives**: if every class has a co-integral
representative of index `≤ M` and the local count holds for `T ≤ M`. -/
theorem classOf_surjective_of_bounded (M : ℕ)
    (hrep : ∀ I, IsLeftLattice (C.O 0) I →
      ∃ α, qnrd α ≠ 0 ∧ ∃ T, 0 < T ∧ T ≤ M ∧ rmul I α ∈ overModules (C.O 0) T)
    (hloc : ∀ T, 0 < T → T ≤ M → (overModules (C.O 0) T).encard ≤ localBound p T) :
    Function.Surjective C.classOf := by
  intro c
  induction c using Quotient.inductionOn with
  | h I =>
    obtain ⟨α, hα, T, hT, hTM, hK⟩ := hrep I.1 I.2
    obtain ⟨j, β, hβ, e⟩ := C.exists_eq_rmul_of_mem_overModules hT (hloc T hT hTM) hK
    refine ⟨j, Quotient.sound ⟨β * qinv α, ?_, ?_⟩⟩
    · rw [qnrd_mul, qnrd_qinv]
      exact mul_ne_zero (qnrd_ne_zero C.hc₁ C.hc₃ hβ) (inv_ne_zero hα)
    · show I.1 = rmul (C.I j) (β * qinv α)
      rw [← rmul_rmul, ← e, rmul_rmul, mul_qinv hα, rmul_one]

/-- **The listed classes are all the classes.** -/
noncomputable def classEquiv (hsurj : Function.Surjective C.classOf) : Fin h ≃ LeftClass (C.O 0) :=
  Equiv.ofBijective C.classOf ⟨C.classOf_injective, hsurj⟩

theorem rightOrder_I (j : Fin h) : rightOrder (C.I j) = C.O j :=
  SetLike.coe_injective (C.right_order j).symm

theorem unitCount_classOf (j : Fin h) : (C.classOf j).unitCount = Nat.card (C.O j)ˣ := by
  show Nat.card (rightOrder (C.I j))ˣ = _
  rw [C.rightOrder_I]

/-- **Eichler's mass formula over all left ideal classes**, given completeness:
`∑ᶠ [I] ∈ Cls_L O_0, 1/#O_R(I)^× = (p − 1)/24`. -/
theorem mass_all [NeZero p] (hsurj : Function.Surjective C.classOf) :
    ∑ᶠ c : LeftClass (C.O 0), (1 : ℚ) / c.unitCount = ((p : ℚ) - 1) / 24 := by
  rw [← finsum_comp_equiv (C.classEquiv hsurj), finsum_eq_sum_of_fintype, ← C.mass]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  show (1 : ℚ) / (C.classOf j).unitCount = _
  rw [C.unitCount_classOf]

/-- **Finiteness and the class number.** -/
theorem natCard_leftClass (hsurj : Function.Surjective C.classOf) :
    Nat.card (LeftClass (C.O 0)) = h := by
  rw [← Nat.card_congr (C.classEquiv hsurj), Nat.card_eq_fintype_card, Fintype.card_fin]

end ClassList

end TauTrack.MassFormula
