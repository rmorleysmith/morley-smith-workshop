module

public import TauTrack.MassFormula.LatticeIndex

/-!
# Right translates of a lattice and their count

**The model.** In the definite algebra `B = ℍ[ℚ, c₁, 0, c₃]` (`c₁, c₃ < 0`), a left ideal class of an
order `O` is the set of right translates `I α = {x α : x ∈ I}` (`rmul I α`, `α ≠ 0`) of a left
`O`-ideal `I`; two left ideals are in the same class when one is a right translate of the other.
An **integral** ideal is one contained in `O`, and its reduced norm `m` is read off the index,
`[O : J] = m²` (the corpus normalisation: the corpus ideals `I_i` are left ideals of `O_0`,
`Q{p}Orders.lean`).

This file is generic in the algebra and in the lattices:

* `qinv α = nrd(α)⁻¹ ᾱ`, the inverse in the division algebra (`mul_qinv`, `qinv_mul`);
* `rmul`, `rmul_rmul`, `rmul_one`, `rmul_unit`: right translation is an action, and a unit of the
  right order fixes `I`;
* `rmul_eq_rmul`: **if `I α = I β` (`α ≠ 0`), then `β α⁻¹` is a unit of the right order of `I`**;
* `shell I O c = {α : I α ⊆ O, nrd α = c}` and `translates I O c = {I α : α ∈ shell I O c}`;
* `natCard_translates_mul`: **`#translates · #R^× = #shell`**, `R` the right order of `I`: the
  integral translates of `I` with `nrd α = c` are the elements of the shell modulo the free action of
  `R^×` on the left (Eichler; Gross 1987, §1);
* `inv_eq_image_star`: under the hypotheses that make `s Ī` the inverse of `I` (`I Ī s ⊆ O`,
  `1 ∈ s Ī I`, `O` closed under conjugation and `O I ⊆ I`), `{α : I α ⊆ O} = s Ī`;
* `natCard_shell_eq`: hence **`#shell I O c = #{y ∈ I : nrd y = c/s²}`**.

Classical (recalled): Eichler (1937, 1955), Deuring (1950), Gross (1987, §1), Voight,
*Quaternion Algebras*, §17.4 (ideal classes) and §41.1 (Brandt matrices count integral ideals). No
novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ}

/-! ## Inverses -/

/-- The inverse `nrd(α)⁻¹ ᾱ`. -/
def qinv (α : ℍ[ℚ, c₁, 0, c₃]) : ℍ[ℚ, c₁, 0, c₃] := (qnrd α)⁻¹ • star α

theorem mul_qinv {α : ℍ[ℚ, c₁, 0, c₃]} (h : qnrd α ≠ 0) : α * qinv α = 1 := by
  rw [qinv, mul_smul_comm, mul_star_eq_qnrd, ← QuaternionAlgebra.coe_smul, smul_eq_mul,
    inv_mul_cancel₀ h, QuaternionAlgebra.coe_one]

theorem qinv_mul {α : ℍ[ℚ, c₁, 0, c₃]} (h : qnrd α ≠ 0) : qinv α * α = 1 := by
  rw [qinv, smul_mul_assoc, star_mul_eq_qnrd, ← QuaternionAlgebra.coe_smul, smul_eq_mul,
    inv_mul_cancel₀ h, QuaternionAlgebra.coe_one]

theorem qnrd_qinv (α : ℍ[ℚ, c₁, 0, c₃]) : qnrd (qinv α) = (qnrd α)⁻¹ := by
  rw [qinv, qnrd_smul, qnrd_star]
  rcases eq_or_ne (qnrd α) 0 with h | h
  · simp [h]
  · field_simp

theorem qnrd_ne_zero (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {α : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0) :
    qnrd α ≠ 0 := fun h ↦ hα ((nrd_eq_zero_iff_of_neg hc₁ hc₃ α).mp h)

theorem qnrd_pos (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {α : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0) :
    0 < qnrd α :=
  lt_of_le_of_ne (nrd_nonneg_of_neg hc₁ hc₃ α) (qnrd_ne_zero hc₁ hc₃ hα).symm

/-! ## Right translates -/

/-- **The right translate `I α = {x α : x ∈ I}`.** -/
def rmul (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (α : ℍ[ℚ, c₁, 0, c₃]) :
    AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  I.map (AddMonoidHom.mulRight α)

theorem mem_rmul {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {α y : ℍ[ℚ, c₁, 0, c₃]} :
    y ∈ rmul I α ↔ ∃ x ∈ I, x * α = y := by
  simp [rmul]

theorem mul_mem_rmul {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ I)
    (α : ℍ[ℚ, c₁, 0, c₃]) : x * α ∈ rmul I α :=
  mem_rmul.mpr ⟨x, hx, rfl⟩

theorem rmul_rmul (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (α β : ℍ[ℚ, c₁, 0, c₃]) :
    rmul (rmul I α) β = rmul I (α * β) := by
  ext y
  simp only [mem_rmul]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul_assoc _ _ _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x * α, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩

theorem rmul_one (I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : rmul I 1 = I := by
  ext y
  simp [mem_rmul]

theorem rmul_le_of_mem {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {γ : ℍ[ℚ, c₁, 0, c₃]}
    (hγ : ∀ y ∈ I, y * γ ∈ I) : rmul I γ ≤ I := by
  rintro _ ⟨x, hx, rfl⟩
  exact hγ x hx

/-- `I γ = I` when `γ` and `γ⁻¹` lie in the right order of `I`. -/
theorem rmul_eq_self {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {γ γ' : ℍ[ℚ, c₁, 0, c₃]}
    (hγ : ∀ y ∈ I, y * γ ∈ I) (hγ' : ∀ y ∈ I, y * γ' ∈ I) (h : γ' * γ = 1) : rmul I γ = I := by
  refine le_antisymm (rmul_le_of_mem hγ) fun y hy ↦ ?_
  exact mem_rmul.mpr ⟨y * γ', hγ' y hy, by rw [mul_assoc, h, mul_one]⟩

/-- **The stabiliser.** If `I α = I β` with `α ≠ 0`, then `γ = β α⁻¹` satisfies `I γ = I`, so `γ` and
`γ⁻¹ = α β⁻¹` lie in the right order of `I`. -/
theorem rmul_eq_rmul {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {α β : ℍ[ℚ, c₁, 0, c₃]}
    (hα : qnrd α ≠ 0) (h : rmul I α = rmul I β) : rmul I (β * qinv α) = I := by
  rw [← rmul_rmul, ← h, rmul_rmul, mul_qinv hα, rmul_one]

theorem mem_rightOrder_of_rmul_eq {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {γ : ℍ[ℚ, c₁, 0, c₃]}
    (h : rmul I γ = I) : ∀ y ∈ I, y * γ ∈ I := fun _ hy ↦ h ▸ mul_mem_rmul hy γ

/-! ## A unit of the right order from a stabilising element -/

section Units

variable {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {R : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- The unit `γ` of `R` with inverse `γ'`. -/
def mkUnit (hR : (R : Set ℍ[ℚ, c₁, 0, c₃]) = {x | ∀ y ∈ I, y * x ∈ I})
    {γ γ' : ℍ[ℚ, c₁, 0, c₃]} (hγ : ∀ y ∈ I, y * γ ∈ I) (hγ' : ∀ y ∈ I, y * γ' ∈ I)
    (h₁ : γ * γ' = 1) (h₂ : γ' * γ = 1) : Rˣ where
  val := ⟨γ, by rw [← SetLike.mem_coe, hR]; exact hγ⟩
  inv := ⟨γ', by rw [← SetLike.mem_coe, hR]; exact hγ'⟩
  val_inv := Subtype.ext h₁
  inv_val := Subtype.ext h₂

theorem unit_mem_rightOrder (hR : (R : Set ℍ[ℚ, c₁, 0, c₃]) = {x | ∀ y ∈ I, y * x ∈ I})
    (u : Rˣ) : ∀ y ∈ I, y * ((u : R) : ℍ[ℚ, c₁, 0, c₃]) ∈ I := by
  have := (u : R).2
  rw [← SetLike.mem_coe, hR] at this
  exact this

/-- **A unit of the right order fixes `I`**: `I u = I`. -/
theorem rmul_unit (hR : (R : Set ℍ[ℚ, c₁, 0, c₃]) = {x | ∀ y ∈ I, y * x ∈ I}) (u : Rˣ) :
    rmul I ((u : R) : ℍ[ℚ, c₁, 0, c₃]) = I :=
  rmul_eq_self (unit_mem_rightOrder hR u) (unit_mem_rightOrder hR u⁻¹)
    (by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one])

end Units

/-! ## The shell and the translates -/

/-- **The shell** `{α : I α ⊆ O, nrd α = c}`. -/
def shell (I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (c : ℚ) : Set ℍ[ℚ, c₁, 0, c₃] :=
  {α | (∀ y ∈ I, y * α ∈ O) ∧ qnrd α = c}

/-- **The integral translates** `{I α : I α ⊆ O, nrd α = c}`. -/
def translates (I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (c : ℚ) : Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {J | ∃ α ∈ shell I O c, J = rmul I α}

/-- **`#translates · #R^× = #shell`**: the integral right translates `I α` with `nrd α = c` are the
elements `α` of the shell modulo left multiplication by the units of the right order `R` of `I`,
which act freely. -/
theorem natCard_translates_mul (I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (R : Subring ℍ[ℚ, c₁, 0, c₃]) (hR : (R : Set ℍ[ℚ, c₁, 0, c₃]) = {x | ∀ y ∈ I, y * x ∈ I})
    (hun : ∀ u : Rˣ, qnrd ((u : R) : ℍ[ℚ, c₁, 0, c₃]) = 1) {c : ℚ} (hc : 0 < c) :
    Nat.card (translates I O c) * Nat.card Rˣ = Nat.card (shell I O c) := by
  classical
  have hne : ∀ {α}, α ∈ shell I O c → qnrd α ≠ 0 := fun h ↦ by rw [h.2]; exact hc.ne'
  -- a chosen generator of each translate
  have hgen : ∀ J : translates I O c, ∃ α ∈ shell I O c, J.1 = rmul I α := fun J ↦ J.2
  choose g hg hgJ using hgen
  have hmem : ∀ (J : translates I O c) (u : Rˣ),
      ((u : R) : ℍ[ℚ, c₁, 0, c₃]) * g J ∈ shell I O c := by
    intro J u
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · rw [← mul_assoc]
      exact (hg J).1 _ (unit_mem_rightOrder hR u y hy)
    · rw [qnrd_mul, hun u, one_mul, (hg J).2]
  let F : translates I O c × Rˣ → shell I O c := fun ⟨J, u⟩ ↦ ⟨_, hmem J u⟩
  have hrmul : ∀ (J : translates I O c) (u : Rˣ),
      rmul I (((u : R) : ℍ[ℚ, c₁, 0, c₃]) * g J) = J.1 := by
    intro J u
    rw [← rmul_rmul, rmul_unit hR, hgJ]
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨J, u⟩ ⟨J', u'⟩ h
      have h' : ((u : R) : ℍ[ℚ, c₁, 0, c₃]) * g J = ((u' : R) : ℍ[ℚ, c₁, 0, c₃]) * g J' :=
        congrArg Subtype.val h
      have hJ : J = J' := Subtype.ext (by rw [← hrmul J u, ← hrmul J' u', h'])
      subst hJ
      have hu : ((u : R) : ℍ[ℚ, c₁, 0, c₃]) = ((u' : R) : ℍ[ℚ, c₁, 0, c₃]) := by
        have := congrArg (· * qinv (g J)) h'
        simpa only [mul_assoc, mul_qinv (hne (hg J)), mul_one] using this
      exact Prod.ext rfl (Units.ext (Subtype.ext hu))
    · rintro ⟨β, hβ⟩
      let J : translates I O c := ⟨rmul I β, β, hβ, rfl⟩
      have hα := hne (hg J)
      have heq : rmul I (g J) = rmul I β := (hgJ J).symm
      have hst := rmul_eq_rmul hα heq
      have hβ0 := hne hβ
      -- `γ = β α⁻¹` and `γ⁻¹ = α β⁻¹`
      have hst' : rmul I (g J * qinv β) = I := rmul_eq_rmul hβ0 heq.symm
      have h₁ : (β * qinv (g J)) * (g J * qinv β) = 1 := by
        rw [mul_assoc, ← mul_assoc (qinv (g J)), qinv_mul hα, one_mul, mul_qinv hβ0]
      have h₂ : (g J * qinv β) * (β * qinv (g J)) = 1 := by
        rw [mul_assoc, ← mul_assoc (qinv β), qinv_mul hβ0, one_mul, mul_qinv hα]
      let u : Rˣ := mkUnit hR (mem_rightOrder_of_rmul_eq hst)
        (mem_rightOrder_of_rmul_eq hst') h₁ h₂
      refine ⟨⟨J, u⟩, Subtype.ext ?_⟩
      show (β * qinv (g J)) * g J = β
      rw [mul_assoc, qinv_mul hα, mul_one]
  rw [← Nat.card_prod]
  exact Nat.card_eq_of_bijective F hF

/-! ## The shell as a set of conjugates -/

/-- **`{α : I α ⊆ O} = s Ī`** when `I Ī s ⊆ O`, `1 ∈ s Ī I`, `Ō = O` and `O I ⊆ I`. -/
theorem inv_eq_image_star {I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {s : ℚ}
    (hstar : ∀ o ∈ O, star o ∈ O) (hOI : ∀ o ∈ O, ∀ y ∈ I, o * y ∈ I)
    (hin : ∀ y ∈ I, ∀ y' ∈ I, s • (y * star y') ∈ O) (hone : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt s I I)
    (α : ℍ[ℚ, c₁, 0, c₃]) : (∀ y ∈ I, y * α ∈ O) ↔ ∃ y ∈ I, α = s • star y := by
  constructor
  · intro h
    let g : ℍ[ℚ, c₁, 0, c₃] →+ ℍ[ℚ, c₁, 0, c₃] :=
      { toFun := fun y ↦ s • star y
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [smul_add] }
    have hg : ∀ y, g y = s • star y := fun y ↦ rfl
    have hle : prodLatt s I I ≤ (I.map g).comap (AddMonoidHom.mulRight α) := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [SetLike.mem_coe, AddSubgroup.mem_comap, AddMonoidHom.coe_mulRight,
        AddSubgroup.mem_map]
      refine ⟨star (y * α) * x, hOI _ (hstar _ (h y hy)) x hx, ?_⟩
      rw [hg, star_mul, star_star, smul_mul_assoc, mul_assoc]
    have h1 := hle hone
    simp only [AddSubgroup.mem_comap, AddMonoidHom.coe_mulRight, one_mul,
      AddSubgroup.mem_map] at h1
    obtain ⟨y, hy, hy'⟩ := h1
    exact ⟨y, hy, by rw [← hy', hg]⟩
  · rintro ⟨y, hy, rfl⟩ y' hy'
    rw [mul_smul_comm]
    exact hin y' hy' y hy

theorem nrd_eq_qnrd (x : ℍ[ℚ, c₁, 0, c₃]) : nrd x = qnrd x := rfl

/-- **The shell is the set of conjugates of a norm shell of `I`**: `#shell I O c = #{y ∈ I : nrd y =
c/s²}`. -/
theorem natCard_shell_eq {I O : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {s : ℚ} (hs : s ≠ 0)
    (hstar : ∀ o ∈ O, star o ∈ O) (hOI : ∀ o ∈ O, ∀ y ∈ I, o * y ∈ I)
    (hin : ∀ y ∈ I, ∀ y' ∈ I, s • (y * star y') ∈ O) (hone : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt s I I)
    (c : ℚ) :
    Nat.card (shell I O c) = {x : I | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c / s ^ 2}.ncard := by
  rw [← Nat.card_coe_set_eq]
  symm
  have hiff := inv_eq_image_star hstar hOI hin hone
  refine Nat.card_eq_of_bijective (fun x ↦ ⟨s • star (x.1 : ℍ[ℚ, c₁, 0, c₃]),
    (hiff _).mpr ⟨x.1, x.1.2, rfl⟩, ?_⟩) ⟨?_, ?_⟩
  · have hx := x.2
    simp only [Set.mem_ofPred_eq, nrd_eq_qnrd] at hx
    rw [qnrd_smul, qnrd_star, hx]
    field_simp
  · intro x x' h
    have h' : s • star (x.1 : ℍ[ℚ, c₁, 0, c₃]) = s • star (x'.1 : ℍ[ℚ, c₁, 0, c₃]) :=
      congrArg Subtype.val h
    have := star_injective (smul_right_injective _ hs h')
    exact Subtype.ext (Subtype.ext this)
  · rintro ⟨α, hα, hc⟩
    obtain ⟨y, hy, rfl⟩ := (hiff α).mp hα
    refine ⟨⟨⟨y, hy⟩, ?_⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, nrd_eq_qnrd]
    rw [qnrd_smul, qnrd_star] at hc
    rw [← hc]
    field_simp

end TauTrack.MassFormula
