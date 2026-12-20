module

public import TauTrack.MassFormula.IdealClass
public import TauTrack.MassFormula.ConstantTerm
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite

/-!
# A list of left ideal classes: the shared lemma and distinctness

`ClassList p c₁ c₃ h` packages the data that the generator `gen_quat.py p` produces at a prime level
`p` (`TernarySplit/Q{p}*.lean`): orders `O_i` and left `O_0`-ideals `I_i` (`I_0 = O_0`) with reduced
norms `nI i`, right orders `O_i`, the gluings `glue i j` of the lattices `I_i⁻¹ I_j` (form
`2 nrd / n`), the weights `w_i = #O_i^×/2`, `B(1) = 1` off the diagonal, and the row sums of row `0`
(from the theta–Eisenstein comparison of `BrandtTheta.lean`).

**Normalisation.** The corpus Brandt matrix is `B(m)_ij = r_ij(2m)/(2 w_j)`, `r_ij` the
representation numbers of `I_i⁻¹ I_j` (left order `O_i`, right order `O_j`). Row `0` uses
`I_0⁻¹ I_j = I_j`, and `B(m)_0j` counts integral left `O_0`-ideals in the class of `I_j`.

* `natCard_ideals`: **the shared lemma.** The integral left `O_0`-ideals of reduced norm `m` in the
  class of `I_j`, `idealsOfNorm j m = {J ≤ O_0 : [O_0 : J] = m², J = I_j α}`, number
  `r_0j(2m)/#O_j^× = B(m)_0j`: they are the elements `α ∈ I_j⁻¹ = s_j Ī_j` with
  `nrd α = m/nrd(I_j)` modulo `O_j^×` (`IdealClass.natCard_translates_mul`), and conjugation
  identifies these with the vectors of `I_j` of normalised norm `m` (`IdealClass.natCard_shell_eq`).
* `mem_idealsOfNorm_iff`: `I_j α ⊆ O_0` has index `(nrd(I_j) nrd(α))²` (`LatticeIndex`), so the
  norm read off the index is `nrd(I_j) nrd(α)`.
* `eq_of_rmul_eq`: **the listed classes are distinct**: `I_i α = I_j β` forces `i = j`. If
  `I_j = I_i γ` then `I_i⁻¹ I_j = O_i γ`, two bases of one lattice have the same Gram determinant, so
  `nrd γ` is the norm of `I_i⁻¹ I_j` and `γ` is a vector of normalised norm `1`; `B(1) = 1` leaves
  none off the diagonal.
* `sum_natCard_idealsOfNorm`: **the listed classes account for `σ₁⁽ᵖ⁾(m)` integral ideals of norm
  `m`**, for every `m ≥ 1`, and they are pairwise disjoint (`disjoint_idealsOfNorm`).

Classical (recalled): Eichler (1955), Gross (1987, §1: "`B_ij(m)` is the number of integral ideals
of norm `m` in the class of `I_j`"), Pizer (1980), Voight, *Quaternion Algebras*, Prop. 41.2.4. No
novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.GrossZagier.QuaternionBrandtSystem TauTrack.TernarySplit.ThetaBrandt
open TauCeti.IntegralLattice

variable {c₁ c₃ : ℚ}

/-! ## Finiteness of shells -/

theorem norm_coordEquiv {N : ℕ} (L : EvenQuatGram N) (v : Fin 4 → ℤ) :
    L.lattice.norm (L.coordEquiv v : Fin 4 → ℚ) = (qf L.G (v 0) (v 1) (v 2) (v 3) : ℤ) := by
  have h := L.norm_point (v 0, v 1, v 2, v 3)
  have e : L.point (v 0, v 1, v 2, v 3) = L.coordEquiv v := by
    rw [EvenQuatGram.point]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h

/-- **The norm shells of a gluing are finite.** -/
theorem finite_shell_glue {q : ℕ} (Q : QuatGlue q c₁ c₃) (c : ℚ) :
    {x : latt Q.b | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c}.Finite := by
  have hfin := Q.L.isPosDef_lattice.finite_vectorsOfNorm (2 * c / Q.n)
  have hS : {v : Fin 4 → ℤ | Q.L.coordEquiv v ∈ Q.L.lattice.vectorsOfNorm (2 * c / Q.n)}.Finite :=
    hfin.preimage Q.L.coordEquiv.injective.injOn
  refine (hS.image fun v ↦ (⟨ofCoord Q.b v, v, rfl⟩ : latt Q.b)).subset ?_
  rintro ⟨_, v, rfl⟩ hx
  refine ⟨v, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, mem_vectorsOfNorm] at hx ⊢
  rw [norm_coordEquiv, Q.two_qnrd v, ← nrd_eq_qnrd, hx]

/-- `{x : A | P x}.ncard` depends only on the subgroup `A`. -/
theorem ncard_congr_subgroup {X : Type*} [AddGroup X] {A A' : AddSubgroup X} (h : A = A')
    (P : X → Prop) : {x : A | P x}.ncard = {x : A' | P x}.ncard := by
  subst h
  rfl

/-! ## The structure -/

/-- **A list of left ideal classes** of the maximal order `O_0` of `ℍ[ℚ, c₁, 0, c₃]` at level `p`,
as produced by `gen_quat.py p`. -/
structure ClassList (p : ℕ) (c₁ c₃ : ℚ) (h : ℕ) [NeZero h] where
  /-- The orders `O_i` (the right orders of the `I_i`). -/
  O : Fin h → Subring ℍ[ℚ, c₁, 0, c₃]
  /-- The left `O_0`-ideals `I_i`. -/
  I : Fin h → AddSubgroup ℍ[ℚ, c₁, 0, c₃]
  /-- The reduced norms `nrd(I_i)`. -/
  nI : Fin h → ℕ
  /-- `s_i = 1/nrd(I_i)`. -/
  s : Fin h → ℚ
  /-- The weights `w_i = #O_i^×/2`. -/
  w : Fin h → ℕ
  /-- The gluings of the lattices `Ī_i I_j / nrd(I_min(i,j))`. -/
  glue : Fin h → Fin h → QuatGlue p c₁ c₃
  hc₁ : c₁ < 0
  hc₃ : c₃ < 0
  s_mul : ∀ i, s i * nI i = 1
  one_mem_zero : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ I 0
  integral : ∀ i, I i ≤ (O 0).toAddSubgroup
  star_mem : ∀ i, ∀ x ∈ O i, star x ∈ O i
  left_mul : ∀ i, ∀ o ∈ O 0, ∀ y ∈ I i, o * y ∈ I i
  right_order : ∀ i, (O i : Set ℍ[ℚ, c₁, 0, c₃]) = {x | ∀ y ∈ I i, y * x ∈ I i}
  mul_star : ∀ i, ∀ y ∈ I i, ∀ y' ∈ I i, s i • (y * star y') ∈ O 0
  star_mul : ∀ i, ∀ y ∈ I i, ∀ y' ∈ I i, s i • (star y * y') ∈ O i
  one_mem : ∀ i, (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt (s i) (I i) (I i)
  latt_glue : ∀ i j, latt (glue i j).b = prodLatt (s (min i j)) (I i) (I j)
  n_glue_zero : ∀ j, (glue 0 j).n = nI j
  n_glue_diag : ∀ i, (glue i i).n = 1
  card_units : ∀ i, Nat.card (O i)ˣ = 2 * w i
  w_pos : ∀ i, 0 < w i
  r2_one : ∀ i j, i ≠ j → r2 (glue i j).L 1 = 0
  row_sum : ∀ m, 0 < m → ∑ j, (r2 (glue 0 j).L m : ℚ) / (2 * w j) = sigmaN p m

namespace ClassList

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

theorem nI_ne (i : Fin h) : (C.nI i : ℚ) ≠ 0 := by
  intro h0
  have := C.s_mul i
  rw [h0, mul_zero] at this
  exact zero_ne_one this

theorem nI_pos (i : Fin h) : (0 : ℚ) < C.nI i :=
  lt_of_le_of_ne (Nat.cast_nonneg _) (C.nI_ne i).symm

theorem s_ne (i : Fin h) : C.s i ≠ 0 := by
  intro h0
  have := C.s_mul i
  rw [h0, zero_mul] at this
  exact zero_ne_one this

theorem nI_zero : C.nI 0 = 1 := by
  have h1 := C.n_glue_zero 0
  rw [C.n_glue_diag 0] at h1
  exact_mod_cast h1.symm

theorem s_zero : C.s 0 = 1 := by
  have := C.s_mul 0
  rwa [C.nI_zero, Nat.cast_one, mul_one] at this

/-- `I_0 = O_0`: `1 ∈ I_0`, `O_0 I_0 ⊆ I_0` and `I_0 Ī_0 ⊆ O_0`. -/
theorem I_zero : C.I 0 = (C.O 0).toAddSubgroup := by
  apply le_antisymm
  · intro y hy
    have := C.mul_star 0 y hy 1 C.one_mem_zero
    rwa [star_one, mul_one, C.s_zero, one_smul] at this
  · intro x hx
    have := C.left_mul 0 x hx 1 C.one_mem_zero
    rwa [mul_one] at this

theorem right_mul (i : Fin h) : ∀ y ∈ C.I i, ∀ x ∈ C.O i, y * x ∈ C.I i := by
  intro y hy x hx
  have : x ∈ (C.O i : Set ℍ[ℚ, c₁, 0, c₃]) := hx
  rw [C.right_order i] at this
  exact this y hy

/-- `Ī_i I_i / nrd(I_i) = O_i`. -/
theorem prodLatt_self (i : Fin h) : prodLatt (C.s i) (C.I i) (C.I i) = (C.O i).toAddSubgroup :=
  prodLatt_self_eq (fun y hy y' hy' ↦ C.star_mul i y hy y' hy') (C.one_mem i)
    (fun y hy x hx ↦ C.right_mul i y hy x hx)

theorem latt_glue_diag (i : Fin h) : latt (C.glue i i).b = (C.O i).toAddSubgroup := by
  rw [C.latt_glue, min_self, C.prodLatt_self]

/-- `I_0⁻¹ I_j = I_j`. -/
theorem latt_glue_zero (j : Fin h) : latt (C.glue 0 j).b = C.I j := by
  rw [C.latt_glue, min_eq_left (Fin.zero_le j), C.s_zero, C.I_zero]
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨o, ho, y, hy, rfl⟩
    rw [one_smul]
    exact C.left_mul j _ (C.star_mem 0 o ho) y hy
  · intro y hy
    refine AddSubgroup.subset_closure ⟨1, (C.O 0).one_mem, y, hy, ?_⟩
    rw [star_one, one_mul, one_smul]

theorem nrd_nat (i : Fin h) : ∀ x ∈ C.O i, ∃ k : ℕ, nrd x = k := by
  intro x hx
  have hx' : x ∈ latt (C.glue i i).b := by rw [C.latt_glue_diag]; exact hx
  obtain ⟨v, rfl⟩ := hx'
  exact (C.glue i i).nrd_nat (C.n_glue_diag i) v

theorem nrd_unit (i : Fin h) (u : (C.O i)ˣ) : qnrd ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 :=
  (unitsEquivNrdOne (C.O i) (C.star_mem i) (C.nrd_nat i) u).2

instance finite_units (i : Fin h) : Finite (C.O i)ˣ :=
  Nat.finite_of_card_ne_zero (by rw [C.card_units]; have := C.w_pos i; omega)

/-! ## The shared lemma -/

/-- **The integral left `O_0`-ideals of reduced norm `m` in the class of `I_j`**:
`{J ≤ O_0 : [O_0 : J] = m², J = I_j α for some α ≠ 0}`. -/
def idealsOfNorm (j : Fin h) (m : ℕ) : Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {J | J ≤ (C.O 0).toAddSubgroup ∧ J.relIndex (C.O 0).toAddSubgroup = m ^ 2 ∧
    ∃ α, α ≠ 0 ∧ J = rmul (C.I j) α}

/-- **The index of an integral translate**: `[O_0 : I_j α] = (nrd(I_j) nrd(α))²`. -/
theorem relIndex_rmul (j : Fin h) {α : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0)
    (hle : rmul (C.I j) α ≤ (C.O 0).toAddSubgroup) :
    (((rmul (C.I j) α).relIndex (C.O 0).toAddSubgroup : ℕ) : ℚ) = (qnrd α * C.nI j) ^ 2 := by
  have h := relIndex_rmul_glue C.hc₁ C.hc₃ (C.glue 0 0) (C.glue 0 j) hα (by
    rw [C.latt_glue_zero j, C.latt_glue_zero 0, C.I_zero]
    exact hle)
  rw [C.latt_glue_zero j, C.latt_glue_zero 0, C.n_glue_zero j, C.n_glue_zero 0, C.nI_zero,
    Nat.cast_one, div_one, C.I_zero] at h
  exact h

/-- **The norm read off the index is `nrd(I_j) nrd(α)`**: the integral ideals of norm `m` in the class
of `I_j` are the translates `I_j α` with `I_j α ⊆ O_0` and `nrd α = m / nrd(I_j)`. -/
theorem idealsOfNorm_eq_translates (j : Fin h) {m : ℕ} (hm : 0 < m) :
    C.idealsOfNorm j m = translates (C.I j) (C.O 0).toAddSubgroup (m / C.nI j) := by
  ext J
  constructor
  · rintro ⟨hle, hidx, α, hα, rfl⟩
    have hr := C.relIndex_rmul j hα hle
    rw [hidx] at hr
    have hpos := qnrd_pos C.hc₁ C.hc₃ hα
    have hn := C.nI_pos j
    have e : qnrd α * C.nI j = m := by
      have h1 : ((m : ℚ)) ^ 2 = (qnrd α * C.nI j) ^ 2 := by exact_mod_cast hr
      exact ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1).symm
    refine ⟨α, ⟨fun y hy ↦ hle (mul_mem_rmul hy α), ?_⟩, rfl⟩
    field_simp
    linarith
  · rintro ⟨α, ⟨hO, hc⟩, rfl⟩
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have hα : α ≠ 0 := by
      rintro rfl
      simp [qnrd] at hc
      exact absurd hc.symm (div_ne_zero hmq.ne' (C.nI_ne j))
    have hle : rmul (C.I j) α ≤ (C.O 0).toAddSubgroup := by
      rintro _ ⟨y, hy, rfl⟩
      exact hO y hy
    refine ⟨hle, ?_, α, hα, rfl⟩
    have hr := C.relIndex_rmul j hα hle
    rw [hc, div_mul_cancel₀ _ (C.nI_ne j)] at hr
    exact_mod_cast hr

/-- **The shared lemma**: `#{integral ideals of norm m in the class of I_j} · #O_j^× = r_0j(2m)`. -/
theorem natCard_idealsOfNorm_mul (j : Fin h) {m : ℕ} (hm : 0 < m) :
    Nat.card (C.idealsOfNorm j m) * (2 * C.w j) = r2 (C.glue 0 j).L m := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  rw [C.idealsOfNorm_eq_translates j hm, ← C.card_units j,
    natCard_translates_mul (C.I j) (C.O 0).toAddSubgroup (C.O j) (C.right_order j)
      (C.nrd_unit j) (div_pos hmq (C.nI_pos j)),
    natCard_shell_eq (C.s_ne j) (C.star_mem 0) (C.left_mul j) (C.mul_star j) (C.one_mem j),
    r2, (C.glue 0 j).rep_eq_ncard m]
  have e := ncard_congr_subgroup (C.latt_glue_zero j)
    (fun y ↦ nrd y = (m : ℚ) * (C.glue 0 j).n)
  rw [e, C.n_glue_zero]
  have hs : C.s j = 1 / C.nI j := by
    rw [eq_div_iff (C.nI_ne j)]
    exact C.s_mul j
  have hval : (m : ℚ) / C.nI j / C.s j ^ 2 = m * C.nI j := by
    rw [hs]
    have := C.nI_ne j
    field_simp
  rw [hval]

/-- **The shared lemma, in the corpus normalisation**: the number of integral left `O_0`-ideals of
reduced norm `m` in the class of `I_j` is `B(m)_0j = r_0j(2m)/(2 w_j)`. -/
theorem natCard_idealsOfNorm (j : Fin h) {m : ℕ} (hm : 0 < m) :
    (Nat.card (C.idealsOfNorm j m) : ℚ) = (r2 (C.glue 0 j).L m : ℚ) / (2 * C.w j) := by
  have h := C.natCard_idealsOfNorm_mul j hm
  have hw : (2 * (C.w j : ℚ)) ≠ 0 := by have := C.w_pos j; positivity
  rw [eq_div_iff hw]
  exact_mod_cast h

/-! ## Distinctness -/

/-- `Ī (J γ) s = (Ī J s) γ`. -/
theorem prodLatt_rmul (s : ℚ) (I J : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) (γ : ℍ[ℚ, c₁, 0, c₃]) :
    prodLatt s I (rmul J γ) = rmul (prodLatt s I J) γ := by
  simp only [rmul, prodLatt]
  rw [AddMonoidHom.map_closure]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, AddMonoidHom.coe_mulRight]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨y', hy', rfl⟩ := AddSubgroup.mem_map.mp hy
    exact ⟨_, ⟨x, hx, y', hy', rfl⟩, by
      simp only [AddMonoidHom.coe_mulRight, smul_mul_assoc, mul_assoc]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y * γ, mul_mem_rmul hy γ, by rw [smul_mul_assoc, mul_assoc]⟩

/-- If `I_j = I_i γ` with `i ≤ j`, then `γ` is a vector of normalised norm `1` of `I_i⁻¹ I_j`. -/
theorem r2_one_pos {i j : Fin h} (hij : i ≤ j) {γ : ℍ[ℚ, c₁, 0, c₃]} (hγ : γ ≠ 0)
    (heq : C.I j = rmul (C.I i) γ) : 0 < r2 (C.glue i j).L 1 := by
  -- the lattice `I_i⁻¹ I_j` is `O_i γ`
  have hlatt : latt (C.glue i j).b = latt (fun r ↦ (C.glue i i).b r * γ) := by
    rw [latt_mul_right, C.latt_glue, min_eq_left hij, heq, prodLatt_rmul, C.prodLatt_self,
      C.latt_glue_diag]
    rfl
  -- equal Gram determinants
  have hdet := relIndex_sq_mul_det (C.glue i j).ofCoord_injective hlatt.symm.le (by
    rw [det_gramOf_mul_right, det_gramOf_glue]
    have := qnrd_ne_zero C.hc₁ C.hc₃ hγ
    have := (C.glue i i).hq.ne_zero
    have := (C.glue i i).hn
    positivity)
  rw [hlatt, AddSubgroup.relIndex_self, Nat.cast_one, one_pow, one_mul, det_gramOf_glue,
    det_gramOf_mul_right, det_gramOf_glue, C.n_glue_diag] at hdet
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast (C.glue i i).hq.ne_zero
  have hn := (C.glue i j).n_pos
  have hg := qnrd_pos C.hc₁ C.hc₃ hγ
  have h4 : ((C.glue i j).n) ^ 4 = (qnrd γ) ^ 4 := by
    field_simp at hdet
    linarith
  have hnγ : qnrd γ = (C.glue i j).n :=
    ((pow_left_inj₀ hn.le hg.le (by norm_num : (4 : ℕ) ≠ 0)).mp h4).symm
  -- `γ` lies in the shell of normalised norm `1`
  have hγmem : γ ∈ latt (C.glue i j).b := by
    rw [hlatt, latt_mul_right]
    have h1 : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ latt (C.glue i i).b := by
      rw [C.latt_glue_diag]; exact (C.O i).one_mem
    exact ⟨1, h1, one_mul γ⟩
  rw [r2, (C.glue i j).rep_eq_ncard 1, Nat.cast_one, one_mul]
  refine (Set.ncard_pos (finite_shell_glue _ _)).mpr ⟨⟨γ, hγmem⟩, ?_⟩
  show nrd γ = (C.glue i j).n
  rw [nrd_eq_qnrd, hnγ]

theorem eq_of_rmul_eq_of_le {i j : Fin h} (hij : i ≤ j) {α β : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0)
    (hβ : β ≠ 0) (heq : rmul (C.I i) α = rmul (C.I j) β) : i = j := by
  by_contra hne
  have hβ' := qnrd_ne_zero C.hc₁ C.hc₃ hβ
  have hγ : α * qinv β ≠ 0 := by
    intro h0
    have := congrArg qnrd h0
    rw [qnrd_mul, qnrd_qinv, show qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 by simp [qnrd]] at this
    exact mul_ne_zero (qnrd_ne_zero C.hc₁ C.hc₃ hα) (inv_ne_zero hβ') this
  have hI : C.I j = rmul (C.I i) (α * qinv β) := by
    rw [← rmul_rmul, heq, rmul_rmul, mul_qinv hβ', rmul_one]
  have := C.r2_one_pos hij hγ hI
  rw [C.r2_one i j hne] at this
  exact lt_irrefl 0 this

/-- **The listed classes are distinct**: `I_i α = I_j β` (`α, β ≠ 0`) forces `i = j`. -/
theorem eq_of_rmul_eq {i j : Fin h} {α β : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : rmul (C.I i) α = rmul (C.I j) β) : i = j := by
  rcases le_total i j with hij | hji
  · exact C.eq_of_rmul_eq_of_le hij hα hβ heq
  · exact (C.eq_of_rmul_eq_of_le hji hβ hα heq.symm).symm

theorem disjoint_idealsOfNorm {i j : Fin h} (hij : i ≠ j) (m : ℕ) :
    Disjoint (C.idealsOfNorm i m) (C.idealsOfNorm j m) := by
  rw [Set.disjoint_left]
  rintro J ⟨_, _, α, hα, rfl⟩ ⟨_, _, β, hβ, hJ⟩
  exact hij (C.eq_of_rmul_eq hα hβ hJ)

/-- **The listed classes account for `σ₁⁽ᵖ⁾(m)` integral ideals of norm `m`**: `Σ_j B(m)_0j`. -/
theorem sum_natCard_idealsOfNorm {m : ℕ} (hm : 0 < m) :
    ∑ j, (Nat.card (C.idealsOfNorm j m) : ℚ) = sigmaN p m := by
  rw [← C.row_sum m hm]
  exact Finset.sum_congr rfl fun j _ ↦ C.natCard_idealsOfNorm j hm

/-- **The mass of the list**: `Σ_j 1/#O_j^× = (p − 1)/24`, by the constant term of row `0`
(`ConstantTerm.mass_eq_of_count`). -/
theorem mass [NeZero p] :
    ∑ j, (1 : ℚ) / Nat.card (C.O j)ˣ = ((p : ℚ) - 1) / 24 := by
  have h := mass_eq_of_count (fun j ↦ (C.glue 0 j).L) (fun j ↦ (2 * C.w j : ℚ)) fun m hm ↦
    C.row_sum m hm
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C.card_units]
  push_cast
  rfl

end ClassList

end TauTrack.MassFormula
