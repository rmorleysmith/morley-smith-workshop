import TauTrack.Braiding.SiegelMetaplecticTower

/-!
# Integral matrices on tuples, and the pairing of tuples of classes

Preliminaries for the Weyl operators of `TauTrack.SiegelLevel.Weyl`.

* `mv M u`: the left action `(M u)_i = ∑_j M_ij • u_j` of an integral matrix on tuples of
  elements of an abelian group; `mv_mul`, `mv_one`, `mv_fromBlocks`; the action
  `tupleAct a U` of `Braiding/SiegelMetaplecticTower.lean` is `mv Uᵀ a` (`tupleAct_eq_mv`).
* `pairC A a b = ∏_i e(b_A(a_i, b_i))`: the bicharacter of `Aⁿ` attached to a finite quadratic
  module; it is non-degenerate when `A` is (`exists_pairC_ne_one`), and integral matrices are
  moved across it by transposition (`pairC_mv`).
* `cls hL : L^∨ →+ A_L` and `ip u v = ∑_i ⟪u_i, v_i⟫` on tuples of dual vectors, with
  `pairC [u] [v] = exp(2πi · ip u v)` (`pairC_clsT`) and, for a symmetric integral matrix `S`,
  `e(weilTPhase S [w]) = exp(πi · ip w (S w))` (`expCircle_weilTPhase_clsT`).

The last two identities are what allows every phase in `ℚ/ℤ` to be computed with real inner
products of representatives in the dual lattice.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower

set_option linter.unusedSectionVars false

/-! ## Integral matrices acting on tuples -/

section Tuples

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The left action of an integral matrix on tuples: `(M u)_i = ∑_j M_ij • u_j`. -/
def mv (M : Matrix m n ℤ) (u : n → X) : m → X := fun i ↦ ∑ j, M i j • u j

theorem mv_apply (M : Matrix m n ℤ) (u : n → X) (i : m) : mv M u i = ∑ j, M i j • u j := rfl

theorem mv_mul (M : Matrix l m ℤ) (N : Matrix m n ℤ) (u : n → X) :
    mv (M * N) u = mv M (mv N u) := by
  funext i
  simp only [mv_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

@[simp]
theorem mv_one [DecidableEq n] (u : n → X) : mv (1 : Matrix n n ℤ) u = u := by
  funext i
  simp [mv_apply, Matrix.one_apply, ite_smul]

@[simp]
theorem mv_zero_left (u : n → X) : mv (0 : Matrix m n ℤ) u = 0 := by
  funext i
  simp [mv_apply]

@[simp]
theorem mv_zero (M : Matrix m n ℤ) : mv M (0 : n → X) = 0 := by
  funext i
  simp [mv_apply]

theorem mv_add (M : Matrix m n ℤ) (u v : n → X) : mv M (u + v) = mv M u + mv M v := by
  funext i
  simp [mv_apply, smul_add, Finset.sum_add_distrib]

theorem mv_neg (M : Matrix m n ℤ) (u : n → X) : mv M (-u) = -mv M u := by
  funext i
  simp [mv_apply]

theorem mv_sub (M : Matrix m n ℤ) (u v : n → X) : mv M (u - v) = mv M u - mv M v := by
  rw [sub_eq_add_neg, mv_add, mv_neg, sub_eq_add_neg]

theorem mv_add_left (M N : Matrix m n ℤ) (u : n → X) : mv (M + N) u = mv M u + mv N u := by
  funext i
  simp [mv_apply, add_smul, Finset.sum_add_distrib]

theorem mv_neg_left (M : Matrix m n ℤ) (u : n → X) : mv (-M) u = -mv M u := by
  funext i
  simp [mv_apply]

theorem mv_smul_left (c : ℤ) (M : Matrix m n ℤ) (u : n → X) : mv (c • M) u = c • mv M u := by
  funext i
  simp [mv_apply, Finset.smul_sum, smul_smul]

/-- Additive maps commute with the action of integral matrices. -/
theorem map_mv (f : X →+ Y) (M : Matrix m n ℤ) (u : n → X) :
    (fun i ↦ f (mv M u i)) = mv M fun j ↦ f (u j) := by
  funext i
  simp [mv_apply]

theorem tupleAct_eq_mv (a : n → X) (U : Matrix n n ℤ) : tupleAct a U = mv Uᵀ a := rfl

theorem mv_fromBlocks (A : Matrix n n ℤ) (B : Matrix n m ℤ) (C : Matrix m n ℤ)
    (D : Matrix m m ℤ) (p : n → X) (t : m → X) :
    mv (fromBlocks A B C D) (Sum.elim p t) = Sum.elim (mv A p + mv B t) (mv C p + mv D t) := by
  funext i
  cases i <;> simp [mv_apply, Fintype.sum_sum_type]

theorem mv_comp_inl (M : Matrix (n ⊕ m) (n ⊕ m) ℤ) (h : n ⊕ m → X) :
    mv M h ∘ Sum.inl = mv M.toBlocks₁₁ (h ∘ Sum.inl) + mv M.toBlocks₁₂ (h ∘ Sum.inr) := by
  funext i
  simp [mv_apply, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₁₂]

theorem mv_comp_inr (M : Matrix (n ⊕ m) (n ⊕ m) ℤ) (h : n ⊕ m → X) :
    mv M h ∘ Sum.inr = mv M.toBlocks₂₁ (h ∘ Sum.inl) + mv M.toBlocks₂₂ (h ∘ Sum.inr) := by
  funext i
  simp [mv_apply, Fintype.sum_sum_type, toBlocks₂₁, toBlocks₂₂]

end Tuples

/-! ## The bicharacter of `Aⁿ` -/

section PairC

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The bicharacter `(a, b) ↦ ∏_i e(b_A(a_i, b_i))` of `Aⁿ`. -/
noncomputable def pairC (A : FiniteQuadraticModule) (a b : n → A) : ℂ :=
  ∏ i, expCircle (A.toFiniteBilinearModule.pairing (a i) (b i))

variable (A : FiniteQuadraticModule)

theorem pairC_comm (a b : n → A) : pairC A a b = pairC A b a := by
  unfold pairC
  exact Finset.prod_congr rfl fun i _ ↦ by rw [A.toFiniteBilinearModule.pairing_comm]

theorem pairC_add_right (a b c : n → A) : pairC A a (b + c) = pairC A a b * pairC A a c := by
  unfold pairC
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.add_apply, FiniteBilinearModule.pairing_add_right, AddChar.map_add_eq_mul]

theorem pairC_add_left (a b c : n → A) : pairC A (a + b) c = pairC A a c * pairC A b c := by
  rw [pairC_comm, pairC_add_right, pairC_comm A c a, pairC_comm A c b]

@[simp]
theorem pairC_zero_right (a : n → A) : pairC A a 0 = 1 := by
  unfold pairC
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [Pi.zero_apply, FiniteBilinearModule.pairing_zero_right, AddChar.map_zero_eq_one]

@[simp]
theorem pairC_zero_left (a : n → A) : pairC A 0 a = 1 := by
  rw [pairC_comm, pairC_zero_right]

theorem pairC_ne_zero (a b : n → A) : pairC A a b ≠ 0 := by
  intro h
  have h1 : pairC A a (b + -b) = 1 := by rw [add_neg_cancel, pairC_zero_right]
  rw [pairC_add_right, h, zero_mul] at h1
  exact zero_ne_one h1

theorem pairC_neg_right (a b : n → A) : pairC A a (-b) = (pairC A a b)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pairC_add_right, neg_add_cancel, pairC_zero_right]

theorem pairC_neg_left (a b : n → A) : pairC A (-a) b = (pairC A a b)⁻¹ := by
  rw [pairC_comm, pairC_neg_right, pairC_comm]

theorem pairC_sub_right (a b c : n → A) :
    pairC A a (b - c) = pairC A a b * (pairC A a c)⁻¹ := by
  rw [sub_eq_add_neg, pairC_add_right, pairC_neg_right]

theorem pairC_sub_left (a b c : n → A) :
    pairC A (a - b) c = pairC A a c * (pairC A b c)⁻¹ := by
  rw [sub_eq_add_neg, pairC_add_left, pairC_neg_left]

/-- The kernel of the finite Fourier transform `weilFSiegel` is the inverse of `pairC`. -/
theorem prod_expCircle_neg_pairing (a b : n → A) :
    ∏ i, expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i)) = (pairC A a b)⁻¹ := by
  rw [← pairC_neg_right]
  unfold pairC
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.neg_apply, FiniteBilinearModule.pairing_neg_right]

/-- `pairC` as `e` of a single sum. -/
theorem pairC_eq_expCircle_sum (a b : n → A) :
    pairC A a b = expCircle (∑ i, A.toFiniteBilinearModule.pairing (a i) (b i)) := by
  rw [AddChar.map_sum_eq_prod]
  rfl

/-- Integral matrices move across the bicharacter by transposition. -/
theorem pairC_mv (M : Matrix m n ℤ) (a : n → A) (b : m → A) :
    pairC A (mv M a) b = pairC A a (mv Mᵀ b) := by
  rw [pairC_eq_expCircle_sum, pairC_eq_expCircle_sum]
  congr 1
  have h1 (i : m) : A.toFiniteBilinearModule.pairing (mv M a i) (b i) =
      ∑ j, M i j • A.toFiniteBilinearModule.pairing (a j) (b i) := by
    rw [A.toFiniteBilinearModule.pairing_comm, mv_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_zsmul, A.toFiniteBilinearModule.pairing_comm]
  have h2 (j : n) : A.toFiniteBilinearModule.pairing (a j) (mv Mᵀ b j) =
      ∑ i, M i j • A.toFiniteBilinearModule.pairing (a j) (b i) := by
    rw [mv_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, Matrix.transpose_apply]
  simp only [h1, h2]
  exact Finset.sum_comm

/-- Non-degeneracy: a non-zero tuple is detected by some character. -/
theorem exists_pairC_ne_one {A : FiniteQuadraticModule} (hA : A.IsNondegenerate) [DecidableEq n]
    {a : n → A} (ha : a ≠ 0) : ∃ b : n → A, pairC A b a ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hne : A.toFiniteBilinearModule.pairing (a i) ≠ 0 := fun h ↦
    hi (hA.1 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ : ∃ y, A.toFiniteBilinearModule.pairing (a i) y ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (AddMonoidHom.ext h)
  refine ⟨Pi.single i y, ?_⟩
  have hprod : pairC A (Pi.single i y) a =
      expCircle (A.toFiniteBilinearModule.pairing y (a i)) := by
    unfold pairC
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, FiniteBilinearModule.pairing_zero_left,
        AddChar.map_zero_eq_one]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hprod, A.toFiniteBilinearModule.pairing_comm]
  exact fun h ↦ hy (expCircle_eq_one_iff.mp h)

end PairC

/-! ## Classes of dual vectors -/

section Classes

variable {m n : Type*} [Fintype m] [Fintype n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The class map `L^∨ → A_L`, with values in the finite quadratic module of `L`. -/
noncomputable def cls (hL : IsEven L) : dual L →+ latticeModule hL :=
  (latticeEquiv hL).toAddMonoidHom.comp (L.submoduleOf (dual L)).mkQ.toAddMonoidHom

theorem cls_apply (hL : IsEven L) (x : dual L) :
    cls hL x = latticeEquiv hL (Submodule.Quotient.mk x) := rfl

theorem cls_surjective (hL : IsEven L) : Function.Surjective (cls hL) := fun a ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  exact ⟨x, by rw [cls_apply, hx, AddEquiv.apply_symm_apply]⟩

theorem cls_eq_zero_iff (hL : IsEven L) (x : dual L) : cls hL x = 0 ↔ (x : E) ∈ L := by
  rw [cls_apply, AddEquiv.map_eq_zero_iff, ZLattice.discriminantGroup_mk_eq_zero_iff]

theorem expCircle_pairing_cls (hL : IsEven L) (x y : dual L) :
    expCircle ((latticeModule hL).toFiniteBilinearModule.pairing (cls hL x) (cls hL y)) =
      cexp (2 * π * I * (⟪(x : E), (y : E)⟫ : ℝ)) := by
  rw [cls_apply, cls_apply, ← discriminantPairingChar_eq,
    hL.isIntegral.discriminantPairingChar_mk_mk]

theorem expCircle_quadratic_cls (hL : IsEven L) (x : dual L) :
    expCircle ((latticeModule hL).quadratic (cls hL x)) =
      cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ)) := by
  rw [cls_apply, ← discriminantQuadraticChar_eq, hL.discriminantQuadraticChar_mk]

/-- The tuple of classes of a tuple of dual vectors. -/
noncomputable def clsT (hL : IsEven L) (u : n → dual L) : n → latticeModule hL :=
  fun i ↦ cls hL (u i)

@[simp] theorem clsT_apply (hL : IsEven L) (u : n → dual L) (i : n) :
    clsT hL u i = cls hL (u i) := rfl

theorem clsT_surjective (hL : IsEven L) :
    Function.Surjective (clsT (n := n) hL) := fun a ↦
  ⟨fun i ↦ (cls_surjective hL (a i)).choose, funext fun i ↦ (cls_surjective hL (a i)).choose_spec⟩

@[simp] theorem clsT_zero (hL : IsEven L) : clsT (n := n) hL 0 = 0 := by
  funext i
  simp

theorem clsT_add (hL : IsEven L) (u v : n → dual L) :
    clsT hL (u + v) = clsT hL u + clsT hL v := by
  funext i
  simp

theorem clsT_neg (hL : IsEven L) (u : n → dual L) : clsT hL (-u) = -clsT hL u := by
  funext i
  simp

theorem clsT_sub (hL : IsEven L) (u v : n → dual L) :
    clsT hL (u - v) = clsT hL u - clsT hL v := by
  funext i
  simp

theorem clsT_mv (hL : IsEven L) (M : Matrix m n ℤ) (u : n → dual L) :
    clsT hL (mv M u) = mv M (clsT hL u) :=
  map_mv (cls hL) M u

/-- The sum `∑_i ⟪u_i, v_i⟫` of inner products of two tuples of dual vectors. -/
noncomputable def ip (u v : n → dual L) : ℝ := ∑ i, ⟪(u i : E), (v i : E)⟫

theorem ip_comm (u v : n → dual L) : ip u v = ip v u := by
  unfold ip
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

theorem ip_add_left (u v w : n → dual L) : ip (u + v) w = ip u w + ip v w := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.add_apply, Submodule.coe_add, inner_add_left]

theorem ip_add_right (u v w : n → dual L) : ip u (v + w) = ip u v + ip u w := by
  rw [ip_comm, ip_add_left, ip_comm v, ip_comm w]

theorem ip_neg_left (u v : n → dual L) : ip (-u) v = -ip u v := by
  unfold ip
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.neg_apply, Submodule.coe_neg, inner_neg_left]

theorem ip_neg_right (u v : n → dual L) : ip u (-v) = -ip u v := by
  rw [ip_comm, ip_neg_left, ip_comm]

theorem ip_sub_left (u v w : n → dual L) : ip (u - v) w = ip u w - ip v w := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, sub_eq_add_neg]

theorem ip_sub_right (u v w : n → dual L) : ip u (v - w) = ip u v - ip u w := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, sub_eq_add_neg]

@[simp] theorem ip_zero_left (u : n → dual L) : ip 0 u = 0 := by
  simp [ip]

@[simp] theorem ip_zero_right (u : n → dual L) : ip u 0 = 0 := by
  simp [ip]

theorem coe_mv (M : Matrix m n ℤ) (u : n → dual L) (i : m) :
    ((mv M u i : dual L) : E) = ∑ j, (M i j : ℝ) • (u j : E) := by
  simp only [mv_apply, Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]

/-- Integral matrices move across `ip` by transposition. -/
theorem ip_mv (M : Matrix m n ℤ) (u : n → dual L) (v : m → dual L) :
    ip (mv M u) v = ip u (mv Mᵀ v) := by
  unfold ip
  simp only [coe_mv, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- `ip u (S v)` as a double sum. -/
theorem ip_mv_right (S : Matrix n n ℤ) (u v : n → dual L) :
    ip u (mv S v) = ∑ i, ∑ j, (S i j : ℝ) * ⟪(u i : E), (v j : E)⟫ := by
  unfold ip
  simp only [coe_mv, inner_sum, inner_smul_right]

/-- On classes of dual vectors the bicharacter is `exp(2πi ∑_i ⟪u_i, v_i⟫)`. -/
theorem pairC_clsT (hL : IsEven L) (u v : n → dual L) :
    pairC (latticeModule hL) (clsT hL u) (clsT hL v) = cexp (2 * π * I * (ip u v : ℝ)) := by
  unfold pairC ip
  simp only [clsT_apply, expCircle_pairing_cls]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

private theorem sum_symm_eq_diag_add_two_mul_lt [DecidableEq n] (F : n → n → ℂ)
    (hF : ∀ i j, F i j = F j i) :
    (∑ i : n, ∑ j : n, F i j) =
      (∑ i : n, F i i) +
        2 * ∑ i : n, ∑ j : n with Fintype.equivFin n i < Fintype.equivFin n j, F i j := by
  let e := Fintype.equivFin n
  have hpt (i j : n) :
      F i j = (if i = j then F i j else 0) +
        (if e i < e j then F i j else 0) +
        (if e j < e i then F i j else 0) := by
    rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
    · have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt)
      simp [hij, hlt, lt_asymm hlt]
    · have hij : i = j := e.injective heq
      subst hij
      simp
    · have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hgt)
      simp [hij, hgt, lt_asymm hgt]
  conv_lhs => enter [2, i, 2, j]; rw [hpt i j]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : n, ∑ j : n, if i = j then F i j else 0) = ∑ i : n, F i i := by simp
  have hlt1 : (∑ i : n, ∑ j : n, if e i < e j then F i j else 0) =
      ∑ i : n, ∑ j : n with e i < e j, F i j := by
    simp [Finset.sum_filter]
  have hlt2 : (∑ i : n, ∑ j : n, if e j < e i then F i j else 0) =
      ∑ i : n, ∑ j : n with e i < e j, F i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ hF i j
  rw [hdiag, hlt1, hlt2, add_assoc, ← two_mul]

/-- For a symmetric integral matrix `S` the quadratic phase of `weilTSiegel` at a tuple of
classes is `exp(πi ∑_{i,j} S_ij ⟪w_i, w_j⟫)`. -/
theorem expCircle_weilTPhase_clsT [DecidableEq n] (hL : IsEven L) {S : Matrix n n ℤ}
    (hS : S.IsSymm) (w : n → dual L) :
    expCircle (weilTPhase (latticeModule hL) S (clsT hL w)) =
      cexp (π * I * (ip w (mv S w) : ℝ)) := by
  have hsym : ∀ i j : n,
      (S i j : ℂ) * (⟪(w i : E), (w j : E)⟫ : ℂ) =
        (S j i : ℂ) * (⟪(w j : E), (w i : E)⟫ : ℂ) :=
    fun i j ↦ by rw [hS.apply i j, real_inner_comm]
  have hip : ((ip w (mv S w) : ℝ) : ℂ) =
      ∑ i : n, ∑ j : n, (S i j : ℂ) * (⟪(w i : E), (w j : E)⟫ : ℂ) := by
    rw [ip_mv_right]
    push_cast
    rfl
  rw [hip, sum_symm_eq_diag_add_two_mul_lt _ hsym, mul_add, Complex.exp_add, weilTPhase,
    AddChar.map_add_eq_mul]
  congr 1
  · rw [Finset.mul_sum, Complex.exp_sum, AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq,
      show π * I * ((S i i : ℂ) * ((‖(w i : E)‖ ^ 2 : ℝ) : ℂ)) =
        (S i i : ℤ) * (π * I * (‖(w i : E)‖ ^ 2 : ℝ)) by ring,
      Complex.exp_intCast_mul, ← expCircle_quadratic_cls hL (w i), clsT_apply,
      AddChar.map_zsmul_eq_zpow]
  · rw [← mul_assoc, Finset.mul_sum, Complex.exp_sum, AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.exp_sum, AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show π * I * 2 * ((S i j : ℂ) * (⟪(w i : E), (w j : E)⟫ : ℂ)) =
        (S i j : ℤ) * (2 * π * I * (⟪(w i : E), (w j : E)⟫ : ℝ)) by ring,
      Complex.exp_intCast_mul, ← expCircle_pairing_cls hL (w i) (w j), clsT_apply, clsT_apply,
      AddChar.map_zsmul_eq_zpow]

end Classes

end TauTrack.SiegelLevel
