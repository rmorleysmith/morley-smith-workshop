module

public import TauTrack.TernarySplit.Glue

/-!
# Ternary gluings from matrix certificates

`TernaryGlue.ofCert` builds a `TernaryGlue N` (`TernarySplit/Count.lean`) from finitely many
integer matrix identities, each of which is one small kernel computation:

* `ιᵀ·(S₁ ⊕ S₂)·ι = 2·Λ²G` and `ιᵀ·(S₁ ⊕ −S₂)·ι = k·P`, where `P` is the Gram matrix of `2·pf`
  (so `N₁ + N₂ = 2·W` and `N₁ − N₂ = 2k·pf`);
* `ι·K = K·ι = 2q` and `K = q·a λᵀ + 2·b μᵀ + 2q·C` (injectivity and the image);
* `λᵀι = 2·l` and `μᵀι = q·l′`;
* `Sᵢ − c·μᵢμᵢᵀ = q·Qᵢ` (the reduction mod `q` has rank one).

The polynomial identities of the hand-made gluings (`Glue37.lean`, `Level43.lean`) are replaced by
these matrix identities, so that a gluing costs a few kernel evaluations of `6 × 6` integer
products. Generated gluings at 389 use it (`TernarySplit/Level389*.lean`).
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer

/-- The block matrix `S₁ ⊕ S₂` on `ℤ⁶ = ℤ³ ⊕ ℤ³`. -/
def blk (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    if h : i.val < 3 ∧ j.val < 3 then S₁ ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if h' : 3 ≤ i.val ∧ 3 ≤ j.val then S₂ ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩
    else 0

/-- The Gram matrix of `2·pf`: `p ⬝ (P p) = 2(p₀p₅ − p₁p₄ + p₂p₃)`. -/
def pfGram : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]

theorem dotProduct_blk (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) :
    v ⬝ᵥ (blk S₁ S₂ *ᵥ v) = N₁ S₁ v + N₂ S₂ v := by
  simp [blk, N₁, N₂, LatticeCholesky.tf, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
  ring

theorem dotProduct_pfGram (p : Fin 6 → ℤ) : p ⬝ᵥ (pfGram *ᵥ p) = 2 * pfInt p := by
  simp [pfGram, pfInt, KleinQuadric.pf, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
  ring

theorem N₂_neg (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : N₂ (-S) v = -N₂ S v := by
  simp [N₂, LatticeCholesky.tf]
  ring

/-- `(ι p) ⬝ (M (ι p)) = p ⬝ ((ιᵀ M ι) p)`. -/
theorem dotProduct_mulVec_conj (ι M : Matrix (Fin 6) (Fin 6) ℤ) (p : Fin 6 → ℤ) :
    (ι *ᵥ p) ⬝ᵥ (M *ᵥ (ι *ᵥ p)) = p ⬝ᵥ ((ιᵀ * M * ι) *ᵥ p) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec p ιᵀ,
    Matrix.vecMul_transpose]

theorem form_add_of_cert {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} {ι W : Matrix (Fin 6) (Fin 6) ℤ}
    (h : ιᵀ * blk S₁ S₂ * ι = (2 : ℤ) • W) (p : Fin 6 → ℤ) :
    N₁ S₁ (ι *ᵥ p) + N₂ S₂ (ι *ᵥ p) = 2 * (p ⬝ᵥ (W *ᵥ p)) := by
  rw [← dotProduct_blk, dotProduct_mulVec_conj, h, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

theorem form_sub_of_cert {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} {ι : Matrix (Fin 6) (Fin 6) ℤ} {k : ℤ}
    (h : ιᵀ * blk S₁ (-S₂) * ι = k • pfGram) (p : Fin 6 → ℤ) :
    N₁ S₁ (ι *ᵥ p) - N₂ S₂ (ι *ᵥ p) = (2 * k) * pfInt p := by
  rw [sub_eq_add_neg, ← N₂_neg, ← dotProduct_blk, dotProduct_mulVec_conj, h, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_pfGram]
  ring

theorem mulVec_mulVec_of_mul_eq {A B : Matrix (Fin 6) (Fin 6) ℤ} {n : ℤ} (h : A * B = n • 1)
    (w : Fin 6 → ℤ) : A *ᵥ (B *ᵥ w) = n • w := by
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem mulVec_eq_of_decomp {K C : Matrix (Fin 6) (Fin 6) ℤ} {lam mu a b : Fin 6 → ℤ} {Q n : ℤ}
    (h : K = Q • vecMulVec a lam + (2 : ℤ) • vecMulVec b mu + n • C) (w : Fin 6 → ℤ) :
    K *ᵥ w = (Q * (lam ⬝ᵥ w)) • a + (2 * (mu ⬝ᵥ w)) • b + n • (C *ᵥ w) := by
  rw [h, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    op_smul_eq_smul, smul_smul, smul_smul]

theorem dotProduct_mulVec_of_vecMul {lam l : Fin 6 → ℤ} {ι : Matrix (Fin 6) (Fin 6) ℤ} {n : ℤ}
    (h : vecMul lam ι = n • l) (w : Fin 6 → ℤ) : lam ⬝ᵥ (ι *ᵥ w) = n * (l ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]

/-- The first three coordinates of a vector of `ℤ⁶`. -/
def lo (μ : Fin 6 → ℤ) : Fin 3 → ℤ := ![μ 0, μ 1, μ 2]

/-- The last three coordinates of a vector of `ℤ⁶`. -/
def hi (μ : Fin 6 → ℤ) : Fin 3 → ℤ := ![μ 3, μ 4, μ 5]

theorem tf_sub_vecMulVec (S : Matrix (Fin 3) (Fin 3) ℤ) (c : ℤ) (m : Fin 3 → ℤ) (y0 y1 y2 : ℤ) :
    LatticeCholesky.tf (S - c • vecMulVec m m) y0 y1 y2 =
      LatticeCholesky.tf S y0 y1 y2 - c * (m 0 * y0 + m 1 * y1 + m 2 * y2) ^ 2 := by
  simp only [LatticeCholesky.tf, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul]
  ring

theorem tf_smul (S : Matrix (Fin 3) (Fin 3) ℤ) (q : ℤ) (y0 y1 y2 : ℤ) :
    LatticeCholesky.tf (q • S) y0 y1 y2 = q * LatticeCholesky.tf S y0 y1 y2 := by
  simp only [LatticeCholesky.tf, Matrix.smul_apply, smul_eq_mul]
  ring

theorem sq₁_of_cert {S Q : Matrix (Fin 3) (Fin 3) ℤ} {c q : ℤ} {mu : Fin 6 → ℤ}
    (h : S - c • vecMulVec (lo mu) (lo mu) = q • Q) (w : Fin 6 → ℤ) :
    q ∣ N₁ S w - c * muL mu w ^ 2 := by
  have := tf_sub_vecMulVec S c (lo mu) (w 0) (w 1) (w 2)
  rw [h, tf_smul] at this
  exact ⟨_, by rw [N₁, muL]; simpa [lo] using this.symm⟩

theorem sq₂_of_cert {S Q : Matrix (Fin 3) (Fin 3) ℤ} {c q : ℤ} {mu : Fin 6 → ℤ}
    (h : S - c • vecMulVec (hi mu) (hi mu) = q • Q) (w : Fin 6 → ℤ) :
    q ∣ N₂ S w - c * muR mu w ^ 2 := by
  have := tf_sub_vecMulVec S c (hi mu) (w 3) (w 4) (w 5)
  rw [h, tf_smul] at this
  exact ⟨_, by rw [N₂, muR]; simpa [hi] using this.symm⟩

theorem par_of_cert {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm)
    (w : Fin 6 → ℤ) :
    2 ∣ N₁ S₁ w + N₂ S₂ w - ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2] ⬝ᵥ w := by
  have e01 : ∀ (S : Matrix (Fin 3) (Fin 3) ℤ), S.IsSymm → S 0 1 = S 1 0 := fun S h ↦
    (congrFun (congrFun h 1) 0)
  have e02 : ∀ (S : Matrix (Fin 3) (Fin 3) ℤ), S.IsSymm → S 0 2 = S 2 0 := fun S h ↦
    (congrFun (congrFun h 2) 0)
  have e12 : ∀ (S : Matrix (Fin 3) (Fin 3) ℤ), S.IsSymm → S 1 2 = S 2 1 := fun S h ↦
    (congrFun (congrFun h 2) 1)
  have a1 := two_dvd_tf_sub_diag S₁ (e01 _ h₁) (e02 _ h₁) (e12 _ h₁) (w 0) (w 1) (w 2)
  have a2 := two_dvd_tf_sub_diag S₂ (e01 _ h₂) (e02 _ h₂) (e12 _ h₂) (w 3) (w 4) (w 5)
  have e : N₁ S₁ w + N₂ S₂ w - ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2] ⬝ᵥ w =
      (LatticeCholesky.tf S₁ (w 0) (w 1) (w 2) - (S₁ 0 0 * w 0 + S₁ 1 1 * w 1 + S₁ 2 2 * w 2)) +
      (LatticeCholesky.tf S₂ (w 3) (w 4) (w 5) - (S₂ 0 0 * w 3 + S₂ 1 1 * w 4 + S₂ 2 2 * w 5)) := by
    simp [N₁, N₂, dotProduct, Fin.sum_univ_six]
    ring
  rw [e]
  exact a1.add a2

/-- **A ternary gluing from matrix certificates.** Every hypothesis after the bounds is an
identity of small integer matrices, checked by one kernel evaluation each. -/
def TernaryGlue.ofCert {N : ℕ} (L : EvenQuatGram N) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ)
    (ι K C : Matrix (Fin 6) (Fin 6) ℤ) (q : ℕ) (k c : ℤ) (mu a b l l' : Fin 6 → ℤ)
    (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℤ) (d₁ d₂ : ℕ)
    (bound₁ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₁ * LatticeCholesky.tf S₁ a b e)
    (bound₂ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₂ * LatticeCholesky.tf S₂ a b e)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : k ≠ 0) (hc : ¬ (q : ℤ) ∣ c)
    (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm)
    (hadd : ιᵀ * blk S₁ S₂ * ι = (2 : ℤ) • wedge2Gram L.G)
    (hsub : ιᵀ * blk S₁ (-S₂) * ι = k • pfGram)
    (hιK : ι * K = (2 * q : ℤ) • 1) (hKι : K * ι = (2 * q : ℤ) • 1)
    (hK : K = (q : ℤ) • vecMulVec a ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2] +
      (2 : ℤ) • vecMulVec b mu + (2 * q : ℤ) • C)
    (hlam : vecMul ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2] ι = (2 : ℤ) • l)
    (hmu : vecMul mu ι = (q : ℤ) • l')
    (hsq₁ : S₁ - c • vecMulVec (lo mu) (lo mu) = (q : ℤ) • Q₁)
    (hsq₂ : S₂ - c • vecMulVec (hi mu) (hi mu) = (q : ℤ) • Q₂) : TernaryGlue N where
  L := L
  S₁ := S₁
  S₂ := S₂
  ι := ι
  q := q
  κ := 2 * k
  c := c
  lam := ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2]
  mu := mu
  hq := hq
  hq2 := hq2
  hκ := mul_ne_zero two_ne_zero hk
  hc := hc
  form_add := form_add_of_cert hadd
  form_sub := form_sub_of_cert hsub
  inj := injective_of_mulVec_left_inv (mulVec_mulVec_of_mul_eq hKι)
    (by have := hq.pos; omega)
  range_iff := range_iff_of_decomp (Q := q) (n := 2 * q) rfl rfl (by have := hq.pos; omega)
    (mulVec_mulVec_of_mul_eq hιK) (mulVec_eq_of_decomp hK)
    (fun w ↦ ⟨_, dotProduct_mulVec_of_vecMul hlam w⟩)
    (fun w ↦ ⟨_, dotProduct_mulVec_of_vecMul hmu w⟩)
  par := par_of_cert hS₁ hS₂
  sq₁ := sq₁_of_cert hsq₁
  sq₂ := sq₂_of_cert hsq₂
  d₁ := d₁
  d₂ := d₂
  bound₁ := bound₁
  bound₂ := bound₂

/-! ## Swapping the two halves -/

/-- The swap `(v₀, …, v₅) ↦ (v₃, v₄, v₅, v₀, v₁, v₂)` of the two halves of `ℤ⁶`. -/
def swapVec (v : Fin 6 → ℤ) : Fin 6 → ℤ := ![v 3, v 4, v 5, v 0, v 1, v 2]

/-- The matrix of `swapVec`. -/
def swapMat : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0]

theorem swapMat_mulVec (v : Fin 6 → ℤ) : swapMat *ᵥ v = swapVec v := by
  funext i
  fin_cases i <;> simp [swapMat, swapVec, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

theorem swapVec_swapVec (v : Fin 6 → ℤ) : swapVec (swapVec v) = v := by
  funext i
  fin_cases i <;> rfl

theorem N₁_swapVec (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : N₁ S (swapVec v) = N₂ S v :=
  rfl

theorem N₂_swapVec (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : N₂ S (swapVec v) = N₁ S v :=
  rfl

theorem swapVec_dotProduct (a v : Fin 6 → ℤ) : swapVec a ⬝ᵥ v = a ⬝ᵥ swapVec v := by
  simp [swapVec, dotProduct, Fin.sum_univ_six]
  ring

theorem muL_swapVec (mu v : Fin 6 → ℤ) : muL (swapVec mu) v = muR mu (swapVec v) := rfl

theorem muR_swapVec (mu v : Fin 6 → ℤ) : muR (swapVec mu) v = muL mu (swapVec v) := rfl

/-- **The swapped gluing**: `L → S₂ ⊕ S₁`, with `κ` replaced by `−κ`. With the conjugation
`x ↦ x̄`, which carries `I_i⁻¹ I_j` to a multiple of `I_j⁻¹ I_i` and preserves the normalised norm
form, it is the gluing of `I_j⁻¹ I_i` from that of `I_i⁻¹ I_j`. -/
def TernaryGlue.swap {N : ℕ} (g : TernaryGlue N) : TernaryGlue N where
  L := g.L
  S₁ := g.S₂
  S₂ := g.S₁
  ι := swapMat * g.ι
  q := g.q
  κ := -g.κ
  c := g.c
  lam := swapVec g.lam
  mu := swapVec g.mu
  hq := g.hq
  hq2 := g.hq2
  hκ := neg_ne_zero.mpr g.hκ
  hc := g.hc
  form_add p := by
    rw [← Matrix.mulVec_mulVec, swapMat_mulVec, ← N₂_swapVec g.S₂, ← N₁_swapVec g.S₁,
      swapVec_swapVec, add_comm, g.form_add]
  form_sub p := by
    rw [← Matrix.mulVec_mulVec, swapMat_mulVec, ← N₂_swapVec g.S₂, ← N₁_swapVec g.S₁,
      swapVec_swapVec, neg_mul, ← g.form_sub]
    ring
  inj x y h := by
    apply g.inj
    have h' := congrArg swapVec h
    simp only [← Matrix.mulVec_mulVec, swapMat_mulVec, swapVec_swapVec] at h'
    exact h'
  range_iff v := by
    rw [swapVec_dotProduct, swapVec_dotProduct, ← g.range_iff]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [← hp, ← Matrix.mulVec_mulVec, swapMat_mulVec, swapVec_swapVec]
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [← Matrix.mulVec_mulVec, hp, swapMat_mulVec, swapVec_swapVec]
  par v := by
    have := g.par (swapVec v)
    rwa [N₁_swapVec, N₂_swapVec, add_comm, ← swapVec_dotProduct] at this
  sq₁ v := by
    have := g.sq₂ (swapVec v)
    rwa [N₂_swapVec, ← muL_swapVec] at this
  sq₂ v := by
    have := g.sq₁ (swapVec v)
    rwa [N₁_swapVec, ← muR_swapVec] at this
  d₁ := g.d₂
  d₂ := g.d₁
  bound₁ := g.bound₂
  bound₂ := g.bound₁

end TauTrack.TernarySplit
