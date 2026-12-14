import TauTrack.SiegelLevel.Boundary
import TauTrack.SiegelLevel.Generation

/-!
# The stabiliser of the last basis vector and the orbits of `Γ₀⁽ⁿ⁾(p)` on primitive vectors

Two statements about `Sp(2n, ℤ)` acting on `ℤ²ⁿ`, with `e_i` the `i`-th vector of the first
half of the standard basis.

* `exists_kRel_of_fix`: every element of `Sp(2(n+1), ℤ)` fixing `e_{n+1}` is a product of
  translations, of elements of `GL(n+1, ℤ)` fixing `e_{n+1}` and of block embeddings of
  `Sp(2n, ℤ)`, and so lies in the domain of the relation `KRel` of `Boundary.lean`. This is the
  frozen-set induction of `Generation.lean` at level `1` with the frozen set `{n+1}`.

* `exists_Gamma0_mul_fix`: for a prime `p`, `Sp(2n, ℤ) = Γ₀⁽ⁿ⁾(p)·P ∪ Γ₀⁽ⁿ⁾(p)·J·P`, where `P`
  is the stabiliser of `e_i`. The first coset is the set of `γ` whose column `γ e_i = (a; c)`
  has `c ≡ 0 (mod p)`; this is the vector lemma of `Generation.lean`. For the second, the map
  `(a; c) ↦ (c; −p a)` turns the column into a primitive vector with second half divisible by
  `p`, and it conjugates the generators of `Γ₀⁽ⁿ⁾(p)` used by the vector lemma into
  `Γ₀⁽ⁿ⁾(p)` (`exists_fricke`).

Together (`exists_decomposition`): for a prime `p`, every `γ ∈ Sp(2(n+1), ℤ)` is `γ₀ q` or
`γ₀ J q` with `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(p)` and `KRel q q'` for some `q' ∈ Sp(2n, ℤ)`.
-/

open Matrix
open scoped MatrixGroups

namespace TauTrack.SiegelLevel

open TauTrack.Siegel TauTrack.Siegel.Generation TauTrack.Siegel.SiegelModularForm

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The stabiliser of the last basis vector -/

theorem blocks_of_fix {U : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ}
    (h : U *ᵥ Pi.single (Sum.inr 0) 1 = Pi.single (Sum.inr 0) 1) :
    U.toBlocks₁₂ = 0 ∧ U.toBlocks₂₂ = 1 := by
  have hc : ∀ i, U i (Sum.inr 0) = (Pi.single (Sum.inr 0) 1 : n ⊕ Fin 1 → ℤ) i := fun i ↦ by
    have h' := congrFun h i
    rw [mulVec_single_one] at h'
    exact h'
  constructor
  · ext i x
    rw [Fin.eq_zero x]
    simpa [toBlocks₁₂] using hc (Sum.inl i)
  · ext x y
    rw [Fin.eq_zero x, Fin.eq_zero y]
    simpa [toBlocks₂₂] using hc (Sum.inr 0)

theorem update_inl (k : n) (σ : SL(2, ℤ)) (i : n ⊕ Fin 1) :
    Function.update (1 : n ⊕ Fin 1 → SL(2, ℤ)) (Sum.inl k) σ i =
      Sum.elim (Function.update (1 : n → SL(2, ℤ)) k σ) 1 i := by
  rcases i with i | i
  · by_cases h : i = k
    · subst h
      simp
    · have h' : (Sum.inl i : n ⊕ Fin 1) ≠ Sum.inl k := fun h'' ↦ h (Sum.inl_injective h'')
      rw [Function.update_of_ne h', Sum.elim_inl, Function.update_of_ne h]
      rfl
  · simp

/-- The rank-one embedding at an index of the first block is a block embedding. -/
theorem emb_inl (k : n) (σ : SL(2, ℤ)) :
    emb (Sum.inl k : n ⊕ Fin 1) σ = blockEmbedInt (Fin 1) (emb k σ) := by
  apply Subtype.ext
  change (dEmb _).1 = blockEmbed (Fin 1) (dEmb _).1
  rw [dEmb_val, dEmb_val, blockEmbed, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp only [update_inl]
  congr 1 <;>
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [diagonal_apply, Matrix.one_apply]

/-- **The stabiliser of the last basis vector** lies in the domain of `KRel`. -/
theorem exists_kRel_of_fix (q : symplecticGroup (n ⊕ Fin 1) ℤ)
    (hq : q.1 *ᵥ e (Sum.inr 0) = e (Sum.inr 0)) : ∃ q' : symplecticGroup n ℤ, KRel q q' := by
  have hmem := mem_closure_fixGens_of_fix 1 {Sum.inr 0} (M := q)
    (by rw [Gamma0_one]; trivial) (fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact hq)
  clear hq
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with (⟨U, hU, rfl⟩ | ⟨k, hk, σ, -, rfl⟩) | ⟨S, hS, rfl⟩
    · have hU1 := hU (Sum.inr 0) (Finset.mem_singleton_self _)
      have hV1 : (U⁻¹).1 *ᵥ Pi.single (Sum.inr 0) 1 = Pi.single (Sum.inr 0) 1 := by
        conv_lhs => rw [← hU1, mulVec_mulVec, Units.inv_mul, one_mulVec]
      obtain ⟨h12, h22⟩ := blocks_of_fix hU1
      obtain ⟨hV12, hV22⟩ := blocks_of_fix hV1
      exact ⟨_, KRel.lin U.1 (U⁻¹).1 (Units.mul_inv U) (Units.inv_mul U) h12 h22 hV12 hV22⟩
    · rcases k with k | k
      · rw [emb_inl]
        exact ⟨_, KRel.embed _⟩
      · exact absurd (show (Sum.inr k : n ⊕ Fin 1) ∈ ({Sum.inr 0} : Finset (n ⊕ Fin 1)) by
          rw [Fin.eq_zero k]
          exact Finset.mem_singleton_self _) hk
    · exact ⟨_, KRel.trans S hS⟩
  | one => exact ⟨1, KRel.one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨x', hx'⟩ := ihx
    obtain ⟨y', hy'⟩ := ihy
    exact ⟨_, hx'.mul hy'⟩
  | inv x _ ih =>
    obtain ⟨x', hx'⟩ := ih
    exact ⟨_, hx'.inv⟩

/-! ## The Fricke map on vectors -/

/-- The map `(a; c) ↦ (c; −N a)` on `ℤ²ⁿ`. -/
def fr (N : ℕ) (v : n ⊕ n → ℤ) : n ⊕ n → ℤ :=
  Sum.elim (v ∘ Sum.inr) (-(N : ℤ) • (v ∘ Sum.inl))

theorem fr_elim (N : ℕ) (a c : n → ℤ) : fr N (Sum.elim a c) = Sum.elim c (-(N : ℤ) • a) := rfl

/-- The map `fr N` conjugates the generators of the vector lemma into `Γ₀⁽ⁿ⁾(N)`. -/
theorem exists_fricke {N : ℕ} {h : symplecticGroup n ℤ}
    (hh : h ∈ fixSubgroup N (∅ : Finset n)) :
    ∃ γ₀ ∈ Gamma0 n N, ∀ v : n ⊕ n → ℤ, h.1 *ᵥ fr N v = fr N (γ₀.1 *ᵥ v) := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨U, -, rfl⟩ | ⟨k, -, σ, hσ, rfl⟩
    · refine ⟨gU (U⁻¹).1ᵀ U.1ᵀ (by rw [← transpose_mul, Units.inv_mul, transpose_one]),
        gU_mem_Gamma0 N _, fun v ↦ ?_⟩
      obtain ⟨a, c, rfl⟩ : ∃ a c, v = Sum.elim a c := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
      change fromBlocks U.1 0 0 (U⁻¹).1ᵀ *ᵥ _ = fr N (fromBlocks (U⁻¹).1ᵀ 0 0 U.1ᵀᵀ *ᵥ _)
      simp only [fr_elim, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
        add_zero, zero_add, transpose_transpose, mulVec_smul, smul_zero]
    · obtain ⟨r, hr⟩ := hσ
      have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
        have h1 := σ.2
        rwa [det_fin_two] at h1
      let σ' : SL(2, ℤ) := ⟨!![σ 1 1, -r; -(σ 0 1 * N), σ 0 0], by
        rw [det_fin_two_of]
        rw [hr] at hdet
        linear_combination hdet⟩
      have e00 : σ' 0 0 = σ 1 1 := rfl
      have e01 : σ' 0 1 = -r := rfl
      have e10 : σ' 1 0 = -(σ 0 1 * N) := rfl
      have e11 : σ' 1 1 = σ 0 0 := rfl
      refine ⟨emb k σ', genSubgroup_le_Gamma0 N (emb_mem_gen k (by
        rw [e10]
        exact ⟨-(σ 0 1), by ring⟩)), fun v ↦ ?_⟩
      obtain ⟨a, c, rfl⟩ : ∃ a c, v = Sum.elim a c := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
      rw [fr_elim, emb_mulVec, emb_mulVec, fr_elim, e00, e01, e10, e11, hr]
      congr 1
      · congr 1
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · funext j
        by_cases hj : j = k
        · subst hj
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [Function.update_of_ne hj, Pi.smul_apply]
  | one =>
    exact ⟨1, one_mem _, fun v ↦ by rw [Submonoid.coe_one, one_mulVec, one_mulVec]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨γx, hγx, hx⟩ := ihx
    obtain ⟨γy, hγy, hy⟩ := ihy
    refine ⟨γx * γy, mul_mem hγx hγy, fun v ↦ ?_⟩
    rw [Submonoid.coe_mul, ← mulVec_mulVec, hy, hx, Submonoid.coe_mul, mulVec_mulVec]
  | inv x _ ih =>
    obtain ⟨γx, hγx, hx⟩ := ih
    refine ⟨γx⁻¹, inv_mem hγx, fun v ↦ ?_⟩
    have h1 := hx ((γx⁻¹).1 *ᵥ v)
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec] at h1
    rw [← h1, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]

/-! ## The two orbits of `Γ₀⁽ⁿ⁾(p)` -/

/-- **`Sp(2n, ℤ) = Γ₀⁽ⁿ⁾(p)·P ∪ Γ₀⁽ⁿ⁾(p)·J·P`** for a prime `p`, where `P` is the stabiliser
of the basis vector `e_i`. -/
theorem exists_Gamma0_mul_fix (N : ℕ) [hN : Fact N.Prime] (i : n) (γ : symplecticGroup n ℤ) :
    ∃ γ₀ ∈ Gamma0 n N, ∃ q : symplecticGroup n ℤ, q.1 *ᵥ e i = e i ∧
      (γ = γ₀ * q ∨ γ = γ₀ * gJ * q) := by
  have hi : i ∉ (∅ : Finset n) := by simp
  have hfix : γ ∈ fixer (∅ : Finset n) := fun j hj ↦ absurd hj (by simp)
  by_cases hcol : ∀ k, (N : ℤ) ∣ γ.1 (Sum.inr k) (Sum.inl i)
  · obtain ⟨h, hh, hv⟩ := exists_fix_mul_fix hi γ hcol hfix
    exact ⟨h⁻¹, inv_mem (genSubgroup_le_Gamma0 N (fixSubgroup_le N _ hh).1), h * γ, hv,
      Or.inl (by rw [inv_mul_cancel_left])⟩
  · push Not at hcol
    obtain ⟨k₀, hk₀⟩ := hcol
    obtain ⟨a, c, hv⟩ : ∃ a c : n → ℤ, γ.1 *ᵥ e i = Sum.elim a c :=
      ⟨_, _, (Sum.elim_comp_inl_inr _).symm⟩
    obtain ⟨w, w', -, hbez⟩ := bezout_of_fix hi γ hfix a c hv
    have hck : c k₀ = γ.1 (Sum.inr k₀) (Sum.inl i) := by
      have h' := mulVec_e γ.1 i (Sum.inr k₀)
      rw [hv] at h'
      exact h'
    have hcop : IsCoprime (N : ℤ) (c k₀) := by
      rw [hck]
      exact (Nat.prime_iff_prime_int.mp hN.out).coprime_iff_not_dvd.mpr hk₀
    obtain ⟨x, y, hxy⟩ := hcop
    obtain ⟨h, hh, hr⟩ := reachN_e_of_bezout (N := N) (s := ∅) hi c (-(N : ℤ) • a)
      ⟨w' + (y * (w ⬝ᵥ a)) • Pi.single k₀ 1, -x • w, fun j hj ↦ absurd hj (by simp), by
        simp only [add_dotProduct, smul_dotProduct, single_one_dotProduct, dotProduct_smul,
          smul_eq_mul]
        linear_combination hbez + (w ⬝ᵥ a) * hxy⟩
      (fun j hj ↦ absurd hj (by simp)) (fun k ↦ ⟨-(a k), by simp⟩)
    obtain ⟨γ₁, hγ₁, hfr⟩ := exists_fricke hh
    have h1 := hfr (Sum.elim a c)
    rw [fr_elim, hr, e, fr] at h1
    have hNne : -(N : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hN.out.ne_zero)
    have h2 : Pi.single i 1 = (γ₁.1 *ᵥ Sum.elim a c) ∘ Sum.inr := by
      have h' := congrArg (fun f ↦ f ∘ Sum.inl) h1
      simpa only [Sum.elim_comp_inl] using h'
    have h3 : (γ₁.1 *ᵥ Sum.elim a c) ∘ Sum.inl = 0 := by
      have h' := congrArg (fun f ↦ f ∘ Sum.inr) h1
      simp only [Sum.elim_comp_inr] at h'
      exact (smul_eq_zero.mp h'.symm).resolve_left hNne
    have hgam : γ₁.1 *ᵥ Sum.elim a c = Sum.elim (0 : n → ℤ) (Pi.single i 1) := by
      rw [← Sum.elim_comp_inl_inr (γ₁.1 *ᵥ Sum.elim a c), h3, ← h2]
    have hJ : (gJ : symplecticGroup n ℤ).1 *ᵥ e i = Sum.elim (0 : n → ℤ) (Pi.single i 1) := by
      rw [show (gJ : symplecticGroup n ℤ).1 = fromBlocks 0 (-1) 1 0 from rfl,
        fromBlocks_mulVec_e, zero_mulVec, one_mulVec]
    refine ⟨γ₁⁻¹, inv_mem hγ₁, gJ⁻¹ * (γ₁ * γ), ?_, Or.inr (by group)⟩
    rw [Submonoid.coe_mul, ← mulVec_mulVec, Submonoid.coe_mul, ← mulVec_mulVec, hv, hgam, ← hJ,
      mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]

/-- **The decomposition at a prime level**: every `γ ∈ Sp(2(n+1), ℤ)` is `γ₀ q` or `γ₀ J q`
with `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(p)` and `q` in the domain of `KRel`. -/
theorem exists_decomposition (N : ℕ) [Fact N.Prime] (γ : symplecticGroup (n ⊕ Fin 1) ℤ) :
    ∃ γ₀ ∈ Gamma0 (n ⊕ Fin 1) N, ∃ (q : symplecticGroup (n ⊕ Fin 1) ℤ)
      (q' : symplecticGroup n ℤ), KRel q q' ∧ (γ = γ₀ * q ∨ γ = γ₀ * gJ * q) := by
  obtain ⟨γ₀, hγ₀, q, hq, hγ⟩ := exists_Gamma0_mul_fix N (Sum.inr 0) γ
  obtain ⟨q', hK⟩ := exists_kRel_of_fix q hq
  exact ⟨γ₀, hγ₀, q, q', hK, hγ⟩

end TauTrack.SiegelLevel
