module

public import TauTrack.GrossZagier.Embeddings
public import TauTrack.GrossZagier.GrossGenus
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Shared geometry-of-numbers, `M₂(𝔽_p)` left ideals, quaternion conjugation, and `ℚ(√D)` ideal conjugation

This module consolidates level-independent lemmas shared across the Gross–Zagier height-pairing
proofs at levels `N = 11` and `N = 37`:

1. **Geometry of numbers**: `fundamentalDomain_sublattice_measure` (covolume scaling for a
   finite-index sublattice).
2. **`M₂(ZMod p)` modules and left ideals**: `mat2_submodule_finrank`,
   `card_left_ideal_mat2_ne`, and `mat2_left_ideal_dim2_exists_vec`.
3. **Definite quaternion algebras `(c₁, c₃)` over `ℚ`**: `nrd_pos`, `nrd_mul`, `invQuat`,
   `mul_invQuat`, `invQuat_mul`, `nrd_invQuat`, and inner conjugation `conjQuat`.
4. **Imaginary quadratic field `K = ℚ(√D)` and its embeddings into `(c₁, c₃)`**:
   `not_isSquare_rat_of_neg`, `omegaD`, `omegaD_sq`, `omegaD_isIntegral`, `mem_O_K_iff_exists_int`,
   `two_smul_omegaD_sub_D`, `algHomOfSq`, `algHomOfSq_omegaD`, `phi_delta_sq`,
   `centralizer_K_in_quat`, `exists_conj_of_algHom`.
5. **Complex conjugation on `K`, `𝓞 K`, ideals, and `Cl(K)`**:
   `conjK`, `conjK_omegaD`, `conjK_invol`, `absNorm_span_singleton_eq_norm_K`, `conjOK`,
   `conjOK_invol`, `conjIdeal`, `mem_conjIdeal_iff`, `conjIdeal_mul`, `conjIdeal_span_int`,
   `conjIdeal_ne_bot`, `absNorm_conjIdeal`, `mul_conjIdeal_isPrincipal`,
   `classGroup_mk0_conjIdeal`, and `sum_idealClassCount_eq_rK`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.QuadFieldConj

open Quaternion NumberField IsDedekindDomain
open TauTrack.GrossZagier (nrd mul_star_eq_nrd)
open TauTrack.GrossZagier.GrossGenus
open scoped NumberField Matrix

/-! ## Section 1: Geometry of numbers (sublattice covolume) -/

section FundamentalDomainMeasure

open scoped Pointwise

lemma fundamentalDomain_sublattice_measure {E : Type*} [NormedAddCommGroup E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    {L L₀ : AddSubgroup E}
    {F F₀ : Set E} (hF : MeasureTheory.IsAddFundamentalDomain L F)
    (hF₀ : MeasureTheory.IsAddFundamentalDomain L₀ F₀)
    (hL : L ≤ L₀) [Countable L] [Countable L₀]
    [Finite (L₀ ⧸ L.addSubgroupOf L₀)] :
    MeasureTheory.volume F =
      (Nat.card (L₀ ⧸ L.addSubgroupOf L₀) : ENNReal) * MeasureTheory.volume F₀ := by
  let Q := L₀ ⧸ L.addSubgroupOf L₀
  let s : Q → L₀ := Quotient.out
  have : Countable Q := Finite.to_countable
  have hbij : Function.Bijective (fun p : L × Q ↦ (⟨p.1.1, hL p.1.2⟩ + s p.2 : L₀)) := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, q₁⟩ ⟨⟨a₂, ha₂⟩, q₂⟩ heq
      have hq : q₁ = q₂ := by
        have := congrArg (QuotientAddGroup.mk' (L.addSubgroupOf L₀)) heq
        simp only [map_add, QuotientAddGroup.mk'_apply] at this
        have h1 : (⟨a₁, hL ha₁⟩ : L₀) ∈ L.addSubgroupOf L₀ := ha₁
        have h2 : (⟨a₂, hL ha₂⟩ : L₀) ∈ L.addSubgroupOf L₀ := ha₂
        rw [(QuotientAddGroup.eq_zero_iff _).mpr h1, (QuotientAddGroup.eq_zero_iff _).mpr h2,
          zero_add, zero_add] at this
        simpa [s] using this
      subst hq
      have ha : a₁ = a₂ := congrArg Subtype.val (add_right_cancel heq)
      simp [ha]
    · intro g
      let q : Q := QuotientAddGroup.mk' (L.addSubgroupOf L₀) g
      have hdiff : g - s q ∈ L.addSubgroupOf L₀ := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' (L.addSubgroupOf L₀) (g - s q) = 0
        rw [map_sub, QuotientAddGroup.mk'_apply]
        simp [q, s]
      refine ⟨⟨⟨(g - s q).1, hdiff⟩, q⟩, ?_⟩
      ext; simp
  have h1 : MeasureTheory.volume F =
      ∑' g : L₀, MeasureTheory.volume (F ∩ (g +ᵥ F₀)) :=
    hF₀.measure_eq_tsum' F
  rw [h1, ← Equiv.tsum_eq (Equiv.ofBijective _ hbij), tsum_prod', tsum_comm]
  have hterm : ∀ q : Q,
      (∑' l : L, MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀))) =
        MeasureTheory.volume F₀ := by
    intro q
    have hq_eq : ∀ l : L,
        MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀)) =
          MeasureTheory.volume (((-l) +ᵥ F) ∩ (s q +ᵥ F₀)) := by
      intro l
      have hv : MeasureTheory.volume (((-l) +ᵥ F) ∩ (s q +ᵥ F₀)) =
          MeasureTheory.volume ((l : E) +ᵥ (((-l) +ᵥ F) ∩ (s q +ᵥ F₀))) :=
        (MeasureTheory.measure_vadd MeasureTheory.volume (l : E) _).symm
      have hA : (l : E) +ᵥ ((-l) +ᵥ F) = F := by
        change (l : E) +ᵥ (-(l : E) +ᵥ F) = F
        rw [vadd_vadd, add_neg_cancel, zero_vadd]
      have hB : (l : E) +ᵥ (s q +ᵥ F₀) = (⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀ := by
        change (l : E) +ᵥ ((s q : E) +ᵥ F₀) = ((l : E) + (s q : E)) +ᵥ F₀
        rw [vadd_vadd]
      rw [hv, Set.vadd_set_inter, hA, hB]
    simp_rw [hq_eq]
    rw [← Equiv.tsum_eq (Equiv.neg L)]
    simp_rw [Equiv.neg_apply, neg_neg]
    have hsum : (∑' g : L, MeasureTheory.volume ((g +ᵥ F) ∩ (s q +ᵥ F₀))) =
        ∑' g : L, MeasureTheory.volume ((s q +ᵥ F₀) ∩ (g +ᵥ F)) := by
      congr 1; ext g; rw [Set.inter_comm]
    rw [hsum, ← hF.measure_eq_tsum' (s q +ᵥ F₀)]
    exact MeasureTheory.measure_vadd MeasureTheory.volume (s q : E) F₀
  have : Fintype Q := Fintype.ofFinite Q
  calc (∑' q : Q, ∑' l : L, MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀)))
      = ∑' _ : Q, MeasureTheory.volume F₀ := tsum_congr hterm
    _ = (Nat.card Q : ENNReal) * MeasureTheory.volume F₀ := by
        rw [tsum_fintype]
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]

end FundamentalDomainMeasure

/-! ## Section 2: `M₂(ZMod p)`-modules and left ideals -/

section Mat2Modules

lemma mat2_submodule_finrank {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (act : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) V)
    (U : Submodule (ZMod p) V) (hU : ∀ M, ∀ u ∈ U, act M u ∈ U) :
    Module.finrank (ZMod p) U =
      2 * Module.finrank (ZMod p) (U.map (act !![(1 : ZMod p), 0; 0, 0])) := by
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  let e22 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 0, 1]
  let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
  let e21 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
  have he_sum : e11 + e22 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22]
  have he11_22 : e11 * e22 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22, Matrix.mul_apply, Fin.sum_univ_two]
  have he12_21 : e12 * e21 = e11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he21_12 : e21 * e12 = e22 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he21_11 : e21 * e11 = e21 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he12_22 : e12 * e22 = e12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, Matrix.mul_apply, Fin.sum_univ_two]
  let U11 := U.map (act e11)
  let U22 := U.map (act e22)
  have hsup : U = U11 ⊔ U22 := by
    apply le_antisymm
    · intro u hu
      have hu1 : act e11 u ∈ U11 := Submodule.mem_map_of_mem hu
      have hu2 : act e22 u ∈ U22 := Submodule.mem_map_of_mem hu
      have hsum : u = act e11 u + act e22 u := by
        calc u = act 1 u := by rw [map_one]; rfl
          _ = act (e11 + e22) u := by rw [he_sum]
          _ = act e11 u + act e22 u := by rw [map_add]; rfl
      rw [hsum]
      exact Submodule.add_mem_sup hu1 hu2
    · refine sup_le (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hU e11 u hu)
        (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hU e22 u hu)
  have hdisj : Disjoint U11 U22 := by
    rw [disjoint_iff]
    apply eq_bot_iff.mpr
    rintro v ⟨⟨u1, _, rfl⟩, ⟨u2, _, hu2⟩⟩
    have h1 : act e11 (act e11 u1) = act e11 u1 := by
      rw [← mul_apply_eq_comp, ← map_mul act]
      have he11 : e11 * e11 = e11 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e11, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he11]
    have h2 : act e11 (act e22 u2) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul act, he11_22, map_zero]; rfl
    rw [← h1, ← hu2, h2]
    exact Submodule.zero_mem _
  have hdim_eq : Module.finrank (ZMod p) U22 = Module.finrank (ZMod p) U11 := by
    let f12 : U11 →ₗ[ZMod p] U22 :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨act e21 v, by
          rcases hv with ⟨u, hu, rfl⟩
          refine ⟨act e21 u, hU e21 u hu, ?_⟩
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he21_11, show e22 * e21 = e21 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e22, e21, Matrix.mul_apply, Fin.sum_univ_two]]⟩
        map_add' := fun a b ↦ by ext1; simp
        map_smul' := fun c a ↦ by ext1; simp }
    let f21 : U22 →ₗ[ZMod p] U11 :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨act e12 v, by
          rcases hv with ⟨u, hu, rfl⟩
          refine ⟨act e12 u, hU e12 u hu, ?_⟩
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he12_22, show e11 * e12 = e12 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]]⟩
        map_add' := fun a b ↦ by ext1; simp
        map_smul' := fun c a ↦ by ext1; simp }
    let e : U11 ≃ₗ[ZMod p] U22 :=
      LinearEquiv.ofLinearMap f12 f21
        (LinearMap.ext fun ⟨v, hv⟩ ↦ by
          ext1; rcases hv with ⟨u, _, rfl⟩
          dsimp [f12, f21]
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he21_12, show e22 * e22 = e22 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e22, Matrix.mul_apply, Fin.sum_univ_two]])
        (LinearMap.ext fun ⟨v, hv⟩ ↦ by
          ext1; rcases hv with ⟨u, _, rfl⟩
          dsimp [f12, f21]
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he12_21, show e11 * e11 = e11 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e11, Matrix.mul_apply, Fin.sum_univ_two]])
    exact e.symm.finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U11 U22
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero, hdim_eq] at hadd
  change Module.finrank (ZMod p) U = 2 * Module.finrank (ZMod p) U11
  omega

lemma card_left_ideal_mat2_ne (p : ℕ) [Fact p.Prime]
    (J : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hJ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ B ∈ J, A * B ∈ J) :
    Nat.card J ≠ p := by
  intro hcard
  have : Fintype J := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card] at hcard
  have h1 : 1 < Fintype.card J := by rw [hcard]; exact (Fact.out : Nat.Prime p).one_lt
  obtain ⟨B, hBJ, hB0⟩ : ∃ B ∈ J, B ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton J := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Subtype.ext_iff]; rw [h a ha, h b hb]⟩
    have : Fintype.card J ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  have hne : ∃ i₀ j₀ : Fin 2, B i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hB0 (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₀, j₀, hBij⟩ := hne
  let E0 : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single 0 i₀ 1
  let E1 : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single 1 i₀ 1
  have h0J : E0 * B ∈ J := hJ E0 B hBJ
  have h1J : E1 * B ∈ J := hJ E1 B hBJ
  have h_inj : Function.Injective (fun (c : ZMod p × ZMod p) ↦
      ((c.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E0 * B) +
       (c.2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E1 * B))) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    have he0 := congrArg (fun M ↦ M 0 j₀) heq
    have he1 := congrArg (fun M ↦ M 1 j₀) heq
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, E0, E1, Matrix.single, Fin.sum_univ_two] at he0 he1
    fin_cases i₀ <;> simp_all
  have hmem : ∀ (c : ZMod p × ZMod p),
      (c.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E0 * B) +
      (c.2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E1 * B) ∈ J := fun c ↦
    J.add_mem (hJ _ _ h0J) (hJ _ _ h1J)
  have hle : Fintype.card (ZMod p × ZMod p) ≤ Fintype.card J := by
    refine Fintype.card_le_of_injective
      (fun c ↦ ⟨_, hmem c⟩) fun c1 c2 h ↦ h_inj (congrArg Subtype.val h)
  rw [Fintype.card_prod, ZMod.card, hcard] at hle
  nlinarith [(Fact.out : Nat.Prime p).two_le]

lemma mat2_left_ideal_dim2_exists_vec {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hW : ∀ A M, M ∈ W → A * M ∈ W)
    (hdim : Module.finrank (ZMod p) W = 2) :
    ∃ v : Fin 2 → ZMod p, (v = ![1, 0] ∨ ∃ t : ZMod p, v = ![t, 1]) ∧
      ∀ M ∈ W, M *ᵥ v = 0 := by
  let leftAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+*
      Module.End (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { toFun := fun A ↦ LinearMap.mulLeft (ZMod p) A
      map_one' := by ext M i j; simp
      map_mul' := fun A B ↦ by ext M i j; simp
      map_zero' := by ext M i j; simp
      map_add' := fun A B ↦ by ext M i j; simp [add_mul] }
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
  have hW1_dim : Module.finrank (ZMod p) (W.map (leftAct e11)) = 1 := by
    have h := mat2_submodule_finrank leftAct W (fun A M hM ↦ hW A M hM)
    rw [hdim] at h
    change Module.finrank (ZMod p) (W.map (leftAct !![1, 0; 0, 0])) = 1
    omega
  have hW1_ne : W.map (leftAct e11) ≠ ⊥ := by
    intro hbot; rw [hbot] at hW1_dim; simp at hW1_dim
  obtain ⟨A, hA_mem, hA_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW1_ne
  obtain ⟨A₀, hA₀W, rfl⟩ := hA_mem
  let M₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := e11 * A₀
  have hM₀_mem : M₀ ∈ W.map (leftAct e11) := ⟨A₀, hA₀W, rfl⟩
  have hM₀_ne : M₀ ≠ 0 := hA_ne
  have hM₀_10 : M₀ 1 0 = 0 := by simp [M₀, e11, Matrix.vecMul, dotProduct]
  have hM₀_11 : M₀ 1 1 = 0 := by simp [M₀, e11, Matrix.vecMul, dotProduct]
  have hspan_eq : Submodule.span (ZMod p) {M₀} = W.map (leftAct e11) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀_mem)
    · rw [finrank_span_singleton hM₀_ne, hW1_dim]
  have hkill_of_M0 : ∀ v : Fin 2 → ZMod p, M₀ 0 0 * v 0 + M₀ 0 1 * v 1 = 0 →
      ∀ M ∈ W, M *ᵥ v = 0 := by
    intro v hv M hMW
    have h1 : e11 * M ∈ Submodule.span (ZMod p) {M₀} := by
      rw [hspan_eq]; exact ⟨M, hMW, rfl⟩
    have h2 : e11 * (e12 * M) ∈ Submodule.span (ZMod p) {M₀} := by
      rw [hspan_eq]; exact ⟨e12 * M, hW e12 M hMW, rfl⟩
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp h2
    ext i
    fin_cases i
    · have h00 : M 0 0 = c₁ * M₀ 0 0 := by
        have := congrFun (congrFun hc₁ 0) 0
        simpa [e11, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
      have h01 : M 0 1 = c₁ * M₀ 0 1 := by
        have := congrFun (congrFun hc₁ 0) 1
        simpa [e11, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
      simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      rw [h00, h01]; linear_combination c₁ * hv
    · have h10 : M 1 0 = c₂ * M₀ 0 0 := by
        have := congrFun (congrFun hc₂ 0) 0
        simpa [e11, e12, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using this.symm
      have h11 : M 1 1 = c₂ * M₀ 0 1 := by
        have := congrFun (congrFun hc₂ 0) 1
        simpa [e11, e12, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using this.symm
      simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      rw [h10, h11]; linear_combination c₂ * hv
  by_cases hc : M₀ 0 0 = 0
  · refine ⟨![1, 0], Or.inl rfl, hkill_of_M0 ![1, 0] (by simp [hc])⟩
  · refine ⟨![-(M₀ 0 1) * (M₀ 0 0)⁻¹, 1], Or.inr ⟨-(M₀ 0 1) * (M₀ 0 0)⁻¹, rfl⟩,
      hkill_of_M0 _ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have : M₀ 0 0 * (-(M₀ 0 1) * (M₀ 0 0)⁻¹) = -(M₀ 0 1) * (M₀ 0 0 * (M₀ 0 0)⁻¹) := by ring
    rw [this, mul_inv_cancel₀ hc, mul_one, neg_add_cancel]

end Mat2Modules

/-! ## Section 3: Definite quaternion algebras `(c₁, c₃)` over `ℚ` -/

section DefiniteQuat

lemma nrd_mul {c₁ c₃ : ℚ} (a b : ℍ[ℚ, c₁, 0, c₃]) : nrd (a * b) = nrd a * nrd b := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

lemma star_mul_eq_nrd {c₁ c₃ : ℚ} (q : ℍ[ℚ, c₁, 0, c₃]) :
    star q * q = ((nrd q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold nrd) <;> ring

lemma nrd_pos {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ≠ 0) :
    0 < nrd x := by
  simp only [nrd]
  have h0 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have h1 : 0 ≤ -c₁ * x.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ -c₃ * x.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ c₁ * c₃ * x.imK ^ 2 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hc₁.le hc₃.le) (sq_nonneg _)
  by_contra h
  have hz : x.re ^ 2 + (-c₁) * x.imI ^ 2 + (-c₃) * x.imJ ^ 2 + (c₁ * c₃) * x.imK ^ 2 = 0 := by
    linarith
  have hr : x.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hi : x.imI = 0 := by
    have : (-c₁) * x.imI ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (by linarith))
  have hj : x.imJ = 0 := by
    have : (-c₃) * x.imJ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (by linarith))
  have hk : x.imK = 0 := by
    have : (c₁ * c₃) * x.imK ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hc₁.ne hc₃.ne))
  exact hx (by ext <;> assumption)

/-- Multiplicative inverse `x⁻¹ = (nrd x)⁻¹ • star x` in `ℍ[ℚ, c₁, 0, c₃]`. -/
def invQuat {c₁ c₃ : ℚ} (x : ℍ[ℚ, c₁, 0, c₃]) : ℍ[ℚ, c₁, 0, c₃] :=
  (nrd x)⁻¹ • star x

lemma mul_invQuat {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ≠ 0) :
    x * invQuat x = 1 := by
  have hpos : nrd x ≠ 0 := (nrd_pos hc₁ hc₃ hx).ne'
  rw [invQuat, Algebra.mul_smul_comm, mul_star_eq_nrd]
  ext <;> simp [inv_mul_cancel₀ hpos]

lemma invQuat_mul {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ≠ 0) :
    invQuat x * x = 1 := by
  have hpos : nrd x ≠ 0 := (nrd_pos hc₁ hc₃ hx).ne'
  rw [invQuat, Algebra.smul_mul_assoc, star_mul_eq_nrd]
  ext <;> simp [inv_mul_cancel₀ hpos]

lemma nrd_invQuat {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ≠ 0) :
    nrd (invQuat x) = (nrd x)⁻¹ := by
  have h := nrd_mul x (invQuat x)
  rw [mul_invQuat hc₁ hc₃ hx] at h
  have h1 : nrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 := by simp [nrd]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Inner automorphism `z ↦ g * z * invQuat g` of a definite quaternion algebra `ℍ[ℚ, c₁, 0, c₃]`. -/
def conjQuat {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {g : ℍ[ℚ, c₁, 0, c₃]} (hg : g ≠ 0) :
    ℍ[ℚ, c₁, 0, c₃] ≃ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃] where
  toFun x := g * x * invQuat g
  invFun x := invQuat g * x * g
  left_inv x := by
    change invQuat g * (g * x * invQuat g) * g = x
    calc invQuat g * (g * x * invQuat g) * g
        = (invQuat g * g) * x * (invQuat g * g) := by simp only [mul_assoc]
      _ = x := by rw [invQuat_mul hc₁ hc₃ hg, one_mul, mul_one]
  right_inv x := by
    change g * (invQuat g * x * g) * invQuat g = x
    calc g * (invQuat g * x * g) * invQuat g
        = (g * invQuat g) * x * (g * invQuat g) := by simp only [mul_assoc]
      _ = x := by rw [mul_invQuat hc₁ hc₃ hg, one_mul, mul_one]
  map_mul' x y := by
    calc g * (x * y) * invQuat g = g * x * (invQuat g * g) * y * invQuat g := by
          rw [invQuat_mul hc₁ hc₃ hg, mul_one]; simp only [mul_assoc]
      _ = (g * x * invQuat g) * (g * y * invQuat g) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by
    have hr : algebraMap ℚ ℍ[ℚ, c₁, 0, c₃] r = r • (1 : ℍ[ℚ, c₁, 0, c₃]) := by ext <;> simp
    rw [hr, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_invQuat hc₁ hc₃ hg]

lemma conjQuat_apply {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : g ≠ 0) (x : ℍ[ℚ, c₁, 0, c₃]) :
    conjQuat hc₁ hc₃ hg x = g * x * invQuat g := rfl

end DefiniteQuat

/-! ## Section 4: Imaginary quadratic field `ℚ(√D)` and embeddings into `(c₁, c₃)` -/

section QuadField

/-- If `D < 0` then `(D : ℚ)` is not a square. -/
lemma not_isSquare_rat_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare (D : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have h2 : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
  linarith

/-- The generator `ω_D = (D + √D) / 2` of `𝓞 (QuadraticAlgebra ℚ D 0)`. -/
def omegaD (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 :=
  ⟨(D : ℚ) / 2, 1 / 2⟩

lemma omegaD_sq (D : ℤ) :
    omegaD D * omegaD D - (D : ℚ) • omegaD D +
      (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := by
  ext <;> simp [omegaD] <;> ring

lemma omegaD_isIntegral {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    IsIntegral ℤ (omegaD D) := by
  have hdvd : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, _⟩ | ⟨_, _, _⟩
    · have : D = 4 * (D / 4) + 1 := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
    · have : D = 4 * (D / 4) := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
  let c : ℤ := (D ^ 2 - D) / 4
  have hc : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C D * Polynomial.X - Polynomial.C c), ?_, ?_⟩
  · have hdeg : (Polynomial.C D * Polynomial.X - Polynomial.C c).degree ≤ 1 := by
      compute_degree!
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hc' : (c : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) / 4 := by
      have : (4 : ℚ) * (c : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) := by exact_mod_cast hc
      linarith
    ext <;> simp [sq, omegaD, hc'] <;> ring

lemma mem_O_K_iff_exists_int {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    IsIntegral ℤ α ↔
      ∃ m n : ℤ, α = (m : QuadraticAlgebra ℚ (D : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  have hstar_int : ∀ (c : ℤ),
      star ((Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) c) =
        (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) c := fun c ↦ by
    ext <;> simp
  have hbar_int : IsIntegral ℤ α → IsIntegral ℤ (star α) := by
    rintro ⟨p, hp, hpa⟩
    refine ⟨p, hp, ?_⟩
    have hst' : ∀ q : Polynomial ℤ,
        q.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) (star α) =
          star (q.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) α) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => simp only [Polynomial.eval₂_add, star_add, hq₁, hq₂]
      | monomial n c =>
        simp only [Polynomial.eval₂_monomial, star_mul, star_pow, hstar_int, mul_comm]
    have hst := hst' p
    change p.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) (star α) = 0
    rw [hst, show p.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) α = 0 from hpa,
      star_zero]
  have hq_int_of_alg : ∀ q : ℚ,
      IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) q) → ∃ z : ℤ, q = z := by
    intro q ⟨p, hp, hpa⟩
    have hq : IsIntegral ℤ q := by
      refine ⟨p, hp, ?_⟩
      apply FaithfulSMul.algebraMap_injective ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)
      have hhom := Polynomial.hom_eval₂ p (Int.castRingHom ℚ)
        (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) q
      rw [map_zero]
      have heq : (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)).comp (Int.castRingHom ℚ) =
          Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0) := by
        ext1; simp
      rw [heq] at hhom
      exact hhom.trans hpa
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨z, hz.symm⟩
  constructor
  · intro hα
    have hbar := hbar_int hα
    have h_alg : ∀ q : ℚ, algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) q = ⟨q, 0⟩ := fun _ ↦ rfl
    have hsum : α + star α = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (2 * α.re) := by
      have hst : star α = (⟨α.re, -α.im⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp
      rw [hst, h_alg]; ext <;> simp; ring
    have hprod : α * star α =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (α.re ^ 2 - (D : ℚ) * α.im ^ 2) := by
      have hst : star α = (⟨α.re, -α.im⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp
      rw [hst, h_alg]; ext <;> simp <;> ring
    obtain ⟨t, ht⟩ := hq_int_of_alg (2 * α.re) (hsum ▸ hα.add hbar)
    obtain ⟨N, hN⟩ := hq_int_of_alg (α.re ^ 2 - (D : ℚ) * α.im ^ 2) (hprod ▸ hα.mul hbar)
    have heq : (D : ℚ) * (2 * α.im) ^ 2 = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
      push_cast; rw [← ht, ← hN]; ring
    have hrat_sq_int : ∀ (c : ℤ) (hc : Squarefree c) (q : ℚ),
        (c : ℚ) * q ^ 2 ∈ Set.range (Int.cast : ℤ → ℚ) → ∃ u : ℤ, q = u := by
      intro c hc q ⟨z, hz⟩
      have hc0 : c ≠ 0 := hc.ne_zero
      have h1 : IsIntegral ℤ ((c : ℚ) * q) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (c * z), ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          push_cast
          linear_combination (c : ℚ) * hz.symm
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
      have hcq : (c : ℚ) * q = k := hk.symm
      have hkz : k ^ 2 = c * z := by
        exact_mod_cast (by
          push_cast
          linear_combination -((c : ℚ) * hz) + (k + (c : ℚ) * q) * hcq.symm :
            ((k ^ 2 : ℤ) : ℚ) = ((c * z : ℤ) : ℚ))
      have hdiv : c ∣ k := by
        by_cases hk0 : k = 0
        · subst hk0; exact dvd_zero c
        · have hnat : c.natAbs ∣ k.natAbs ^ 2 := by
            have hd : c ∣ k ^ 2 := ⟨z, hkz⟩
            simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
          have hsf : Squarefree c.natAbs := Int.squarefree_natAbs.mpr hc
          have hk0' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
          have hnat' : c.natAbs ∣ k.natAbs := by
            rw [← Nat.factorization_le_iff_dvd hsf.ne_zero hk0']
            intro p
            by_cases hp : p.Prime
            · have hle1 : c.natAbs.factorization p ≤ 1 := by
                by_contra hgt
                have h2 : p ^ 2 ∣ c.natAbs := (hp.pow_dvd_iff_le_factorization hsf.ne_zero).mpr (by omega)
                exact hp.ne_one (Nat.isUnit_iff.mp (hsf p (by simpa [sq] using h2)))
              have hle2 : c.natAbs.factorization p ≤ 2 * k.natAbs.factorization p := by
                have hle := (Nat.factorization_le_iff_dvd hsf.ne_zero (pow_ne_zero 2 hk0')).mpr hnat p
                simpa [Nat.factorization_pow] using hle
              omega
            · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
          exact Int.natAbs_dvd_natAbs.mp hnat'
      obtain ⟨u, hu⟩ := hdiv
      refine ⟨u, ?_⟩
      have : (c : ℚ) * q = (c : ℚ) * (u : ℚ) := by rw [hcq, hu]; push_cast; ring
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hc0) this
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, hsf⟩ | ⟨hmod, hsf, h4⟩
    · obtain ⟨u, hu⟩ := hrat_sq_int D hsf (2 * α.im) ⟨t ^ 2 - 4 * N, heq.symm⟩
      have hsq : t ^ 2 - D * u ^ 2 = 4 * N := by
        have : ((t ^ 2 - D * u ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
          push_cast at heq ⊢; rw [← hu]; linarith [heq]
        exact_mod_cast this
      have hpar : (2 : ℤ) ∣ t - D * u := by
        have hD1 : D - 1 = 4 * ((D - 1) / 4) := by omega
        have hsub : (t - D * u) * (t + D * u) = (t ^ 2 - D * u ^ 2) - D * (D - 1) * u ^ 2 := by ring
        rw [hsq, hD1] at hsub
        have h4d : (4 : ℤ) ∣ (t - D * u) * (t + D * u) :=
          ⟨N - D * ((D - 1) / 4) * u ^ 2, by linear_combination hsub⟩
        have hsum_par : t + D * u = (t - D * u) + 2 * (D * u) := by ring
        rw [hsum_par] at h4d
        by_contra hodd
        have h1 : t - D * u = 2 * ((t - D * u) / 2) + 1 := by omega
        obtain ⟨q, hq⟩ := h4d
        rw [h1] at hq
        have hmod2 : ((2 * ((t - D * u) / 2) + 1) * (2 * ((t - D * u) / 2) + 1 + 2 * (D * u))) % 2 = (4 * q) % 2 :=
          congrArg (· % 2) hq
        have h4q : (4 * q) % 2 = 0 := by omega
        rw [Int.mul_emod, Int.add_emod, Int.add_emod _ (2 * (D * u)),
          Int.mul_emod_right, Int.mul_emod_right, h4q] at hmod2
        norm_num at hmod2
      obtain ⟨m, hm⟩ := hpar
      refine ⟨m, u, ?_⟩
      ext <;> simp [omegaD]
      · have hm' : (t : ℚ) - (D : ℚ) * (u : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
        linarith
      · linarith
    · have hD4 : D = 4 * (D / 4) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
      have heq' : ((D / 4 : ℤ) : ℚ) * (4 * α.im) ^ 2 = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
        have hDq : (D : ℚ) = 4 * ((D / 4 : ℤ) : ℚ) := by exact_mod_cast hD4
        calc ((D / 4 : ℤ) : ℚ) * (4 * α.im) ^ 2
            = (4 * ((D / 4 : ℤ) : ℚ)) * (2 * α.im) ^ 2 := by ring
          _ = (D : ℚ) * (2 * α.im) ^ 2 := by rw [← hDq]
          _ = ((t ^ 2 - 4 * N : ℤ) : ℚ) := heq
      obtain ⟨v, hv⟩ := hrat_sq_int (D / 4) hsf (4 * α.im) ⟨t ^ 2 - 4 * N, heq'.symm⟩
      have hsq : (D / 4) * v ^ 2 = t ^ 2 - 4 * N := by
        have : (((D / 4) * v ^ 2 : ℤ) : ℚ) = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
          push_cast at heq' ⊢; rw [← hv]; exact heq'
        exact_mod_cast this
      have hv_even : (2 : ℤ) ∣ v := by
        have hmod4 : ((D / 4) * v ^ 2) % 4 = (t ^ 2 - 4 * N) % 4 := congrArg (· % 4) hsq
        rw [sq, sq, Int.mul_emod, Int.mul_emod v v, Int.sub_emod, Int.mul_emod t t,
          show (4 * N) % 4 = 0 from by omega, sub_zero, Int.emod_emod] at hmod4
        have hv4 : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
        have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases h4 with h4m | h4m <;> rcases hv4 with hv0 | hv1 | hv2 | hv3 <;>
          rcases ht4 with ht0 | ht1 | ht2 | ht3
        all_goals (rw [h4m] at hmod4)
        all_goals (try rw [hv0] at hmod4)
        all_goals (try rw [hv1] at hmod4)
        all_goals (try rw [hv2] at hmod4)
        all_goals (try rw [hv3] at hmod4)
        all_goals (try rw [ht0] at hmod4)
        all_goals (try rw [ht1] at hmod4)
        all_goals (try rw [ht2] at hmod4)
        all_goals (try rw [ht3] at hmod4)
        all_goals omega
      obtain ⟨b, hb⟩ := hv_even
      have ht_even : (2 : ℤ) ∣ t := by
        have hsq' : 4 * ((D / 4) * b ^ 2 + N) = t ^ 2 := by
          rw [hb] at hsq; linarith [hsq]
        have hmod4 : (4 * ((D / 4) * b ^ 2 + N)) % 4 = t ^ 2 % 4 := congrArg (· % 4) hsq'
        rw [Int.mul_emod_right, sq, Int.mul_emod t t] at hmod4
        have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases ht4 with ht0 | ht1 | ht2 | ht3
        · rw [ht0] at hmod4; omega
        · rw [ht1] at hmod4; omega
        · rw [ht2] at hmod4; omega
        · rw [ht3] at hmod4; omega
      obtain ⟨k, hk⟩ := ht_even
      refine ⟨k - (D / 2) * b, b, ?_⟩
      have hD2 : (D : ℚ) / 2 = ((D / 2 : ℤ) : ℚ) := by
        have : (D : ℚ) = 2 * ((D / 2 : ℤ) : ℚ) := by exact_mod_cast (by omega : D = 2 * (D / 2))
        linarith
      have hm_eq : ((k - (D / 2) * b : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨((k - (D / 2) * b : ℤ) : ℚ), 0⟩ :=
        (map_intCast (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) _).symm
      have hb_eq : ((b : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(b : ℚ), 0⟩ :=
        (map_intCast (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) _).symm
      rw [hm_eq, hb_eq]
      ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, omegaD, zero_mul, add_zero,
        mul_zero]
      · have hk' : (t : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
        have hD2' : ((D / 2 : ℤ) : ℚ) = (D : ℚ) / 2 := hD2.symm
        push_cast; rw [hD2']; linarith
      · have hb' : 4 * α.im = 2 * (b : ℚ) := by
          have : (v : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
          linarith
        linarith
  · rintro ⟨m, n, rfl⟩
    exact (isIntegral_intCast (R := ℤ) m).add
      ((isIntegral_intCast (R := ℤ) n).mul (omegaD_isIntegral hD_fund))

lemma two_smul_omegaD_sub_D {D : ℤ} :
    (2 : ℚ) • omegaD D - ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨0, 1⟩ := by
  ext
  · simp [omegaD]; ring
  · simp [omegaD]

/-- Construct a `ℚ`-algebra homomorphism `ℚ(√D) →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]` from `δ` with `δ² = D`. -/
def algHomOfSq {c₁ c₃ : ℚ} {D : ℤ} (δ : ℍ[ℚ, c₁, 0, c₃])
    (hδ : δ * δ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃])) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃] where
  toFun z := z.re • (1 : ℍ[ℚ, c₁, 0, c₃]) + z.im • δ
  map_one' := by
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨1, 0⟩ := rfl
    rw [h1]; ext <;> simp
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    rw [add_mul, mul_add, mul_add]
    have h1 : (a.re • (1 : ℍ[ℚ, c₁, 0, c₃])) * (b.re • (1 : ℍ[ℚ, c₁, 0, c₃])) =
        (a.re * b.re) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h2 : (a.re • (1 : ℍ[ℚ, c₁, 0, c₃])) * (b.im • δ) = (a.re * b.im) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h3 : (a.im • δ) * (b.re • (1 : ℍ[ℚ, c₁, 0, c₃])) = (a.im * b.re) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    have h4 : (a.im • δ) * (b.im • δ) = ((D : ℚ) * (a.im * b.im)) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hδ, smul_smul]
      ext <;> simp; ring
    rw [h1, h2, h3, h4, add_smul, add_smul, mul_assoc]
    abel
  map_zero' := by
    have h0 : (0 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨0, 0⟩ := rfl
    rw [h0]; ext <;> simp
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]
    abel
  commutes' r := by
    have hr : algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) r = ⟨r, 0⟩ := rfl
    rw [hr]; ext <;> simp [Algebra.algebraMap_eq_smul_one]

lemma algHomOfSq_omegaD {c₁ c₃ : ℚ} {D : ℤ} (δ : ℍ[ℚ, c₁, 0, c₃])
    (hδ : δ * δ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃])) :
    algHomOfSq δ hδ (omegaD D) = ((D : ℚ) / 2 : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃]) + (1 / 2 : ℚ) • δ := by
  simp [algHomOfSq, omegaD]

lemma phi_delta_sq {c₁ c₃ : ℚ} {D : ℤ}
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
      algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) by ext <;> simp,
    AlgHom.commutes]
  ext <;> simp

lemma centralizer_K_in_quat {c₁ c₃ : ℚ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    {z : ℍ[ℚ, c₁, 0, c₃]} (hz : z * φ ⟨0, 1⟩ = φ ⟨0, 1⟩ * z) :
    z ∈ Set.range φ := by
  let δ := φ ⟨0, 1⟩
  have hδ_sq : δ * δ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := phi_delta_sq φ
  have hδ_re : δ.re = 0 := by
    have hD1 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imI = 0 := rfl
    have hD2 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imJ = 0 := rfl
    have hD3 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imK = 0 := rfl
    have h1 := congrArg QuaternionAlgebra.imI hδ_sq
    have h2 := congrArg QuaternionAlgebra.imJ hδ_sq
    have h3 := congrArg QuaternionAlgebra.imK hδ_sq
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, hD1, hD2, hD3] at h1 h2 h3
    by_contra hre
    have h2re : 2 * δ.re ≠ 0 := mul_ne_zero two_ne_zero hre
    have hI : δ.imI = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imI = 0)).resolve_left h2re
    have hJ : δ.imJ = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imJ = 0)).resolve_left h2re
    have hK : δ.imK = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imK = 0)).resolve_left h2re
    have h0 := congrArg QuaternionAlgebra.re hδ_sq
    simp only [QuaternionAlgebra.re_mul, hI, hJ, hK] at h0
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    have hre2 : (0 : ℚ) ≤ δ.re * δ.re := mul_self_nonneg δ.re
    have h0' : δ.re * δ.re = (D : ℚ) := by simpa using h0
    linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hre := congrArg QuaternionAlgebra.re hδ_sq
    rw [h0, zero_mul] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    simp only [QuaternionAlgebra.re_zero] at hre
    have : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).re = (D : ℚ) := rfl
    linarith
  have hI := congrArg QuaternionAlgebra.imI hz
  have hJ := congrArg QuaternionAlgebra.imJ hz
  have hK := congrArg QuaternionAlgebra.imK hz
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] at hI hJ hK
  have h1 : δ.imJ * z.imK = δ.imK * z.imJ := by
    have hmul : (2 * c₃) * (δ.imJ * z.imK - δ.imK * z.imJ) = 0 := by linear_combination hI
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hc₃)
    linarith
  have h2 : δ.imK * z.imI = δ.imI * z.imK := by
    have hmul : (2 * c₁) * (δ.imK * z.imI - δ.imI * z.imK) = 0 := by linear_combination hJ
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hc₁)
    linarith
  have h3 : δ.imI * z.imJ = δ.imJ * z.imI := by linarith
  have h_im_ne : δ.imI ≠ 0 ∨ δ.imJ ≠ 0 ∨ δ.imK ≠ 0 := by
    by_contra h; push Not at h; apply hδ_ne; ext <;> simp [hδ_re, h.1, h.2.1, h.2.2]
  obtain ⟨c, hcI, hcJ, hcK⟩ :
      ∃ c : ℚ, z.imI = c * δ.imI ∧ z.imJ = c * δ.imJ ∧ z.imK = c * δ.imK := by
    rcases h_im_ne with h | h | h
    · refine ⟨z.imI / δ.imI, ?_, ?_, ?_⟩
      · field_simp [h]
      · field_simp [h]; linarith
      · field_simp [h]; linarith
    · refine ⟨z.imJ / δ.imJ, ?_, ?_, ?_⟩
      · field_simp [h]; linarith
      · field_simp [h]
      · field_simp [h]; linarith
    · refine ⟨z.imK / δ.imK, ?_, ?_, ?_⟩
      · field_simp [h]; linarith
      · field_simp [h]; linarith
      · field_simp [h]
  refine ⟨⟨z.re, c⟩, ?_⟩
  have hq : (⟨z.re, c⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
      algebraMap ℚ _ z.re + c • ⟨0, 1⟩ := by
    change (⟨z.re, c⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨z.re, 0⟩ + c • ⟨0, 1⟩
    ext <;> simp
  rw [hq, map_add, map_smul, AlgHom.commutes]
  ext <;> simp [hcI, hcJ, hcK, hδ_re, δ]

/-- Skolem–Noether for two embeddings of `ℚ(√D)` into a definite quaternion algebra
`ℍ[ℚ, c₁, 0, c₃]` (`c₁ < 0, c₃ < 0`). -/
lemma exists_conj_of_algHom {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    {D : ℤ} (hD_neg : D < 0)
    (φ₁ φ₂ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    ∃ b : ℍ[ℚ, c₁, 0, c₃], ∃ hb : b ≠ 0, ∀ α, φ₂ α = conjQuat hc₁ hc₃ hb (φ₁ α) := by
  let δ₁ := φ₁ ⟨0, 1⟩
  let δ₂ := φ₂ ⟨0, 1⟩
  have hsq1 : δ₁ * δ₁ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := phi_delta_sq φ₁
  have hsq2 : δ₂ * δ₂ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := phi_delta_sq φ₂
  have hinter : ∃ b : ℍ[ℚ, c₁, 0, c₃], b ≠ 0 ∧ δ₂ * b = b * δ₁ := by
    by_cases hsum : δ₁ + δ₂ ≠ 0
    · refine ⟨δ₁ + δ₂, hsum, ?_⟩
      calc δ₂ * (δ₁ + δ₂) = δ₂ * δ₁ + δ₂ * δ₂ := mul_add _ _ _
        _ = δ₂ * δ₁ + δ₁ * δ₁ := by rw [hsq2, hsq1]
        _ = (δ₁ + δ₂) * δ₁ := by rw [add_mul]; abel
    · push Not at hsum
      have hδ₂ : δ₂ = -δ₁ := eq_neg_of_add_eq_zero_right hsum
      have hδ₁_ne : δ₁ ≠ 0 := by
        intro h0
        have hre := congrArg QuaternionAlgebra.re hsq1
        rw [h0, zero_mul] at hre
        have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
        have : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).re = (D : ℚ) := rfl
        simp only [QuaternionAlgebra.re_zero] at hre; linarith
      have hδ₁_re : δ₁.re = 0 := by
        have hD1 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imI = 0 := rfl
        have hD2 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imJ = 0 := rfl
        have hD3 : ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]).imK = 0 := rfl
        have h1 := congrArg QuaternionAlgebra.imI hsq1
        have h2 := congrArg QuaternionAlgebra.imJ hsq1
        have h3 := congrArg QuaternionAlgebra.imK hsq1
        simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, hD1, hD2, hD3] at h1 h2 h3
        by_contra hre
        have h2re : 2 * δ₁.re ≠ 0 := mul_ne_zero two_ne_zero hre
        have hI : δ₁.imI = 0 := (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imI = 0)).resolve_left h2re
        have hJ : δ₁.imJ = 0 := (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imJ = 0)).resolve_left h2re
        have hK : δ₁.imK = 0 := (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imK = 0)).resolve_left h2re
        have h0 := congrArg QuaternionAlgebra.re hsq1
        simp only [QuaternionAlgebra.re_mul, hI, hJ, hK] at h0
        have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
        have hre2 : (0 : ℚ) ≤ δ₁.re * δ₁.re := mul_self_nonneg δ₁.re
        have h0' : δ₁.re * δ₁.re = (D : ℚ) := by simpa using h0
        linarith
      have h_anti : ∀ e : ℍ[ℚ, c₁, 0, c₃], e * δ₁ - δ₁ * e ≠ 0 →
          ∃ b : ℍ[ℚ, c₁, 0, c₃], b ≠ 0 ∧ δ₂ * b = b * δ₁ := by
        intro e he
        refine ⟨e * δ₁ - δ₁ * e, he, ?_⟩
        rw [hδ₂, neg_mul]
        have hcancel : (e * δ₁ - δ₁ * e) * δ₁ = -(δ₁ * (e * δ₁ - δ₁ * e)) := by
          calc (e * δ₁ - δ₁ * e) * δ₁ = e * (δ₁ * δ₁) - δ₁ * e * δ₁ := by rw [sub_mul, mul_assoc]
            _ = e * ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) - δ₁ * e * δ₁ := by rw [hsq1]
            _ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * e - δ₁ * e * δ₁ := by
                congr 1; ext <;> simp <;> ring
            _ = (δ₁ * δ₁) * e - δ₁ * e * δ₁ := by rw [hsq1]
            _ = -(δ₁ * (e * δ₁ - δ₁ * e)) := by rw [mul_sub, mul_assoc, mul_assoc]; abel
        exact hcancel.symm
      by_cases hi : (⟨0, 1, 0, 0⟩ : ℍ[ℚ, c₁, 0, c₃]) * δ₁ - δ₁ * ⟨0, 1, 0, 0⟩ ≠ 0
      · exact h_anti ⟨0, 1, 0, 0⟩ hi
      · by_cases hj : (⟨0, 0, 1, 0⟩ : ℍ[ℚ, c₁, 0, c₃]) * δ₁ - δ₁ * ⟨0, 0, 1, 0⟩ ≠ 0
        · exact h_anti ⟨0, 0, 1, 0⟩ hj
        · by_cases hk : (⟨0, 0, 0, 1⟩ : ℍ[ℚ, c₁, 0, c₃]) * δ₁ - δ₁ * ⟨0, 0, 0, 1⟩ ≠ 0
          · exact h_anti ⟨0, 0, 0, 1⟩ hk
          · exfalso
            push Not at hi hj hk
            have hi_J := congrArg QuaternionAlgebra.imJ hi
            have hi_K := congrArg QuaternionAlgebra.imK hi
            have hj_K := congrArg QuaternionAlgebra.imK hj
            simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
              QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
              QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at hi_J hi_K hj_K
            have hK : δ₁.imK = 0 := by
              have hmul : (2 * c₁) * δ₁.imK = 0 := by linear_combination hi_J
              exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hc₁.ne)
            have hJ : δ₁.imJ = 0 := by linarith
            have hI : δ₁.imI = 0 := by linarith
            apply hδ₁_ne
            ext <;> simp [hδ₁_re, hI, hJ, hK]
  obtain ⟨b, hb0, hb⟩ := hinter
  refine ⟨b, hb0, fun α ↦ ?_⟩
  have hα : α = algebraMap ℚ _ α.re + α.im • ⟨0, 1⟩ := by
    change α = ⟨α.re, 0⟩ + α.im • ⟨0, 1⟩; ext <;> simp
  rw [hα, map_add, map_smul, AlgHom.commutes, map_add, map_smul, AlgHom.commutes]
  have hδ₂ : δ₂ = conjQuat hc₁ hc₃ hb0 δ₁ := by
    change δ₂ = b * δ₁ * invQuat b
    rw [← hb, mul_assoc, mul_invQuat hc₁ hc₃ hb0, mul_one]
  change (algebraMap ℚ ℍ[ℚ, c₁, 0, c₃]) α.re + α.im • δ₂ =
    conjQuat hc₁ hc₃ hb0 ((algebraMap ℚ ℍ[ℚ, c₁, 0, c₃]) α.re + α.im • δ₁)
  rw [hδ₂, map_add, map_smul, AlgEquiv.commutes]

end QuadField

/-! ## Section 5: Complex conjugation on `K = ℚ(√D)`, `𝓞 K`, ideals, and `Cl(K)` -/

section IdealConjugation

/-- Complex conjugation on `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
def conjK (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' a b := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; ring
  commutes' r := by ext <;> simp

lemma conjK_omegaD (D : ℤ) :
    conjK D (omegaD D) = (D : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
  ext <;> simp [conjK, omegaD]; ring

lemma conjK_invol (D : ℤ) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    conjK D (conjK D α) = α := by
  ext <;> simp [conjK]

lemma absNorm_span_singleton_eq_norm_K {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))] (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (Ideal.absNorm (Ideal.span {α}) : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
  have h1 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : QuadraticAlgebra ℚ (D : ℚ) 0) :=
    Algebra.coe_norm_int α
  have h2 := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have h3 := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have hnorm_eq : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 -
      (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
    rw [h1, h2, h3]; ring
  have hnonneg : (0 : ℚ) ≤ α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    have hDq : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.im]
  have hznonneg : 0 ≤ Algebra.norm ℤ α := by
    exact_mod_cast (by rw [hnorm_eq]; exact hnonneg : (0 : ℚ) ≤ (Algebra.norm ℤ α : ℚ))
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natAbs_of_nonneg hznonneg, hnorm_eq]

noncomputable def conjOK {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] :
    𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) where
  toFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval; rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) := RingHom.ext fun n ↦ by simp
    rw [← h1, ← hc]
    exact (Polynomial.hom_eval₂ p (algebraMap ℤ _) (conjK D).toRingHom α.1).symm⟩
  invFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval; rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) := RingHom.ext fun n ↦ by simp
    rw [← h1, ← hc]
    exact (Polynomial.hom_eval₂ p (algebraMap ℤ _) (conjK D).toRingHom α.1).symm⟩
  left_inv α := Subtype.ext (conjK_invol D α.1)
  right_inv α := Subtype.ext (conjK_invol D α.1)
  map_mul' α β := Subtype.ext (map_mul (conjK D) α.1 β.1)
  map_add' α β := Subtype.ext (map_add (conjK D) α.1 β.1)

lemma conjOK_invol {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : conjOK (conjOK α) = α :=
  conjOK.left_inv α

noncomputable def conjIdeal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  𝔞.map (conjOK (D := D)).toRingHom

lemma mem_conjIdeal_iff {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    α ∈ conjIdeal 𝔞 ↔ conjOK α ∈ 𝔞 := by
  change α ∈ 𝔞.map (conjOK (D := D)).toRingHom ↔ conjOK α ∈ 𝔞
  have hsurj : Function.Surjective (conjOK (D := D)).toRingHom := conjOK.surjective
  constructor
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h
    rcases h with ⟨β, hβ, rfl⟩
    change conjOK (conjOK β) ∈ 𝔞
    rwa [conjOK_invol]
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj]
    exact ⟨conjOK α, h, conjOK_invol α⟩

lemma conjIdeal_mul {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    conjIdeal (𝔞 * 𝔟) = conjIdeal 𝔞 * conjIdeal 𝔟 :=
  Ideal.map_mul _ 𝔞 𝔟

lemma conjIdeal_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (m : ℤ) :
    conjIdeal (Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  rw [conjIdeal, Ideal.map_span, Set.image_singleton, map_intCast]

lemma conjIdeal_ne_bot {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥) :
    conjIdeal 𝔞 ≠ ⊥ := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
  have : conjOK x ∈ (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
    rw [← h0, mem_conjIdeal_iff, conjOK_invol]; exact hx
  rw [Ideal.mem_bot] at this
  exact hx0 (by rw [← conjOK_invol x, this, map_zero])

lemma absNorm_conjIdeal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    Ideal.absNorm (conjIdeal 𝔞) = Ideal.absNorm 𝔞 := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  have h1 : Submodule.cardQuot (conjIdeal 𝔞) =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ conjIdeal 𝔞) := rfl
  have h2 : Submodule.cardQuot 𝔞 =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ 𝔞) := rfl
  rw [h1, h2]
  exact Nat.card_congr (Ideal.quotientEquiv 𝔞 (conjIdeal 𝔞) conjOK rfl).symm.toEquiv

lemma mul_conjIdeal_isPrincipal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) := by
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n → Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) by
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 h𝔞 hn
    by_cases htop : 𝔞 = ⊤
    · subst htop
      have hconj_top : conjIdeal (⊤ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [mem_conjIdeal_iff]; exact Submodule.mem_top
      rw [hconj_top, Ideal.mul_top]
      exact ⟨1, by simp [Ideal.submodule_span_eq]⟩
    · obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      have h𝔭_princ : Submodule.IsPrincipal (𝔭 * conjIdeal 𝔭) := by
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          have : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨k, rfl⟩ := hpm
                rw [Nat.cast_mul] at hmem
                rcases h𝔭_prime.mem_or_mem hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k hk_lt hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp₀_mem)
          have hdvd_norm : Ideal.absNorm 𝔭 ∣
              Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
            Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          have hnorm_p₀ :
              Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p₀ ^ 2 := by
            have hq_norm :
                (Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
                  (p₀ : ℚ) ^ 2 := by
              rw [absNorm_span_singleton_eq_norm_K hD_neg]
              change (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
                (D : ℚ) * (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (p₀ : ℚ) ^ 2
              rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
            exact_mod_cast hq_norm
          rw [hnorm_p₀] at hdvd_norm
          have hq_eq : q = p₀ :=
            (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp
              (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hdvd_norm))
          simpa [hq_eq] using hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        have hnorm_q :
            Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          have hq_norm :
              (Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
                (q : ℚ) ^ 2 := by
            rw [absNorm_span_singleton_eq_norm_K hD_neg]
            change (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
              (D : ℚ) * (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (q : ℚ) ^ 2
            rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; push_cast; ring
          exact_mod_cast hq_norm
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          rw [← hq_eq, conjIdeal_span_int, Ideal.span_singleton_mul_span_singleton]
          exact ⟨((q : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
        · have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦ by
            rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          have hconj_eq : conjIdeal 𝔭 = 𝔮 := by
            have hconj_prime : (conjIdeal 𝔭).IsPrime := by
              rw [Ideal.isPrime_iff]
              refine ⟨fun htop' ↦ h𝔭_ne_top (by
                rw [eq_top_iff]; intro x _
                have := htop' ▸ (Submodule.mem_top : conjOK x ∈ ⊤)
                rwa [mem_conjIdeal_iff, conjOK_invol] at this), fun {x y} hxy ↦ ?_⟩
              rw [mem_conjIdeal_iff, map_mul] at hxy
              rcases h𝔭_prime.mem_or_mem hxy with hx | hy
              · left; rwa [mem_conjIdeal_iff]
              · right; rwa [mem_conjIdeal_iff]
            have hle_conj : 𝔭 * 𝔮 ≤ conjIdeal 𝔭 := by
              rw [← hq_eq, ← conjIdeal_span_int q, hq_eq, conjIdeal_mul]
              exact Ideal.mul_le_left
            have h𝔮_max : 𝔮.IsMaximal := by
              have hmul_n : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
                rw [← map_mul, ← hq_eq, hnorm_q]
              have hq_norm_eq : Ideal.absNorm 𝔮 = q := by
                have hgt1_q : 1 < Ideal.absNorm 𝔮 := by
                  have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
                  have hne1 : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
                  omega
                rcases (Nat.dvd_prime_pow hq_prime).mp
                    ⟨Ideal.absNorm 𝔭, by rw [mul_comm, hmul_n]⟩ with ⟨e, he, heq⟩
                rw [heq] at hmul_n hgt1_q ⊢
                have he1 : e = 1 := by
                  by_contra hne
                  interval_cases e
                  · simp at hgt1_q
                  · exact hne rfl
                  · rw [pow_two] at hmul_n
                    have : Ideal.absNorm 𝔭 = 1 := by nlinarith [hq_prime.pos]
                    omega
                simp [he1]
              obtain ⟨𝔪, h𝔪_max, h𝔮_le⟩ := Ideal.exists_le_maximal 𝔮 h𝔮_top
              have hdvd : Ideal.absNorm 𝔪 ∣ Ideal.absNorm 𝔮 :=
                Ideal.absNorm_dvd_absNorm_of_le h𝔮_le
              rw [hq_norm_eq] at hdvd
              rcases hq_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
              · exact absurd (Ideal.absNorm_eq_one_iff.mp h1) h𝔪_max.ne_top
              · have h𝔪_eq : 𝔮 = 𝔪 := by
                  obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr h𝔮_le
                  have hnorm_c : Ideal.absNorm 𝔠 = 1 := by
                    have : Ideal.absNorm 𝔮 = Ideal.absNorm 𝔪 * Ideal.absNorm 𝔠 := by
                      rw [h𝔠, map_mul]
                    rw [hq_norm_eq, heq] at this
                    exact mul_left_cancel₀ hq_prime.ne_zero (by linarith)
                  rw [h𝔠, Ideal.absNorm_eq_one_iff.mp hnorm_c, Ideal.mul_top]
                rwa [h𝔪_eq]
            rcases hconj_prime.mul_le.mp hle_conj with hle_p | hle_q
            · have hpeq : 𝔭 = conjIdeal 𝔭 := h𝔭_max.eq_of_le hconj_prime.ne_top hle_p
              by_cases hpq : 𝔭 = 𝔮
              · rw [← hpeq, hpq]
              · exfalso
                have hnot_le : ¬ (𝔭 ≤ 𝔮) := fun hle ↦ hpq (h𝔭_max.eq_of_le h𝔮_max.ne_top hle)
                obtain ⟨α, hα_p, hα_nq⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
                have hconj_α : conjOK α ∈ 𝔭 := by
                  rw [hpeq, mem_conjIdeal_iff, conjOK_invol]; exact hα_p
                have hnorm_int : ∃ k : ℤ,
                    α * conjOK α = ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
                  refine ⟨Algebra.norm ℤ α, Subtype.ext ?_⟩
                  have h1 : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
                    have ha := Algebra.coe_norm_int α
                    have hb := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0)
                      (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    have hc := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 -
                      (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
                    rw [ha, hb, hc]; ring
                  change α.1 * conjK D α.1 =
                    ((Algebra.norm ℤ α : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)
                  ext
                  · simp [conjK, QuadraticAlgebra.re_intCast, h1]; ring
                  · simp [conjK, QuadraticAlgebra.im_intCast]; ring
                obtain ⟨k, hk⟩ := hnorm_int
                have hk_mem : ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                  rw [← hk]; exact Ideal.mul_mem_right (conjOK α) 𝔭 hα_p
                have hq_dvd_k : (q : ℤ) ∣ k := by
                  by_contra hndvd
                  have hcop : IsCoprime (q : ℤ) k :=
                    (Int.prime_iff_natAbs_prime.mpr
                      (by simpa using hq_prime)).coprime_iff_not_dvd.mpr hndvd
                  obtain ⟨a, b, hab⟩ := hcop
                  have h1_mem : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                    have hcast : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
                        ((a : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _) + ((b : ℤ) : 𝓞 _) * ((k : ℤ) : 𝓞 _) := by
                      exact_mod_cast hab.symm
                    rw [hcast]
                    exact Ideal.add_mem 𝔭 (Ideal.mul_mem_left 𝔭 _ hq_mem)
                      (Ideal.mul_mem_left 𝔭 _ hk_mem)
                  exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_mem isUnit_one)
                obtain ⟨t, ht⟩ := hq_dvd_k
                have hprod_q : α * conjOK α ∈ 𝔮 := by
                  have hmem_span :
                      α * conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                    rw [hk, ht, Int.cast_mul, Ideal.mem_span_singleton]
                    exact ⟨((t : ℤ) : 𝓞 _), rfl⟩
                  rw [hq_eq] at hmem_span
                  exact Ideal.mul_le_right hmem_span
                have hconj_q : conjOK α ∈ 𝔮 :=
                  (h𝔮_max.isPrime.mem_or_mem hprod_q).resolve_left hα_nq
                have hcop_pq : IsCoprime 𝔭 𝔮 := by
                  rw [Ideal.isCoprime_iff_sup_eq]
                  by_contra hne
                  have heq : 𝔭 = 𝔭 ⊔ 𝔮 := h𝔭_max.eq_of_le hne le_sup_left
                  have hqp : 𝔮 ≤ 𝔭 := heq ▸ le_sup_right
                  exact hpq (h𝔮_max.eq_of_le h𝔭_max.ne_top hqp).symm
                have hinf_eq :
                    𝔭 ⊓ 𝔮 = Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [hq_eq]; exact (Ideal.mul_eq_inf_of_isCoprime hcop_pq).symm
                have hconj_span :
                    conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← hinf_eq]; exact ⟨hconj_α, hconj_q⟩
                have hα_span :
                    α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← conjIdeal_span_int q, mem_conjIdeal_iff]; exact hconj_span
                rw [hq_eq] at hα_span
                exact hα_nq (Ideal.mul_le_right hα_span)
            · exact (h𝔮_max.eq_of_le hconj_prime.ne_top hle_q).symm
          rw [hconj_eq, ← hq_eq]
          exact ⟨((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
      have h𝔟_lt : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]
        have hpos_b : 0 < Ideal.absNorm 𝔟 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact lt_mul_of_one_lt_left hpos_b (by omega)
      obtain ⟨γ₁, hγ₁⟩ := h𝔭_princ
      obtain ⟨γ₂, hγ₂⟩ := ih (Ideal.absNorm 𝔟) h𝔟_lt 𝔟 h𝔟_ne rfl
      refine ⟨γ₁ * γ₂, ?_⟩
      rw [h𝔞_eq, conjIdeal_mul, show (𝔭 * 𝔟) * (conjIdeal 𝔭 * conjIdeal 𝔟) =
        (𝔭 * conjIdeal 𝔭) * (𝔟 * conjIdeal 𝔟) by ring]
      simp only [Ideal.submodule_span_eq] at hγ₁ hγ₂ ⊢
      rw [hγ₁, hγ₂, Ideal.span_singleton_mul_span_singleton]

lemma classGroup_mk0_conjIdeal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    ClassGroup.mk0 ⟨conjIdeal 𝔞.1,
      mem_nonZeroDivisors_iff_ne_zero.mpr (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2))⟩ =
      (ClassGroup.mk0 𝔞)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact mul_conjIdeal_isPrincipal hD_neg 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2)

lemma sum_idealClassCount_eq_rK {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {m : ℕ} (_hm : 0 < m) :
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount A m : ℂ) =
      RankinSelbergOne.rK hD_fund m := by
  have h1 := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
    (S := ∅) (Finset.empty_subset _) (n := m)
  have hchi_empty : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (GrossGenus.genusCharClassGroup hD_neg hD_fund (S := ∅) (Finset.empty_subset _) A : ℂ) = 1 := by
    intro A
    rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund (Finset.empty_subset _)]
    simp
  simp_rw [hchi_empty, one_mul] at h1
  rw [h1]
  have hprod : ∏ P ∈ (∅ : Finset ℤ), P = 1 := rfl
  have hsdiff : GrossGenus.primeDiscrsOf hD_fund \ ∅ = GrossGenus.primeDiscrsOf hD_fund :=
    Finset.sdiff_empty
  have hD2 : ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q = D := by
    rw [hsdiff]; exact GrossGenus.primeDiscrsOf_prod hD_fund
  rw [← GrossGenus.rGenus_one_left hD_fund m]
  have : NeZero (∏ P ∈ (∅ : Finset ℤ), P).natAbs := ⟨by decide⟩
  have : NeZero (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q).natAbs := by
    rw [hD2]; infer_instance
  have hcongr : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
      (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂),
      E₁ = 1 → E₂ = D →
      GrossGenus.rGenus E₁ E₂ h₁ h₂ m =
        GrossGenus.rGenus 1 D Int.isFundamentalDiscr_one hD_fund m := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hcongr _ _ _ _ hprod hD2

end IdealConjugation

end TauTrack.GrossZagier.QuadFieldConj
