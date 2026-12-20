module

public import TauTrack.Corners.Embeddings.EichlerTransitivity
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import all Mathlib.Algebra.Group.Even
import all Mathlib.Algebra.QuadraticAlgebra.Defs
import all Mathlib.Basic.Logic.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Field
import all TauTrack.Corners.Embeddings.Saturation
import all TauTrack.MassFormula.ClassList
import Aesop.Search.Queue
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Square
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.FieldTheory.RealClosure.Complexification
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.End.Centralizer
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Topology.Algebra.Algebra.Subalgebra

/-!
# Eichler's optimal-embedding theorem

Let `C : MassFormula.ClassList p c₁ c₃ h` be a class list of `B_{p,∞} = ℍ[ℚ, c₁, 0, c₃]` (`p` an
odd prime), and let `d < 0` be a negative discriminant (`d % 4 = 0 ∨ d % 4 = 1`).

Combining:
- the free `Pic(O_d)` action and Atkin–Lehner involution (`PicAction`),
- existence (`EichlerTransitivity.nonempty_embClass`) and transitivity up to Atkin–Lehner
  (`EichlerTransitivity.exists_picAct_eq_or_alAct`),
- split and `p² ∣ d` vanishing (`RamifiedPrime.isEmpty_optEmb_of_*`),

this module establishes the exact orbit count at the ramified prime `p`:
- **Inert (`jacobiSym d p = -1`)**: `alAct` maps outside every `Pic(O_d)`-orbit
  (`alAct_ne_picAct_of_inert`), giving a bijection `Fin 2 × Pic(O_d) ≃ EmbClass C hd` and
  `#EmbClass = 2 · #Pic(O_d)`.
- **Ramified (`p ‖ d`, i.e., `jacobiSym d p = 0` and `¬ p² ∣ d`)**: the ramified prime ideal
  `𝔭 = (p, ω_d)` satisfies `𝔭² = (p)` and sends each embedding to its Atkin–Lehner image
  (`exists_picAct_eq_alAct_of_ramified`), giving a bijection `Pic(O_d) ≃ EmbClass C hd` and
  `#EmbClass = #Pic(O_d)`.

The resulting headline theorems are **Eichler's optimal-embedding theorem** `(E1)` and `(E2)`
for EVERY negative discriminant `d < 0` with `¬ p² ∣ d` (both in `jacobiSym d p` and
`TauCeti.kroneckerSym d p` forms), together with the vanishing theorems when `p² ∣ d` or
`jacobiSym d p = 1`.

Classical (recalled): M. Eichler (1955); M.-F. Vignéras, LNM 800 (1980), ch. III §5;
J. Voight, *Quaternion Algebras*, GTM 288 (2021), ch. 30. No novelty is claimed.
-/

@[expose] public section

open Quaternion
open scoped nonZeroDivisors

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier TauTrack.GrossZagier.QuadFieldConj
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula
open TauTrack.MassFormula.Residue (IntOrder nrdZ trdZ)
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

variable {c₁ c₃ : ℚ}
variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-! ## Helper: relative index of `p • C.I i` in `C.I i` -/

private theorem relIndex_rmul_p (i : Fin h) :
    (rmul (C.I i) (p : ℚ)).relIndex (C.I i) = p ^ 4 := by
  have hp_ne : ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hp_ne_zero C] at this
  have hrm := C.relIndex_rmul i hp_ne (by
    intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (C.integral i hy) p)
  have hmul := AddSubgroup.relIndex_mul_relIndex (rmul (C.I i) (p : ℚ)) (C.I i)
    (C.O 0).toAddSubgroup (by
      intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
      rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hy p) (C.integral i)
  rw [relIndex_I_O0 C i] at hmul
  rw [← hmul, show qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (p : ℚ) ^ 2 by simp [qnrd]] at hrm
  have hq : ((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℚ) * (C.nI i : ℚ) ^ 2 =
      ((p : ℚ) ^ 4) * (C.nI i : ℚ) ^ 2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, hrm]; push_cast; ring
  have hq' : ((rmul (C.I i) (p : ℚ)).relIndex (C.I i) : ℚ) = (p : ℚ) ^ 4 :=
    mul_right_cancel₀ (pow_ne_zero 2 (C.nI_ne i)) hq
  exact_mod_cast hq'

/-! ## Inert case: `alAct` never lies in the same `Pic(O_d)`-orbit -/

section InertTwoOrbits

variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)

/-- If `d` is inert at `p` (`jacobiSym d p = -1`), then for every `a ∈ O_d` with `φ(a) ∈ ramIdeal C i`,
`p` divides `a` in `O_d` (so `φ(a) ∈ p • C.O i`). -/
private lemma mem_rmul_p_of_mem_ramIdeal_inert (hd_neg : d < 0)
    (hjac : jacobiSym d p = -1) (i : Fin h) (φ : OptEmb (C.O i) d hd)
    {a : QuadraticAlgebra ℚ (d : ℚ) 0} (ha : a ∈ toSubalgebra d hd)
    (hram : φ.1 a ∈ ramIdeal C i) :
    φ.1 a ∈ rmul (C.O i).toAddSubgroup (p : ℚ) := by
  have hO := classList_intOrder C i
  have : Fact p.Prime := ⟨hp_prime C⟩
  have hp_odd : p ≠ 2 := hp_ne_two C
  obtain ⟨m, n, rfl⟩ := (mem_toSubalgebra_iff d hd a).mp ha
  have ha_O : φ.1 (m • 1 + n • generator d) ∈ C.O i := ramIdeal_le C i hram
  have hp_dvd_nrd : (p : ℤ) ∣ nrdZ (⟨φ.1 (m • 1 + n • generator d), ha_O⟩ : C.O i) :=
    (mem_ramIdeal_iff_p_dvd_nrdZ C i ⟨φ.1 (m • 1 + n • generator d), ha_O⟩).mp hram
  -- Compute `4 * nrdZ (φ(m + n ω_d)) = (2 m + n d)² - d n²`
  have hgen_tr_nr := trd_nrd_apply_generator hd_neg φ.1
  have h4nrd : 4 * nrdZ (⟨φ.1 (m • 1 + n • generator d), ha_O⟩ : C.O i) =
      (2 * m + n * d) ^ 2 - d * n ^ 2 := by
    have hq : (4 : ℚ) * ((nrdZ (⟨φ.1 (m • 1 + n • generator d), ha_O⟩ : C.O i) : ℤ) : ℚ) =
        ((2 * m + n * d : ℤ) : ℚ) ^ 2 - (d : ℚ) * (n : ℚ) ^ 2 := by
      rw [hO.nrdZ_cast]
      change (4 : ℚ) * qnrd (φ.1 (m • 1 + n • generator d)) = _
      have hφ_eq : φ.1 (m • 1 + n • generator d) =
          ((m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + (n : ℚ) • φ.1 (generator d) := by
        rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ, ← QuaternionAlgebra.coe_mul_eq_smul, mul_one]
      rw [hφ_eq]
      have hnrd_lin : qnrd (((m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + (n : ℚ) • φ.1 (generator d)) =
          (m : ℚ) ^ 2 + (m : ℚ) * (n : ℚ) * (2 * (φ.1 (generator d)).re) +
            (n : ℚ) ^ 2 * qnrd (φ.1 (generator d)) := by
        simp [qnrd]
        ring
      rw [hnrd_lin, ← nrd_eq_qnrd, hgen_tr_nr.1, hgen_tr_nr.2]
      push_cast; ring
    exact_mod_cast hq
  have hp_dvd_quad : (p : ℤ) ∣ (2 * m + n * d) ^ 2 - d * n ^ 2 :=
    h4nrd ▸ hp_dvd_nrd.mul_left 4
  have hmod : (((2 * m + n * d : ℤ) : ZMod p) ^ 2) = (d : ZMod p) * ((n : ZMod p) ^ 2) := by
    have h0 : (((2 * m + n * d) ^ 2 - d * n ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_quad
    rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow] at h0
    exact sub_eq_zero.mp h0
  -- If `n ≢ 0 (mod p)`, then `d` is a square in `ZMod p`, contradicting `legendreSym p d = -1`!
  have hn_dvd : (p : ℤ) ∣ n := by
    by_contra hndvd
    have hn0 : (n : ZMod p) ≠ 0 := by
      intro h0; exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
    have hd_sq : IsSquare (d : ZMod p) := by
      refine ⟨((2 * m + n * d : ℤ) : ZMod p) * (n : ZMod p)⁻¹, ?_⟩
      have h1 : (((2 * m + n * d : ℤ) : ZMod p) * (n : ZMod p)⁻¹) ^ 2 =
          (((2 * m + n * d : ℤ) : ZMod p) ^ 2) * ((n : ZMod p) ^ 2)⁻¹ := by
        rw [mul_pow, inv_pow]
      rw [← sq, h1, hmod, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn0), mul_one]
    have hleg : legendreSym p d = -1 := by
      rwa [← jacobiSym.legendreSym.to_jacobiSym] at hjac
    have hnsq : ¬ IsSquare (d : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
    exact hnsq hd_sq
  have hm_dvd : (p : ℤ) ∣ m := by
    have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn_dvd
    rw [hn0, zero_pow two_ne_zero, mul_zero] at hmod
    have h2m0 : ((2 * m + n * d : ℤ) : ZMod p) = 0 := sq_eq_zero_iff.mp hmod
    push_cast at h2m0
    rw [hn0, zero_mul, add_zero] at h2m0
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
      have hp_le : p ≤ 2 := by
        have := Int.le_of_dvd (by norm_num) hdvd2
        omega
      have := (hp_prime C).two_le
      omega
    have hm0 : (m : ZMod p) = 0 := (mul_eq_zero.mp h2m0).resolve_left h2_ne
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm0
  obtain ⟨m', rfl⟩ := hm_dvd
  obtain ⟨n', rfl⟩ := hn_dvd
  have hsub : m' • (1 : QuadraticAlgebra ℚ (d : ℚ) 0) + n' • generator d ∈ toSubalgebra d hd :=
    (mem_toSubalgebra_iff d hd _).mpr ⟨m', n', rfl⟩
  refine mem_rmul.mpr ⟨φ.1 (m' • 1 + n' • generator d), (φ.2 _).mpr hsub, ?_⟩
  have hlin : ((p : ℤ) * m') • (1 : QuadraticAlgebra ℚ (d : ℚ) 0) + ((p : ℤ) * n') • generator d =
      (p : ℚ) • (m' • 1 + n' • generator d) := by
    rw [smul_add, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
      Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [hlin, map_smul, QuaternionAlgebra.mul_coe_eq_smul]

/-- **Inert 2-orbit separation**: when `jacobiSym d p = -1`, `alAct` maps every embedding class
outside its `Pic(O_d)`-orbit. -/
theorem alAct_ne_picAct_of_inert (hd_neg : d < 0) [Fact (¬ IsSquare d)]
    (hjac : jacobiSym d p = -1)
    (c : Pic (QuadraticOrder.numberFieldOrder d hd)) (e : EmbClass C hd) :
    picAct C hd hd_neg c e ≠ alAct C hd e := by
  intro heq_act
  obtain ⟨𝔞, rfl⟩ := (QuadraticOrder.numberFieldOrder d hd).mkPic_surjective c
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [picAct_mk, idealAct_mk, alAct_mk] at heq_act
  obtain ⟨j, g, hg, hL_eq⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  rw [idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg hL_eq] at heq_act
  have hj : j = alPerm C i := congrArg Sigma.fst heq_act
  subst hj
  obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp heq_act
  -- `g' := qinv (alElem C i) * (u * g)` commutes with `φ.1(K)`!
  set α := alElem C i
  have hα_qnrd : qnrd α ≠ 0 := qnrd_alElem_ne_zero C i
  have hu_qnrd : qnrd ((u : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    rw [C.nrd_unit (alPerm C i) u]; exact one_ne_zero
  set ug : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃]) * g
  have hug_qnrd : qnrd ug ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hu_qnrd hg
  set g' : ℍ[ℚ, c₁, 0, c₃] := qinv α * ug
  have hg'_qnrd : qnrd g' ≠ 0 := by
    rw [qnrd_mul, qnrd_qinv]; exact mul_ne_zero (inv_ne_zero hα_qnrd) hug_qnrd
  have hcomm : g' * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * g' := by
    have h1 := congrFun (congrArg (fun ψ : OptEmb (C.O (alPerm C i)) d hd ↦ (ψ.1 : _ → _)) hu) ⟨0, 1⟩
    change ((u : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃]) * (g * φ.1 ⟨0, 1⟩ * qinv g) *
        qinv ((u : C.O (alPerm C i)) : ℍ[ℚ, c₁, 0, c₃]) = α * φ.1 ⟨0, 1⟩ * qinv α at h1
    have h2 := congrFun (congrArg DFunLike.coe (conjAlgHom_mul hu_qnrd hg φ.1)) ⟨0, 1⟩
    simp only [conjAlgHom_apply] at h2
    have h3 : ug * φ.1 ⟨0, 1⟩ * qinv ug = α * φ.1 ⟨0, 1⟩ * qinv α := h2.trans h1
    have h4 := congrArg (fun z ↦ qinv α * z * ug) h3
    have hlhs : qinv α * (ug * φ.1 ⟨0, 1⟩ * qinv ug) * ug = g' * φ.1 ⟨0, 1⟩ := by
      calc qinv α * (ug * φ.1 ⟨0, 1⟩ * qinv ug) * ug
          = (qinv α * ug) * φ.1 ⟨0, 1⟩ * (qinv ug * ug) := by simp only [mul_assoc]
        _ = g' * φ.1 ⟨0, 1⟩ := by rw [qinv_mul hug_qnrd, mul_one]
    have hrhs : qinv α * (α * φ.1 ⟨0, 1⟩ * qinv α) * ug = φ.1 ⟨0, 1⟩ * g' := by
      calc qinv α * (α * φ.1 ⟨0, 1⟩ * qinv α) * ug
          = (qinv α * α) * φ.1 ⟨0, 1⟩ * (qinv α * ug) := by simp only [mul_assoc]
        _ = φ.1 ⟨0, 1⟩ * g' := by rw [qinv_mul hα_qnrd, one_mul]
    rw [hlhs, hrhs] at h4
    exact h4
  obtain ⟨x, hx⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hd_neg φ.1 hcomm
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact hg'_qnrd (by rw [← hx]; simp [qnrd])
  -- Scale `𝔞` by `x⁻¹` to get `𝔭` with `embIdealMul C hd i φ.1 𝔭.1 = dualP C i`!
  set O_d := (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
  let xu : (QuadraticAlgebra ℚ (d : ℚ) 0)ˣ := Units.mk0 x hx0
  let 𝔭 : (FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ :=
    𝔞 * (toPrincipalIdeal O_d (QuadraticAlgebra ℚ (d : ℚ) 0) xu)⁻¹
  have h𝔭_eq : embIdealMul C hd i φ.1 𝔭.1 = dualP C i := by
    have hL_dual : embIdealMul C hd i φ.1 𝔞.1 = rmul (dualP C i) (φ.1 x) := by
      rw [hL_eq, ← rmul_unit (C.right_order (alPerm C i)) u, rmul_rmul, dualP_eq_rmul_alElem C i,
        rmul_rmul, hx]
      have hαg' : α * g' = ug := by rw [← mul_assoc, mul_qinv hα_qnrd, one_mul]
      rw [hαg']
    have hinv_span : ((toPrincipalIdeal O_d (QuadraticAlgebra ℚ (d : ℚ) 0) xu)⁻¹).1 =
        FractionalIdeal.spanSingleton (nonZeroDivisors O_d) x⁻¹ := by
      rw [← map_inv, coe_toPrincipalIdeal, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [Units.val_mul, hinv_span, embIdealMul_spanSingleton, hL_dual, rmul_rmul, ← map_mul,
      mul_inv_cancel₀ hx0, map_one, rmul_one]
  -- Every `a ∈ 𝔭.1` has `φ.1 a ∈ ramIdeal C i`, hence `φ.1 a ∈ p • C.O i`!
  have hdual_le_p : dualP C i ≤ rmul (C.I i) (p : ℚ) := by
    rw [← h𝔭_eq]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, a, ha, rfl⟩
    have ha_O : φ.1 a ∈ C.O i := by
      rw [← SetLike.mem_coe, C.right_order i]
      intro y' hy'
      exact dualP_le C i (h𝔭_eq ▸ mul_mem_embIdealMul C hd i φ.1 𝔭.1 hy' ha)
    have ha_Od : a ∈ toSubalgebra d hd := (φ.2 a).mp ha_O
    have ha_ram : φ.1 a ∈ ramIdeal C i := by
      have h1_mem := C.one_mem i
      have hstep : ∀ z ∈ prodLatt (C.s i) (C.I i) (C.I i), z * φ.1 a ∈ ramIdeal C i := by
        intro z hz
        refine AddSubgroup.closure_induction
          (p := fun z _ ↦ z * φ.1 a ∈ ramIdeal C i) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
          rw [smul_mul_assoc, mul_assoc]
          exact star_mul_mem_ramIdeal_of_mem_dualP C i hy₁
            (h𝔭_eq ▸ mul_mem_embIdealMul C hd i φ.1 𝔭.1 hy₂ ha)
        · rw [zero_mul]; exact (ramIdeal C i).zero_mem
        · intro u' v' _ _ hu' hv'; rw [add_mul]; exact (ramIdeal C i).add_mem hu' hv'
        · intro u' _ hu'; rw [neg_mul]; exact (ramIdeal C i).neg_mem hu'
      simpa only [one_mul] using hstep 1 h1_mem
    obtain ⟨o, ho, ho_eq⟩ := mem_rmul.mp (mem_rmul_p_of_mem_ramIdeal_inert C hd hd_neg hjac i φ ha_Od ha_ram)
    refine mem_rmul.mpr ⟨y * o, C.right_mul i y hy o ho, ?_⟩
    rw [← ho_eq, mul_assoc]
  -- Contradict `(dualP C i).relIndex (C.I i) = p^2` vs `(rmul (C.I i) p).relIndex (C.I i) = p^4`!
  have hmul := AddSubgroup.relIndex_mul_relIndex (dualP C i) (rmul (C.I i) (p : ℚ)) (C.I i)
    hdual_le_p (by
      intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
      rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hy p)
  rw [relIndex_dualP C i, relIndex_rmul_p C i] at hmul
  have hp2_pos : 0 < p ^ 2 := pow_pos (hp_prime C).pos 2
  have hle : p ^ 4 ≤ p ^ 2 := by
    have hpos : 0 < (dualP C i).relIndex (rmul (C.I i) (p : ℚ)) := by
      by_contra h0; have hz : (dualP C i).relIndex (rmul (C.I i) (p : ℚ)) = 0 := by omega
      rw [hz, zero_mul] at hmul; omega
    nlinarith
  have hp1 : 1 < p := (hp_prime C).one_lt
  have hlt : p ^ 2 < p ^ 4 := by nlinarith
  omega

/-- **Inert cardinality**: when `jacobiSym d p = -1`,
`Nat.card (EmbClass C hd) = 2 * Nat.card (Pic (numberFieldOrder d hd))`. -/
theorem natCard_embClass_of_inert (hd_neg : d < 0) [Fact (¬ IsSquare d)]
    (hjac : jacobiSym d p = -1) :
    Nat.card (EmbClass C hd) = 2 * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) := by
  have hnsq : ¬ (p : ℤ) ^ 2 ∣ d := by
    intro hdvd
    have hp_dvd : (p : ℤ) ∣ d := (dvd_pow_self (p : ℤ) two_ne_zero).trans hdvd
    have : Fact p.Prime := ⟨hp_prime C⟩
    have h0 : jacobiSym d p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hp_dvd
    omega
  obtain ⟨e₀⟩ := nonempty_embClass C hd_neg hd hnsq (by omega)
  have hmul_act : ∀ a b e, picAct C hd hd_neg (a * b) e = picAct C hd hd_neg a (picAct C hd hd_neg b e) :=
    (picMulAction C hd hd_neg).mul_smul
  have hone_act : ∀ e, picAct C hd hd_neg 1 e = e :=
    (picMulAction C hd hd_neg).one_smul
  let f : Fin 2 × Pic (QuadraticOrder.numberFieldOrder d hd) → EmbClass C hd :=
    fun ⟨k, c⟩ ↦ if k = 0 then picAct C hd hd_neg c e₀ else alAct C hd (picAct C hd hd_neg c e₀)
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hfeq
      fin_cases k₁ <;> fin_cases k₂
      · change picAct C hd hd_neg c₁ e₀ = picAct C hd hd_neg c₂ e₀ at hfeq
        have hfix : picAct C hd hd_neg (c₂⁻¹ * c₁) e₀ = e₀ := by
          rw [hmul_act, hfeq, ← hmul_act, inv_mul_cancel, hone_act]
        have hc := picAct_free C hd hd_neg (c₂⁻¹ * c₁) e₀ hfix
        exact Prod.ext rfl (inv_mul_eq_one.mp hc).symm
      · exfalso
        change picAct C hd hd_neg c₁ e₀ = alAct C hd (picAct C hd hd_neg c₂ e₀) at hfeq
        have hbad : picAct C hd hd_neg (c₂⁻¹ * c₁) e₀ = alAct C hd e₀ := by
          rw [hmul_act, hfeq, ← alAct_picAct C hd hd_neg c₂⁻¹ (picAct C hd hd_neg c₂ e₀),
            ← hmul_act, inv_mul_cancel, hone_act]
        exact alAct_ne_picAct_of_inert C hd hd_neg hjac (c₂⁻¹ * c₁) e₀ hbad
      · exfalso
        change alAct C hd (picAct C hd hd_neg c₁ e₀) = picAct C hd hd_neg c₂ e₀ at hfeq
        have hbad : picAct C hd hd_neg (c₁⁻¹ * c₂) e₀ = alAct C hd e₀ := by
          rw [hmul_act, ← hfeq, ← alAct_picAct C hd hd_neg c₁⁻¹ (picAct C hd hd_neg c₁ e₀),
            ← hmul_act, inv_mul_cancel, hone_act]
        exact alAct_ne_picAct_of_inert C hd hd_neg hjac (c₁⁻¹ * c₂) e₀ hbad
      · change alAct C hd (picAct C hd hd_neg c₁ e₀) = alAct C hd (picAct C hd hd_neg c₂ e₀) at hfeq
        have hfeq' : picAct C hd hd_neg c₁ e₀ = picAct C hd hd_neg c₂ e₀ :=
          alAct_involutive C hd |>.injective hfeq
        have hfix : picAct C hd hd_neg (c₂⁻¹ * c₁) e₀ = e₀ := by
          rw [hmul_act, hfeq', ← hmul_act, inv_mul_cancel, hone_act]
        have hc := picAct_free C hd hd_neg (c₂⁻¹ * c₁) e₀ hfix
        exact Prod.ext rfl (inv_mul_eq_one.mp hc).symm
    · intro e
      rcases exists_picAct_eq_or_alAct C hd hd_neg e₀ e with ⟨c, hc | hc⟩
      · exact ⟨(0, c), by simpa [f] using hc⟩
      · exact ⟨(1, c), by simpa [f, show (1 : Fin 2) ≠ 0 by decide] using hc⟩
  have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at heq
  exact heq.symm

end InertTwoOrbits

/-! ## Ramified case (`p ‖ d`): single `Pic(O_d)`-orbit -/

section RamifiedOneOrbit

variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)

/-- **Ramified 1-orbit theorem**: when `p ‖ d` (`p ∣ d` and `¬ p² ∣ d`), the ramified ideal
`𝔭 = (p, ω_d)` in `O_d` is invertible (`𝔭² = (p)`) and maps every embedding class `e` to
`alAct e`. -/
theorem exists_picAct_eq_alAct_of_ramified (hd_neg : d < 0) [Fact (¬ IsSquare d)]
    (hp_dvd : (p : ℤ) ∣ d) (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) (e : EmbClass C hd) :
    ∃ c : Pic (QuadraticOrder.numberFieldOrder d hd),
      picAct C hd hd_neg c e = alAct C hd e := by
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  set O_d := (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
  have hgen_Od : generator d ∈ O_d := (mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩
  set ω : O_d := ⟨generator d, hgen_Od⟩
  -- Write `d = p * d₁` with `¬ p ∣ d₁`, and `(d^2 - d)/4 = p * k` with `¬ p ∣ k`
  obtain ⟨d₁, hd₁⟩ := hp_dvd
  have hd₁_ndvd : ¬ (p : ℤ) ∣ d₁ := by
    intro h; obtain ⟨q, rfl⟩ := h; exact hnsq ⟨q, by rw [hd₁]; ring⟩
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hp_dvd_Nω : (p : ℤ) ∣ (d ^ 2 - d) / 4 := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hp_prime C)
    have h4mul : 4 * ((d ^ 2 - d) / 4) = d ^ 2 - d := Int.mul_ediv_cancel' hd4
    have hp_dvd4 : (p : ℤ) ∣ 4 * ((d ^ 2 - d) / 4) := by
      rw [h4mul, hd₁]; exact ⟨p * d₁ ^ 2 - d₁, by ring⟩
    refine (hp_int.dvd_or_dvd hp_dvd4).resolve_left ?_
    intro hp4
    have hp4_nat : p ∣ 4 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp4)
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by norm_num) hp4_nat
    have := (hp_prime C).two_le
    have := hp_ne_two C
    have hp_or : p = 3 ∨ p = 4 := by omega
    rcases hp_or with h3 | h4
    · rw [h3] at hp4_nat; omega
    · exact (hp_prime C).not_dvd_one (by
        have := (hp_prime C).eq_one_or_self_of_dvd 2 (by rw [h4]; decide)
        omega)
  obtain ⟨k, hk⟩ := hp_dvd_Nω
  have hk_ndvd : ¬ (p : ℤ) ∣ k := by
    intro hpk
    have h4k : 4 * k = d * d₁ - d₁ := by
      have h4mul : 4 * ((d ^ 2 - d) / 4) = d ^ 2 - d := Int.mul_ediv_cancel' hd4
      rw [hk, hd₁] at h4mul
      have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hp_ne_zero C)
      exact mul_left_cancel₀ hp0 (by rw [hd₁]; linarith)
    have hp_dvd_d1 : (p : ℤ) ∣ d₁ := by
      obtain ⟨k', rfl⟩ := hpk
      exact ⟨d₁ ^ 2 - 4 * k', by rw [hd₁] at h4k; linarith⟩
    exact hd₁_ndvd hp_dvd_d1
  -- Quadratic equation in `O_d`: `ω^2 = (p : O_d) * (d₁ • ω - k)`
  have hω_sq : ω * ω = (p : O_d) * ((d₁ : O_d) * ω - (k : O_d)) := by
    have hd4q : (4 : ℚ) * (((d ^ 2 - d) / 4 : ℤ) : ℚ) = (d : ℚ) ^ 2 - (d : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' hd4
    apply Subtype.ext
    have hcoe_nat : ((p : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) = (p : QuadraticAlgebra ℚ (d : ℚ) 0) :=
      map_natCast O_d.val p
    have hcoe_int : ∀ z : ℤ, ((z : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
        (z : QuadraticAlgebra ℚ (d : ℚ) 0) := fun z ↦ map_intCast O_d.val z
    change generator d * generator d =
      ((p : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) *
        (((d₁ : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) * generator d -
          ((k : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0))
    rw [hcoe_nat, hcoe_int, hcoe_int]
    have hre_nat : ((p : QuadraticAlgebra ℚ (d : ℚ) 0)).re = (p : ℚ) := by simp
    have him_nat : ((p : QuadraticAlgebra ℚ (d : ℚ) 0)).im = 0 := by simp
    have hre_int : ∀ z : ℤ, ((z : QuadraticAlgebra ℚ (d : ℚ) 0)).re = (z : ℚ) := fun z ↦ by simp
    have him_int : ∀ z : ℤ, ((z : QuadraticAlgebra ℚ (d : ℚ) 0)).im = 0 := fun z ↦ by simp
    have hkd : (p : ℚ) * (k : ℚ) = (((d ^ 2 - d) / 4 : ℤ) : ℚ) := by exact_mod_cast hk.symm
    have hpd1 : (p : ℚ) * (d₁ : ℚ) = (d : ℚ) := by exact_mod_cast hd₁.symm
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_mul, hre_nat, him_nat, hre_int, him_int, generator_re, generator_im]
      linear_combination hd4q / 4 + hkd - hpd1 * (d : ℚ) / 2
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_mul, hre_nat, him_nat, hre_int, him_int, generator_re, generator_im]
      linear_combination -hpd1 / 2
  -- Build `𝔭_I = Ideal.span {p, ω}` and prove `𝔭_I * 𝔭_I = Ideal.span {p}`!
  let 𝔭_I : Ideal O_d := Ideal.span {(p : O_d), ω}
  have hp_in_𝔭 : (p : O_d) ∈ 𝔭_I := Ideal.subset_span (Set.mem_insert _ _)
  have hω_in_𝔭 : ω ∈ 𝔭_I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h𝔭_sq : 𝔭_I * 𝔭_I = Ideal.span {(p : O_d)} := by
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨(p : O_d), rfl⟩
      · exact ⟨ω, rfl⟩
      · exact ⟨ω, mul_comm ω (p : O_d)⟩
      · exact ⟨(d₁ : O_d) * ω - (k : O_d), hω_sq⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hcop : IsCoprime (p : ℤ) k :=
        (Nat.prime_iff_prime_int.mp (hp_prime C)).coprime_iff_not_dvd.mpr hk_ndvd
      obtain ⟨u, v, huv⟩ := hcop
      have hp_eq : (p : O_d) = (u : O_d) * ((p : O_d) * (p : O_d)) +
          (v : O_d) * ((d₁ : O_d) * ((p : O_d) * ω) - ω * ω) := by
        rw [hω_sq]
        have huv_O : (u : O_d) * (p : O_d) + (v : O_d) * (k : O_d) = 1 := by
          have := congrArg (Int.cast : ℤ → O_d) huv
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
        calc (p : O_d) = ((u : O_d) * (p : O_d) + (v : O_d) * (k : O_d)) * (p : O_d) := by
              rw [huv_O, one_mul]
          _ = _ := by ring
      rw [hp_eq]
      exact (𝔭_I * 𝔭_I).add_mem
        ((𝔭_I * 𝔭_I).mul_mem_left _ (Ideal.mul_mem_mul hp_in_𝔭 hp_in_𝔭))
        ((𝔭_I * 𝔭_I).mul_mem_left _
          ((𝔭_I * 𝔭_I).sub_mem
            ((𝔭_I * 𝔭_I).mul_mem_left _ (Ideal.mul_mem_mul hp_in_𝔭 hω_in_𝔭))
            (Ideal.mul_mem_mul hω_in_𝔭 hω_in_𝔭)))
  -- Lift `𝔭_I` to an invertible fractional ideal `𝔭_u` with `𝔭_u² = (p)`
  let 𝔭_f : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    (𝔭_I : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))
  let 𝔭_inv : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    FractionalIdeal.spanSingleton (nonZeroDivisors O_d) (((p : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * 𝔭_f
  have h𝔭_sq_f : 𝔭_f * 𝔭_f =
      FractionalIdeal.spanSingleton (nonZeroDivisors O_d) ((p : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
    rw [← FractionalIdeal.coeIdeal_mul, h𝔭_sq, FractionalIdeal.coeIdeal_span_singleton,
      map_natCast, Rat.cast_natCast]
  have h𝔭_mul_inv : 𝔭_f * 𝔭_inv = 1 := by
    have h1 : 𝔭_f * 𝔭_inv =
        FractionalIdeal.spanSingleton (nonZeroDivisors O_d) (((p : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
          (𝔭_f * 𝔭_f) := by simp only [𝔭_inv]; ring
    rw [h1, h𝔭_sq_f, ← map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors O_d))]
    have hinv : (((p : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
        ((p : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = 1 := by
      rw [← Rat.cast_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hp_ne_zero C)), Rat.cast_one]
    rw [hinv, map_one]
  let 𝔭_u : (FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ :=
    ⟨𝔭_f, 𝔭_inv, h𝔭_mul_inv, mul_comm 𝔭_inv 𝔭_f ▸ h𝔭_mul_inv⟩
  -- Helper: for ANY `(r, ψ)`, `embIdealMul C hd r ψ.1 𝔭_u.1 ≤ dualP C r`!
  have hle_dual : ∀ (r : Fin h) (ψ : OptEmb (C.O r) d hd),
      embIdealMul C hd r ψ.1 𝔭_u.1 ≤ dualP C r := by
    intro r ψ
    have hOr := classList_intOrder C r
    have hω_ram : ψ.1 (generator d) ∈ ramIdeal C r := by
      have hgen_r : ψ.1 (generator d) ∈ C.O r := (ψ.2 _).mpr hgen_Od
      rw [show ψ.1 (generator d) = ((⟨ψ.1 (generator d), hgen_r⟩ : C.O r) : ℍ[ℚ, c₁, 0, c₃]) from rfl,
        mem_ramIdeal_iff_p_dvd_nrdZ C r]
      have htr_nr := trd_nrd_apply_generator hd_neg ψ.1
      have hnr : ((nrdZ (⟨ψ.1 (generator d), hgen_r⟩ : C.O r) : ℤ) : ℚ) =
          ((d : ℚ) ^ 2 - (d : ℚ)) / 4 := by rw [hOr.nrdZ_cast]; exact htr_nr.2
      have h4z : 4 * nrdZ (⟨ψ.1 (generator d), hgen_r⟩ : C.O r) = d ^ 2 - d := by
        have h4q : (4 : ℚ) * ((nrdZ (⟨ψ.1 (generator d), hgen_r⟩ : C.O r) : ℤ) : ℚ) =
            (d : ℚ) ^ 2 - (d : ℚ) := by linarith
        exact_mod_cast h4q
      have h4mul : 4 * ((d ^ 2 - d) / 4) = d ^ 2 - d := Int.mul_ediv_cancel' hd4
      have hnr_eq : nrdZ (⟨ψ.1 (generator d), hgen_r⟩ : C.O r) = (d ^ 2 - d) / 4 := by omega
      rw [hnr_eq, hk]
      exact dvd_mul_right (p : ℤ) k
    have h𝔭_ram : ∀ a ∈ 𝔭_I, ψ.1 (a : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ ramIdeal C r := by
      intro a ha
      refine Submodule.span_induction (M := O_d)
        (p := fun (a : O_d) _ ↦ ψ.1 (a : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ ramIdeal C r)
        ?_ ?_ ?_ ?_ ha
      · rintro b hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl
        · have hcast : ψ.1 ((p : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) = ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            change ψ.1 (O_d.val (p : O_d)) = _
            rw [map_natCast, map_natCast]; ext <;> simp
          rw [hcast]; exact p_mem_ramIdeal C r
        · exact hω_ram
      · rw [Subalgebra.coe_zero, map_zero]; exact (ramIdeal C r).zero_mem
      · intro a₁ a₂ _ _ h₁ h₂
        rw [Subalgebra.coe_add, map_add]; exact (ramIdeal C r).add_mem h₁ h₂
      · intro s a₁ _ h₁
        rw [smul_eq_mul, Subalgebra.coe_mul, map_mul]
        exact ramIdeal_mul_left C r ((ψ.2 _).mpr s.2) h₁
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, a, ha, rfl⟩
    obtain ⟨a₀, ha₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
    exact mul_mem_dualP_of_mem_ramIdeal C r hy (h𝔭_ram a₀ ha₀)
  -- Now squeeze indices: `L := embIdealMul i φ 𝔭_u = rmul (C.I j) g` and `L' := embIdealMul j ψ 𝔭_u`!
  set L := embIdealMul C hd i φ.1 𝔭_u.1
  have hL_dual : L ≤ dualP C i := hle_dual i φ
  obtain ⟨j, g, hg, hL_eq⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔭_u
  let ψ : OptEmb (C.O j) d hd :=
    ⟨conjAlgHom g hg φ.1, isOptimalEmb_of_embIdealMul_eq_rmul C hd hg hL_eq⟩
  set L' := embIdealMul C hd j ψ.1 𝔭_u.1
  have hL'_dual : L' ≤ dualP C j := hle_dual j ψ
  -- `rmul L' g = embIdealMul i φ (𝔭_u * 𝔭_u) = rmul (C.I i) p`!
  have hrmul_L' : rmul L' g = rmul (C.I i) (p : ℚ) := by
    have hmul1 : embIdealMul C hd i φ.1 (𝔭_u.1 * 𝔭_u.1) = rmul (C.I i) (p : ℚ) := by
      rw [show 𝔭_u.1 * 𝔭_u.1 = 1 * FractionalIdeal.spanSingleton (nonZeroDivisors O_d)
        ((p : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) by rw [one_mul]; exact h𝔭_sq_f,
        embIdealMul_spanSingleton, embIdealMul_one C hd i φ,
        show φ.1 ((p : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) from
          φ.1.commutes (p : ℚ)]
    rw [← hmul1]
    apply le_antisymm
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ w * g ∈ embIdealMul C hd i φ.1 (𝔭_u.1 * 𝔭_u.1)) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, hy, b, hb, rfl⟩
        have hyg : y * g ∈ embIdealMul C hd i φ.1 𝔭_u.1 := hL_eq.symm ▸ mul_mem_rmul hy g
        have heq1 : y * ψ.1 b * g = (y * g) * φ.1 b := by
          change y * (g * φ.1 b * qinv g) * g = y * g * φ.1 b
          calc y * (g * φ.1 b * qinv g) * g
              = y * g * φ.1 b * (qinv g * g) := by simp only [mul_assoc]
            _ = y * g * φ.1 b := by rw [qinv_mul hg, mul_one]
        rw [heq1]
        refine AddSubgroup.closure_induction
          (p := fun t _ ↦ t * φ.1 b ∈ embIdealMul C hd i φ.1 (𝔭_u.1 * 𝔭_u.1)) ?_ ?_ ?_ ?_ hyg
        · rintro _ ⟨y₀, hy₀, a, ha, rfl⟩
          rw [mul_assoc, ← map_mul]
          exact mul_mem_embIdealMul C hd i φ.1 (𝔭_u.1 * 𝔭_u.1) hy₀ (FractionalIdeal.mul_mem_mul ha hb)
        · rw [zero_mul]; exact (embIdealMul _ _ _ _ _).zero_mem
        · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact (embIdealMul _ _ _ _ _).add_mem h₁ h₂
        · intro u₁ _ h₁; rw [neg_mul]; exact (embIdealMul _ _ _ _ _).neg_mem h₁
      · rw [zero_mul]; exact (embIdealMul _ _ _ _ _).zero_mem
      · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact (embIdealMul _ _ _ _ _).add_mem h₁ h₂
      · intro u₁ _ h₁; rw [neg_mul]; exact (embIdealMul _ _ _ _ _).neg_mem h₁
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨y₀, hy₀, c, hc, rfl⟩
      refine FractionalIdeal.mul_induction_on
        (C := fun c ↦ y₀ * φ.1 c ∈ rmul L' g) hc ?_ ?_
      · intro a ha b hb
        have hy₀a : y₀ * φ.1 a ∈ rmul (C.I j) g := hL_eq ▸ mul_mem_embIdealMul C hd i φ.1 𝔭_u.1 hy₀ ha
        obtain ⟨y, hy, hyg⟩ := mem_rmul.mp hy₀a
        refine mem_rmul.mpr ⟨y * ψ.1 b, mul_mem_embIdealMul C hd j ψ.1 𝔭_u.1 hy hb, ?_⟩
        change y * (g * φ.1 b * qinv g) * g = y₀ * φ.1 (a * b)
        calc y * (g * φ.1 b * qinv g) * g
            = (y * g) * φ.1 b * (qinv g * g) := by simp only [mul_assoc]
          _ = (y₀ * φ.1 a) * φ.1 b := by rw [hyg, qinv_mul hg, mul_one]
          _ = y₀ * φ.1 (a * b) := by rw [mul_assoc, ← map_mul]
      · intro c₁' c₂' h₁ h₂; rw [map_add, mul_add]; exact (rmul _ _).add_mem h₁ h₂
  -- Index squeeze: `p² ≤ [I_i : L]` and `p² ≤ [I_j : L']` and `[I_j : L'] * [I_i : L] = p⁴` ⇒ `[I_i : L] = p²`!
  have hL_le_I : L ≤ C.I i := hL_dual.trans (dualP_le C i)
  have hL'_le_J : L' ≤ C.I j := hL'_dual.trans (dualP_le C j)
  have hp_le_L : rmul (C.I i) (p : ℚ) ≤ L := by
    have hL_eq' : L = rmul (C.I j) g := hL_eq
    rw [← hrmul_L', hL_eq']
    intro z hz; obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz; exact mul_mem_rmul (hL'_le_J hw) g
  have hidx_L' : L'.relIndex (C.I j) = (rmul (C.I i) (p : ℚ)).relIndex L := by
    have hmap := AddSubgroup.relIndex_map_map_of_injective L' (C.I j) (mulRight_injective hg)
    change (rmul L' g).relIndex (rmul (C.I j) g) = L'.relIndex (C.I j) at hmap
    rw [hrmul_L', ← hL_eq] at hmap
    exact hmap.symm
  have hprod_p4 : L'.relIndex (C.I j) * L.relIndex (C.I i) = p ^ 4 := by
    rw [hidx_L', AddSubgroup.relIndex_mul_relIndex (rmul (C.I i) (p : ℚ)) L (C.I i) hp_le_L hL_le_I,
      relIndex_rmul_p C i]
  have hL_mul : L.relIndex (dualP C i) * p ^ 2 = L.relIndex (C.I i) := by
    rw [← relIndex_dualP C i, AddSubgroup.relIndex_mul_relIndex L (dualP C i) (C.I i) hL_dual (dualP_le C i)]
  have hL'_mul : L'.relIndex (dualP C j) * p ^ 2 = L'.relIndex (C.I j) := by
    rw [← relIndex_dualP C j, AddSubgroup.relIndex_mul_relIndex L' (dualP C j) (C.I j) hL'_dual (dualP_le C j)]
  have hL_idx_one : L.relIndex (dualP C i) = 1 := by
    have hmul' : (L'.relIndex (dualP C j) * L.relIndex (dualP C i)) * p ^ 4 = p ^ 4 := by
      calc (L'.relIndex (dualP C j) * L.relIndex (dualP C i)) * p ^ 4
          = (L'.relIndex (dualP C j) * p ^ 2) * (L.relIndex (dualP C i) * p ^ 2) := by ring
        _ = L'.relIndex (C.I j) * L.relIndex (C.I i) := by rw [hL'_mul, hL_mul]
        _ = p ^ 4 := hprod_p4
    have hp4_pos : 0 < p ^ 4 := pow_pos (hp_prime C).pos 4
    have h1 : L'.relIndex (dualP C j) * L.relIndex (dualP C i) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp4_pos (by simpa [one_mul] using hmul')
    exact (mul_eq_one.mp h1).2
  have hL_eq_dual : embIdealMul C hd i φ.1 𝔭_u.1 = dualP C i :=
    le_antisymm hL_dual (AddSubgroup.relIndex_eq_one.mp hL_idx_one)
  -- Therefore `picAct [𝔭_u] (mk i φ) = alAct (mk i φ)`!
  refine ⟨ClassGroup.mk (QuadraticAlgebra ℚ (d : ℚ) 0) 𝔭_u, ?_⟩
  rw [picAct_mk, idealAct_mk, alAct_mk,
    idealActRep_eq_of_rmul C hd hd_neg 𝔭_u (qnrd_alElem_ne_zero C i)
      (hL_eq_dual.trans (dualP_eq_rmul_alElem C i))]
  rfl

/-- **Ramified cardinality**: when `p ‖ d` (`p ∣ d` and `¬ p² ∣ d`),
`Nat.card (EmbClass C hd) = Nat.card (Pic (numberFieldOrder d hd))`. -/
theorem natCard_embClass_of_ramified (hd_neg : d < 0) [Fact (¬ IsSquare d)]
    (hp_dvd : (p : ℤ) ∣ d) (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) :
    Nat.card (EmbClass C hd) = Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) := by
  have : Fact p.Prime := ⟨hp_prime C⟩
  have hjac0 : jacobiSym d p = 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hp_dvd
  obtain ⟨e₀⟩ := nonempty_embClass C hd_neg hd hnsq (by omega)
  have hmul_act : ∀ a b e, picAct C hd hd_neg (a * b) e = picAct C hd hd_neg a (picAct C hd hd_neg b e) :=
    (picMulAction C hd hd_neg).mul_smul
  have hone_act : ∀ e, picAct C hd hd_neg 1 e = e :=
    (picMulAction C hd hd_neg).one_smul
  let f : Pic (QuadraticOrder.numberFieldOrder d hd) → EmbClass C hd :=
    fun c ↦ picAct C hd hd_neg c e₀
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ hfeq
      change picAct C hd hd_neg c₁ e₀ = picAct C hd hd_neg c₂ e₀ at hfeq
      have hfix : picAct C hd hd_neg (c₂⁻¹ * c₁) e₀ = e₀ := by
        rw [hmul_act, hfeq, ← hmul_act, inv_mul_cancel, hone_act]
      exact (inv_mul_eq_one.mp (picAct_free C hd hd_neg (c₂⁻¹ * c₁) e₀ hfix)).symm
    · intro e
      rcases exists_picAct_eq_or_alAct C hd hd_neg e₀ e with ⟨c, hc | hc⟩
      · exact ⟨c, hc⟩
      · obtain ⟨c_p, hc_p⟩ := exists_picAct_eq_alAct_of_ramified C hd hd_neg hp_dvd hnsq e₀
        refine ⟨c * c_p, ?_⟩
        dsimp only [f]
        rw [hmul_act, hc_p, ← alAct_picAct C hd hd_neg c e₀, hc]
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

end RamifiedOneOrbit

/-! ## Eichler's optimal-embedding theorem `(E1)` and `(E2)` -/

section EichlerHeadlines

variable {d : ℤ}

/-- **Eichler's theorem `(E2)`** (orbit-count form): for any class list `C` of `B_{p,∞}` (`p` odd
prime) and any negative discriminant `d < 0` with `¬ p² ∣ d`,
`∑ i, orbitCount C hd i = (1 - jacobiSym d p).toNat * Nat.card (Pic (numberFieldOrder d hd))`. -/
theorem eichler_E2 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, orbitCount C hd i =
      (1 - jacobiSym d p).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) := by
  have : Fact p.Prime := ⟨hp_prime C⟩
  rw [← natCard_embClass_eq_sum C hd hd_neg]
  by_cases hp_dvd : (p : ℤ) ∣ d
  · have hjac : jacobiSym d p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hp_dvd
    rw [hjac, sub_zero, show (1 : ℤ).toNat = 1 by rfl, one_mul]
    exact natCard_embClass_of_ramified C hd hd_neg hp_dvd hnsq
  · have hd0 : (d : ZMod p) ≠ 0 := by
      intro h0; exact hp_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
    rcases legendreSym.eq_one_or_neg_one p hd0 with hleg | hleg
    · have hjac : jacobiSym d p = 1 := by rwa [← jacobiSym.legendreSym.to_jacobiSym]
      rw [hjac, sub_self, show (0 : ℤ).toNat = 0 by rfl, zero_mul]
      have hE : IsEmpty (EmbClass C hd) := by
        refine ⟨fun e ↦ ?_⟩
        obtain ⟨i, φ, _⟩ := mkEmbClass_surjective C hd e
        exact (isEmpty_optEmb_of_jacobiSym_eq_one C i hd_neg hd hjac).false φ
      exact (@Nat.card_eq_fintype_card _ (@Fintype.ofIsEmpty _ hE)).trans
        (@Fintype.card_eq_zero _ (@Fintype.ofIsEmpty _ hE) hE)
    · have hjac : jacobiSym d p = -1 := by rwa [← jacobiSym.legendreSym.to_jacobiSym]
      rw [hjac, show (1 - (-1 : ℤ)).toNat = 2 by rfl]
      exact natCard_embClass_of_inert C hd hd_neg hjac

/-- **Eichler's theorem `(E1)`** (weighted embedding-count form): for any class list `C` of
`B_{p,∞}` (`p` odd prime) and any negative discriminant `d < 0` with `¬ p² ∣ d`,
`∑ i, #OptEmb(O_d, O_i) / (2 * w_i) = (1 - (d/p)) * #Pic(O_d) / #O_dˣ`. -/
theorem eichler_E1 (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * (C.w i : ℚ)) =
      (1 - (jacobiSym d p : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) := by
  have hsub : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra = toSubalgebra d hd :=
    numberFieldOrder_toSubalgebra d hd
  have hcards : ∀ i : Fin h, (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * (C.w i : ℚ)) =
      (orbitCount C hd i : ℚ) / (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) := by
    intro i
    rw [natCard_optEmb_div_two_w C hd i hd_neg, hsub]
  simp_rw [hcards, ← Finset.sum_div]
  congr 1
  have hE2 := eichler_E2 C hd_neg hd hnsq
  have hcast : ((∑ i : Fin h, orbitCount C hd i : ℕ) : ℚ) =
      (((1 - jacobiSym d p).toNat : ℕ) : ℚ) *
        (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) := by
    rw [hE2, Nat.cast_mul]
  rw [Nat.cast_sum] at hcast
  rw [hcast]
  congr 1
  have : Fact p.Prime := ⟨hp_prime C⟩
  have hle : jacobiSym d p ≤ 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    by_cases h0 : (d : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p d).mpr h0]; omega
    · rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> omega
  have hnn : 0 ≤ 1 - jacobiSym d p := by omega
  have htoNat : ((1 - jacobiSym d p).toNat : ℤ) = 1 - jacobiSym d p :=
    Int.toNat_of_nonneg hnn
  have htoNatQ : (((1 - jacobiSym d p).toNat : ℤ) : ℚ) = 1 - (jacobiSym d p : ℚ) := by
    rw [htoNat]; push_cast; rfl
  exact_mod_cast htoNatQ

/-- **Eichler's theorem `(E2)` with `TauCeti.kroneckerSym`**: identical to `eichler_E2`, stated
with the Kronecker symbol `kroneckerSym d p`. -/
theorem eichler_E2_kronecker (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, orbitCount C hd i =
      (1 - kroneckerSym d p).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) := by
  have hp_odd_nat : Odd p := (hp_prime C).odd_of_ne_two (hp_ne_two C)
  rw [kroneckerSym_eq_jacobiSym d hp_odd_nat]
  exact eichler_E2 C hd_neg hd hnsq

/-- **Eichler's theorem `(E1)` with `TauCeti.kroneckerSym`**: identical to `eichler_E1`, stated
with the Kronecker symbol `kroneckerSym d p`. -/
theorem eichler_E1_kronecker (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * (C.w i : ℚ)) =
      (1 - (kroneckerSym d p : ℚ)) * (Nat.card (Pic (QuadraticOrder.numberFieldOrder d hd)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder d hd).toSubalgebraˣ : ℚ) := by
  have hp_odd_nat : Odd p := (hp_prime C).odd_of_ne_two (hp_ne_two C)
  rw [kroneckerSym_eq_jacobiSym d hp_odd_nat]
  exact eichler_E1 C hd_neg hd hnsq

/-- **Eichler's theorem `(E2)` for `d = -n` (`n : ℕ`, `[NeZero n]`)** — no `[Fact]` argument needed. -/
theorem eichler_E2_negNat (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ (-n : ℤ)) :
    ∑ i : Fin h, orbitCount C hn i =
      (1 - kroneckerSym (-n : ℤ) p).toNat * Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
  eichler_E2_kronecker C (by have := NeZero.pos n; omega) hn hnsq

/-- **Eichler's theorem `(E1)` for `d = -n` (`n : ℕ`, `[NeZero n]`)** — no `[Fact]` argument needed. -/
theorem eichler_E1_negNat (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ (-n : ℤ)) :
    ∑ i : Fin h, (Nat.card (OptEmb (C.O i) (-n) hn) : ℚ) / (2 * (C.w i : ℚ)) =
      (1 - (kroneckerSym (-n : ℤ) p : ℚ)) *
          (Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) : ℚ) /
        (Nat.card (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebraˣ : ℚ) :=
  eichler_E1_kronecker C (by have := NeZero.pos n; omega) hn hnsq

/-- **Vanishing when `p² ∣ d` (`(E2)` form)**: if `p² ∣ d`, every orbit count is `0`. -/
theorem eichler_E2_of_p_sq_dvd (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (hsq : (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, orbitCount C hd i = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hE1 : IsEmpty (OptEmb (C.O i) d hd) := isEmpty_optEmb_of_p_sq_dvd C i hd_neg hd hsq
  have hE2 : IsEmpty (EmbOrbit C hd i) := ⟨fun q ↦ Quotient.inductionOn q fun φ ↦ hE1.false φ⟩
  exact (@Nat.card_eq_fintype_card _ (@Fintype.ofIsEmpty _ hE2)).trans
    (@Fintype.card_eq_zero _ (@Fintype.ofIsEmpty _ hE2) hE2)

/-- **Vanishing when `p² ∣ d` (`(E1)` form)**: if `p² ∣ d`, every optimal embedding count is `0`. -/
theorem eichler_E1_of_p_sq_dvd (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (hsq : (p : ℤ) ^ 2 ∣ d) :
    ∑ i : Fin h, (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * (C.w i : ℚ)) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hE : IsEmpty (OptEmb (C.O i) d hd) := isEmpty_optEmb_of_p_sq_dvd C i hd_neg hd hsq
  have h0 : Nat.card (OptEmb (C.O i) d hd) = 0 :=
    (@Nat.card_eq_fintype_card _ (@Fintype.ofIsEmpty _ hE)).trans
      (@Fintype.card_eq_zero _ (@Fintype.ofIsEmpty _ hE) hE)
  rw [h0, Nat.cast_zero, zero_div]

/-- **Vanishing when `p` splits (`jacobiSym d p = 1`)**: every optimal embedding count is `0`. -/
theorem eichler_E1_of_jacobiSym_eq_one (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (hsplit : jacobiSym d p = 1) :
    ∑ i : Fin h, (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * (C.w i : ℚ)) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hE : IsEmpty (OptEmb (C.O i) d hd) := isEmpty_optEmb_of_jacobiSym_eq_one C i hd_neg hd hsplit
  have h0 : Nat.card (OptEmb (C.O i) d hd) = 0 :=
    (@Nat.card_eq_fintype_card _ (@Fintype.ofIsEmpty _ hE)).trans
      (@Fintype.card_eq_zero _ (@Fintype.ofIsEmpty _ hE) hE)
  rw [h0, Nat.cast_zero, zero_div]

end EichlerHeadlines

end TauTrack.Corners.Embeddings
