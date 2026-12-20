module

public import TauTrack.FontaineLaffaille.PeriodRankOne
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# Fontaine–Laffaille in rank two: `T*` is exact on the crystalline period

The extension `0 → M_0(u₀) → M → M_j(u) → 0` of Fontaine–Laffaille modules over `(W, id, 0)`,
`1 ≤ j`: on `W² = W e₀ ⊕ W e_j`, `Fil^i = W²` for `i ≤ 0`, `W e_j` for `1 ≤ i ≤ j`, `0` above;
`φ_0 e₀ = u₀ e₀`, `φ_j e_j = c e₀ + u e_j`. For `j = 1`, `u₀ = u = 1` it is FLSplit's
`peuModule c` (`extModuleOneIsoPeu`), and for `c ≠ 0` it does not split
(`not_exists_section_extProj`, extending `not_exists_comp_eq_id_peu` to every `j`).

* **`homExtEquiv`**: morphisms `M ⟶ E` are the pairs `(x₀, x_j)`, `x₀ ∈ Fil^0` with
  `φ_0 x₀ = u₀ x₀`, `x_j ∈ Fil^j` with `φ_j x_j = c x₀ + u x_j`.
* `extSolEquivProd`: with a particular solution of the second equation for each `x₀`, the pairs
  are in bijection with the product of the two rank-one solution sets.
* `exists_root_integer`: `Z^p = aZ + b` has a root in `O` (`ℚ̄_p` algebraically closed, and a
  root with `‖z‖ > 1` would have `‖z‖^p ≤ ‖z‖`). `exists_crisPart`: so on the crystalline period
  `φ_j x_j = c x₀ + u x_j` always has a solution `x_j = ϖ^j z`, `z^p = (−1)^j(u ϖ^j z + c x₀)`:
  an Artin–Schreier-type equation in the divided-power variable.
* **`nat_card_hom_ext_cris`**: for `1 ≤ j ≤ p − 2`, `u₀, u ≠ 0` and every `c`,
  `#Hom(M, crisPeriod) = p²`. The peu ramifié case is `j = 1`.
* **`nat_card_hom_ext_wild`**: on the wild period `O/p` (`Fil^i = π^i`) the same count is `p`
  when `c ≠ 0`: `c x₀ ∈ π^j (O/p)` forces `x₀^p = 0`, so `x₀ = 0`. This is the limit of
  STRUCTURES 1.144, now a theorem.
* Exactness of `0 → T*(M_j(u)) → T*(M) → T*(M_0(u₀)) → 0` on the crystalline period:
  `extProj_comp_injective`, **`extIncl_comp_eq_zero_iff`** (any target), and
  **`exists_extIncl_comp_eq`** (restriction is onto).

Classical: Fontaine–Laffaille (1982), exactness of `T*` on `MF_tor^{[0, p−2]}`; for `j = 1` the
peu ramifié extensions of Serre (1987).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing Polynomial
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe u

/-- On a filtered Frobenius module over `(W, id, 0)`, `φ_i` vanishes on `Fil^{i+1}`. -/
theorem phi_eq_zero_of_mem_succ {W : Type u} [CommRing W]
    (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) {i : ℤ} {x : E}
    (hx : x ∈ E.fil i) (hx1 : x ∈ E.fil (i + 1)) : E.phi i ⟨x, hx⟩ = 0 := by
  rw [show (⟨x, hx⟩ : E.fil i) = ⟨x, E.fil_antitone (lt_add_one i).le hx1⟩ from rfl,
    E.phi_succ i x hx1, zero_smul]

/-! ## The extension of `M_j(u)` by `M_0(u₀)` -/

section ext

variable {W : Type u} [CommRing W] {j : ℕ}

/-- The filtration of the extension: `W²` in degrees `≤ 0`, `W e_j` in degrees `1, …, j`, `0`
above. -/
def extFil (j : ℕ) (i : ℤ) : Submodule W (W × W) :=
  if i ≤ 0 then ⊤ else if i ≤ j then LinearMap.range (LinearMap.inr W W W) else ⊥

theorem mem_extFil_of_nonpos {i : ℤ} (hi : i ≤ 0) (x : W × W) : x ∈ extFil (W := W) j i := by
  simp [extFil, hi]

theorem mem_extFil_iff_of_pos {i : ℤ} (h0 : 0 < i) (hij : i ≤ j) {x : W × W} :
    x ∈ extFil (W := W) j i ↔ x.1 = 0 := by
  simp only [extFil, show ¬ i ≤ 0 by omega, hij, ite_false, ite_true, LinearMap.mem_range,
    LinearMap.inr_apply]
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨x.2, Prod.ext h.symm rfl⟩

theorem mem_extFil_iff_of_lt {i : ℤ} (hij : (j : ℤ) < i) {x : W × W} :
    x ∈ extFil (W := W) j i ↔ x = 0 := by
  simp [extFil, show ¬ i ≤ 0 by omega, show ¬ i ≤ j by omega]

theorem mem_extFil_succ_of_ne {i : ℤ} (h0 : i ≠ 0) (hj : i ≠ j) {x : W × W}
    (hx : x ∈ extFil (W := W) j i) : x ∈ extFil (W := W) j (i + 1) := by
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · exact mem_extFil_of_nonpos (by omega) x
  · rcases lt_or_gt_of_ne hj with hlt' | hgt'
    · exact (mem_extFil_iff_of_pos (by omega) (by omega)).2
        ((mem_extFil_iff_of_pos hgt hlt'.le).1 hx)
    · rw [(mem_extFil_iff_of_lt hgt').1 hx]
      exact zero_mem _

variable (j) in
/-- The divided Frobenius maps of the extension on all of `W²`: `φ_0 (x, z) = (u₀ x, 0)`,
`φ_j (x, z) = (c z, u z)`, zero otherwise. -/
noncomputable def extPhi (u₀ u c : W) (i : ℤ) : (W × W) →ₗ[W] (W × W) :=
  if i = 0 then u₀ • (LinearMap.inl W W W ∘ₗ LinearMap.fst W W W)
  else if i = j then (c • LinearMap.inl W W W + u • LinearMap.inr W W W) ∘ₗ LinearMap.snd W W W
  else 0

variable {u₀ u c : W}

theorem extPhi_zero_apply (x : W × W) : extPhi j u₀ u c 0 x = (u₀ * x.1, 0) := by
  ext <;> simp [extPhi]

theorem extPhi_self_apply (hj : 1 ≤ j) (x : W × W) :
    extPhi j u₀ u c j x = (c * x.2, u * x.2) := by
  ext <;> simp [extPhi, show j ≠ 0 by omega]

theorem extPhi_of_ne {i : ℤ} (h0 : i ≠ 0) (hj : i ≠ j) (x : W × W) :
    extPhi j u₀ u c i x = 0 := by
  simp [extPhi, h0, hj]

theorem extPhi_eq_zero_of_mem (hj : 1 ≤ j) {i : ℤ} {x : W × W}
    (hx : x ∈ extFil (W := W) j (i + 1)) : extPhi j u₀ u c i x = 0 := by
  by_cases h0 : i = 0
  · subst h0
    rw [zero_add, mem_extFil_iff_of_pos (by norm_num) (by exact_mod_cast hj)] at hx
    rw [extPhi_zero_apply, hx, mul_zero]
    rfl
  by_cases h1 : i = j
  · subst h1
    rw [(mem_extFil_iff_of_lt (by omega)).1 hx, map_zero]
  · exact extPhi_of_ne h0 h1 x

variable (j) in
/-- **The extension of `M_j(u)` by `M_0(u₀)`** with extension parameter `c`: `W²` with
`Fil^i = W²` (`i ≤ 0`), `W e_j` (`1 ≤ i ≤ j`), `0` (`i > j`), `φ_0 e₀ = u₀ e₀` and
`φ_j e_j = c e₀ + u e_j`. -/
noncomputable def extModule (hj : 1 ≤ j) (u₀ u c : W) :
    FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W) where
  toModuleCat := ModuleCat.of W (W × W)
  fil := extFil j
  fil_antitone a b hab := by
    simp only [extFil]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 (by simp [extFil]))
  iInf_fil := le_bot_iff.1 (iInf_le_of_le ((j : ℤ) + 1)
    (by simp [extFil, show ¬ ((j : ℤ) + 1 ≤ 0) by omega]))
  phi i := (extPhi j u₀ u c i).comp (extFil j i).subtype
  phi_succ i x hx := by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, zero_smul]
    exact extPhi_eq_zero_of_mem hj hx

variable (j) in
/-- The inclusion `M_0(u₀) ⟶ M`, `1 ↦ e₀`. -/
noncomputable def extIncl (hj : 1 ≤ j) (u₀ u c : W) :
    concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) 0 ⟶ extModule j hj u₀ u c where
  hom := LinearMap.inl W W W
  map_fil i x hx := by
    rcases (mem_concentrated_fil_iff _ 0).1 hx with hi | rfl
    · exact mem_extFil_of_nonpos hi _
    · exact zero_mem (extFil j i)
  hom_phi i x hx := by
    show ((concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) 0).phi i ⟨x, hx⟩, (0 : W)) =
      extPhi j u₀ u c i (x, 0)
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [concentrated_phi_of_le _ 0 hlt.le, extPhi_of_ne hlt.ne (by omega)]
      obtain ⟨n, hn⟩ : ∃ n, (0 - i).toNat = n + 1 := ⟨(0 - i).toNat - 1, by omega⟩
      rw [hn, zero_pow (Nat.succ_ne_zero n), zero_smul]
      rfl
    · rw [concentrated_phi_self, extPhi_zero_apply]
      simp
    · have hx0 : x = 0 := ((mem_concentrated_fil_iff _ 0).1 hx).resolve_left (by omega)
      subst hx0
      rw [concentrated_phi_of_lt _ 0 hgt]
      exact (map_zero (extPhi j u₀ u c i)).symm

theorem extProj_hom_phi_aux (hj : 1 ≤ j) {i : ℤ} (x : W × W) (hx : x ∈ extFil (W := W) j i)
    (hx' : x.2 ∈ (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j).fil i) :
    (extPhi j u₀ u c i x).2 =
      (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j).phi i ⟨x.2, hx'⟩ := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [concentrated_phi_of_le _ _ hlt.le]
    obtain ⟨n, hn⟩ : ∃ n, ((j : ℤ) - i).toNat = n + 1 := ⟨((j : ℤ) - i).toNat - 1, by omega⟩
    rw [hn, zero_pow (Nat.succ_ne_zero n), zero_smul]
    by_cases h0 : i = 0
    · subst h0
      rw [extPhi_zero_apply]
    · rw [extPhi_of_ne h0 hlt.ne]
      rfl
  · rw [concentrated_phi_self, extPhi_self_apply hj]
    simp
  · have hx0 : x = 0 := (mem_extFil_iff_of_lt hgt).1 hx
    subst hx0
    rw [concentrated_phi_of_lt _ _ hgt, map_zero]
    rfl

variable (j) in
/-- The projection `M ⟶ M_j(u)`, `(x, z) ↦ z`. -/
noncomputable def extProj (hj : 1 ≤ j) (u₀ u c : W) :
    extModule j hj u₀ u c ⟶ concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j where
  hom := LinearMap.snd W W W
  map_fil i x hx := by
    show x.2 ∈ (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j).fil i
    rw [mem_concentrated_fil_iff]
    by_cases hi : i ≤ j
    · exact Or.inl hi
    · right
      have h0 : x = 0 := (mem_extFil_iff_of_lt (by omega)).1 hx
      rw [h0]
      rfl
  hom_phi i x hx := extProj_hom_phi_aux hj (x : W × W) hx _

variable (hj : 1 ≤ j)

theorem extIncl_comp_extProj : extIncl j hj u₀ u c ≫ extProj j hj u₀ u c = 0 :=
  hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- **The extension does not split** for `c ≠ 0`: `M ⟶ M_j(u)` has no section. A section sends
`1` to `v ∈ Fil^j = W e_j` with `v₂ = 1`, and `u v = φ_j v = (c, u)` forces `c = u v₁ = 0`. -/
theorem not_exists_section_extProj (hc : c ≠ 0) :
    ¬ ∃ s : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j ⟶ extModule j hj u₀ u c,
      s ≫ extProj j hj u₀ u c = 𝟙 _ := by
  rintro ⟨s, hs⟩
  set v : W × W := s.hom (1 : W) with hv
  have hmem : (1 : W) ∈ (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j).fil j :=
    (mem_concentrated_fil_iff _ j).2 (Or.inl le_rfl)
  have hv1 : v ∈ extFil (W := W) j j := s.map_fil j hmem
  have hv1' : v.1 = 0 := (mem_extFil_iff_of_pos (by omega) le_rfl).1 hv1
  have hv2 : v.2 = 1 := congrArg (fun f ↦ f.hom (1 : W)) hs
  have hphi := s.hom_phi j (1 : W) hmem
  rw [concentrated_phi_self] at hphi
  have e : s.hom ((u • LinearMap.id : W →ₗ[W] W) 1) = u • v := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rfl
  have hphi' : u • v = extPhi j u₀ u c j v := by
    rw [← e]
    exact hphi
  have h1 := congrArg Prod.fst hphi'
  rw [extPhi_self_apply hj, hv2, mul_one] at h1
  simp only [Prod.smul_fst, smul_eq_mul, hv1', mul_zero] at h1
  exact hc h1.symm

theorem extFil_one_eq_peuFil (i : ℤ) : extFil (W := W) 1 i = peuFil i := by
  simp only [extFil, peuFil, Nat.cast_one]
  split_ifs <;> first | rfl | omega

theorem extPhi_one_eq_peuPhi (y : W) (i : ℤ) (x : W × W) :
    extPhi 1 (1 : W) 1 y i x = peuPhi y i x := by
  by_cases h0 : i = 0
  · subst h0
    rw [extPhi_zero_apply]
    ext <;> simp [peuPhi]
  by_cases h1 : i = 1
  · subst h1
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, extPhi_self_apply le_rfl]
    ext <;> simp [peuPhi]
  · rw [extPhi_of_ne h0 (by exact_mod_cast h1)]
    simp [peuPhi, h0, h1]

/-- **FLSplit's peu ramifié example is the case `j = 1`, `u₀ = u = 1`.** -/
noncomputable def extModuleOneIsoPeu (y : W) : extModule 1 le_rfl (1 : W) 1 y ≅ peuModule y :=
  isoMk (LinearEquiv.refl W (W × W))
    (fun i ↦ by
      show Submodule.map (LinearMap.id : (W × W) →ₗ[W] (W × W)) (extFil 1 i) = peuFil i
      rw [Submodule.map_id, extFil_one_eq_peuFil])
    (fun i x _ ↦ extPhi_one_eq_peuPhi y i x)

/-! ## Morphisms out of the extension -/

/-- The linear map `(a, b) ↦ a x₀ + b x_j`. -/
noncomputable def extLift {E : Type*} [AddCommGroup E] [Module W E] (x₀ xj : E) :
    (W × W) →ₗ[W] E :=
  (LinearMap.toSpanSingleton W E x₀).coprod (LinearMap.toSpanSingleton W E xj)

omit hj in
theorem extLift_apply {E : Type*} [AddCommGroup E] [Module W E] (x₀ xj : E) (m : W × W) :
    extLift x₀ xj m = m.1 • x₀ + m.2 • xj := by
  simp [extLift]

omit hj in
theorem extLift_mem_fil (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) {x₀ xj : E}
    (h0 : x₀ ∈ E.fil 0) (h1 : xj ∈ E.fil j) {i : ℤ} {m : W × W}
    (hm : m ∈ extFil (W := W) j i) : extLift x₀ xj m ∈ E.fil i := by
  rw [extLift_apply]
  rcases le_or_gt i 0 with hi | hi
  · exact add_mem (Submodule.smul_mem _ _ (E.fil_antitone hi h0))
      (Submodule.smul_mem _ _ (E.fil_antitone (by omega) h1))
  rcases le_or_gt i j with hij | hij
  · rw [(mem_extFil_iff_of_pos hi hij).1 hm, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (E.fil_antitone hij h1)
  · rw [(mem_extFil_iff_of_lt hij).1 hm]
    simp

omit hj in
theorem extLift_hom_phi (hj : 1 ≤ j) (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W))
    {x₀ xj : E} (h0 : x₀ ∈ E.fil 0) (h1 : xj ∈ E.fil j) (hφ0 : E.phi 0 ⟨x₀, h0⟩ = u₀ • x₀)
    (hφ1 : E.phi j ⟨xj, h1⟩ = c • x₀ + u • xj) {i : ℤ} (m : W × W)
    (hm : m ∈ extFil (W := W) j i) :
    extLift x₀ xj (extPhi j u₀ u c i m) =
      E.phi i ⟨extLift x₀ xj m, extLift_mem_fil E h0 h1 hm⟩ := by
  by_cases hi0 : i = 0
  · subst hi0
    have h10 : xj ∈ E.fil 0 := E.fil_antitone (by omega) h1
    have h11 : xj ∈ E.fil (0 + 1) := E.fil_antitone (by omega) h1
    have e : (⟨extLift x₀ xj m, extLift_mem_fil E h0 h1 hm⟩ : E.fil 0) =
        m.1 • ⟨x₀, h0⟩ + m.2 • ⟨xj, h10⟩ :=
      Subtype.ext (extLift_apply _ _ m)
    rw [e, map_add, map_smulₛₗ, map_smulₛₗ, RingHom.id_apply, RingHom.id_apply, hφ0,
      phi_eq_zero_of_mem_succ E h10 h11, smul_zero, add_zero, extPhi_zero_apply, extLift_apply]
    simp only [zero_smul, add_zero, smul_smul]
    rw [mul_comm]
  by_cases hij : i = j
  · subst hij
    have hm1 : m.1 = 0 := (mem_extFil_iff_of_pos (by omega) le_rfl).1 hm
    have e : (⟨extLift x₀ xj m, extLift_mem_fil E h0 h1 hm⟩ : E.fil j) = m.2 • ⟨xj, h1⟩ :=
      Subtype.ext (by
        show extLift x₀ xj m = m.2 • xj
        rw [extLift_apply, hm1, zero_smul, zero_add])
    rw [e, map_smulₛₗ, RingHom.id_apply, hφ1, extPhi_self_apply hj, extLift_apply, smul_add,
      smul_smul, smul_smul]
    simp only [mul_comm]
  · rw [extPhi_of_ne hi0 hij, map_zero]
    exact (phi_eq_zero_of_mem_succ E _
      (extLift_mem_fil E h0 h1 (mem_extFil_succ_of_ne hi0 hij hm))).symm

/-- A morphism out of the extension is determined by the images of `e₀` and `e_j`. -/
theorem extHom_apply {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (f : extModule j hj u₀ u c ⟶ E) (m : W × W) :
    f.hom m = m.1 • f.hom ((1 : W), (0 : W)) + m.2 • f.hom ((0 : W), (1 : W)) := by
  have hm : m = m.1 • ((1 : W), (0 : W)) + m.2 • ((0 : W), (1 : W)) := by ext <;> simp
  refine (congrArg f.hom hm).trans ?_
  exact (map_add f.hom (m.1 • ((1 : W), (0 : W))) (m.2 • ((0 : W), (1 : W)))).trans
    (congrArg₂ (· + ·) (map_smul f.hom m.1 _) (map_smul f.hom m.2 _))

/-- **Morphisms out of the extension** into any `E` over `(W, id, 0)`: the pairs `(x₀, x_j)` with
`x₀ ∈ Fil^0`, `φ_0 x₀ = u₀ x₀`, `x_j ∈ Fil^j` and `φ_j x_j = c x₀ + u x_j`. -/
noncomputable def homExtEquiv (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) :
    (extModule j hj u₀ u c ⟶ E) ≃
      {x : E × E // ∃ h0 : x.1 ∈ E.fil 0, ∃ h1 : x.2 ∈ E.fil j,
        E.phi 0 ⟨x.1, h0⟩ = u₀ • x.1 ∧ E.phi j ⟨x.2, h1⟩ = c • x.1 + u • x.2} where
  toFun f := by
    have m0 : ((1 : W), (0 : W)) ∈ extFil (W := W) j 0 := mem_extFil_of_nonpos le_rfl _
    have m1 : ((0 : W), (1 : W)) ∈ extFil (W := W) j j :=
      (mem_extFil_iff_of_pos (by omega) le_rfl).2 rfl
    refine ⟨(f.hom (1, 0), f.hom (0, 1)), f.map_fil 0 m0, f.map_fil j m1, ?_, ?_⟩
    · rw [← f.hom_phi 0 _ m0]
      show f.hom (extPhi j u₀ u c 0 (1, 0)) = u₀ • f.hom (1, 0)
      rw [extPhi_zero_apply, show (u₀ * ((1 : W), (0 : W)).1, (0 : W)) = u₀ • ((1 : W), (0 : W))
        by ext <;> simp]
      exact map_smul f.hom u₀ ((1 : W), (0 : W))
    · rw [← f.hom_phi j _ m1]
      show f.hom (extPhi j u₀ u c j (0, 1)) = c • f.hom (1, 0) + u • f.hom (0, 1)
      rw [extPhi_self_apply hj, show (c * ((0 : W), (1 : W)).2, u * ((0 : W), (1 : W)).2) =
        c • ((1 : W), (0 : W)) + u • ((0 : W), (1 : W)) by ext <;> simp]
      exact (map_add f.hom (c • ((1 : W), (0 : W))) (u • ((0 : W), (1 : W)))).trans
        (congrArg₂ (· + ·) (map_smul f.hom c _) (map_smul f.hom u _))
  invFun x :=
    { hom := extLift x.1.1 x.1.2
      map_fil := fun i m hm ↦ by
        obtain ⟨h0, h1, -, -⟩ := x.2
        exact extLift_mem_fil E h0 h1 hm
      hom_phi := fun i m hm ↦ by
        obtain ⟨h0, h1, hφ0, hφ1⟩ := x.2
        exact extLift_hom_phi hj E h0 h1 hφ0 hφ1 (m : W × W) hm }
  left_inv f := by
    refine hom_ext (LinearMap.ext fun (m : W × W) ↦ ?_)
    show extLift (f.hom (1, 0)) (f.hom (0, 1)) m = f.hom m
    rw [extLift_apply, extHom_apply hj f m]
  right_inv x := Subtype.ext (Prod.ext
    (show extLift x.1.1 x.1.2 ((1 : W), (0 : W)) = x.1.1 by rw [extLift_apply]; simp)
    (show extLift x.1.1 x.1.2 ((0 : W), (1 : W)) = x.1.2 by rw [extLift_apply]; simp))

/-- With a particular solution `part x₀` of `φ_j x = c x₀ + u x` for every `x₀`, the pairs of
`homExtEquiv` are in bijection with the product of the rank-one solution sets for `(0, u₀)` and
`(j, u)`: `(x₀, x_j) ↦ (x₀, x_j − part x₀)`. -/
noncomputable def extSolEquivProd (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W))
    (part : E → E)
    (hpart : ∀ x₀ : E, ∃ h : part x₀ ∈ E.fil j, E.phi j ⟨part x₀, h⟩ = c • x₀ + u • part x₀) :
    {x : E × E // ∃ h0 : x.1 ∈ E.fil 0, ∃ h1 : x.2 ∈ E.fil j,
        E.phi 0 ⟨x.1, h0⟩ = u₀ • x.1 ∧ E.phi j ⟨x.2, h1⟩ = c • x.1 + u • x.2} ≃
      {x : E // ∃ hx : x ∈ E.fil 0, E.phi 0 ⟨x, hx⟩ = u₀ • x} ×
        {x : E // ∃ hx : x ∈ E.fil j, E.phi j ⟨x, hx⟩ = u • x} where
  toFun x := by
    refine (⟨x.1.1, ?_⟩, ⟨x.1.2 - part x.1.1, ?_⟩)
    · obtain ⟨h0, -, hφ0, -⟩ := x.2
      exact ⟨h0, hφ0⟩
    · obtain ⟨-, h1, -, hφ1⟩ := x.2
      obtain ⟨hp, hφp⟩ := hpart x.1.1
      refine ⟨sub_mem h1 hp, ?_⟩
      have e : (⟨x.1.2 - part x.1.1, sub_mem h1 hp⟩ : E.fil j) = ⟨x.1.2, h1⟩ - ⟨part x.1.1, hp⟩ :=
        rfl
      rw [e, map_sub, hφ1, hφp, smul_sub]
      abel
  invFun y := by
    refine ⟨(y.1.1, y.2.1 + part y.1.1), ?_⟩
    obtain ⟨h0, hφ0⟩ := y.1.2
    obtain ⟨h1, hφ1⟩ := y.2.2
    obtain ⟨hp, hφp⟩ := hpart y.1.1
    refine ⟨h0, add_mem h1 hp, hφ0, ?_⟩
    have e : (⟨y.2.1 + part y.1.1, add_mem h1 hp⟩ : E.fil j) = ⟨y.2.1, h1⟩ + ⟨part y.1.1, hp⟩ :=
      rfl
    show E.phi j ⟨y.2.1 + part y.1.1, add_mem h1 hp⟩ = c • y.1.1 + u • (y.2.1 + part y.1.1)
    rw [e, map_add, hφ1, hφp, smul_add]
    abel
  left_inv x := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv y := Prod.ext (Subtype.ext rfl) (Subtype.ext (add_sub_cancel_right _ _))

/-! ## Exactness of `0 → T*(M_j) → T*(M) → T*(M_0)` in the middle, for any target -/

theorem extProj_hom_surjective : Function.Surjective (extProj j hj u₀ u c).hom :=
  fun z ↦ ⟨(0, z), rfl⟩

/-- `g ↦ π ≫ g` is injective: `π` is onto. -/
theorem extProj_comp_injective {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    {g g' : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j ⟶ E}
    (h : extProj j hj u₀ u c ≫ g = extProj j hj u₀ u c ≫ g') : g = g' :=
  hom_ext (LinearMap.ext fun z ↦ congrArg (fun f ↦ f.hom ((0 : W), z)) h)

/-- **Exactness in the middle**: a morphism `M ⟶ E` kills `M_0(u₀)` iff it factors through
`M ⟶ M_j(u)`. -/
theorem extIncl_comp_eq_zero_iff {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (f : extModule j hj u₀ u c ⟶ E) :
    extIncl j hj u₀ u c ≫ f = 0 ↔
      ∃ g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j ⟶ E,
        f = extProj j hj u₀ u c ≫ g := by
  constructor
  · intro hf
    have hf0 : f.hom (1, 0) = 0 := congrArg (fun g ↦ g.hom (1 : W)) hf
    obtain ⟨h0, h1, -, hφ1⟩ := (homExtEquiv hj E f).2
    have h1' : f.hom (0, 1) ∈ E.fil j := h1
    have hφ1' : E.phi j ⟨f.hom (0, 1), h1'⟩ = c • f.hom (1, 0) + u • f.hom (0, 1) := hφ1
    refine ⟨(homRankOneEquiv E u j).symm ⟨f.hom (0, 1), h1', ?_⟩, ?_⟩
    · rw [hφ1', hf0, smul_zero, zero_add]
    · refine hom_ext (LinearMap.ext fun (m : W × W) ↦ ?_)
      show f.hom m = m.2 • f.hom (0, 1)
      rw [extHom_apply hj f m, hf0, smul_zero, zero_add]
  · rintro ⟨g, rfl⟩
    rw [← Category.assoc, extIncl_comp_extProj, Limits.zero_comp]

end ext

/-! ## The count on the two periods -/

section count

variable {p : ℕ} [hp : Fact p.Prime]

/-- `Z^p = aZ + b` has a root in `O`: `ℚ̄_p` is algebraically closed, and a root with `‖z‖ > 1`
would have `‖z‖^p = ‖az + b‖ ≤ ‖z‖`. -/
theorem exists_root_integer (a b : 𝒪[PadicAlgCl p]) :
    ∃ z : 𝒪[PadicAlgCl p], z ^ p = a * z + b := by
  set P : (PadicAlgCl p)[X] := X ^ p - (C (a : PadicAlgCl p) * X + C (b : PadicAlgCl p))
  have hdeg : P.degree = p := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by rw [hdeg]; exact_mod_cast hp.out.ne_zero)
  have hz' : z ^ p = a * z + b := by
    simpa [P, sub_eq_zero] using hz
  have ha : ‖(a : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 a.2
  have hb : ‖(b : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 b.2
  have hz1 : ‖z‖ ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : ‖z‖ ^ p ≤ ‖z‖ := by
      rw [← norm_pow, hz']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hb.trans h.le))
      rw [norm_mul]
      calc ‖(a : PadicAlgCl p)‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ = ‖z‖ := one_mul _
    have h2 : ‖z‖ ^ 1 < ‖z‖ ^ p := pow_lt_pow_right₀ h hp.out.one_lt
    rw [pow_one] at h2
    exact (lt_irrefl _ (h2.trans_le h1))
  exact ⟨⟨z, Valued.integer.mem_iff.2 hz1⟩, Subtype.ext (by simpa using hz')⟩

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **The particular solution on the crystalline period**: for every `x₀` there is `x_j ∈ Fil^j`
with `φ_j x_j = c x₀ + u x_j`, namely `x_j = ϖ^j z` with `z^p = (−1)^j (u ϖ^j z + c x₀)`. -/
theorem exists_crisPart {j : ℕ} (hj : j < p) (u c : ZMod p) (x₀ : WildPeriod p) :
    ∃ y : WildPeriod p, ∃ h : y ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨y, h⟩ = c • x₀ + u • y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  obtain ⟨z, hz⟩ := exists_root_integer
    ((-1) ^ j * ((u.val : ℕ) : 𝒪[PadicAlgCl p]) * ϖ ^ j)
    ((-1) ^ j * ((c.val : ℕ) : 𝒪[PadicAlgCl p]) * x)
  have hxz : Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * z) =
      Ideal.Quotient.mk (pIdeal p) ϖ ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) z := by
    rw [Int.toNat_natCast, map_mul, map_pow]
  refine ⟨_, (crisPeriod_mem_fil hϖ).2 ⟨_, hxz.symm⟩, ?_⟩
  rw [crisPeriod_phi_eq hϖ (Int.natCast_nonneg j) (by exact_mod_cast hj) hxz]
  show ((-1) ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) z ^ p : WildPeriod p) =
    c • Ideal.Quotient.mk (pIdeal p) x + u • Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * z)
  rw [Algebra.smul_def, Algebra.smul_def, ← mk_natCast_val u, ← mk_natCast_val c, ← map_pow, hz,
    Int.toNat_natCast]
  simp only [map_mul, map_add, map_pow, map_neg, map_one]
  linear_combination
    (Ideal.Quotient.mk (pIdeal p) ((u.val : ℕ) : 𝒪[PadicAlgCl p]) *
        Ideal.Quotient.mk (pIdeal p) ϖ ^ j * Ideal.Quotient.mk (pIdeal p) z +
      Ideal.Quotient.mk (pIdeal p) ((c.val : ℕ) : 𝒪[PadicAlgCl p]) *
        Ideal.Quotient.mk (pIdeal p) x) * neg_one_pow_sq (WildPeriod p) j

/-- **Fontaine–Laffaille is exact in rank two on the crystalline period**: for `1 ≤ j ≤ p − 2`,
`u₀, u ∈ 𝔽_p^×` and every extension parameter `c`, `T*(M) = Hom(M, crisPeriod)` has exactly
`p²` elements. -/
theorem nat_card_hom_ext_cris {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (c : ZMod p) :
    Nat.card (extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) = p ^ 2 := by
  have hp2 := hp.out.two_le
  choose part hpart using fun x₀ ↦ exists_crisPart hϖ (j := j) (by omega) u c x₀
  have h0 := nat_card_sol_cris hϖ hu₀ (j := 0) (by omega)
  rw [Nat.cast_zero] at h0
  rw [Nat.card_congr ((homExtEquiv hj1 (crisPeriod hϖ)).trans
      (extSolEquivProd (crisPeriod hϖ) part hpart)), Nat.card_prod, h0,
    nat_card_sol_cris hϖ hu hj, sq]

/-- **Restriction to `M_0(u₀)` is onto on the crystalline period** (exactness on the right). -/
theorem exists_extIncl_comp_eq {j : ℕ} (hj1 : 1 ≤ j) (hj : j < p) {u₀ u c : ZMod p}
    (g : concentrated (0 : ZMod p) (u₀ • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) 0 ⟶
      crisPeriod hϖ) :
    ∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f = g := by
  obtain ⟨y, hy, hφy⟩ := exists_crisPart hϖ hj u c (g.hom 1)
  obtain ⟨h0, hφ0⟩ := (homRankOneEquiv _ u₀ 0 g).2
  refine ⟨(homExtEquiv hj1 (crisPeriod hϖ)).symm ⟨(g.hom 1, y), h0, hy, hφ0, hφy⟩, ?_⟩
  refine hom_ext (LinearMap.ext_ring ?_)
  show extLift (g.hom 1) y ((1 : ZMod p), (0 : ZMod p)) = g.hom 1
  exact (extLift_apply (g.hom 1) y ((1 : ZMod p), (0 : ZMod p))).trans
    (by simp; exact zero_smul _ _)

end count

/-! ## The wild period sees only the sub -/

section wild

variable {p : ℕ} [hp : Fact p.Prime] {π : 𝒪[PadicAlgCl p]}
  (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
include hπ

/-- On the wild period (`φ_j(Fil^j) ⊆ Fil^j`), a pair `(x₀, x_j)` for an extension with `c ≠ 0`
has `x₀ = 0`: `c x₀ = φ_j x_j − u x_j ∈ π^j (O/p)`, so `u₀ x₀ = x₀^p ∈ π^{jp}(O/p) = 0`. -/
theorem ext_wild_fst_eq_zero {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p} (hu₀ : u₀ ≠ 0)
    (hc : c ≠ 0) {x₀ xj : WildPeriod p} (h0 : x₀ ∈ (wildPeriod hπ).fil 0)
    (h1 : xj ∈ (wildPeriod hπ).fil j) (hφ0 : (wildPeriod hπ).phi 0 ⟨x₀, h0⟩ = u₀ • x₀)
    (hφ1 : (wildPeriod hπ).phi j ⟨xj, h1⟩ = c • x₀ + u • xj) : x₀ = 0 := by
  set P := Ideal.Quotient.mk (pIdeal p) π with hPdef
  have hP0 : P ^ (p - 1) = 0 := mk_pi_pow_eq_zero hπ
  obtain ⟨y, hy⟩ := (wildPeriod_mem_fil hπ).1 h1
  have e1 := wildPeriod_phi_eq hπ (Int.natCast_nonneg j) hy.symm h1
  have h2 : ((-1) ^ j * P ^ j * y ^ p : WildPeriod p) =
      algebraMap (ZMod p) (WildPeriod p) c * x₀ + algebraMap (ZMod p) (WildPeriod p) u * xj := by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    have := e1.symm.trans hφ1
    simp only [Int.toNat_natCast] at this
    exact this
  simp only [Int.toNat_natCast] at hy
  subst hy
  have hc' : algebraMap (ZMod p) (WildPeriod p) c⁻¹ * algebraMap (ZMod p) (WildPeriod p) c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hx : x₀ = P ^ j * (algebraMap (ZMod p) (WildPeriod p) c⁻¹ *
      ((-1) ^ j * y ^ p - algebraMap (ZMod p) (WildPeriod p) u * y)) := by
    linear_combination (-algebraMap (ZMod p) (WildPeriod p) c⁻¹) * h2 - x₀ * hc'
  have hjp : p - 1 ≤ j * p := (Nat.sub_le p 1).trans (Nat.le_mul_of_pos_left p hj1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjp
  have hxp : x₀ ^ p = 0 := by
    rw [hx, mul_pow, ← pow_mul, hk, pow_add, hP0, zero_mul, zero_mul]
  have e0 := wildPeriod_phi_eq hπ (le_refl (0 : ℤ)) (x := x₀) (z := x₀) (by simp) h0
  have h3 : (x₀ ^ p : WildPeriod p) = algebraMap (ZMod p) (WildPeriod p) u₀ * x₀ := by
    rw [← Algebra.smul_def]
    have := e0.symm.trans hφ0
    simp only [Int.toNat_zero, pow_zero, one_mul] at this
    exact this
  have h4 : algebraMap (ZMod p) (WildPeriod p) u₀ * x₀ = 0 := h3.symm.trans hxp
  calc x₀ = algebraMap (ZMod p) (WildPeriod p) u₀⁻¹ *
        (algebraMap (ZMod p) (WildPeriod p) u₀ * x₀) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu₀, map_one, one_mul]
    _ = 0 := by rw [h4, mul_zero]

/-- On the wild period the pairs of `homExtEquiv` are the rank-one solutions for `(j, u)`. -/
noncomputable def extWildSolEquiv {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p} (hu₀ : u₀ ≠ 0)
    (hc : c ≠ 0) :
    {x : wildPeriod hπ × wildPeriod hπ // ∃ h0 : x.1 ∈ (wildPeriod hπ).fil 0,
        ∃ h1 : x.2 ∈ (wildPeriod hπ).fil j, (wildPeriod hπ).phi 0 ⟨x.1, h0⟩ = u₀ • x.1 ∧
          (wildPeriod hπ).phi j ⟨x.2, h1⟩ = c • x.1 + u • x.2} ≃
      {x : wildPeriod hπ // ∃ hx : x ∈ (wildPeriod hπ).fil (j : ℤ),
        (wildPeriod hπ).phi j ⟨x, hx⟩ = u • x} where
  toFun x := ⟨x.1.2, by
    obtain ⟨h0, h1, hφ0, hφ1⟩ := x.2
    refine ⟨h1, ?_⟩
    have hx0 : x.1.1 = (0 : wildPeriod hπ) := ext_wild_fst_eq_zero hπ hj1 hu₀ hc h0 h1 hφ0 hφ1
    rw [hφ1, hx0, smul_zero, zero_add]⟩
  invFun y := ⟨(0, y.1), by
    obtain ⟨h1, hφ1⟩ := y.2
    refine ⟨zero_mem _, h1, ?_, ?_⟩
    · rw [smul_zero]
      exact map_zero ((wildPeriod hπ).phi 0)
    · rw [hφ1, smul_zero, zero_add]⟩
  left_inv x := by
    obtain ⟨h0, h1, hφ0, hφ1⟩ := x.2
    exact Subtype.ext (Prod.ext (ext_wild_fst_eq_zero hπ hj1 hu₀ hc h0 h1 hφ0 hφ1).symm rfl)
  right_inv y := rfl

/-- **On the wild period the non-split extension has only `p` morphisms**: for `c ≠ 0`,
`1 ≤ j ≤ p − 2` and `u₀, u ≠ 0`, `#Hom(M, O/p) = p`, so `T*` is not exact there; compare
`nat_card_hom_ext_cris`. -/
theorem nat_card_hom_ext_wild {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    Nat.card (extModule j hj1 u₀ u c ⟶ wildPeriod hπ) = p := by
  rw [Nat.card_congr ((homExtEquiv hj1 (wildPeriod hπ)).trans
      ((extWildSolEquiv hπ hj1 hu₀ hc).trans (homRankOneEquiv (wildPeriod hπ) u j).symm)),
    nat_card_hom_rankOne_wild hπ hu hj]

end wild

end TauTrack.FontaineLaffaille
