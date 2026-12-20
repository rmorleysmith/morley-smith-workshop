module

public import TauTrack.MassFormula.ResidueAlgebra
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The local count without per-level data

Let `O` be an order of `B = ℍ[ℚ, c₁, 0, c₃]` and `ℓ` a prime such that `O/ℓO` has matrix units
`e, u, v` (`Residue.MatrixUnits`; at a maximal order of `B_{p,∞}` they exist for every `ℓ ≠ p`,
`Residue.exists_matrixUnits_of_glue`).

* `MatrixUnits.relIndex_eq_sq`: **for `O`-stable lattices `L ⊆ K` with `ℓK ⊆ L`, the index
  `[K : L]` is the square of `[L + eK : L]`.** The map `k ↦ uk` induces `K/(L + eK) ≅ (L + eK)/L`,
  and `K = (L + eK) + v(L + eK)`; this is the Morita equivalence between `M₂(𝔽_ℓ)`-modules and
  `𝔽_ℓ`-vector spaces, `M ↦ eM`.
* `MatrixUnits.encard_planes_le`: **over an `O`-stable lattice `L` with `[ℓ⁻¹L : L] = ℓ⁴` there are
  at most `ℓ + 1` `O`-stable `K` with `ℓK ⊆ L` and `[K : L] = ℓ²`.** `K ↦ L + eK` is injective, and
  its values are the lines of the plane `(L + e ℓ⁻¹L)/L` over `𝔽_ℓ`, which number `ℓ + 1`
  (`encard_lines_le`, Mathlib's `Projectivization.card_of_finrank_two`). For `L = O` these are the
  `ℓ + 1` left ideals of `M₂(𝔽_ℓ)` of dimension `2`.
* `MatrixUnits.overModules_odd`: there is no `O`-stable `K ⊇ O` of index `ℓ^(2a+1)`.
* `MatrixUnits.encard_overModules_le`: **at most `σ₁(ℓ^a) = 1 + ℓ + ⋯ + ℓ^a` `O`-stable `K ⊇ O`
  of index `ℓ^(2a)`.** Split them by whether `K ⊇ ℓ⁻¹O`. Those that do are `ℓ⁻¹K'` with `K'` of
  index `ℓ^(2a−4)`. Those that do not (`cyc a`) map by `K ↦ O + ℓK` to `cyc (a − 1)`, and `K` is
  one of the `ℓ + 1` planes over `O + ℓK` other than `ℓ⁻¹O + (O + ℓK)`; so
  `#cyc a ≤ (ℓ + 1) ℓ^(a−1)`. In the language of the Bruhat–Tits tree of `PGL₂(ℚ_ℓ)` these are the
  vertices at distance `a` from the root (each has `ℓ` children), and `σ₁(ℓ^a)` counts the vertices
  at distance `a, a − 2, a − 4, …`.
* `encard_overModules_sq_le_of_glue`, `overModules_odd_of_glue`: **for a maximal order of
  `B_{q,∞}` given by a gluing (`QuatGlue`), at every prime `ℓ ≠ q` and every `a`,
  `#{K ⊇ O stable : [K : O] = ℓ^(2a)} ≤ σ₁(ℓ^a)` and there is none of index `ℓ^(2a+1)`**, with no
  per-level data.

Classical (recalled): M. Eichler (1955); F. Bruhat and J. Tits (1972); J.-P. Serre, *Trees*
(1980), ch. II.1; J. Voight, *Quaternion Algebras*, §17.4, §41.2 and §42.2. No novelty is claimed.
-/

@[expose] public section

open Quaternion
open scoped ArithmeticFunction.sigma

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem
open Residue

/-! ## Lines in a plane over `𝔽_ℓ` -/

/-- **A group of order `ℓ²` killed by `ℓ` has at most `ℓ + 1` subgroups of order `ℓ`**, in the form
of intermediate subgroups `L ≤ J ≤ E`. -/
theorem encard_lines_le {G : Type*} [AddCommGroup G] {L E : AddSubgroup G}
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓE : ∀ x ∈ E, ℓ • x ∈ L) (hE : L.relIndex E = ℓ ^ 2) :
    {J : AddSubgroup G | L ≤ J ∧ J ≤ E ∧ L.relIndex J = ℓ}.encard ≤ ℓ + 1 := by
  have := Fact.mk hℓ
  set L' := L.addSubgroupOf E
  have hL' : ∀ x : E, ℓ • x ∈ L' := fun x ↦ by
    rw [AddSubgroup.mem_addSubgroupOf]
    exact hℓE x x.2
  have _ : Module (ZMod ℓ) (E ⧸ L') := QuotientAddGroup.zmodModule hL'
  have hcardV : Nat.card (E ⧸ L') = ℓ ^ 2 := hE
  have : Finite (E ⧸ L') :=
    Nat.finite_of_card_ne_zero (by rw [hcardV]; exact pow_ne_zero 2 hℓ.ne_zero)
  have hrank : Module.finrank (ZMod ℓ) (E ⧸ L') = 2 := by
    have h := @Module.natCard_eq_pow_finrank (ZMod ℓ) (E ⧸ L') _ _ _ Module.Finite.of_finite
    rw [hcardV, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hℓ.two_le h).symm
  set mk := QuotientAddGroup.mk' L'
  have hk : ∀ {J : AddSubgroup G}, L ≤ J → mk.ker ≤ J.addSubgroupOf E := fun hLJ x hx ↦ by
    rw [QuotientAddGroup.ker_mk'] at hx
    rw [AddSubgroup.mem_addSubgroupOf] at hx ⊢
    exact hLJ hx
  let f : AddSubgroup G → Submodule (ZMod ℓ) (E ⧸ L') := fun J ↦
    AddSubgroup.toZModSubmodule ℓ ((J.addSubgroupOf E).map mk)
  have hmaps : Set.MapsTo f {J | L ≤ J ∧ J ≤ E ∧ L.relIndex J = ℓ}
      {W : Submodule (ZMod ℓ) (E ⧸ L') | Module.finrank (ZMod ℓ) ↥W = 1} := by
    rintro J ⟨hLJ, hJE, hJ⟩
    have hJE' : J.relIndex E = ℓ := by
      have := AddSubgroup.relIndex_mul_relIndex L J E hLJ hJE
      rw [hJ, hE] at this
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos (by rw [this]; ring)
    have hidx : ((J.addSubgroupOf E).map mk).index = ℓ := by
      rw [AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective _) (hk hLJ)]
      exact hJE'
    have hcardW : Nat.card ((J.addSubgroupOf E).map mk) = ℓ := by
      have := AddSubgroup.card_mul_index ((J.addSubgroupOf E).map mk)
      rw [hidx, hcardV] at this
      exact Nat.eq_of_mul_eq_mul_right hℓ.pos (by rw [this]; ring)
    show Module.finrank (ZMod ℓ) ↥(f J) = 1
    have h := @Module.natCard_eq_pow_finrank (ZMod ℓ) ↥(f J) _ _ _ Module.Finite.of_finite
    have hc : Nat.card ↥(f J) = ℓ := hcardW
    rw [hc, Nat.card_zmod] at h
    exact Nat.pow_right_injective hℓ.two_le (h.symm.trans (pow_one ℓ).symm)
  have hinj : Set.InjOn f {J | L ≤ J ∧ J ≤ E ∧ L.relIndex J = ℓ} := by
    rintro J ⟨hLJ, hJE, -⟩ J' ⟨hLJ', hJE', -⟩ h
    have h1 := (AddSubgroup.toZModSubmodule ℓ).injective h
    have h2 := congrArg (AddSubgroup.comap mk) h1
    rw [AddSubgroup.comap_map_eq_self (hk hLJ), AddSubgroup.comap_map_eq_self (hk hLJ'),
      AddSubgroup.addSubgroupOf_inj, inf_of_le_left hJE, inf_of_le_left hJE'] at h2
    exact h2
  refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
  have hP := Projectivization.card_of_finrank_two (ZMod ℓ) (E ⧸ L') hrank
  rw [Nat.card_zmod] at hP
  have e := Nat.card_congr (Projectivization.equivSubmodule (ZMod ℓ) (E ⧸ L'))
  rw [hP] at e
  have : Finite {W : Submodule (ZMod ℓ) (E ⧸ L') // Module.finrank (ZMod ℓ) ↥W = 1} :=
    Nat.finite_of_card_ne_zero (by rw [← e]; omega)
  rw [Set.encard, ENat.card_eq_coe_natCard]
  have e' : Nat.card {W : Submodule (ZMod ℓ) (E ⧸ L') | Module.finrank (ZMod ℓ) ↥W = 1} =
      ℓ + 1 := e.symm
  rw [e']
  push_cast
  rfl

/-! ## The square lemma and the planes over a lattice -/

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]} {ℓ : ℕ}

/-- A congruence modulo `ℓO` acts trivially on `K/L` when `ℓK ⊆ L`. -/
theorem mul_sub_mem_of_toRes_eq {a b : O} (h : toRes O ℓ a = toRes O ℓ b)
    {K L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : IsStable O L) (hKL : ∀ k ∈ K, ℓ • k ∈ L)
    {k : ℍ[ℚ, c₁, 0, c₃]} (hk : k ∈ K) :
    (a : ℍ[ℚ, c₁, 0, c₃]) * k - (b : ℍ[ℚ, c₁, 0, c₃]) * k ∈ L := by
  obtain ⟨y, hy⟩ := toRes_eq_iff.mp h
  have e : (a : ℍ[ℚ, c₁, 0, c₃]) * k - (b : ℍ[ℚ, c₁, 0, c₃]) * k =
      (y : ℍ[ℚ, c₁, 0, c₃]) * (ℓ • k) := by
    rw [← sub_mul, ← AddSubgroupClass.coe_sub, hy, Subring.coe_mul, Subring.coe_natCast,
      Nat.cast_comm, mul_assoc, nsmul_eq_mul]
  rw [e]
  exact hL _ y.2 _ (hKL k hk)

/-- **The planes over `L`**: `O`-stable `K ⊇ L` with `ℓK ⊆ L` and `[K : L] = ℓ²`. -/
def planes (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {K | IsStable O K ∧ L ≤ K ∧ (∀ k ∈ K, ℓ • k ∈ L) ∧ L.relIndex K = ℓ ^ 2}

namespace Residue.MatrixUnits

variable (M : MatrixUnits O ℓ)

/-- `L + eK`. -/
def phi (L K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  L ⊔ K.map (AddMonoidHom.mulLeft (M.e : ℍ[ℚ, c₁, 0, c₃]))

theorem phi_mono (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) {K K' : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (h : K ≤ K') : M.phi L K ≤ M.phi L K' :=
  sup_le_sup_left (AddSubgroup.map_mono h) _

section Square

variable {L K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : IsStable O L) (hK : IsStable O K)
  (hLK : L ≤ K) (hkill : ∀ k ∈ K, ℓ • k ∈ L)
include hL hkill

/-- `k ≡ ek + v(uk)` modulo `L`. -/
theorem decomp {k : ℍ[ℚ, c₁, 0, c₃]} (hk : k ∈ K) :
    k - ((M.e : ℍ[ℚ, c₁, 0, c₃]) * k +
      (M.v : ℍ[ℚ, c₁, 0, c₃]) * ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k)) ∈ L := by
  have h1 : toRes O ℓ 1 = toRes O ℓ (M.e + M.v * M.u) := by
    rw [map_add, M.vu, map_one]
    abel
  have := mul_sub_mem_of_toRes_eq h1 hL hkill hk
  rwa [Subring.coe_one, one_mul, Subring.coe_add, Subring.coe_mul, add_mul, mul_assoc] at this

include hK in
theorem mul_u_mem_phi {k : ℍ[ℚ, c₁, 0, c₃]} (hk : k ∈ K) :
    (M.u : ℍ[ℚ, c₁, 0, c₃]) * k ∈ M.phi L K := by
  have h := mul_sub_mem_of_toRes_eq M.eu.symm hL hkill hk
  rw [Subring.coe_mul] at h
  have e : (M.u : ℍ[ℚ, c₁, 0, c₃]) * k = (M.e : ℍ[ℚ, c₁, 0, c₃]) * ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k) -
      ((M.e : ℍ[ℚ, c₁, 0, c₃]) * M.u * k - (M.u : ℍ[ℚ, c₁, 0, c₃]) * k) := by
    rw [mul_assoc]; abel
  rw [e]
  refine AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_right ⟨_, hK _ M.u.2 _ hk, rfl⟩) ?_
  exact AddSubgroup.mem_sup_left (by rw [← neg_sub]; exact L.neg_mem h)

/-- **The kernel of `k ↦ uk` modulo `L` is `L + eK`.** -/
theorem mul_u_mem_iff {k : ℍ[ℚ, c₁, 0, c₃]} (hk : k ∈ K) :
    (M.u : ℍ[ℚ, c₁, 0, c₃]) * k ∈ L ↔ k ∈ M.phi L K := by
  constructor
  · intro h
    have hd := M.decomp hL hkill hk
    have e : k = (k - ((M.e : ℍ[ℚ, c₁, 0, c₃]) * k + (M.v : ℍ[ℚ, c₁, 0, c₃]) *
        ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k))) + (M.v : ℍ[ℚ, c₁, 0, c₃]) * ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k) +
        (M.e : ℍ[ℚ, c₁, 0, c₃]) * k := by abel
    rw [e]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (L.add_mem hd (hL _ M.v.2 _ h)))
      (AddSubgroup.mem_sup_right ⟨k, hk, rfl⟩)
  · intro h
    obtain ⟨l, hl, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp h
    obtain ⟨k', hk', rfl⟩ := AddSubgroup.mem_map.mp hz
    rw [mul_add]
    refine L.add_mem (hL _ M.u.2 _ hl) ?_
    have h0 : toRes O ℓ (M.u * M.e) = toRes O ℓ 0 := by rw [M.ue, map_zero]
    have := mul_sub_mem_of_toRes_eq h0 hL hkill hk'
    rwa [Subring.coe_zero, zero_mul, sub_zero, Subring.coe_mul, mul_assoc] at this

include hK in
/-- **`k ↦ uk` maps `K` onto `(L + eK)/L`.** -/
theorem exists_mul_u {z : ℍ[ℚ, c₁, 0, c₃]} (hz : z ∈ M.phi L K) :
    ∃ k ∈ K, (M.u : ℍ[ℚ, c₁, 0, c₃]) * k - z ∈ L := by
  obtain ⟨l, hl, z', hz', rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨k', hk', rfl⟩ := AddSubgroup.mem_map.mp hz'
  set ek : ℍ[ℚ, c₁, 0, c₃] := (M.e : ℍ[ℚ, c₁, 0, c₃]) * k'
  have hek : ek ∈ K := hK _ M.e.2 _ hk'
  refine ⟨(M.v : ℍ[ℚ, c₁, 0, c₃]) * ek, hK _ M.v.2 _ hek, ?_⟩
  have h1 := mul_sub_mem_of_toRes_eq M.uv hL hkill hek
  have h2 := mul_sub_mem_of_toRes_eq M.ee hL hkill hk'
  rw [Subring.coe_mul] at h1 h2
  have e : (M.u : ℍ[ℚ, c₁, 0, c₃]) * ((M.v : ℍ[ℚ, c₁, 0, c₃]) * ek) -
      (l + (AddMonoidHom.mulLeft (M.e : ℍ[ℚ, c₁, 0, c₃])) k') =
      ((M.u : ℍ[ℚ, c₁, 0, c₃]) * M.v * ek - (M.e : ℍ[ℚ, c₁, 0, c₃]) * ek) +
      ((M.e : ℍ[ℚ, c₁, 0, c₃]) * M.e * k' - (M.e : ℍ[ℚ, c₁, 0, c₃]) * k') - l := by
    simp only [ek, AddMonoidHom.coe_mulLeft, mul_assoc]
    abel
  rw [e]
  exact L.sub_mem (L.add_mem h1 h2) hl

omit hL hkill in
include hK hLK in
theorem phi_le : M.phi L K ≤ K :=
  sup_le hLK fun _ hz ↦ by
    obtain ⟨k, hk, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact hK _ M.e.2 _ hk

include hK hLK in
/-- **`K = (L + eK) + v(L + eK)`**: `K` is determined by `L + eK`. -/
theorem eq_sup_phi :
    K = M.phi L K ⊔ (M.phi L K).map (AddMonoidHom.mulLeft (M.v : ℍ[ℚ, c₁, 0, c₃])) := by
  refine le_antisymm (fun k hk ↦ ?_) (sup_le (M.phi_le hK hLK) fun _ hz ↦ ?_)
  · have hd := M.decomp hL hkill hk
    have e : k = (k - ((M.e : ℍ[ℚ, c₁, 0, c₃]) * k + (M.v : ℍ[ℚ, c₁, 0, c₃]) *
        ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k))) + (M.e : ℍ[ℚ, c₁, 0, c₃]) * k +
        (M.v : ℍ[ℚ, c₁, 0, c₃]) * ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k) := by abel
    rw [e]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left hd) (AddSubgroup.mem_sup_right ⟨k, hk, rfl⟩)))
      (AddSubgroup.mem_sup_right ⟨_, M.mul_u_mem_phi hL hK hkill hk, rfl⟩)
  · obtain ⟨z, hz', rfl⟩ := AddSubgroup.mem_map.mp hz
    exact hK _ M.v.2 _ (M.phi_le hK hLK hz')

include hK in
/-- **`[K : L + eK] = [L + eK : L]`**, by `k ↦ uk`. -/
theorem relIndex_phi : (M.phi L K).relIndex K = L.relIndex (M.phi L K) := by
  set P := M.phi L K
  let α : K →+ P ⧸ L.addSubgroupOf P :=
    { toFun := fun k ↦ QuotientAddGroup.mk ⟨_, M.mul_u_mem_phi hL hK hkill k.2⟩
      map_zero' := by
        rw [← QuotientAddGroup.mk_zero]
        congr 1
        exact Subtype.ext (by simp)
      map_add' := fun k k' ↦ by
        rw [← QuotientAddGroup.mk_add]
        congr 1
        exact Subtype.ext (by simp [mul_add]) }
  have hker : α.ker = P.addSubgroupOf K := by
    ext k
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    show (QuotientAddGroup.mk _ : P ⧸ L.addSubgroupOf P) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact M.mul_u_mem_iff hL hkill k.2
  have hsurj : Function.Surjective α := by
    rintro x
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      obtain ⟨k, hk, hkz⟩ := M.exists_mul_u hL hK hkill z.2
      refine ⟨⟨k, hk⟩, ?_⟩
      show (QuotientAddGroup.mk _ : P ⧸ L.addSubgroupOf P) = QuotientAddGroup.mk z
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have : -((M.u : ℍ[ℚ, c₁, 0, c₃]) * k) + z = -((M.u : ℍ[ℚ, c₁, 0, c₃]) * k - z) := by abel
      simpa [this] using L.neg_mem hkz
  have h := AddSubgroup.index_ker α
  rw [hker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top] at h
  exact h

include hK hLK in
/-- **The square lemma**: `[K : L] = [L + eK : L]²`. -/
theorem relIndex_eq_sq : L.relIndex K = L.relIndex (M.phi L K) ^ 2 := by
  rw [← AddSubgroup.relIndex_mul_relIndex L (M.phi L K) K le_sup_left
    (M.phi_le hK hLK), M.relIndex_phi hL hK hkill, sq]

end Square

include M in
/-- **At most `ℓ + 1` planes over `L`**, when `[ℓ⁻¹L : L] = ℓ⁴`. -/
theorem encard_planes_le (hℓ : ℓ.Prime) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : IsStable O L)
    (hH : L.relIndex (rmul L (invQ ℓ)) = ℓ ^ 4) : (planes O ℓ L).encard ≤ ℓ + 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  set H := rmul L (invQ ℓ)
  have hmemH : ∀ x, x ∈ H ↔ ℓ • x ∈ L := fun x ↦ mem_rmul_inv hℓ.ne_zero
  have hHst : IsStable O H := rmul_left_mul hL _
  have hLH : L ≤ H := fun x hx ↦ (hmemH x).mpr (L.nsmul_mem hx ℓ)
  have hHk : ∀ x ∈ H, ℓ • x ∈ L := fun x hx ↦ (hmemH x).mp hx
  set E := M.phi L H
  have hEH : E ≤ H := M.phi_le hHst hLH
  have hE : L.relIndex E = ℓ ^ 2 := by
    have h := M.relIndex_eq_sq hL hHst hLH hHk
    rw [hH, show ℓ ^ 4 = (ℓ ^ 2) ^ 2 by ring] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  have hmaps : Set.MapsTo (M.phi L) (planes O ℓ L)
      {J | L ≤ J ∧ J ≤ E ∧ L.relIndex J = ℓ} := by
    rintro K ⟨hK, hLK, hkill, hidx⟩
    refine ⟨le_sup_left, M.phi_mono L fun x hx ↦ (hmemH x).mpr (hkill x hx), ?_⟩
    have h := M.relIndex_eq_sq hL hK hLK hkill
    rw [hidx] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  have hinj : Set.InjOn (M.phi L) (planes O ℓ L) := by
    rintro K ⟨hK, hLK, hkill, -⟩ K' ⟨hK', hLK', hkill', -⟩ h
    rw [M.eq_sup_phi hL hK hLK hkill, M.eq_sup_phi hL hK' hLK' hkill', h]
  exact (Set.encard_le_encard_of_injOn hmaps hinj).trans
    (encard_lines_le hℓ (fun x hx ↦ hHk x (hEH hx)) hE)

end Residue.MatrixUnits

/-! ## Counting by fibres -/

/-- If `f` maps `s` into `t` with fibres of at most `m` points, then `#s ≤ #t · m`. -/
theorem encard_le_mul_of_fibres {α β : Type*} {s : Set α} {t : Set β} (f : α → β)
    (hf : Set.MapsTo f s t) {m : ℕ} (hfib : ∀ b ∈ t, {a ∈ s | f a = b}.encard ≤ m) :
    s.encard ≤ t.encard * m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have h0 : {a' ∈ s | f a' = f a}.encard = 0 := by
        have := hfib (f a) (hf ha)
        rwa [Nat.cast_zero, nonpos_iff_eq_zero] at this
      rw [Set.encard_eq_zero] at h0
      exact (Set.eq_empty_iff_forall_notMem.mp h0 a) ⟨ha, rfl⟩
    simp [hs]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hg : ∀ b, ∃ g : α → Fin m, b ∈ t → Set.InjOn g {a ∈ s | f a = b} := by
      intro b
      by_cases hb : b ∈ t
      · have hfin : {a ∈ s | f a = b}.Finite := Set.finite_of_encard_le_coe (hfib b hb)
        obtain ⟨g, -, hinj⟩ := hfin.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin m)))
          (by simpa [Set.encard_univ] using hfib b hb)
        exact ⟨g, fun _ ↦ hinj⟩
      · exact ⟨fun _ ↦ ⟨0, hm⟩, fun h ↦ absurd h hb⟩
    choose g hg using hg
    have hmaps : Set.MapsTo (fun a ↦ (f a, g (f a) a)) s (t ×ˢ (Set.univ : Set (Fin m))) :=
      fun a ha ↦ ⟨hf ha, Set.mem_univ _⟩
    have hinj : Set.InjOn (fun a ↦ (f a, g (f a) a)) s := by
      intro a ha a' ha' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h1] at h2
      exact hg (f a) (hf ha) ⟨ha, rfl⟩ ⟨ha', h1.symm⟩ h2
    refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
    rw [Set.encard_prod]
    simp [Set.encard_univ]

/-! ## `ℓ⁻¹ L` -/

theorem natCast_mul_invQ (hℓ : ℓ ≠ 0) : (ℓ : ℍ[ℚ, c₁, 0, c₃]) * invQ ℓ = 1 := by
  rw [← QuaternionAlgebra.coe_natCast, ← QuaternionAlgebra.coe_mul,
    mul_inv_cancel₀ (by exact_mod_cast hℓ), QuaternionAlgebra.coe_one]

theorem rmul_natCast_rmul_inv (hℓ : ℓ ≠ 0) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    rmul (rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])) (invQ ℓ) = K := by
  rw [rmul_rmul, natCast_mul_invQ hℓ, rmul_one]

theorem le_rmul_inv (hℓ : ℓ ≠ 0) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : K ≤ rmul K (invQ ℓ) :=
  fun _ hx ↦ (mem_rmul_inv hℓ).mpr (K.nsmul_mem hx ℓ)

theorem isStable_sup {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hA : IsStable O A) (hB : IsStable O B) :
    IsStable O (A ⊔ B) := by
  intro o ho z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [mul_add]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hA o ho x hx))
    (AddSubgroup.mem_sup_right (hB o ho y hy))

theorem nsmul_mem_addL {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (ℓ : ℕ) {k : ℍ[ℚ, c₁, 0, c₃]}
    (hk : k ∈ K) : ℓ • k ∈ addL O ℓ K :=
  AddSubgroup.mem_sup_right (by rw [← mul_natCast_eq]; exact mul_mem_rmul hk _)

/-- **`[ℓ⁻¹L : L] = ℓ⁴`** for every lattice `L ⊇ O` of finite index, from `[ℓ⁻¹O : O] = ℓ⁴`. -/
theorem relIndex_rmul_inv_of_le (hℓ : ℓ ≠ 0)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4)
    {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hOL : O.toAddSubgroup ≤ L)
    (hL0 : O.toAddSubgroup.relIndex L ≠ 0) : L.relIndex (rmul L (invQ ℓ)) = ℓ ^ 4 := by
  have hinj : Function.Injective (AddMonoidHom.mulRight (invQ ℓ : ℍ[ℚ, c₁, 0, c₃])) := by
    intro x y h
    have h' : x * invQ ℓ = y * invQ ℓ := h
    have := congrArg (· * (ℓ : ℍ[ℚ, c₁, 0, c₃])) h'
    simpa only [mul_assoc, invQ_mul hℓ, mul_one] using this
  have hmap : (rmul O.toAddSubgroup (invQ ℓ)).relIndex (rmul L (invQ ℓ)) =
      O.toAddSubgroup.relIndex L :=
    AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup L hinj
  have e1 := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup L (rmul L (invQ ℓ)) hOL
    (le_rmul_inv hℓ L)
  have e2 := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup (rmul O.toAddSubgroup (invQ ℓ))
    (rmul L (invQ ℓ)) (le_rmul_inv hℓ _) (AddSubgroup.map_mono hOL)
  rw [h4, hmap, ← e1] at e2
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hL0) (by rw [← e2]; ring))

/-- If `ℓK ⊆ L ⊆ K` and `[K : L] = [ℓ⁻¹L : L]`, then `K = ℓ⁻¹L`. -/
theorem eq_rmul_inv_of_relIndex (hℓ : ℓ ≠ 0) {L K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hLK : L ≤ K)
    (hkill : ∀ k ∈ K, ℓ • k ∈ L) (h4L : L.relIndex (rmul L (invQ ℓ)) = ℓ ^ 4)
    (h : L.relIndex K = ℓ ^ 4) : K = rmul L (invQ ℓ) := by
  have hKH : K ≤ rmul L (invQ ℓ) := fun x hx ↦ (mem_rmul_inv hℓ).mpr (hkill x hx)
  have e := AddSubgroup.relIndex_mul_relIndex L K _ hLK hKH
  rw [h, h4L] at e
  have : K.relIndex (rmul L (invQ ℓ)) = 1 :=
    (Nat.mul_eq_left (pow_ne_zero 4 hℓ)).mp e
  exact le_antisymm hKH (AddSubgroup.relIndex_eq_one.mp this)

/-- **`ℓ⁻¹O ⊆ K` makes `ℓK` an over-lattice of `O` of index `[K : O]/ℓ⁴`.** -/
theorem rmul_natCast_mem (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {j : ℕ} (hK : K ∈ overModules O (ℓ ^ j))
    (hH : rmul O.toAddSubgroup (invQ ℓ) ≤ K) :
    ∃ i, j = i + 4 ∧ rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ∈ overModules O (ℓ ^ i) := by
  set K' := rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])
  have hOK' : O.toAddSubgroup ≤ K' := fun x hx ↦ by
    refine mem_rmul.mpr ⟨x * invQ ℓ, hH (mul_mem_rmul hx _), ?_⟩
    rw [mul_assoc, invQ_mul hℓ.ne_zero, mul_one]
  have hK'st : IsStable O K' := rmul_left_mul hK.2.1 _
  have hprod := AddSubgroup.relIndex_mul_relIndex _ _ _ hOK' (rmul_natCast_le (K := K) ℓ)
  rw [hK.2.2] at hprod
  have hOK'0 : O.toAddSubgroup.relIndex K' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero j hℓ.ne_zero hprod.symm
  have h4K' := relIndex_rmul_inv_of_le hℓ.ne_zero h4 hOK' hOK'0
  rw [rmul_natCast_rmul_inv hℓ.ne_zero] at h4K'
  rw [h4K'] at hprod
  obtain ⟨i, -, hiK⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro _ hprod)
  rw [hiK, ← pow_add] at hprod
  exact ⟨i, (Nat.pow_right_injective hℓ.two_le hprod).symm, hOK', hK'st, hiK⟩

/-- **The over-lattices of index `ℓ^(2a)` not containing `ℓ⁻¹O`.** -/
def cyc (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ a : ℕ) : Set (AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :=
  {K | K ∈ overModules O (ℓ ^ (2 * a)) ∧ ¬ rmul O.toAddSubgroup (invQ ℓ) ≤ K}

namespace Residue.MatrixUnits

variable (M : MatrixUnits O ℓ)
include M

/-- **The index over an `O`-stable `L` of a lattice `K` with `ℓK ⊆ L ⊆ K` is `1`, `ℓ²` or
`ℓ⁴`.** -/
theorem relIndex_cases (hℓ : ℓ.Prime) {L K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : IsStable O L)
    (hK : IsStable O K) (hLK : L ≤ K) (hkill : ∀ k ∈ K, ℓ • k ∈ L)
    (h4L : L.relIndex (rmul L (invQ ℓ)) = ℓ ^ 4) : ∃ t ≤ 2, L.relIndex K = ℓ ^ (2 * t) := by
  have hKH : K ≤ rmul L (invQ ℓ) := fun x hx ↦ (mem_rmul_inv hℓ.ne_zero).mpr (hkill x hx)
  have hdvd : L.relIndex K ∣ ℓ ^ 4 := by
    rw [← h4L, ← AddSubgroup.relIndex_mul_relIndex L K _ hLK hKH]
    exact dvd_mul_right _ _
  obtain ⟨i, hi, hri⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  have hsq := M.relIndex_eq_sq hL hK hLK hkill
  have hs : L.relIndex (M.phi L K) ∣ ℓ ^ i := by
    rw [← hri, hsq]
    exact dvd_pow_self _ two_ne_zero
  obtain ⟨t, -, hst⟩ := (Nat.dvd_prime_pow hℓ).mp hs
  rw [hst, ← pow_mul] at hsq
  have hit : i = t * 2 := Nat.pow_right_injective hℓ.two_le (hri.symm.trans hsq)
  exact ⟨t, by omega, by rw [hri, hit, mul_comm]⟩

/-- **Descent** `K ↦ O + ℓK`: one or two steps down the tree. -/
theorem descent (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {j : ℕ} (hK : K ∈ overModules O (ℓ ^ j)) (hj : j ≠ 0) :
    ∃ i t, j = i + 2 * t ∧ 1 ≤ t ∧ t ≤ 2 ∧ addL O ℓ K ∈ overModules O (ℓ ^ i) ∧
      (addL O ℓ K).relIndex K = ℓ ^ (2 * t) := by
  have hKst : IsStable O K := hK.2.1
  have hLst : IsStable O (addL O ℓ K) := isStable_addL hKst ℓ
  have hprod := relIndex_addL hK ℓ
  have hOL0 : O.toAddSubgroup.relIndex (addL O ℓ K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero j hℓ.ne_zero hprod.symm
  have h4L := relIndex_rmul_inv_of_le hℓ.ne_zero h4 le_sup_left hOL0
  obtain ⟨t, ht2, ht⟩ := M.relIndex_cases hℓ hLst hKst (addL_le hK.1 ℓ)
    (fun k hk ↦ nsmul_mem_addL ℓ hk) h4L
  have ht1 : t ≠ 0 := by
    rintro rfl
    exact relIndex_addL_ne_one hK (Nat.one_lt_pow hj hℓ.one_lt).ne'
      (by rw [ht, mul_zero, pow_zero])
  obtain ⟨i, -, hiL⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro _ hprod)
  rw [hiL, ht, ← pow_add] at hprod
  have hj' : i + 2 * t = j := Nat.pow_right_injective hℓ.two_le hprod
  exact ⟨i, t, hj'.symm, by omega, ht2, ⟨le_sup_left, hLst, hiL⟩, ht⟩

/-- **Every index `[K : O]` that is a power of `ℓ` is an even power.** -/
theorem even_of_mem (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) (j : ℕ) :
    ∀ {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}, K ∈ overModules O (ℓ ^ j) → Even j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro K hK
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, rfl⟩
  obtain ⟨i, t, rfl, ht1, -, hL, -⟩ := M.descent hℓ h4 hK hj.ne'
  exact (ih i (by omega) hL).add (even_two_mul t)

/-- **No `O`-stable over-lattice of index `ℓ^(2a+1)`.** -/
theorem overModules_odd (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) (a : ℕ) :
    overModules O (ℓ ^ (2 * a + 1)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
  obtain ⟨r, hr⟩ := M.even_of_mem hℓ h4 _ hK
  omega

/-- **`O + ℓ⁻¹O` over `L` is a plane** when `L ∈ cyc a`, `a ≥ 1`. -/
theorem sup_mem_planes (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) {a : ℕ} (ha : 1 ≤ a)
    {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : L ∈ cyc O ℓ a) :
    L ⊔ rmul O.toAddSubgroup (invQ ℓ) ∈ planes O ℓ L := by
  obtain ⟨hLm, hHL⟩ := hL
  have hLst : IsStable O L := hLm.2.1
  have hXst : IsStable O (L ⊔ rmul O.toAddSubgroup (invQ ℓ)) :=
    isStable_sup hLst (rmul_left_mul (isStable_self O) _)
  have hkill : ∀ x ∈ L ⊔ rmul O.toAddSubgroup (invQ ℓ), ℓ • x ∈ L := by
    intro x hx
    obtain ⟨l, hl, h, hh, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [smul_add]
    exact L.add_mem (L.nsmul_mem hl ℓ) (hLm.1 ((mem_rmul_inv hℓ.ne_zero).mp hh))
  have hL0 : O.toAddSubgroup.relIndex L ≠ 0 := by
    rw [hLm.2.2]
    exact pow_ne_zero _ hℓ.ne_zero
  have h4L := relIndex_rmul_inv_of_le hℓ.ne_zero h4 hLm.1 hL0
  obtain ⟨t, ht2, ht⟩ := M.relIndex_cases hℓ hLst hXst le_sup_left hkill h4L
  refine ⟨hXst, le_sup_left, hkill, ?_⟩
  interval_cases t
  · exact (hHL (by simpa using ht)).elim
  · simpa using ht
  · have hX := eq_rmul_inv_of_relIndex hℓ.ne_zero le_sup_left hkill h4L (by simpa using ht)
    have hle : L ≤ addL O ℓ L := by
      intro x hx
      have hx' : x * invQ ℓ ∈ L ⊔ rmul O.toAddSubgroup (invQ ℓ) := by
        rw [hX]
        exact mul_mem_rmul hx _
      obtain ⟨l, hl, h, hh, hlh⟩ := AddSubgroup.mem_sup.mp hx'
      have e : x = l * (ℓ : ℍ[ℚ, c₁, 0, c₃]) + h * (ℓ : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [← add_mul, hlh, mul_assoc, invQ_mul hℓ.ne_zero, mul_one]
      rw [e]
      refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right (mul_mem_rmul hl _))
        (AddSubgroup.mem_sup_left ?_)
      rw [mul_natCast_eq]
      exact (mem_rmul_inv hℓ.ne_zero).mp hh
    exact absurd (AddSubgroup.relIndex_eq_one.mpr hle)
      (relIndex_addL_ne_one hLm (Nat.one_lt_pow (by omega) hℓ.one_lt).ne')

/-- **One step down the tree**: for `K ∈ cyc (a + 1)`, `O + ℓK ∈ cyc a` and `K` is a plane over
`O + ℓK` other than `(O + ℓK) + ℓ⁻¹O`. -/
theorem step (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) {a : ℕ} (ha : 1 ≤ a)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : K ∈ cyc O ℓ (a + 1)) :
    addL O ℓ K ∈ cyc O ℓ a ∧ K ∈ planes O ℓ (addL O ℓ K) ∧
      K ≠ addL O ℓ K ⊔ rmul O.toAddSubgroup (invQ ℓ) := by
  obtain ⟨hKm, hHK⟩ := hK
  obtain ⟨i, t, hit, ht1, ht2, hL, ht⟩ := M.descent hℓ h4 hKm (by omega)
  have hLK : addL O ℓ K ≤ K := addL_le hKm.1 ℓ
  have hkill : ∀ k ∈ K, ℓ • k ∈ addL O ℓ K := fun k hk ↦ nsmul_mem_addL ℓ hk
  have hL0 : O.toAddSubgroup.relIndex (addL O ℓ K) ≠ 0 := by
    rw [hL.2.2]
    exact pow_ne_zero _ hℓ.ne_zero
  have h4L := relIndex_rmul_inv_of_le hℓ.ne_zero h4 hL.1 hL0
  have ht1' : t = 1 := by
    by_contra hne
    have ht2' : t = 2 := by omega
    rw [ht2'] at ht
    have hKe := eq_rmul_inv_of_relIndex hℓ.ne_zero hLK hkill h4L (by simpa using ht)
    apply hHK
    rw [hKe]
    exact AddSubgroup.map_mono hL.1
  subst ht1'
  have hi : i = 2 * a := by omega
  rw [hi] at hL
  refine ⟨⟨hL, fun hHL ↦ hHK (hHL.trans hLK)⟩, ⟨hKm.2.1, hLK, hkill, by simpa using ht⟩, ?_⟩
  intro he
  apply hHK
  rw [he]
  exact le_sup_right

/-- **Each vertex of `cyc a` has at most `ℓ` children in `cyc (a + 1)`.** -/
theorem encard_fibre_le (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) {a : ℕ} (ha : 1 ≤ a)
    {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : L ∈ cyc O ℓ a) :
    {K ∈ cyc O ℓ (a + 1) | addL O ℓ K = L}.encard ≤ ℓ := by
  have hsub : {K ∈ cyc O ℓ (a + 1) | addL O ℓ K = L} ⊆
      planes O ℓ L \ {L ⊔ rmul O.toAddSubgroup (invQ ℓ)} := by
    rintro K ⟨hK, rfl⟩
    obtain ⟨-, hp, hne⟩ := M.step hℓ h4 ha hK
    exact ⟨hp, hne⟩
  have hX := M.sup_mem_planes hℓ h4 ha hL
  have hL0 : O.toAddSubgroup.relIndex L ≠ 0 := by
    rw [hL.1.2.2]
    exact pow_ne_zero _ hℓ.ne_zero
  have hpl := M.encard_planes_le hℓ hL.1.2.1 (relIndex_rmul_inv_of_le hℓ.ne_zero h4 hL.1.1 hL0)
  rw [← Set.encard_sdiff_singleton_add_one hX] at hpl
  exact (Set.encard_le_encard hsub).trans ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hpl)

/-- **`#cyc a ≤ (ℓ + 1) ℓ^(a−1)`**: the vertices at distance `a ≥ 1` from the root of the tree,
away from `ℓ⁻¹O`. -/
theorem encard_cyc_le (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) {a : ℕ} (ha : 1 ≤ a) :
    (cyc O ℓ a).encard ≤ (((ℓ + 1) * ℓ ^ (a - 1) : ℕ) : ℕ∞) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have hsub : cyc O ℓ 1 ⊆ planes O ℓ O.toAddSubgroup := by
      rintro K ⟨hK, -⟩
      obtain ⟨i, t, hit, ht1, -, hL, -⟩ := M.descent hℓ h4 hK (by norm_num)
      have hi : i = 0 := by omega
      subst hi
      have hLO : addL O ℓ K = O.toAddSubgroup := overModules_one (by simpa using hL)
      refine ⟨hK.2.1, hK.1, fun k hk ↦ ?_, by simpa using hK.2.2⟩
      rw [← hLO]
      exact nsmul_mem_addL ℓ hk
    calc (cyc O ℓ 1).encard ≤ (planes O ℓ O.toAddSubgroup).encard := Set.encard_le_encard hsub
      _ ≤ ℓ + 1 := M.encard_planes_le hℓ (isStable_self O) h4
      _ = (((ℓ + 1) * ℓ ^ (1 - 1) : ℕ) : ℕ∞) := by simp
  | succ a ha ih =>
    refine (encard_le_mul_of_fibres (addL O ℓ) (fun K hK ↦ (M.step hℓ h4 ha hK).1)
      (fun L hL ↦ M.encard_fibre_le hℓ h4 ha hL)).trans ?_
    calc (cyc O ℓ a).encard * ℓ ≤ (((ℓ + 1) * ℓ ^ (a - 1) : ℕ) : ℕ∞) * ℓ := by gcongr
      _ = (((ℓ + 1) * ℓ ^ (a + 1 - 1) : ℕ) : ℕ∞) := by
        rw [← Nat.cast_mul]
        congr 1
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring

/-- **The local count at `ℓ^(2a)`**: at most `σ₁(ℓ^a)` `O`-stable over-lattices of `O` of index
`ℓ^(2a)`, for any order `O` with matrix units modulo `ℓ` and `[ℓ⁻¹O : O] = ℓ⁴`. -/
theorem encard_overModules_le (hℓ : ℓ.Prime)
    (h4 : O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4) (a : ℕ) :
    (overModules O (ℓ ^ (2 * a))).encard ≤ σ 1 (ℓ ^ a) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  have hsplit : overModules O (ℓ ^ (2 * a)) ⊆
      {K ∈ overModules O (ℓ ^ (2 * a)) | rmul O.toAddSubgroup (invQ ℓ) ≤ K} ∪ cyc O ℓ a := by
    intro K hK
    by_cases hH : rmul O.toAddSubgroup (invQ ℓ) ≤ K
    · exact Or.inl ⟨hK, hH⟩
    · exact Or.inr ⟨hK, hH⟩
  rcases Nat.lt_or_ge a 2 with ha | ha
  · interval_cases a
    · rw [show ℓ ^ (2 * 0) = 1 by simp]
      refine (Set.encard_le_encard overModules_one).trans ?_
      simp
    · have hD : {K ∈ overModules O (ℓ ^ (2 * 1)) | rmul O.toAddSubgroup (invQ ℓ) ≤ K} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
        obtain ⟨i, hi, -⟩ := rmul_natCast_mem hℓ h4 hK.1 hK.2
        omega
      refine (Set.encard_le_encard hsplit).trans ((Set.encard_union_le _ _).trans ?_)
      rw [hD, Set.encard_empty, zero_add]
      refine (M.encard_cyc_le hℓ h4 le_rfl).trans (le_of_eq ?_)
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hℓ]
      simp [Finset.sum_range_succ, add_comm]
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hD : {K ∈ overModules O (ℓ ^ (2 * (b + 2))) | rmul O.toAddSubgroup (invQ ℓ) ≤ K}.encard ≤
        (overModules O (ℓ ^ (2 * b))).encard := by
      refine Set.encard_le_encard_of_injOn (f := fun K ↦ rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])) ?_ ?_
      · rintro K ⟨hK, hH⟩
        obtain ⟨i, hi, hK'⟩ := rmul_natCast_mem hℓ h4 hK hH
        have : i = 2 * b := by omega
        rw [this] at hK'
        exact hK'
      · intro K _ K' _ h
        have := congrArg (fun A ↦ rmul A (invQ ℓ)) h
        simpa only [rmul_natCast_rmul_inv hℓ.ne_zero] using this
    calc (overModules O (ℓ ^ (2 * (b + 2)))).encard
        ≤ ({K ∈ overModules O (ℓ ^ (2 * (b + 2))) | rmul O.toAddSubgroup (invQ ℓ) ≤ K} ∪
          cyc O ℓ (b + 2)).encard := Set.encard_le_encard hsplit
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (σ 1 (ℓ ^ b) : ℕ∞) + (((ℓ + 1) * ℓ ^ (b + 2 - 1) : ℕ) : ℕ∞) :=
        add_le_add (hD.trans (ih b (by omega))) (M.encard_cyc_le hℓ h4 (by omega))
      _ = σ 1 (ℓ ^ (b + 2)) := by
        rw [← Nat.cast_add]
        congr 1
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hℓ,
          ArithmeticFunction.sigma_one_apply_prime_pow hℓ]
        simp only [Finset.sum_range_succ, show b + 2 - 1 = b + 1 by omega]
        ring

end Residue.MatrixUnits

/-! ## Maximal orders of `B_{q,∞}` -/

section Glue

variable {q : ℕ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
  (hQ : latt Q.b = O.toAddSubgroup) (hstar : ∀ x ∈ O, star x ∈ O)
include hc₁ hc₃ Q hn hQ hstar

/-- **No over-lattice of index `ℓ^(2a+1)`** at every prime `ℓ ≠ q`, for a maximal order of
`B_{q,∞}` given by a gluing. -/
theorem overModules_odd_of_glue (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) (a : ℕ) :
    overModules O (ℓ ^ (2 * a + 1)) = ∅ := by
  obtain ⟨M⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  exact M.overModules_odd hℓ (relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero) a

/-- **The local count at `ℓ^(2a)` without per-level data**: at every prime `ℓ ≠ q` and every `a`,
a maximal order of `B_{q,∞}` given by a gluing has at most `σ₁(ℓ^a)` stable over-lattices of
index `ℓ^(2a)`. -/
theorem encard_overModules_sq_le_of_glue (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) (a : ℕ) :
    (overModules O (ℓ ^ (2 * a))).encard ≤ σ 1 (ℓ ^ a) := by
  obtain ⟨M⟩ := exists_matrixUnits_of_glue Q hn hQ hstar hℓ hℓq
  exact M.encard_overModules_le hℓ (relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero) a

end Glue

end TauTrack.MassFormula
