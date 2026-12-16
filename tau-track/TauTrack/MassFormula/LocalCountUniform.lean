import TauTrack.MassFormula.ResidueAlgebra
import Mathlib.LinearAlgebra.Projectivization.Cardinality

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

Classical (recalled): M. Eichler (1955); J.-P. Serre, *Trees* (1980), ch. II.1; J. Voight,
*Quaternion Algebras*, §17.4, §41.2 and §42.2. Counting the residues of a lattice modulo `ℓ` by
the classes they fall into parallels the corpus's shell counts (`Hub/LiouvilleTwelve.lean`,
`Hub/HexSublattice.lean`). No novelty is claimed.
-/

open Quaternion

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
    {k : ℍ[ℚ, c₁, 0, c₃]} (hk : k ∈ K) : (a : ℍ[ℚ, c₁, 0, c₃]) * k - (b : ℍ[ℚ, c₁, 0, c₃]) * k ∈ L := by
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
    k - ((M.e : ℍ[ℚ, c₁, 0, c₃]) * k + (M.v : ℍ[ℚ, c₁, 0, c₃]) * ((M.u : ℍ[ℚ, c₁, 0, c₃]) * k)) ∈ L := by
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
theorem eq_sup_phi : K = M.phi L K ⊔ (M.phi L K).map (AddMonoidHom.mulLeft (M.v : ℍ[ℚ, c₁, 0, c₃])) := by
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

end TauTrack.MassFormula
