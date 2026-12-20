module

public import Mathlib

/-!
# Eichler's commutation relation for quaternary lattices, by isotropic planes

For an integral quaternary quadratic form `Q(x) = xᵀ G x` (`G` symmetric with even diagonal) and a
prime `p`, suppose that modulo `p` the form `Q/2` is hyperbolic: there are integer matrices `A`,
`A'`, inverse to each other modulo `p`, with

  `Q(x) ≡ 2 (u₀u₁ + u₂u₃)  (mod 2p)`,   `u = A x`.

The totally isotropic planes of one ruling of the quadric `u₀u₁ + u₂u₃ = 0` over `𝔽_p` are
`P_s = ker (u ↦ M_u (s, 1)ᵀ)` and `P_∞ = ker (u ↦ M_u (1, 0)ᵀ)`, `M_u = (u₀ u₂; −u₃ u₁)`, one for
each point `s` of `ℙ¹(𝔽_p)`; a nonzero isotropic vector lies on exactly one of them
(`existsUnique_planeCond`), because `det M_u = u₀u₁ + u₂u₃` and a nonzero singular `2 × 2` matrix
has a single kernel line. Let `J_s = {x : A x mod p ∈ P_s}` (`Jp`). Counting the vectors with
`Q(x) = 2pn` plane by plane (`sum_ncard_eq`) gives

  **`Σ_{s ∈ ℙ¹(𝔽_p)} #{x ∈ J_s : Q(x) = 2pn} = r_Q(2pn) + p · r_Q(2n/p)`** (`sum_ncard_Jp`),

with `r_Q(2n/p) = 0` when `p ∤ n`. If each `J_s` has a basis `M` with `Mᵀ G M = p G_s` (a
*plane certificate*, `PlaneCert`), the left side is `Σ_s r_{G_s}(2n)` (`ncard_Jp_eq_rep`), which is
**Eichler's commutation relation** `T_p θ_G = Σ_s θ_{G_s}` on `q`-expansions
(`eichler_relation`): the Hecke operator `T_p` acts on theta series of the genus through a Brandt
matrix.

Everything here is about integer vectors; the lattices and their theta series enter in
`Newform389Lattices.lean`.

Classical sources: M. Eichler, *Über die Darstellbarkeit von Modulformen durch Thetareihen*,
J. reine angew. Math. 195 (1955); A. Pizer, *An algorithm for computing modular forms on `Γ₀(N)`*,
J. Algebra 64 (1980) (Brandt matrices); M. Kneser, *Klassenzahlen definiter quadratischer
Formen*, Arch. Math. 8 (1957) (neighbours).

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

open Matrix

namespace TauTrack.BSDLadder.Newform389

/-- The quadratic form `Q_G(x) = xᵀ G x` of an integer matrix of size 4. -/
def qform (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) : ℤ := x ⬝ᵥ (G *ᵥ x)

theorem qform_mulVec (G M : Matrix (Fin 4) (Fin 4) ℤ) (y : Fin 4 → ℤ) :
    qform G (M *ᵥ y) = qform (Mᵀ * G * M) y := by
  simp only [qform]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Mᵀ,
    Matrix.vecMul_transpose]

theorem qform_smul (G : Matrix (Fin 4) (Fin 4) ℤ) (c : ℤ) (y : Fin 4 → ℤ) :
    qform G (c • y) = c ^ 2 * qform G y := by
  simp only [qform, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem qform_eq (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    qform G x = ∑ i, ∑ j, G i j * x i * x j := by
  simp only [qform, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A symmetric matrix with even diagonal has even values. -/
theorem even_qform {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.IsSymm) (he : ∀ i, Even (G i i))
    (x : Fin 4 → ℤ) : Even (qform G x) := by
  have hs' : ∀ i j, G j i = G i j := fun i j ↦ by
    simpa using congrFun (congrFun hs i) j
  obtain ⟨a0, h0⟩ := he 0
  obtain ⟨a1, h1⟩ := he 1
  obtain ⟨a2, h2⟩ := he 2
  obtain ⟨a3, h3⟩ := he 3
  refine ⟨a0 * x 0 ^ 2 + a1 * x 1 ^ 2 + a2 * x 2 ^ 2 + a3 * x 3 ^ 2 + G 0 1 * x 0 * x 1 +
    G 0 2 * x 0 * x 2 + G 0 3 * x 0 * x 3 + G 1 2 * x 1 * x 2 + G 1 3 * x 1 * x 3 +
    G 2 3 * x 2 * x 3, ?_⟩
  rw [qform_eq]
  simp only [Fin.sum_univ_four, hs' 1 0, hs' 2 0, hs' 3 0, hs' 2 1, hs' 3 1, hs' 3 2, h0, h1, h2,
    h3]
  ring

/-- The representation number `r_G(m) = #{x ∈ ℤ⁴ : xᵀ G x = m}`. -/
noncomputable def rep (G : Matrix (Fin 4) (Fin 4) ℤ) (m : ℤ) : ℕ :=
  {x : Fin 4 → ℤ | qform G x = m}.ncard

/-! ### The planes of one ruling -/

/-- The plane `P_s` of the ruling of `u₀u₁ + u₂u₃ = 0` indexed by `s ∈ ℙ¹(𝔽_p)`:
`s u₀ + u₂ = 0, u₁ = s u₃` for `s ∈ 𝔽_p`, and `u₀ = u₃ = 0` for `s = ∞`. -/
def planeCond {p : ℕ} : Option (ZMod p) → (Fin 4 → ZMod p) → Prop
  | none, u => u 0 = 0 ∧ u 3 = 0
  | some t, u => t * u 0 + u 2 = 0 ∧ u 1 = t * u 3

theorem planeCond_zero {p : ℕ} (s : Option (ZMod p)) : planeCond s 0 := by
  cases s <;> simp [planeCond]

/-- **A nonzero isotropic vector lies on exactly one plane of the ruling.** -/
theorem existsUnique_planeCond {p : ℕ} [Fact p.Prime] (u : Fin 4 → ZMod p) (hu : u ≠ 0)
    (hq : u 0 * u 1 + u 2 * u 3 = 0) : ∃! s : Option (ZMod p), planeCond s u := by
  by_cases h0 : u 0 = 0
  · by_cases h3 : u 3 = 0
    · refine ⟨none, ⟨h0, h3⟩, ?_⟩
      rintro (_ | t) ht
      · rfl
      · exfalso
        obtain ⟨e1, e2⟩ := ht
        rw [h0, mul_zero, zero_add] at e1
        rw [h3, mul_zero] at e2
        exact hu (funext fun i ↦ by fin_cases i <;> simp [h0, h3, e1, e2])
    · have h2 : u 2 = 0 := by
        rw [h0, zero_mul, zero_add] at hq
        exact (mul_eq_zero.mp hq).resolve_right h3
      refine ⟨some (u 1 / u 3), ⟨by rw [h0, h2]; ring, by field_simp⟩, ?_⟩
      rintro (_ | t) ht
      · exact absurd ht.2 h3
      · obtain ⟨_, e2⟩ := ht
        congr 1
        rw [e2]
        field_simp
  · refine ⟨some (-(u 2) / u 0), ⟨by field_simp; ring, ?_⟩, ?_⟩
    · field_simp
      linear_combination hq
    · rintro (_ | t) ht
      · exact absurd ht.1 h0
      · obtain ⟨e1, _⟩ := ht
        congr 1
        field_simp
        linear_combination e1

/-! ### Counting by planes -/

/-- **Counting by planes.** If the points of a finite set `S` satisfying `D` lie on all `c + 1`
planes, and every other point on exactly one, then the plane counts add up to
`|S| + c · |S ∩ D|`. -/
theorem sum_ncard_eq {ι α : Type*} [Fintype ι] (S : Set α) (hS : S.Finite)
    (J : ι → α → Prop) (D : α → Prop) (c : ℕ) (hc : Fintype.card ι = c + 1)
    (hD : ∀ x ∈ S, D x → ∀ i, J i x) (hU : ∀ x ∈ S, ¬ D x → ∃! i, J i x) :
    ∑ i, {x | x ∈ S ∧ J i x}.ncard = S.ncard + c * {x | x ∈ S ∧ D x}.ncard := by
  classical
  set F := hS.toFinset with hF
  have hset : ∀ P : α → Prop, {x | x ∈ S ∧ P x} = ↑(F.filter P) := by
    intro P
    ext x
    simp [hF]
  simp only [hset, Set.ncard_coe_finset]
  rw [Set.ncard_eq_toFinset_card S hS, ← hF]
  have hcount : ∀ x ∈ F, (Finset.univ.filter fun i ↦ J i x).card = if D x then c + 1 else 1 := by
    intro x hx
    have hxS : x ∈ S := by simpa [hF] using hx
    split_ifs with h
    · rw [Finset.filter_true_of_mem fun i _ ↦ hD x hxS h i, Finset.card_univ, hc]
    · obtain ⟨i, hi, hu⟩ := hU x hxS h
      rw [Finset.card_eq_one]
      refine ⟨i, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hu j, fun h ↦ h ▸ hi⟩
  calc ∑ i, (F.filter (J i)).card
      = ∑ i, ∑ x ∈ F, if J i x then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ x ∈ F, ∑ i, if J i x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ F, if D x then c + 1 else 1 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [← hcount x hx, Finset.card_filter]
    _ = F.card + c * (F.filter D).card := by
        rw [Finset.card_filter, Finset.mul_sum, Finset.card_eq_sum_ones,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring

/-! ### Hyperbolic coordinates modulo `p` -/

/-- Reduction of an integer vector modulo `p`. -/
def red (p : ℕ) (x : Fin 4 → ℤ) : Fin 4 → ZMod p := fun i ↦ (x i : ZMod p)

/-- The sublattice `J_s = {x : A x mod p ∈ P_s}`. -/
def Jp (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℤ) (s : Option (ZMod p)) (x : Fin 4 → ℤ) : Prop :=
  planeCond s (red p (A *ᵥ x))

/-- **Hyperbolic coordinates modulo `p`** for `Q_G`: `A`, `A'` inverse to each other modulo `p`,
with `Q_G(x) ≡ 2(u₀u₁ + u₂u₃) (mod 2p)` for `u = A x`. -/
structure Hyp (G : Matrix (Fin 4) (Fin 4) ℤ) (p : ℕ) where
  /-- The coordinates. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  /-- Their inverse modulo `p`. -/
  A' : Matrix (Fin 4) (Fin 4) ℤ
  congr : ∀ x : Fin 4 → ℤ, (2 * p : ℤ) ∣
    qform G x - 2 * ((A *ᵥ x) 0 * (A *ᵥ x) 1 + (A *ᵥ x) 2 * (A *ᵥ x) 3)
  inv : ∀ (x : Fin 4 → ℤ) (i : Fin 4), (p : ℤ) ∣ (A' *ᵥ (A *ᵥ x)) i - x i
  inv' : ∀ (x : Fin 4 → ℤ) (i : Fin 4), (p : ℤ) ∣ (A *ᵥ (A' *ᵥ x)) i - x i

/-- The Gram matrix of `2(u₀u₁ + u₂u₃)`. -/
def hypGram : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

theorem hypGram_transpose : hypGramᵀ = hypGram := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem qform_hypGram (u : Fin 4 → ℤ) : qform hypGram u = 2 * (u 0 * u 1 + u 2 * u 3) := by
  rw [qform_eq]
  simp [Fin.sum_univ_four, hypGram]
  ring

theorem qform_sub (G H : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    qform (G - H) x = qform G x - qform H x := by
  simp [qform, Matrix.sub_mulVec, dotProduct_sub]

theorem qform_smul_left (c : ℤ) (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    qform (c • G) x = c * qform G x := by
  rw [qform, qform, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A symmetric matrix with diagonal in `2pℤ` and entries in `pℤ` has values in `2pℤ`. -/
theorem dvd_qform {D : Matrix (Fin 4) (Fin 4) ℤ} {p : ℤ} (hs : D.IsSymm)
    (hd : ∀ i, 2 * p ∣ D i i) (ho : ∀ i j, p ∣ D i j) (x : Fin 4 → ℤ) : 2 * p ∣ qform D x := by
  have hs' : ∀ i j, D j i = D i j := fun i j ↦ by simpa using congrFun (congrFun hs i) j
  obtain ⟨a0, h0⟩ := hd 0
  obtain ⟨a1, h1⟩ := hd 1
  obtain ⟨a2, h2⟩ := hd 2
  obtain ⟨a3, h3⟩ := hd 3
  obtain ⟨b01, e01⟩ := ho 0 1
  obtain ⟨b02, e02⟩ := ho 0 2
  obtain ⟨b03, e03⟩ := ho 0 3
  obtain ⟨b12, e12⟩ := ho 1 2
  obtain ⟨b13, e13⟩ := ho 1 3
  obtain ⟨b23, e23⟩ := ho 2 3
  refine ⟨a0 * x 0 ^ 2 + a1 * x 1 ^ 2 + a2 * x 2 ^ 2 + a3 * x 3 ^ 2 + b01 * x 0 * x 1 +
    b02 * x 0 * x 2 + b03 * x 0 * x 3 + b12 * x 1 * x 2 + b13 * x 1 * x 3 + b23 * x 2 * x 3, ?_⟩
  rw [qform_eq]
  simp only [Fin.sum_univ_four, hs' 0 1, hs' 0 2, hs' 0 3, hs' 1 2, hs' 1 3, hs' 2 3, h0, h1, h2,
    h3, e01, e02, e03, e12, e13, e23]
  ring

theorem dvd_mulVec_sub {B : Matrix (Fin 4) (Fin 4) ℤ} {p : ℤ} (h : ∀ i j, p ∣ (B - 1) i j)
    (x : Fin 4 → ℤ) (i : Fin 4) : p ∣ (B *ᵥ x) i - x i := by
  have e : (B *ᵥ x) i - x i = ((B - 1) *ᵥ x) i := by
    simp [Matrix.sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ ↦ (h i j).mul_right _

/-- **Hyperbolic coordinates from entrywise congruences**: `G ≡ Aᵀ H A` (diagonal modulo `2p`,
off the diagonal modulo `p`), `A' A ≡ A A' ≡ 1 (mod p)`. -/
def Hyp.ofEntries {G : Matrix (Fin 4) (Fin 4) ℤ} {p : ℕ} (hG : G.IsSymm)
    (A A' : Matrix (Fin 4) (Fin 4) ℤ)
    (hd : ∀ i, (2 * p : ℤ) ∣ (G - Aᵀ * hypGram * A) i i)
    (ho : ∀ i j, (p : ℤ) ∣ (G - Aᵀ * hypGram * A) i j)
    (h1 : ∀ i j, (p : ℤ) ∣ (A' * A - 1) i j) (h2 : ∀ i j, (p : ℤ) ∣ (A * A' - 1) i j) :
    Hyp G p where
  A := A
  A' := A'
  congr x := by
    have hs : (G - Aᵀ * hypGram * A).IsSymm := by
      refine Matrix.IsSymm.sub hG ?_
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hypGram_transpose, Matrix.mul_assoc]
    have := dvd_qform hs hd ho x
    rwa [qform_sub, ← qform_mulVec, qform_hypGram] at this
  inv x i := by
    rw [Matrix.mulVec_mulVec]
    exact dvd_mulVec_sub h1 x i
  inv' x i := by
    rw [Matrix.mulVec_mulVec]
    exact dvd_mulVec_sub h2 x i

theorem red_eq_zero_iff {p : ℕ} (x : Fin 4 → ℤ) : red p x = 0 ↔ ∀ i, (p : ℤ) ∣ x i := by
  simp only [funext_iff, red, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The vectors on all planes are those divisible by `p`. -/
theorem red_mulVec_eq_zero_iff {G : Matrix (Fin 4) (Fin 4) ℤ} {p : ℕ} (h : Hyp G p)
    (x : Fin 4 → ℤ) : red p (h.A *ᵥ x) = 0 ↔ ∀ i, (p : ℤ) ∣ x i := by
  rw [red_eq_zero_iff]
  constructor
  · intro hA i
    have hx := h.inv x i
    have hs : (p : ℤ) ∣ (h.A' *ᵥ (h.A *ᵥ x)) i := by
      rw [mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ ↦ (hA j).mul_left _
    have := dvd_sub hs hx
    rwa [sub_sub_cancel] at this
  · intro hx i
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ (hx j).mul_left _

/-- On the shell `Q = 2pn` the reduction is isotropic. -/
theorem isotropic_of_qform {G : Matrix (Fin 4) (Fin 4) ℤ} {p : ℕ} (h : Hyp G p) {x : Fin 4 → ℤ}
    {n : ℕ} (hx : qform G x = 2 * p * n) :
    red p (h.A *ᵥ x) 0 * red p (h.A *ᵥ x) 1 + red p (h.A *ᵥ x) 2 * red p (h.A *ᵥ x) 3 = 0 := by
  have hc := h.congr x
  rw [hx] at hc
  have h2 : (2 * p : ℤ) ∣ 2 * ((h.A *ᵥ x) 0 * (h.A *ᵥ x) 1 + (h.A *ᵥ x) 2 * (h.A *ᵥ x) 3) := by
    have := dvd_sub (dvd_mul_right (2 * (p : ℤ)) n) hc
    rwa [sub_sub_cancel] at this
  have hp : (p : ℤ) ∣ (h.A *ᵥ x) 0 * (h.A *ᵥ x) 1 + (h.A *ᵥ x) 2 * (h.A *ᵥ x) 3 :=
    (mul_dvd_mul_iff_left two_ne_zero).mp h2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
  push_cast at this
  exact this

/-- **The vectors of `Q = 2pn` divisible by `p`** are `p` times those of `Q = 2n/p`, and there are
none if `p ∤ n` (the values of `Q` are even). -/
theorem ncard_divisible {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.IsSymm) (he : ∀ i, Even (G i i))
    {p : ℕ} (hp : p.Prime) (n : ℕ) :
    {x : Fin 4 → ℤ | qform G x = 2 * p * n ∧ ∀ i, (p : ℤ) ∣ x i}.ncard =
      if p ∣ n then rep G (2 * (n / p : ℕ)) else 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hset : {x : Fin 4 → ℤ | qform G x = 2 * p * n ∧ ∀ i, (p : ℤ) ∣ x i} =
      (fun y ↦ (p : ℤ) • y) '' {y | (p : ℤ) ^ 2 * qform G y = 2 * p * n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hq, hd⟩
      refine ⟨fun i ↦ x i / p, ?_, funext fun i ↦ ?_⟩
      · have hx : x = (p : ℤ) • fun i ↦ x i / p :=
          funext fun i ↦ by simp [Int.mul_ediv_cancel' (hd i)]
        rw [← qform_smul, ← hx, hq]
      · simp [Int.mul_ediv_cancel' (hd i)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [qform_smul, hy], fun i ↦ by simp⟩
  rw [hset, Set.ncard_image_of_injective _ (smul_right_injective _ hp0)]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ hp.pos, rep]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have : (p : ℤ) ^ 2 * qform G y = (p : ℤ) ^ 2 * (2 * m) := by rw [h]; push_cast; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
    · intro h
      rw [h]
      push_cast
      ring
  · suffices he : {y : Fin 4 → ℤ | (p : ℤ) ^ 2 * qform G y = 2 * p * n} = ∅ by
      rw [he, Set.ncard_empty]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : (p : ℤ) * qform G y = 2 * n := by
      have : (p : ℤ) * ((p : ℤ) * qform G y) = (p : ℤ) * (2 * n) := by
        rw [← mul_assoc, ← sq, h]
        ring
      exact mul_left_cancel₀ hp0 this
    obtain ⟨k, hk⟩ := even_qform hs he y
    rw [hk] at h'
    have : (p : ℤ) ∣ n := by
      refine ⟨k, ?_⟩
      linarith
    exact hn (by exact_mod_cast this)

/-- **Counting the shell `Q = 2pn` by planes**: `Σ_s #{x ∈ J_s : Q(x) = 2pn}` is
`r(2pn) + p·r(2n/p)`. -/
theorem sum_ncard_Jp {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.IsSymm) (he : ∀ i, Even (G i i))
    (hfin : ∀ m, {x : Fin 4 → ℤ | qform G x = m}.Finite) {p : ℕ} [hp : Fact p.Prime]
    (h : Hyp G p) (n : ℕ) :
    ∑ s : Option (ZMod p), {x : Fin 4 → ℤ | qform G x = 2 * p * n ∧ Jp p h.A s x}.ncard =
      rep G (2 * p * n) + p * if p ∣ n then rep G (2 * (n / p : ℕ)) else 0 := by
  have := sum_ncard_eq {x : Fin 4 → ℤ | qform G x = 2 * p * n} (hfin _) (Jp p h.A)
    (fun x ↦ ∀ i, (p : ℤ) ∣ x i) p (by simp [Fintype.card_option, ZMod.card])
    (fun x _ hx s ↦ by
      rw [Jp, (red_mulVec_eq_zero_iff h x).mpr hx]
      exact planeCond_zero s)
    (fun x hx hnd ↦ existsUnique_planeCond _
      (fun h0 ↦ hnd ((red_mulVec_eq_zero_iff h x).mp h0)) (isotropic_of_qform h hx))
  simp only [Set.mem_ofPred_eq] at this
  rw [this, ncard_divisible hs he hp.out n]
  rfl

/-! ### Plane certificates -/

/-- The first basis vector of the plane `P_s`, lifted to `ℤ⁴`. -/
def ell1 {p : ℕ} : Option (ZMod p) → Fin 4 → ℤ
  | none => ![0, 1, 0, 0]
  | some t => ![1, 0, -(t.val : ℤ), 0]

/-- The second basis vector of the plane `P_s`, lifted to `ℤ⁴`. -/
def ell2 {p : ℕ} : Option (ZMod p) → Fin 4 → ℤ
  | none => ![0, 0, 1, 0]
  | some t => ![0, (t.val : ℤ), 0, 1]

/-- The coordinates of a point of `P_s` in the basis `ell1 s`, `ell2 s`. -/
def coord1 {p : ℕ} : Option (ZMod p) → (Fin 4 → ℤ) → ℤ
  | none, u => u 1
  | some _, u => u 0

/-- See `coord1`. -/
def coord2 {p : ℕ} : Option (ZMod p) → (Fin 4 → ℤ) → ℤ
  | none, u => u 2
  | some _, u => u 3

theorem red_eq_of_planeCond {p : ℕ} [NeZero p] (s : Option (ZMod p)) (u : Fin 4 → ℤ)
    (h : planeCond s (red p u)) :
    red p u = red p (coord1 s u • ell1 s + coord2 s u • ell2 s) := by
  cases s with
  | none =>
    obtain ⟨h0, h3⟩ := h
    funext i
    fin_cases i <;> simp_all [red, coord1, coord2, ell1, ell2]
  | some t =>
    obtain ⟨h1, h2⟩ := h
    simp only [red] at h1 h2
    funext i
    fin_cases i <;> simp [red, coord1, coord2, ell1, ell2]
    · rw [h2, mul_comm]
    · linear_combination h1

/-- **A plane certificate**: a basis `M` of `J_s` with `Mᵀ G M = p G_s`. Membership of `J_s` in
`M ℤ⁴` is witnessed by `C = p M⁻¹` and preimages `c₁`, `c₂` of the lifted basis of `P_s`. -/
structure PlaneCert (G Gs : Matrix (Fin 4) (Fin 4) ℤ) (p : ℕ) (A A' : Matrix (Fin 4) (Fin 4) ℤ)
    (s : Option (ZMod p)) where
  /-- The basis. -/
  M : Matrix (Fin 4) (Fin 4) ℤ
  /-- `p M⁻¹`. -/
  C : Matrix (Fin 4) (Fin 4) ℤ
  /-- A preimage of `A' ℓ₁`. -/
  c1 : Fin 4 → ℤ
  /-- A preimage of `A' ℓ₂`. -/
  c2 : Fin 4 → ℤ
  gram : Mᵀ * G * M = (p : ℤ) • Gs
  mc : M * C = (p : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  cm : C * M = (p : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  plane : ∀ y, planeCond s (red p ((A * M) *ᵥ y))
  pre1 : M *ᵥ c1 = A' *ᵥ ell1 s
  pre2 : M *ᵥ c2 = A' *ᵥ ell2 s

/-- **The points of `J_s` on the shell `Q = 2pn` are `M y` with `Q_{G_s}(y) = 2n`.** -/
theorem ncard_Jp_eq_rep {G Gs : Matrix (Fin 4) (Fin 4) ℤ} {p : ℕ} [hp : Fact p.Prime]
    (h : Hyp G p) {s : Option (ZMod p)} (c : PlaneCert G Gs p h.A h.A' s) (n : ℕ) :
    {x : Fin 4 → ℤ | qform G x = 2 * p * n ∧ Jp p h.A s x}.ncard = rep Gs (2 * n) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : ∀ y, qform G (c.M *ᵥ y) = p * qform Gs y := fun y ↦ by
    rw [qform_mulVec, c.gram, qform_smul_left]
  have hinj : Function.Injective (c.M *ᵥ ·) := by
    intro y y' hyy
    have e := congrArg (c.C *ᵥ ·) hyy
    simp only [Matrix.mulVec_mulVec, c.cm, Matrix.smul_mulVec, Matrix.one_mulVec] at e
    exact smul_right_injective _ hp0 e
  have hset : {x : Fin 4 → ℤ | qform G x = 2 * p * n ∧ Jp p h.A s x} =
      (c.M *ᵥ ·) '' {y | qform Gs y = 2 * n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hx, hJ⟩
      -- write `x` in the basis `M`
      obtain ⟨u, hu⟩ : ∃ u, u = h.A *ᵥ x := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = coord1 s u := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = coord2 s u := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = x - a • (h.A' *ᵥ ell1 s) - b • (h.A' *ᵥ ell2 s) := ⟨_, rfl⟩
      have hred : red p (h.A *ᵥ w) = 0 := by
        have e := red_eq_of_planeCond s u (hu ▸ hJ)
        rw [← ha, ← hb] at e
        funext i
        have i1 := h.inv' (ell1 s) i
        have i2 := h.inv' (ell2 s) i
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at i1 i2
        have ei := congrFun e i
        simp only [red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ei ⊢
        simp only [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        push_cast at ei ⊢
        rw [← i1, ← i2, ← hu, ei]
        ring
      have hdiv : ∀ i, (p : ℤ) ∣ w i := (red_mulVec_eq_zero_iff h w).mp hred
      set z : Fin 4 → ℤ := fun i ↦ w i / p
      have hz : w = (p : ℤ) • z := funext fun i ↦ by simp [z, Int.mul_ediv_cancel' (hdiv i)]
      have hMz : c.M *ᵥ (c.C *ᵥ z) = w := by
        rw [Matrix.mulVec_mulVec, c.mc, Matrix.smul_mulVec, Matrix.one_mulVec, hz]
      refine ⟨a • c.c1 + b • c.c2 + c.C *ᵥ z, ?_, ?_⟩
      · have hx' : c.M *ᵥ (a • c.c1 + b • c.c2 + c.C *ᵥ z) = x := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            c.pre1, c.pre2, hMz, hw]
          abel
        have := hq (a • c.c1 + b • c.c2 + c.C *ᵥ z)
        rw [hx', hx] at this
        have e : (p : ℤ) * (2 * n) = p * qform Gs (a • c.c1 + b • c.c2 + c.C *ᵥ z) := by
          rw [← this]
          ring
        exact (mul_left_cancel₀ hp0 e).symm
      · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          c.pre1, c.pre2, hMz, hw]
        abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by rw [hq, hy]; ring, ?_⟩
      rw [Jp, Matrix.mulVec_mulVec]
      exact c.plane y
  rw [hset, Set.ncard_image_of_injective _ hinj]
  rfl

/-- **Eichler's commutation relation.** If every plane `J_s` of a ruling has a certificate with
`Mᵀ G M = p G_s`, then for every `n`

  `Σ_{s ∈ ℙ¹(𝔽_p)} r_{G_s}(2n) = r_G(2pn) + p · r_G(2n/p)`  (the last term only when `p ∣ n`),

i.e. `T_p θ_G = Σ_s θ_{G_s}` on `q`-expansions. -/
theorem eichler_relation {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.IsSymm)
    (he : ∀ i, Even (G i i)) (hfin : ∀ m, {x : Fin 4 → ℤ | qform G x = m}.Finite) {p : ℕ}
    [Fact p.Prime] (h : Hyp G p) (Gs : Option (ZMod p) → Matrix (Fin 4) (Fin 4) ℤ)
    (c : ∀ s, PlaneCert G (Gs s) p h.A h.A' s) (n : ℕ) :
    ∑ s, rep (Gs s) (2 * n) =
      rep G (2 * p * n) + p * if p ∣ n then rep G (2 * (n / p : ℕ)) else 0 := by
  rw [← sum_ncard_Jp hs he hfin h n]
  exact Finset.sum_congr rfl fun s _ ↦ (ncard_Jp_eq_rep h (c s) n).symm

end TauTrack.BSDLadder.Newform389
