module

public import TauTrack.TernarySplit.FibreCount
public import TauTrack.GrossZagier.Embeddings

/-!
# Genus-2 orbital sums of a glued lattice are sums of products of ternary counts

A **ternary gluing** (`TernaryGlue`) of an even quaternary lattice `L` (Gram matrix `G`) is an
injective integer map `ι : Λ²L = ℤ⁶ → ℤ³ ⊕ ℤ³` into two ternary lattices `S₁`, `S₂` such that

* `N₁(ι p) + N₂(ι p) = 2·pᵀ(Λ²G)p` and `N₁(ι p) − N₂(ι p) = κ·pf p` with `κ ≠ 0`, where `Nᵢ` is the
  ternary form `tf Sᵢ` on the `i`-th half (`form_add`, `form_sub`);
* the image is `{v : 2 ∣ λ·v, q ∣ μ·v}` for a prime `q ≠ 2` (`range_iff`), where
* `λ` reads the parity, `N₁ + N₂ ≡ λ·v mod 2` (`par`), and `μ = (μ₁, μ₂)` reads the reduction mod
  `q`: `Nᵢ ≡ c·μᵢ² mod q` with `q ∤ c` (`sq₁`, `sq₂`).

For a quaternion ideal lattice `I` of a maximal order ramified at `q` this is the map
`x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)` into Gross's ternary lattices of the left and right
orders (`TernarySplit/Algebra.lean`; the case `q = 37` is `TernarySplit/Glue37.lean`), and then
`κ = ±4q` and the cokernel is cyclic of order `2q`.

Main results, for every `m > 0` (`D = −m`):

* `TernaryGlue.kleinCount_eq`: **`#kleinShell(−m) = ε(m)·R₁(m)·R₂(m)`**, with
  `ε(m) = 1` if `q ∣ m` and `1/2` otherwise, and `Rᵢ(m) = #{y : tf Sᵢ y = m}`. A pair `(u, u′)` of
  ternary vectors of the same norm `m` lies in the image for exactly one of the signs `±u′` when
  `q ∤ m` (their `μ`-values are square roots of `m/c` mod `q`), and for both when `q ∣ m`.
* `TernaryGlue.orbitalSum_eq`: **`S_L(−m) = ∑_{h² ∣ m} h·ε(m/h²)·R₁(m/h²)·R₂(m/h²)`**, for every
  `m`, including `q² ∣ m`.
* `TernaryGlue.orbitalSum_eq_of_fundamental`: at a fundamental discriminant `D = −m` (and Gross-type
  ternary forms, whose values are `≡ 0, 3 mod 4`), **`S_L(D) = ε(m)·R₁(m)·R₂(m)`**; for `q ∤ D`
  this is `½·R₁(|D|)·R₂(|D|)`.
* `TernaryGlue.orbitalSum_eq_of_R_eq`: two gluings with the same ternary counts and the same `q`
  have the same orbital sums, and `TernaryGlue.sum_orbitalSum_eq_zero`: **a combination
  `∑ⱼ aⱼ S_{Lⱼ}(D)` of gluings sharing their first factor vanishes for every `D` when the ternary
  combination `∑ⱼ aⱼ R_{S₂,ⱼ}` vanishes.**

Classical links (recalled): Böcherer–Schulze-Pillot, the Fourier coefficients of Yoshida lifts as
products of ternary representation numbers; Gross (1987) and Waldspurger for the ternary factor;
the Eichler–Zagier/Maass form `∑_{h} h^{k−1} c(D/h²)` of the divisor sum. The link made here is
the explicit gluing and the count it gives, with `ε` and the divisor sum exact for every `D`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-! ## Ternary forms on the two halves of `ℤ⁶` -/

/-- The ternary form `tf S` on the first half `(v₀, v₁, v₂)`. -/
def N₁ (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : ℤ := tf S (v 0) (v 1) (v 2)

/-- The ternary form `tf S` on the second half `(v₃, v₄, v₅)`. -/
def N₂ (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : ℤ := tf S (v 3) (v 4) (v 5)

/-- `μ` on the first half. -/
def muL (μ v : Fin 6 → ℤ) : ℤ := μ 0 * v 0 + μ 1 * v 1 + μ 2 * v 2

/-- `μ` on the second half. -/
def muR (μ v : Fin 6 → ℤ) : ℤ := μ 3 * v 3 + μ 4 * v 4 + μ 5 * v 5

/-- The flip `(u, u′) ↦ (u, −u′)`. -/
def flip (v : Fin 6 → ℤ) : Fin 6 → ℤ := ![v 0, v 1, v 2, -v 3, -v 4, -v 5]

/-- The number `R_S(n)` of ternary vectors `y` with `tf S y = n` (the corpus's `ternSet`). -/
noncomputable def R (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℕ) : ℕ := (ternSet S (n : ℤ)).ncard

/-- `ε(m) = 1` if `q ∣ m`, else `1/2`. -/
noncomputable def eps (q m : ℕ) : ℚ := if q ∣ m then 1 else 1 / 2

theorem dotProduct_eq_muL_add_muR (μ v : Fin 6 → ℤ) : μ ⬝ᵥ v = muL μ v + muR μ v := by
  simp [dotProduct, Fin.sum_univ_six, muL, muR]
  ring

theorem flip_flip (v : Fin 6 → ℤ) : flip (flip v) = v := by
  funext i
  fin_cases i <;> simp [flip]

theorem N₁_flip (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : N₁ S (flip v) = N₁ S v := by
  simp [N₁, flip]

theorem N₂_flip (S : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) : N₂ S (flip v) = N₂ S v := by
  simp [N₂, flip, TauTrack.Siegel.LatticeCholesky.tf]

theorem muL_flip (μ v : Fin 6 → ℤ) : muL μ (flip v) = muL μ v := by
  simp [muL, flip]

theorem muR_flip (μ v : Fin 6 → ℤ) : muR μ (flip v) = -muR μ v := by
  simp [muR, flip]
  ring

theorem abs_le_sq_int (a : ℤ) : |a| ≤ a ^ 2 := by
  rw [Int.abs_eq_natAbs]
  exact Int.natAbs_le_self_sq a

/-- A ternary form bounded below by `|y|²/d` has finite level sets. -/
theorem ternSet_finite {S : Matrix (Fin 3) (Fin 3) ℤ} {d : ℕ}
    (hd : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d * tf S a b e) (n : ℤ) :
    (ternSet S n).Finite := by
  have hbox : ternSet S n ⊆
      Set.Icc (-(d * |n|)) (d * |n|) ×ˢ Set.Icc (-(d * |n|)) (d * |n|) ×ˢ
        Set.Icc (-(d * |n|)) (d * |n|) := by
    rintro ⟨a, b, e⟩ h
    simp only [ternSet, Set.mem_ofPred_eq] at h
    have h0 := hd a b e
    rw [h] at h0
    have hn : (d : ℤ) * n ≤ d * |n| := mul_le_mul_of_nonneg_left (le_abs_self n) (by positivity)
    have ha : |a| ≤ d * |n| := by nlinarith [abs_le_sq_int a, sq_nonneg b, sq_nonneg e]
    have hb : |b| ≤ d * |n| := by nlinarith [abs_le_sq_int b, sq_nonneg a, sq_nonneg e]
    have he : |e| ≤ d * |n| := by nlinarith [abs_le_sq_int e, sq_nonneg a, sq_nonneg b]
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp he⟩
  exact ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).subset hbox

/-- A form bounded below by `|y|²/d` vanishes only at `0`. -/
theorem eq_zero_of_tf_eq_zero {S : Matrix (Fin 3) (Fin 3) ℤ} {d : ℕ}
    (hd : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d * tf S a b e) {a b e : ℤ}
    (h : tf S a b e = 0) : a = 0 ∧ b = 0 ∧ e = 0 := by
  have h0 := hd a b e
  rw [h, mul_zero] at h0
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg e]

/-! ## Ternary gluings -/

/-- **A ternary gluing** of an even quaternary lattice: see the module docstring. -/
structure TernaryGlue (N : ℕ) where
  /-- The quaternary lattice. -/
  L : EvenQuatGram N
  /-- The first ternary form (Gross's lattice of the left order). -/
  S₁ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The second ternary form (Gross's lattice of the right order). -/
  S₂ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The gluing map `Λ²L → S₁ ⊕ S₂` in coordinates. -/
  ι : Matrix (Fin 6) (Fin 6) ℤ
  /-- The ramified prime. -/
  q : ℕ
  /-- The coefficient of `pf` in `N₁ − N₂`. -/
  κ : ℤ
  /-- The constant of the reduction mod `q`. -/
  c : ℤ
  /-- The parity functional. -/
  lam : Fin 6 → ℤ
  /-- The functional mod `q`. -/
  mu : Fin 6 → ℤ
  hq : q.Prime
  hq2 : q ≠ 2
  hκ : κ ≠ 0
  hc : ¬ (q : ℤ) ∣ c
  form_add : ∀ p, N₁ S₁ (ι *ᵥ p) + N₂ S₂ (ι *ᵥ p) = 2 * (p ⬝ᵥ (wedge2Gram L.G *ᵥ p))
  form_sub : ∀ p, N₁ S₁ (ι *ᵥ p) - N₂ S₂ (ι *ᵥ p) = κ * pfInt p
  inj : Function.Injective (ι *ᵥ ·)
  range_iff : ∀ v, (∃ p, ι *ᵥ p = v) ↔ (2 ∣ lam ⬝ᵥ v ∧ (q : ℤ) ∣ mu ⬝ᵥ v)
  par : ∀ v, 2 ∣ N₁ S₁ v + N₂ S₂ v - lam ⬝ᵥ v
  sq₁ : ∀ v, (q : ℤ) ∣ N₁ S₁ v - c * muL mu v ^ 2
  sq₂ : ∀ v, (q : ℤ) ∣ N₂ S₂ v - c * muR mu v ^ 2
  d₁ : ℕ
  d₂ : ℕ
  bound₁ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₁ * tf S₁ a b e
  bound₂ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₂ * tf S₂ a b e

namespace TernaryGlue

variable {N : ℕ} (g : TernaryGlue N)

/-- The ternary shell `{v : N₁ v = m, N₂ v = m}`. -/
def shell (m : ℤ) : Set (Fin 6 → ℤ) := {v | N₁ g.S₁ v = m ∧ N₂ g.S₂ v = m}

/-- The glued shell: the part of the ternary shell in the image of `ι`. -/
def glueShell (m : ℤ) : Set (Fin 6 → ℤ) := {v | v ∈ g.shell m ∧ ∃ p, g.ι *ᵥ p = v}

/-- The ternary shell is the product of the two ternary level sets. -/
def shellEquiv (m : ℤ) : g.shell m ≃ ternSet g.S₁ m × ternSet g.S₂ m where
  toFun v := (⟨(v.1 0, v.1 1, v.1 2), v.2.1⟩, ⟨(v.1 3, v.1 4, v.1 5), v.2.2⟩)
  invFun y := ⟨![y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.2.1.1, y.2.1.2.1, y.2.1.2.2], ⟨y.1.2, y.2.2⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv y := by
    rfl

theorem shell_finite (m : ℤ) : (g.shell m).Finite := by
  have h1 := ternSet_finite g.bound₁ m
  have h2 := ternSet_finite g.bound₂ m
  have : Finite (ternSet g.S₁ m × ternSet g.S₂ m) := by
    have := h1.to_subtype
    have := h2.to_subtype
    infer_instance
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (g.shellEquiv m).symm)

theorem ncard_shell (m : ℕ) : (g.shell (m : ℤ)).ncard = R g.S₁ m * R g.S₂ m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (g.shellEquiv m), Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, R, R]

/-- **`ι` carries the Klein shell onto the glued shell.** -/
theorem mem_kleinShell_iff (p : Fin 6 → ℤ) (m : ℤ) :
    p ∈ kleinShell g.L.G (-m) ↔ g.ι *ᵥ p ∈ g.shell m := by
  have ha := g.form_add p
  have hs := g.form_sub p
  simp only [kleinShell, shell, Set.mem_ofPred_eq, neg_neg]
  constructor
  · rintro ⟨hpf, hW⟩
    rw [hpf, mul_zero] at hs
    rw [hW] at ha
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sub_self] at hs
    refine ⟨(mul_eq_zero.mp hs.symm).resolve_left g.hκ, ?_⟩
    rw [h1, h2] at ha
    linarith

/-- `kleinShell L (−m) ≃ glueShell m` by `ι`. -/
noncomputable def kleinShellEquiv (m : ℤ) : kleinShell g.L.G (-m) ≃ g.glueShell m :=
  Equiv.ofBijective (fun p ↦ ⟨g.ι *ᵥ p.1, (g.mem_kleinShell_iff p.1 m).mp p.2, p.1, rfl⟩)
    ⟨fun p p' h ↦ Subtype.ext (g.inj (congrArg Subtype.val h)), fun v ↦ by
      obtain ⟨hv, p, hp⟩ : v.1 ∈ g.shell m ∧ ∃ p, g.ι *ᵥ p = v.1 := v.2
      exact ⟨⟨p, (g.mem_kleinShell_iff p m).mpr (hp ▸ hv)⟩, Subtype.ext hp⟩⟩

theorem kleinShell_finite (m : ℤ) : (kleinShell g.L.G (-m)).Finite := by
  have : Finite (g.glueShell m) :=
    ((g.shell_finite m).subset fun v (hv : v ∈ g.glueShell m) ↦ hv.1).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (g.kleinShellEquiv m).symm)

/-- On the ternary shell, membership in the image is the condition mod `q`. -/
theorem mem_glueShell_iff {m : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) :
    (∃ p, g.ι *ᵥ p = v) ↔ (g.q : ℤ) ∣ muL g.mu v + muR g.mu v := by
  rw [g.range_iff, dotProduct_eq_muL_add_muR g.mu]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hp := g.par v
  rw [hv.1, hv.2] at hp
  have : g.lam ⬝ᵥ v = 2 * m - (m + m - g.lam ⬝ᵥ v) := by ring
  rw [this]
  exact (dvd_mul_right 2 m).sub hp

theorem flip_mem_shell {m : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) : flip v ∈ g.shell m := by
  simp only [shell, Set.mem_ofPred_eq, N₁_flip, N₂_flip]
  exact hv

theorem prime_q_int : Prime (g.q : ℤ) := Nat.prime_iff_prime_int.mp g.hq

/-- When `q ∣ m`, the whole ternary shell is glued. -/
theorem dvd_mu_of_dvd {m : ℤ} (hm : (g.q : ℤ) ∣ m) {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) :
    (g.q : ℤ) ∣ muL g.mu v + muR g.mu v := by
  have hpq := g.prime_q_int
  have h1 : (g.q : ℤ) ∣ g.c * muL g.mu v ^ 2 := by
    have := g.sq₁ v
    rw [hv.1] at this
    have h := hm.sub this
    simpa using h
  have h2 : (g.q : ℤ) ∣ g.c * muR g.mu v ^ 2 := by
    have := g.sq₂ v
    rw [hv.2] at this
    have h := hm.sub this
    simpa using h
  have e1 := ((hpq.dvd_or_dvd h1).resolve_left g.hc)
  have e2 := ((hpq.dvd_or_dvd h2).resolve_left g.hc)
  exact (hpq.dvd_of_dvd_pow e1).add (hpq.dvd_of_dvd_pow e2)

/-- When `q ∤ m`, exactly one of `(u, ±u′)` is glued: at least one ... -/
theorem dvd_mu_or_flip {m : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) :
    (g.q : ℤ) ∣ muL g.mu v + muR g.mu v ∨ (g.q : ℤ) ∣ muL g.mu v - muR g.mu v := by
  have hpq := g.prime_q_int
  have h : (g.q : ℤ) ∣ g.c * ((muL g.mu v + muR g.mu v) * (muL g.mu v - muR g.mu v)) := by
    have h1 := g.sq₁ v
    have h2 := g.sq₂ v
    rw [hv.1] at h1
    rw [hv.2] at h2
    have := h2.sub h1
    have e : m - g.c * muR g.mu v ^ 2 - (m - g.c * muL g.mu v ^ 2) =
        g.c * ((muL g.mu v + muR g.mu v) * (muL g.mu v - muR g.mu v)) := by ring
    rwa [e] at this
  exact hpq.dvd_or_dvd ((hpq.dvd_or_dvd h).resolve_left g.hc)

/-- ... and not both. -/
theorem not_dvd_mu_and_flip {m : ℤ} (hm : ¬ (g.q : ℤ) ∣ m) {v : Fin 6 → ℤ}
    (hv : v ∈ g.shell m) (hplus : (g.q : ℤ) ∣ muL g.mu v + muR g.mu v)
    (hminus : (g.q : ℤ) ∣ muL g.mu v - muR g.mu v) : False := by
  have hpq := g.prime_q_int
  have h2 : (g.q : ℤ) ∣ 2 * muL g.mu v := by
    have := hplus.add hminus
    rwa [show muL g.mu v + muR g.mu v + (muL g.mu v - muR g.mu v) = 2 * muL g.mu v by ring]
      at this
  have hq2 : ¬ (g.q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    have h2' : (g.q : ℤ) ≠ 2 := by exact_mod_cast g.hq2
    have h0 : (2 : ℤ) ≤ g.q := by exact_mod_cast g.hq.two_le
    omega
  have hmu := (hpq.dvd_or_dvd h2).resolve_left hq2
  apply hm
  have h1 := g.sq₁ v
  rw [hv.1] at h1
  have : (g.q : ℤ) ∣ g.c * muL g.mu v ^ 2 :=
    Dvd.dvd.mul_left (dvd_pow hmu two_ne_zero) _
  have := h1.add this
  simpa using this

/-- **The glued count**: `#glueShell(m) = ε(m)·R₁(m)·R₂(m)`. -/
theorem ncard_glueShell (m : ℕ) :
    ((g.glueShell (m : ℤ)).ncard : ℚ) = eps g.q m * R g.S₁ m * R g.S₂ m := by
  classical
  have hfin := g.shell_finite (m : ℤ)
  have hsh := g.ncard_shell m
  set A := g.glueShell (m : ℤ) with hA
  have hAsub : A ⊆ g.shell m := fun v hv ↦ hv.1
  by_cases hqm : g.q ∣ m
  · -- everything is glued
    have hAeq : A = g.shell m := by
      apply Set.Subset.antisymm hAsub
      intro v hv
      refine ⟨hv, (g.mem_glueShell_iff hv).mpr ?_⟩
      exact g.dvd_mu_of_dvd (by exact_mod_cast hqm) hv
    rw [hAeq, hsh]
    simp [eps, hqm]
  · have hqm' : ¬ (g.q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    set B := flip ⁻¹' A ∩ g.shell m with hB
    have hunion : A ∪ B = g.shell m := by
      apply Set.Subset.antisymm
      · exact Set.union_subset hAsub Set.inter_subset_right
      · intro v hv
        rcases g.dvd_mu_or_flip hv with h | h
        · exact Or.inl ⟨hv, (g.mem_glueShell_iff hv).mpr h⟩
        · refine Or.inr ⟨⟨g.flip_mem_shell hv, (g.mem_glueShell_iff (g.flip_mem_shell hv)).mpr ?_⟩,
            hv⟩
          rw [muL_flip, muR_flip]
          simpa [sub_eq_add_neg] using h
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro v hvA hvB
      have hplus := (g.mem_glueShell_iff hvA.1).mp hvA.2
      have hminus := (g.mem_glueShell_iff hvB.1.1).mp hvB.1.2
      rw [muL_flip, muR_flip] at hminus
      exact g.not_dvd_mu_and_flip hqm' hvA.1 hplus (by simpa [sub_eq_add_neg] using hminus)
    have hAB : A.ncard = B.ncard := by
      refine Set.ncard_congr (fun v _ ↦ flip v) ?_ ?_ ?_
      · intro v hv
        refine ⟨?_, g.flip_mem_shell hv.1⟩
        show flip (flip v) ∈ A
        rw [flip_flip]
        exact hv
      · intro v w _ _ h
        rw [← flip_flip v, h, flip_flip]
      · intro w hw
        exact ⟨flip w, hw.1, flip_flip w⟩
    have hcard := Set.ncard_union_eq hdisj (hfin.subset hAsub)
      (hfin.subset Set.inter_subset_right)
    rw [hunion, hsh, ← hAB] at hcard
    simp only [eps, hqm, ite_false]
    have : ((R g.S₁ m * R g.S₂ m : ℕ) : ℚ) = 2 * (A.ncard : ℚ) := by
      rw [hcard]
      push_cast
      ring
    push_cast at this
    linarith

/-- **`#kleinShell(−m) = ε(m)·R₁(m)·R₂(m)`.** -/
theorem kleinCount_eq (m : ℕ) :
    (kleinCount g.L.G m : ℚ) = eps g.q m * R g.S₁ m * R g.S₂ m := by
  rw [kleinCount, Nat.card_congr (g.kleinShellEquiv (m : ℤ)), Nat.card_coe_set_eq,
    g.ncard_glueShell m]

/-- **The ternary factorisation of the genus-2 orbital sum**, for every `D = −m < 0`:
`S_L(−m) = ∑_{h² ∣ m} h·ε(m/h²)·R₁(m/h²)·R₂(m/h²)`. -/
theorem orbitalSum_eq [NeZero N] {m : ℕ} (hm : 0 < m) :
    orbitalSum g.L.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps g.q (m / h ^ 2) * R g.S₁ (m / h ^ 2) * R g.S₂ (m / h ^ 2)) := by
  rw [orbitalSum_eq_sum_kleinCount g.L hm (fun m' ↦ g.kleinShell_finite (m' : ℤ))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [g.kleinCount_eq]

/-! ## Consequences -/

/-- **Two gluings with the same ternary counts and the same prime have the same orbital sums.** -/
theorem orbitalSum_eq_of_R_eq [NeZero N] {N' : ℕ} [NeZero N'] (g' : TernaryGlue N')
    (hq : g.q = g'.q) (h₁ : ∀ n, R g.S₁ n = R g'.S₁ n) (h₂ : ∀ n, R g.S₂ n = R g'.S₂ n)
    {m : ℕ} (hm : 0 < m) :
    orbitalSum g.L.G (-(m : ℤ)) = orbitalSum g'.L.G (-(m : ℤ)) := by
  rw [g.orbitalSum_eq hm, g'.orbitalSum_eq hm, hq]
  simp_rw [h₁, h₂]

/-- **The vanishing principle**: if the ternary combination `∑ⱼ aⱼ R_{S₂ⱼ}` vanishes, so does the
genus-2 combination `∑ⱼ aⱼ S_{Lⱼ}(D)` for every `D < 0`, for gluings sharing the prime and the
first ternary counts. -/
theorem sum_orbitalSum_eq_zero [NeZero N] {J : Type*} [Fintype J] (G : J → TernaryGlue N)
    (a : J → ℚ) {q : ℕ} (hq : ∀ j, (G j).q = q) (R₁ : ℕ → ℕ) (h₁ : ∀ j n, R (G j).S₁ n = R₁ n)
    (hzero : ∀ n, ∑ j, a j * R (G j).S₂ n = 0) {m : ℕ} (hm : 0 < m) :
    ∑ j, a j * orbitalSum (G j).L.G (-(m : ℤ)) = 0 := by
  simp_rw [fun j ↦ (G j).orbitalSum_eq hm, hq, h₁, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have := hzero (m / h ^ 2)
  calc ∑ j, a j * ((h : ℚ) * (eps q (m / h ^ 2) * (R₁ (m / h ^ 2) : ℚ) *
          (R (G j).S₂ (m / h ^ 2) : ℚ)))
      = (h : ℚ) * eps q (m / h ^ 2) * R₁ (m / h ^ 2) *
          ∑ j, a j * (R (G j).S₂ (m / h ^ 2) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = 0 := by rw [this, mul_zero]

/-- Values of a Gross-type ternary form are `≡ 0, 3 mod 4`, so `R(n) = 0` for `n ≡ 1, 2 mod 4`. -/
theorem R_eq_zero_of_mod_four {S : Matrix (Fin 3) (Fin 3) ℤ}
    (hS : ∀ a b e : ℤ, tf S a b e % 4 = 0 ∨ tf S a b e % 4 = 3) {n : ℕ}
    (hn : n % 4 = 1 ∨ n % 4 = 2) : R S n = 0 := by
  have hempty : ternSet S (n : ℤ) = ∅ := by
    ext ⟨a, b, e⟩
    simp only [ternSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := hS a b e
    rw [h] at this
    omega
  rw [R, hempty, Set.ncard_empty]

/-- **At a fundamental discriminant `D = −m`, `S_L(D) = ε(m)·R₁(m)·R₂(m)`** (Gross-type forms). -/
theorem orbitalSum_eq_of_fundamental [NeZero N]
    (hS₁ : ∀ a b e : ℤ, tf g.S₁ a b e % 4 = 0 ∨ tf g.S₁ a b e % 4 = 3)
    {m : ℕ} (hm : 0 < m) (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    orbitalSum g.L.G (-(m : ℤ)) = eps g.q m * R g.S₁ m * R g.S₂ m := by
  rw [g.orbitalSum_eq hm, Finset.sum_eq_single 1]
  · simp
  · intro h hh h1
    rw [Finset.mem_filter] at hh
    obtain ⟨k, hk⟩ := hh.2
    have hh0 : 0 < h := Nat.pos_of_mem_divisors hh.1
    have hk' : m / h ^ 2 = k := by rw [hk, Nat.mul_div_cancel_left _ (pow_pos hh0 2)]
    rw [hk']
    by_cases hk4 : k % 4 = 1 ∨ k % 4 = 2
    · rw [R_eq_zero_of_mod_four hS₁ hk4]
      simp
    · exfalso
      apply h1
      refine hD.eq_one_of_eq_sq_mul (e := -(k : ℤ)) ?_ ?_
      · rw [hk]
        push_cast
        ring
      · omega
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, hm.ne'⟩, by simp⟩

end TernaryGlue

end TauTrack.TernarySplit
