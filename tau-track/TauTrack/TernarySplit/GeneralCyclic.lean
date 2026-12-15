import TauTrack.TernarySplit.Count

/-!
# Gluings with cyclic cokernel of order `2q`, for every prime `q` (including `q = 2`)

`TernaryGlue` (`Count.lean`) asks for an odd prime `q` and cuts the image of
`ι : Λ²L → S₁ ⊕ S₂` out by two conditions, `2 ∣ λ·v` and `q ∣ μ·v`. For odd `q` the cokernel
`ℤ/2 × ℤ/q` is cyclic of order `2q`, and this is the form that survives at `q = 2`, where the
cokernel of the Hurwitz gluing is `ℤ/4` (`Hurwitz.lean`). A **cyclic gluing** (`CyclicGlue`) is:

* `N₁(ι p) + N₂(ι p) = 2·pᵀ(Λ²G)p`, `N₁(ι p) − N₂(ι p) = κ·pf p`, `κ ≠ 0`, `ι` injective;
* the image is `{v : 2q ∣ ν·v}` (`range_iff`);
* on pairs of equal norm the two halves of `ν` agree up to sign modulo `2q` in the sense
  `4q ∣ ν₁(v)² − ν₂(v)²` (`diag`), and `q ∣ Nᵢ ⇔ q ∣ νᵢ` (`zero₁`, `zero₂`).

`sign_or`, `sign_all`, `sign_unique`: for a prime `q` (odd, or `q = 2`), if `4q ∣ a² − b²` and
`q ∣ m ⇔ q ∣ a ⇔ q ∣ b`, then `2q` divides `a + b` or `a − b`; both when `q ∣ m`; not both
when `q ∤ m`. With the flip `(u, u′) ↦ (u, −u′)` this gives, exactly as in `Count.lean`,

* `CyclicGlue.kleinCount_eq`: `#kleinShell(−m) = ε_q(m)·R₁(m)·R₂(m)`;
* `CyclicGlue.orbitalSum_eq`: `S_L(−m) = ∑_{h² ∣ m} h·ε_q(m/h²)·R₁(m/h²)·R₂(m/h²)`.

`TernaryGlue.toCyclicGlue`: **every `TernaryGlue` is a `CyclicGlue`**, with `ν = q·λ + 2·μ`.
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.General

open TauTrack.TernarySplit
open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-! ## The sign lemma at a prime `q` -/

section Sign

theorem even_sub_of_two_dvd_sq_sub {a b : ℤ} (h : 2 ∣ a ^ 2 - b ^ 2) : Even (a - b) := by
  have h' : Even (a ^ 2 - b ^ 2) := even_iff_two_dvd.mpr h
  rw [Int.even_sub, Int.even_pow, Int.even_pow] at h'
  rw [Int.even_sub]
  simpa using h'

theorem two_dvd_sub_of {a b : ℤ} (h : 2 ∣ a ^ 2 - b ^ 2) : 2 ∣ a - b :=
  even_iff_two_dvd.mp (even_sub_of_two_dvd_sq_sub h)

theorem two_dvd_add_of {a b : ℤ} (h : 2 ∣ a ^ 2 - b ^ 2) : 2 ∣ a + b := by
  have := two_dvd_sub_of h
  have e : a + b = (a - b) + 2 * b := by ring
  rw [e]
  exact this.add (dvd_mul_right 2 b)

/-- At `q = 2`: if `8 ∣ a² − b²` and `a` is even, then `4 ∣ a + b`. -/
theorem four_dvd_add_of_even {a b : ℤ} (h : 8 ∣ a ^ 2 - b ^ 2) (ha : 2 ∣ a) : 4 ∣ a + b := by
  have hb : 2 ∣ b := by
    have h2 := two_dvd_sub_of ((show (2 : ℤ) ∣ 8 by norm_num).trans h)
    omega
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  have h' : 2 ∣ r ^ 2 - s ^ 2 := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by linarith⟩
  have := two_dvd_sub_of h'
  omega

theorem isCoprime_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (k : ℕ) :
    IsCoprime ((2 : ℤ) ^ k) (q : ℤ) := by
  apply IsCoprime.pow_left
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime, Nat.coprime_two_left]
  exact hq.odd_of_ne_two hq2

/-- **One sign glues.** -/
theorem sign_or {q : ℕ} (hq : q.Prime) {a b : ℤ} (hd : (4 * q : ℤ) ∣ a ^ 2 - b ^ 2) :
    (2 * q : ℤ) ∣ a + b ∨ (2 * q : ℤ) ∣ a - b := by
  have h2 : 2 ∣ a ^ 2 - b ^ 2 := (Dvd.intro (2 * (q : ℤ)) (by ring)).trans hd
  by_cases hq2 : q = 2
  · subst hq2
    push_cast at hd ⊢
    have hs := two_dvd_sub_of h2
    by_cases ha : 2 ∣ a
    · exact Or.inl (four_dvd_add_of_even hd ha)
    · omega
  · have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hqd : (q : ℤ) ∣ (a + b) * (a - b) := by
      have : (q : ℤ) ∣ a ^ 2 - b ^ 2 := (Dvd.intro_left 4 rfl).trans hd
      rwa [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring] at this
    have hco := isCoprime_of_odd_prime hq hq2 1
    rw [pow_one] at hco
    rcases hpq.dvd_or_dvd hqd with h | h
    · exact Or.inl (hco.mul_dvd (two_dvd_add_of h2) h)
    · exact Or.inr (hco.mul_dvd (two_dvd_sub_of h2) h)

/-- **When `q ∣ m` both signs glue.** -/
theorem sign_all {q : ℕ} (hq : q.Prime) {a b : ℤ} (hd : (4 * q : ℤ) ∣ a ^ 2 - b ^ 2)
    (ha : (q : ℤ) ∣ a) (hb : (q : ℤ) ∣ b) : (2 * q : ℤ) ∣ a + b := by
  have h2 : 2 ∣ a ^ 2 - b ^ 2 := (Dvd.intro (2 * (q : ℤ)) (by ring)).trans hd
  by_cases hq2 : q = 2
  · subst hq2
    push_cast at hd ha ⊢
    exact four_dvd_add_of_even hd ha
  · have hco := isCoprime_of_odd_prime hq hq2 1
    rw [pow_one] at hco
    exact hco.mul_dvd (two_dvd_add_of h2) (ha.add hb)

/-- **When `q ∤ a` only one sign glues.** -/
theorem sign_unique {q : ℕ} {a b : ℤ} (ha : ¬ (q : ℤ) ∣ a) (h₁ : (2 * q : ℤ) ∣ a + b)
    (h₂ : (2 * q : ℤ) ∣ a - b) : False := by
  apply ha
  have h := h₁.add h₂
  rw [show a + b + (a - b) = 2 * a by ring] at h
  exact Int.dvd_of_mul_dvd_mul_left two_ne_zero h

end Sign

/-! ## Cyclic gluings -/

/-- **A gluing with cyclic cokernel of order `2q`**: see the module docstring. -/
structure CyclicGlue (N : ℕ) where
  /-- The quaternary lattice. -/
  L : EvenQuatGram N
  /-- The first ternary form. -/
  S₁ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The second ternary form. -/
  S₂ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The gluing map `Λ²L → S₁ ⊕ S₂` in coordinates. -/
  ι : Matrix (Fin 6) (Fin 6) ℤ
  /-- The ramified prime (any prime, `2` included). -/
  q : ℕ
  /-- The coefficient of `pf` in `N₁ − N₂`. -/
  κ : ℤ
  /-- The functional mod `2q` cutting out the image. -/
  nu : Fin 6 → ℤ
  hq : q.Prime
  hκ : κ ≠ 0
  form_add : ∀ p, N₁ S₁ (ι *ᵥ p) + N₂ S₂ (ι *ᵥ p) = 2 * (p ⬝ᵥ (wedge2Gram L.G *ᵥ p))
  form_sub : ∀ p, N₁ S₁ (ι *ᵥ p) - N₂ S₂ (ι *ᵥ p) = κ * pfInt p
  inj : Function.Injective (ι *ᵥ ·)
  range_iff : ∀ v, (∃ p, ι *ᵥ p = v) ↔ (2 * q : ℤ) ∣ nu ⬝ᵥ v
  diag : ∀ v, N₁ S₁ v = N₂ S₂ v → (4 * q : ℤ) ∣ muL nu v ^ 2 - muR nu v ^ 2
  zero₁ : ∀ v, (q : ℤ) ∣ N₁ S₁ v ↔ (q : ℤ) ∣ muL nu v
  zero₂ : ∀ v, (q : ℤ) ∣ N₂ S₂ v ↔ (q : ℤ) ∣ muR nu v
  d₁ : ℕ
  d₂ : ℕ
  bound₁ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₁ * tf S₁ a b e
  bound₂ : ∀ a b e : ℤ, a ^ 2 + b ^ 2 + e ^ 2 ≤ d₂ * tf S₂ a b e

namespace CyclicGlue

variable {N : ℕ} (g : CyclicGlue N)

/-- The ternary shell `{v : N₁ v = m, N₂ v = m}`. -/
def shell (m : ℤ) : Set (Fin 6 → ℤ) := {v | N₁ g.S₁ v = m ∧ N₂ g.S₂ v = m}

/-- The glued shell. -/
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

theorem mem_glueShell_iff (v : Fin 6 → ℤ) :
    (∃ p, g.ι *ᵥ p = v) ↔ (2 * g.q : ℤ) ∣ muL g.nu v + muR g.nu v := by
  rw [g.range_iff, dotProduct_eq_muL_add_muR]

theorem flip_mem_shell {m : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) : flip v ∈ g.shell m := by
  simp only [shell, Set.mem_ofPred_eq, N₁_flip, N₂_flip]
  exact hv

theorem diag_of_mem {m : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ g.shell m) :
    (4 * g.q : ℤ) ∣ muL g.nu v ^ 2 - muR g.nu v ^ 2 :=
  g.diag v (hv.1.trans hv.2.symm)

/-- **The glued count**: `#glueShell(m) = ε_q(m)·R₁(m)·R₂(m)`. -/
theorem ncard_glueShell (m : ℕ) :
    ((g.glueShell (m : ℤ)).ncard : ℚ) = eps g.q m * R g.S₁ m * R g.S₂ m := by
  classical
  have hfin := g.shell_finite (m : ℤ)
  have hsh := g.ncard_shell m
  set A := g.glueShell (m : ℤ) with hA
  have hAsub : A ⊆ g.shell m := fun v hv ↦ hv.1
  by_cases hqm : g.q ∣ m
  · have hqm' : (g.q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    have hAeq : A = g.shell m := by
      apply Set.Subset.antisymm hAsub
      intro v hv
      refine ⟨hv, (g.mem_glueShell_iff v).mpr ?_⟩
      have ha := (g.zero₁ v).mp (hv.1 ▸ hqm')
      have hb := (g.zero₂ v).mp (hv.2 ▸ hqm')
      exact sign_all g.hq (g.diag_of_mem hv) ha hb
    rw [hAeq, hsh]
    simp [eps, hqm]
  · have hqm' : ¬ (g.q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    set B := flip ⁻¹' A ∩ g.shell m with hB
    have hunion : A ∪ B = g.shell m := by
      apply Set.Subset.antisymm
      · exact Set.union_subset hAsub Set.inter_subset_right
      · intro v hv
        rcases sign_or g.hq (g.diag_of_mem hv) with h | h
        · exact Or.inl ⟨hv, (g.mem_glueShell_iff v).mpr h⟩
        · refine Or.inr ⟨⟨g.flip_mem_shell hv, (g.mem_glueShell_iff (flip v)).mpr ?_⟩, hv⟩
          rw [muL_flip, muR_flip]
          simpa [sub_eq_add_neg] using h
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro v hvA hvB
      have hplus := (g.mem_glueShell_iff v).mp hvA.2
      have hminus := (g.mem_glueShell_iff (flip v)).mp hvB.1.2
      rw [muL_flip, muR_flip] at hminus
      have ha : ¬ (g.q : ℤ) ∣ muL g.nu v := fun h ↦ hqm' (hvA.1.1 ▸ (g.zero₁ v).mpr h)
      exact sign_unique ha hplus (by simpa [sub_eq_add_neg] using hminus)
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

/-- **`#kleinShell(−m) = ε_q(m)·R₁(m)·R₂(m)`.** -/
theorem kleinCount_eq (m : ℕ) :
    (kleinCount g.L.G m : ℚ) = eps g.q m * R g.S₁ m * R g.S₂ m := by
  rw [kleinCount, Nat.card_congr (g.kleinShellEquiv (m : ℤ)), Nat.card_coe_set_eq,
    g.ncard_glueShell m]

/-- **The ternary factorisation of the genus-2 orbital sum**, for every prime `q`:
`S_L(−m) = ∑_{h² ∣ m} h·ε_q(m/h²)·R₁(m/h²)·R₂(m/h²)`. -/
theorem orbitalSum_eq [NeZero N] {m : ℕ} (hm : 0 < m) :
    orbitalSum g.L.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps g.q (m / h ^ 2) * R g.S₁ (m / h ^ 2) * R g.S₂ (m / h ^ 2)) := by
  rw [orbitalSum_eq_sum_kleinCount g.L hm (fun m' ↦ g.kleinShell_finite (m' : ℤ))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [g.kleinCount_eq]

end CyclicGlue

/-! ## `TernaryGlue` is the case `q` odd -/

namespace TernaryGlueCyclic

variable {N : ℕ} (g : TernaryGlue N)

/-- `ν = q·λ + 2·μ`. -/
def nuOf : Fin 6 → ℤ := fun i ↦ (g.q : ℤ) * g.lam i + 2 * g.mu i

theorem nuOf_dot (v : Fin 6 → ℤ) : nuOf g ⬝ᵥ v = g.q * (g.lam ⬝ᵥ v) + 2 * (g.mu ⬝ᵥ v) := by
  simp [nuOf, dotProduct, Fin.sum_univ_six]
  ring

theorem muL_nuOf (v : Fin 6 → ℤ) : muL (nuOf g) v = g.q * muL g.lam v + 2 * muL g.mu v := by
  simp [nuOf, muL]
  ring

theorem muR_nuOf (v : Fin 6 → ℤ) : muR (nuOf g) v = g.q * muR g.lam v + 2 * muR g.mu v := by
  simp [nuOf, muR]
  ring

theorem not_two_dvd_q : ¬ (2 : ℤ) ∣ g.q := by
  intro h
  have : (2 : ℕ) ∣ g.q := by exact_mod_cast h
  exact g.hq2 ((g.hq.eq_one_or_self_of_dvd 2 this).resolve_left (by norm_num)).symm

theorem not_q_dvd_two : ¬ (g.q : ℤ) ∣ 2 := by
  intro hd
  have := Int.le_of_dvd (by norm_num) hd
  have h2' : (g.q : ℤ) ≠ 2 := by exact_mod_cast g.hq2
  have h0 : (2 : ℤ) ≤ g.q := by exact_mod_cast g.hq.two_le
  omega

theorem range_iff (v : Fin 6 → ℤ) :
    (∃ p, g.ι *ᵥ p = v) ↔ (2 * g.q : ℤ) ∣ nuOf g ⬝ᵥ v := by
  have hpq := g.prime_q_int
  have hco := isCoprime_of_odd_prime g.hq g.hq2 1
  rw [pow_one] at hco
  rw [g.range_iff, nuOf_dot]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨s + t, by rw [hs, ht]; ring⟩
  · intro h
    have h2 : (2 : ℤ) ∣ g.q * (g.lam ⬝ᵥ v) := by
      have := (Dvd.intro (g.q : ℤ) rfl).trans h
      exact (Int.dvd_add_left (dvd_mul_right 2 _)).mp this
    have hq' : (g.q : ℤ) ∣ 2 * (g.mu ⬝ᵥ v) := by
      have := (Dvd.intro_left (2 : ℤ) rfl).trans h
      exact (Int.dvd_add_right (dvd_mul_right _ _)).mp this
    exact ⟨(Int.prime_two.dvd_or_dvd h2).resolve_left (not_two_dvd_q g),
      (hpq.dvd_or_dvd hq').resolve_left (not_q_dvd_two g)⟩

theorem diag (v : Fin 6 → ℤ) (hv : N₁ g.S₁ v = N₂ g.S₂ v) :
    (4 * g.q : ℤ) ∣ muL (nuOf g) v ^ 2 - muR (nuOf g) v ^ 2 := by
  have hpq := g.prime_q_int
  rw [muL_nuOf, muR_nuOf]
  have hpar : 2 ∣ muL g.lam v - muR g.lam v := by
    have h := g.par v
    rw [dotProduct_eq_muL_add_muR, hv] at h
    omega
  set a := muL g.lam v
  set b := muR g.lam v
  set x := muL g.mu v
  set y := muR g.mu v
  have h4 : (4 : ℤ) ∣ (g.q * a + 2 * x) ^ 2 - (g.q * b + 2 * y) ^ 2 := by
    have hs : 2 ∣ (g.q * a + 2 * x) - (g.q * b + 2 * y) := by
      rw [show (g.q * a + 2 * x) - (g.q * b + 2 * y) = g.q * (a - b) + 2 * (x - y) by ring]
      exact (hpar.mul_left _).add (dvd_mul_right 2 _)
    have ht : 2 ∣ (g.q * a + 2 * x) + (g.q * b + 2 * y) := by
      rw [show (g.q * a + 2 * x) + (g.q * b + 2 * y) =
        ((g.q * a + 2 * x) - (g.q * b + 2 * y)) + 2 * (g.q * b + 2 * y) by ring]
      exact hs.add (dvd_mul_right 2 _)
    rw [show ((g.q : ℤ) * a + 2 * x) ^ 2 - (g.q * b + 2 * y) ^ 2 =
      ((g.q * a + 2 * x) + (g.q * b + 2 * y)) * ((g.q * a + 2 * x) - (g.q * b + 2 * y)) by ring,
      show (4 : ℤ) = 2 * 2 by norm_num]
    exact mul_dvd_mul ht hs
  have hq : (g.q : ℤ) ∣ (g.q * a + 2 * x) ^ 2 - (g.q * b + 2 * y) ^ 2 := by
    have h1 := g.sq₁ v
    have h2 := g.sq₂ v
    rw [hv] at h1
    have hc : (g.q : ℤ) ∣ g.c * (x ^ 2 - y ^ 2) := by
      have := h2.sub h1
      rwa [show N₂ g.S₂ v - g.c * y ^ 2 - (N₂ g.S₂ v - g.c * x ^ 2) = g.c * (x ^ 2 - y ^ 2) by
        ring] at this
    have hxy := (hpq.dvd_or_dvd hc).resolve_left g.hc
    rw [show ((g.q : ℤ) * a + 2 * x) ^ 2 - (g.q * b + 2 * y) ^ 2 =
      g.q * (g.q * (a ^ 2 - b ^ 2) + 4 * (a * x - b * y)) + 4 * (x ^ 2 - y ^ 2) by ring]
    exact (dvd_mul_right _ _).add (hxy.mul_left 4)
  have hco := isCoprime_of_odd_prime g.hq g.hq2 2
  norm_num at hco
  exact hco.mul_dvd h4 hq

theorem zero₁ (v : Fin 6 → ℤ) : (g.q : ℤ) ∣ N₁ g.S₁ v ↔ (g.q : ℤ) ∣ muL (nuOf g) v := by
  have hpq := g.prime_q_int
  rw [muL_nuOf]
  have h1 := g.sq₁ v
  constructor
  · intro h
    have hc : (g.q : ℤ) ∣ g.c * muL g.mu v ^ 2 := by
      have := h.sub h1
      simpa using this
    have hx := hpq.dvd_of_dvd_pow ((hpq.dvd_or_dvd hc).resolve_left g.hc)
    exact (dvd_mul_right _ _).add (hx.mul_left 2)
  · intro h
    have h2x : (g.q : ℤ) ∣ 2 * muL g.mu v := (Int.dvd_add_right (dvd_mul_right _ _)).mp h
    have hx := (hpq.dvd_or_dvd h2x).resolve_left (not_q_dvd_two g)
    have := h1.add ((dvd_pow hx two_ne_zero).mul_left g.c)
    simpa using this

theorem zero₂ (v : Fin 6 → ℤ) : (g.q : ℤ) ∣ N₂ g.S₂ v ↔ (g.q : ℤ) ∣ muR (nuOf g) v := by
  have hpq := g.prime_q_int
  rw [muR_nuOf]
  have h1 := g.sq₂ v
  constructor
  · intro h
    have hc : (g.q : ℤ) ∣ g.c * muR g.mu v ^ 2 := by
      have := h.sub h1
      simpa using this
    have hx := hpq.dvd_of_dvd_pow ((hpq.dvd_or_dvd hc).resolve_left g.hc)
    exact (dvd_mul_right _ _).add (hx.mul_left 2)
  · intro h
    have h2x : (g.q : ℤ) ∣ 2 * muR g.mu v := (Int.dvd_add_right (dvd_mul_right _ _)).mp h
    have hx := (hpq.dvd_or_dvd h2x).resolve_left (not_q_dvd_two g)
    have := h1.add ((dvd_pow hx two_ne_zero).mul_left g.c)
    simpa using this

end TernaryGlueCyclic

/-- **Every `TernaryGlue` is a `CyclicGlue`** (with `ν = q·λ + 2·μ`). -/
def _root_.TauTrack.TernarySplit.TernaryGlue.toCyclicGlue {N : ℕ} (g : TernaryGlue N) :
    CyclicGlue N where
  L := g.L
  S₁ := g.S₁
  S₂ := g.S₂
  ι := g.ι
  q := g.q
  κ := g.κ
  nu := TernaryGlueCyclic.nuOf g
  hq := g.hq
  hκ := g.hκ
  form_add := g.form_add
  form_sub := g.form_sub
  inj := g.inj
  range_iff := TernaryGlueCyclic.range_iff g
  diag := TernaryGlueCyclic.diag g
  zero₁ := TernaryGlueCyclic.zero₁ g
  zero₂ := TernaryGlueCyclic.zero₂ g
  d₁ := g.d₁
  d₂ := g.d₂
  bound₁ := g.bound₁
  bound₂ := g.bound₂

end TauTrack.TernarySplit.General
