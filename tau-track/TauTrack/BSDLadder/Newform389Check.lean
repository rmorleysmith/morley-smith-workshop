module

public import TauTrack.BSDLadder.Newform389Eichler

/-!
# Checking Brandt-matrix certificates by evaluation

`Newform389Eichler.lean` turns hyperbolic coordinates (`Hyp`) and one plane certificate
(`PlaneCert`) for each point of `ℙ¹(𝔽_p)` into Eichler's commutation relation. Here the
certificates are packed as data and checked by a Boolean function that the kernel evaluates
(`decide +kernel`); `checkBlock_sound` turns a successful check into the relation.

* A matrix of size 4 is a list of 16 integers read row by row (`ofL`).
* A plane certificate is one natural number: byte 0 is the index `k` of the target lattice, bytes
  `1, …, 16` are the entries of `M` shifted by 128 (`planeK`, `planeM`). The plane is the position
  `j` in the list: `j < p` is `s = j ∈ 𝔽_p`, and `j = p` is `s = ∞` (`optIdx`).
* `C = p M⁻¹` is computed as `p · adj(M) / det M` (`invP`), and the preimages `c₁`, `c₂` as
  `C A' ℓ / p`; the check then verifies `M C = C M = p`, `M cᵢ = A' ℓᵢ`, the Gram relation
  `Mᵀ G M = p G_k`, and that `A M` maps into the plane `P_s` modulo `p` (`checkPlane`).
* `checkHyp` checks `G ≡ Aᵀ H A` and `A A' ≡ A' A ≡ 1`.
* `checkBlock_sound`: **if `checkBlock` returns `true`, then
  `Σ_{j ≤ p} r_{G_{k_j}}(2n) = r_G(2pn) + p r_G(2n/p)` for every `n`.**

Nothing about the evaluation strategy is trusted: the soundness lemmas only read the Boolean
conditions back as equations.

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

open Matrix

namespace TauTrack.BSDLadder.Newform389

/-- A matrix of size 4 from a list of 16 integers, row by row. -/
def ofL (l : List ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦ l.getD (4 * i.val + j.val) 0

/-- Explicit product of matrices of size 4. -/
def mm (X Y : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦ X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j

theorem mm_eq (X Y : Matrix (Fin 4) (Fin 4) ℤ) : mm X Y = X * Y := by
  ext i j
  simp [mm, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit matrix-vector product. -/
def mv (X : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i ↦ X i 0 * v 0 + X i 1 * v 1 + X i 2 * v 2 + X i 3 * v 3

theorem mv_eq (X : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) : mv X v = X *ᵥ v := by
  ext i
  simp [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- All four indices. -/
def allF (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

theorem allF_iff (f : Fin 4 → Bool) : allF f = true ↔ ∀ i, f i = true := by
  constructor
  · intro h i
    simp only [allF, Bool.and_eq_true] at h
    fin_cases i
    exacts [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · intro h
    simp [allF, h]

/-- Equality of matrices, entry by entry. -/
def eqM (X Y : Matrix (Fin 4) (Fin 4) ℤ) : Bool := allF fun i ↦ allF fun j ↦ X i j == Y i j

theorem eq_of_eqM {X Y : Matrix (Fin 4) (Fin 4) ℤ} (h : eqM X Y = true) : X = Y := by
  ext i j
  have := (allF_iff _).mp ((allF_iff _).mp h i) j
  simpa using this

/-- Equality of vectors, entry by entry. -/
def eqV (v w : Fin 4 → ℤ) : Bool := allF fun i ↦ v i == w i

theorem eq_of_eqV {v w : Fin 4 → ℤ} (h : eqV v w = true) : v = w := by
  ext i
  simpa using (allF_iff _).mp h i

/-- `p` times the identity. -/
def scal (c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦ if i = j then c else 0

theorem scal_eq (c : ℤ) : scal c = c • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp [scal, Matrix.one_apply]

/-- The determinant of a matrix of size 3. -/
def det3 (f : Fin 3 → Fin 3 → ℤ) : ℤ :=
  f 0 0 * (f 1 1 * f 2 2 - f 1 2 * f 2 1) - f 0 1 * (f 1 0 * f 2 2 - f 1 2 * f 2 0) +
    f 0 2 * (f 1 0 * f 2 1 - f 1 1 * f 2 0)

/-- The adjugate of a matrix of size 4, by cofactors. -/
def adj4 (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
  (-1) ^ (i.val + j.val) * det3 fun a b ↦ M (j.succAbove a) (i.succAbove b)

/-- The determinant of a matrix of size 4, along the first row. -/
def det4 (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 0 * adj4 M 0 0 + M 0 1 * adj4 M 1 0 + M 0 2 * adj4 M 2 0 + M 0 3 * adj4 M 3 0

/-- `p M⁻¹ = p adj(M) / det M`, exact when `det M = ±p²` and `p ∣ adj M`. -/
def invP (p : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦ p * adj4 M i j / det4 M

/-- The basis of `P_s` lifted to `ℤ⁴`, for the plane at position `j` (`j = p` is `∞`). -/
def ellN (p j : ℕ) : Fin 4 → ℤ := if j < p then ![1, 0, -(j : ℤ), 0] else ![0, 1, 0, 0]

/-- See `ellN`. -/
def ellN' (p j : ℕ) : Fin 4 → ℤ := if j < p then ![0, (j : ℤ), 0, 1] else ![0, 0, 1, 0]

/-- The byte `j` of a natural number. -/
def byte (n j : ℕ) : ℕ := n / 256 ^ j % 256

/-- The target index of a packed plane certificate. -/
def planeK (n : ℕ) : ℕ := byte n 0

/-- The basis matrix of a packed plane certificate. -/
def planeM (n : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b ↦ (byte n (1 + 4 * a.val + b.val) : ℤ) - 128

/-- The rows of `P_s` applied to the columns of `X`, modulo `p`. -/
def planeRows (p j : ℕ) (X : Matrix (Fin 4) (Fin 4) ℤ) : Bool :=
  allF fun c ↦ if j < p then
    ((j : ℤ) * X 0 c + X 2 c) % p == 0 && (X 1 c - (j : ℤ) * X 3 c) % p == 0
  else X 0 c % p == 0 && X 3 c % p == 0

/-- **The check of one plane certificate.** -/
def checkPlane (G : Matrix (Fin 4) (Fin 4) ℤ) (Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (p : ℕ)
    (A A' : Matrix (Fin 4) (Fin 4) ℤ) (j n : ℕ) : Bool :=
  let M := planeM n
  let C := invP p M
  eqM (mm (mm Mᵀ G) M) (fun a b ↦ (p : ℤ) * Gs (planeK n) a b) &&
    eqM (mm M C) (scal p) && eqM (mm C M) (scal p) &&
    planeRows p j (mm A M) &&
    eqV (mv M fun i ↦ mv C (mv A' (ellN p j)) i / p) (mv A' (ellN p j)) &&
    eqV (mv M fun i ↦ mv C (mv A' (ellN' p j)) i / p) (mv A' (ellN' p j))

/-- **The check of the hyperbolic coordinates.** -/
def checkHyp (G A A' : Matrix (Fin 4) (Fin 4) ℤ) (p : ℕ) : Bool :=
  let D := G - mm (mm Aᵀ hypGram) A
  let E := mm A' A - scal 1
  let F := mm A A' - scal 1
  allF (fun i ↦ D i i % (2 * p) == 0) &&
    allF (fun i ↦ allF fun j ↦ D i j % p == 0 && E i j % p == 0 && F i j % p == 0)

/-- **The check of a block**: hyperbolic coordinates and `p + 1` plane certificates. -/
def checkBlock (G : Matrix (Fin 4) (Fin 4) ℤ) (Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (p : ℕ)
    (A A' : List ℤ) (planes : List ℕ) : Bool :=
  checkHyp G (ofL A) (ofL A') p && planes.length == p + 1 &&
    (List.range (p + 1)).all fun j ↦ checkPlane G Gs p (ofL A) (ofL A') j (planes.getD j 0)

/-! ### Soundness -/

theorem dvd_of_emod {a : ℤ} {p : ℤ} (h : (a % p == 0) = true) : p ∣ a := by
  exact Int.dvd_of_emod_eq_zero (beq_iff_eq.mp h)

/-- The hyperbolic coordinates of a successful check. -/
def hypOfCheck {G : Matrix (Fin 4) (Fin 4) ℤ} (hG : G.IsSymm) {p : ℕ} {A A' : List ℤ}
    (h : checkHyp G (ofL A) (ofL A') p = true) : Hyp G p :=
  Hyp.ofEntries hG (ofL A) (ofL A')
    (fun i ↦ by
      simp only [checkHyp, Bool.and_eq_true] at h
      have := (allF_iff _).mp h.1 i
      rw [mm_eq, mm_eq] at this
      exact_mod_cast dvd_of_emod this)
    (fun i j ↦ by
      simp only [checkHyp, Bool.and_eq_true] at h
      have := (allF_iff _).mp ((allF_iff _).mp h.2 i) j
      simp only [Bool.and_eq_true] at this
      have h1 := this.1.1
      rw [mm_eq, mm_eq] at h1
      exact dvd_of_emod h1)
    (fun i j ↦ by
      simp only [checkHyp, Bool.and_eq_true] at h
      have := (allF_iff _).mp ((allF_iff _).mp h.2 i) j
      simp only [Bool.and_eq_true] at this
      have h1 := this.1.2
      rw [mm_eq, scal_eq, one_smul] at h1
      exact dvd_of_emod h1)
    (fun i j ↦ by
      simp only [checkHyp, Bool.and_eq_true] at h
      have := (allF_iff _).mp ((allF_iff _).mp h.2 i) j
      simp only [Bool.and_eq_true] at this
      have h1 := this.2
      rw [mm_eq, scal_eq, one_smul] at h1
      exact dvd_of_emod h1)

theorem hypOfCheck_A {G : Matrix (Fin 4) (Fin 4) ℤ} (hG : G.IsSymm) {p : ℕ} {A A' : List ℤ}
    (h : checkHyp G (ofL A) (ofL A') p = true) : (hypOfCheck hG h).A = ofL A := rfl

theorem hypOfCheck_A' {G : Matrix (Fin 4) (Fin 4) ℤ} (hG : G.IsSymm) {p : ℕ} {A A' : List ℤ}
    (h : checkHyp G (ofL A) (ofL A') p = true) : (hypOfCheck hG h).A' = ofL A' := rfl

/-- The position of a point of `ℙ¹(𝔽_p)`: `t ↦ t.val`, `∞ ↦ p`. -/
def optIdx {p : ℕ} : Option (ZMod p) → ℕ
  | none => p
  | some t => t.val

theorem ellN_optIdx {p : ℕ} [NeZero p] (s : Option (ZMod p)) : ellN p (optIdx s) = ell1 s := by
  cases s with
  | none => simp [ellN, optIdx, ell1]
  | some t => simp [ellN, optIdx, ell1, ZMod.val_lt t]

theorem ellN'_optIdx {p : ℕ} [NeZero p] (s : Option (ZMod p)) :
    ellN' p (optIdx s) = ell2 s := by
  cases s with
  | none => simp [ellN', optIdx, ell2]
  | some t => simp [ellN', optIdx, ell2, ZMod.val_lt t]

/-- The plane condition from the rows checked modulo `p`. -/
theorem planeCond_of_rows {p : ℕ} [NeZero p] (s : Option (ZMod p))
    (X : Matrix (Fin 4) (Fin 4) ℤ) (h : planeRows p (optIdx s) X = true) (y : Fin 4 → ℤ) :
    planeCond s (red p (X *ᵥ y)) := by
  have hc := (allF_iff _).mp h
  have key : ∀ (r : Fin 4 → ℤ), (∀ c, (p : ℤ) ∣ r c) →
      ((∑ c, r c * y c : ℤ) : ZMod p) = 0 := by
    intro r hr
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Finset.dvd_sum fun c _ ↦ (hr c).mul_right _
  cases s with
  | none =>
    simp only [optIdx, lt_irrefl, ↓reduceIte, Bool.and_eq_true] at hc
    refine ⟨?_, ?_⟩
    · have := key (fun c ↦ X 0 c) fun c ↦ dvd_of_emod (hc c).1
      simpa [red, Matrix.mulVec, dotProduct] using this
    · have := key (fun c ↦ X 3 c) fun c ↦ dvd_of_emod (hc c).2
      simpa [red, Matrix.mulVec, dotProduct] using this
  | some t =>
    simp only [optIdx, ZMod.val_lt t, ↓reduceIte, Bool.and_eq_true] at hc
    refine ⟨?_, ?_⟩
    · have := key (fun c ↦ (t.val : ℤ) * X 0 c + X 2 c) fun c ↦ dvd_of_emod (hc c).1
      simp only [red, Matrix.mulVec, dotProduct] at this ⊢
      push_cast at this ⊢
      rw [ZMod.natCast_zmod_val] at this
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← this]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    · have := key (fun c ↦ X 1 c - (t.val : ℤ) * X 3 c) fun c ↦ dvd_of_emod (hc c).2
      simp only [red, Matrix.mulVec, dotProduct] at this ⊢
      push_cast at this ⊢
      rw [ZMod.natCast_zmod_val] at this
      rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← this]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring

/-- The plane certificate of a successful check. -/
def planeCertOfCheck {G : Matrix (Fin 4) (Fin 4) ℤ} {Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
    {p : ℕ} [NeZero p] {A A' : Matrix (Fin 4) (Fin 4) ℤ} (s : Option (ZMod p)) {n : ℕ}
    (h : checkPlane G Gs p A A' (optIdx s) n = true) :
    PlaneCert G (Gs (planeK n)) p A A' s := by
  simp only [checkPlane, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, hmc⟩, hcm⟩, hrows⟩, h1⟩, h2⟩ := h
  refine
    { M := planeM n
      C := invP p (planeM n)
      c1 := fun i ↦ mv (invP p (planeM n)) (mv A' (ellN p (optIdx s))) i / p
      c2 := fun i ↦ mv (invP p (planeM n)) (mv A' (ellN' p (optIdx s))) i / p
      gram := ?_, mc := ?_, cm := ?_, plane := ?_, pre1 := ?_, pre2 := ?_ }
  · rw [← mm_eq, ← mm_eq, eq_of_eqM hg]
    ext a b
    simp
  · rw [← mm_eq, eq_of_eqM hmc, scal_eq]
  · rw [← mm_eq, eq_of_eqM hcm, scal_eq]
  · intro y
    rw [← mm_eq]
    exact planeCond_of_rows s _ hrows y
  · rw [← mv_eq, eq_of_eqV h1, mv_eq, ellN_optIdx]
  · rw [← mv_eq, eq_of_eqV h2, mv_eq, ellN'_optIdx]

/-- A sum over `ℙ¹(𝔽_p)` as a sum over the positions `0, …, p`. -/
theorem sum_optIdx {p : ℕ} [NeZero p] (f : ℕ → ℕ) :
    ∑ s : Option (ZMod p), f (optIdx s) = ∑ j ∈ Finset.range (p + 1), f j := by
  rw [Fintype.sum_option, Finset.sum_range_succ, add_comm]
  congr 1
  refine Finset.sum_bij (fun t _ ↦ t.val) (fun t _ ↦ Finset.mem_range.mpr (ZMod.val_lt t))
    (fun a _ b _ h ↦ ZMod.val_injective p h) (fun j hj ↦ ?_) (fun t _ ↦ rfl)
  refine ⟨(j : ZMod p), Finset.mem_univ _, ?_⟩
  exact ZMod.val_cast_of_lt (Finset.mem_range.mp hj)

/-- **Soundness of a block check**: Eichler's relation with the Brandt row read off the data. -/
theorem checkBlock_sound {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.IsSymm)
    (he : ∀ i, Even (G i i)) (hfin : ∀ m, {x : Fin 4 → ℤ | qform G x = m}.Finite)
    (Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ) {p : ℕ} [hp : Fact p.Prime] (A A' : List ℤ)
    (planes : List ℕ) (h : checkBlock G Gs p A A' planes = true) (n : ℕ) :
    ∑ j ∈ Finset.range (p + 1), rep (Gs (planeK (planes.getD j 0))) (2 * n) =
      rep G (2 * p * n) + p * if p ∣ n then rep G (2 * (n / p : ℕ)) else 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp only [checkBlock, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hh, -⟩, hpl⟩ := h
  set H := hypOfCheck hs hh
  have hc : ∀ s : Option (ZMod p), PlaneCert G (Gs (planeK (planes.getD (optIdx s) 0))) p
      H.A H.A' s := fun s ↦ by
    rw [hypOfCheck_A, hypOfCheck_A']
    refine planeCertOfCheck s (hpl _ ?_)
    cases s with
    | none => simp [optIdx]
    | some t => simp only [optIdx]; have := ZMod.val_lt t; omega
  rw [← eichler_relation hs he hfin H _ hc n]
  exact (sum_optIdx (fun j ↦ rep (Gs (planeK (planes.getD j 0))) (2 * n))).symm

end TauTrack.BSDLadder.Newform389
