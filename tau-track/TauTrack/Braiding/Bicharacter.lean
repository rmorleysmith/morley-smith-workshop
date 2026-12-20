module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Basic

/-!
# Braidings over the trivial associator are bicharacters (S76)

For a finite commutative monoid `M`, TauCeti's F-symbols `FSymbols.ofMul K M` (all entries `1`)
are the standard associator of `M`-graded modules. R-symbols for them are determined by the single
entries `R^{ab}_{ab}`, and the two hexagon equations say exactly that `(a, b) ↦ R^{ab}_{ab}` is a
bicharacter: the forward hexagon gives multiplicativity in the second variable, the reverse
hexagon in the first (`rSymbolsEquivBichar`).

## References

* A. Joyal, R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), 20–78.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), App. E.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

variable (K : Type*) [CommSemiring K] {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- The R-symbols of a bicharacter. -/
def ofBichar (β : M →* M →* Kˣ) : RSymbols (FSymbols.ofMul K M) where
  R a b _ := Matrix.of fun _ _ ↦ (β a b : K)
  Rinv a b _ := Matrix.of fun _ _ ↦ ((β a b)⁻¹ : Kˣ)
  R_mul_Rinv a b c := by
    ext i j
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, FusionRules.ofMul_N,
      mul_comm b a]
  Rinv_mul_R a b c := by
    ext i j
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, FusionRules.ofMul_N,
      mul_comm b a]
  hexagon_forward a b c d e g i j n o := by
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    obtain rfl := FusionRules.mul_eq_of_ofMul j
    obtain rfl := FusionRules.mul_eq_of_ofMul n
    rw [FusionRules.sum_sum_ofMul]
    simp [FusionRules.ofMul_N, mul_comm, mul_left_comm]
  hexagon_reverse a b c d f g k l n o := by
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul l
    obtain rfl := FusionRules.mul_eq_of_ofMul n
    rw [FusionRules.sum_sum_ofMul]
    simp [FusionRules.ofMul_N, mul_comm, mul_left_comm]

variable {K}

theorem ofBichar_R (β : M →* M →* Kˣ) {a b c : M} (i : Fin ((FusionRules.ofMul M).N a b c))
    (j : Fin ((FusionRules.ofMul M).N b a c)) : (ofBichar K β).R a b c i j = β a b := rfl

omit [Fintype M] in
theorem fin_ofMul_mk (a b : M) : 0 < (FusionRules.ofMul M).N a b (a * b) := by
  simp [FusionRules.ofMul_N]

omit [Fintype M] in
theorem fin_ofMul_mk' (a b : M) : 0 < (FusionRules.ofMul M).N b a (a * b) := by
  simp [FusionRules.ofMul_N, mul_comm]

/-- The single entry of `R^{ab}_{ab}`, a unit. -/
def entry (Q : RSymbols (FSymbols.ofMul K M)) (a b : M) : Kˣ where
  val := Q.R a b (a * b) ⟨0, fin_ofMul_mk a b⟩ ⟨0, fin_ofMul_mk' a b⟩
  inv := Q.Rinv a b (a * b) ⟨0, fin_ofMul_mk' a b⟩ ⟨0, fin_ofMul_mk a b⟩
  val_inv := by
    have h := congr_fun₂ (Q.R_mul_Rinv a b (a * b)) ⟨0, fin_ofMul_mk a b⟩ ⟨0, fin_ofMul_mk a b⟩
    simpa [Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨0, fin_ofMul_mk' a b⟩ : Fin ((FusionRules.ofMul M).N b a (a * b)))] using h
  inv_val := by
    have h := congr_fun₂ (Q.Rinv_mul_R a b (a * b)) ⟨0, fin_ofMul_mk' a b⟩
      ⟨0, fin_ofMul_mk' a b⟩
    simpa [Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨0, fin_ofMul_mk a b⟩ : Fin ((FusionRules.ofMul M).N a b (a * b)))] using h

theorem R_eq_entry (Q : RSymbols (FSymbols.ofMul K M)) {a b c : M}
    (i : Fin ((FusionRules.ofMul M).N a b c)) (j : Fin ((FusionRules.ofMul M).N b a c)) :
    Q.R a b c i j = entry Q a b := by
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  rw [Subsingleton.elim i ⟨0, fin_ofMul_mk a b⟩, Subsingleton.elim j ⟨0, fin_ofMul_mk' a b⟩]
  rfl

theorem entry_mul_right (Q : RSymbols (FSymbols.ofMul K M)) (a b c : M) :
    entry Q a (b * c) = entry Q a b * entry Q a c := by
  have h := Q.hexagon_forward a b c (a * b * c) (a * b) (c * a) ⟨0, fin_ofMul_mk a b⟩
    ⟨0, fin_ofMul_mk (a * b) c⟩ ⟨0, fin_ofMul_mk c a⟩
    ⟨0, by simp [FusionRules.ofMul_N, mul_comm, mul_left_comm]⟩
  rw [FusionRules.sum_sum_ofMul] at h
  simp only [FSymbols.ofMul_F, R_eq_entry, one_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, FusionRules.ofMul_N] at h
  simp [mul_comm, mul_left_comm] at h
  exact Units.ext h

theorem entry_one_right (Q : RSymbols (FSymbols.ofMul K M)) (a : M) : entry Q a 1 = 1 := by
  have h := entry_mul_right Q a 1 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem entry_mul_left (Q : RSymbols (FSymbols.ofMul K M)) (a b c : M) :
    entry Q (a * b) c = entry Q a c * entry Q b c := by
  have h := Q.hexagon_reverse a b c (a * (b * c)) (b * c) (c * a) ⟨0, fin_ofMul_mk b c⟩
    ⟨0, fin_ofMul_mk a (b * c)⟩ ⟨0, fin_ofMul_mk c a⟩
    ⟨0, by simp [FusionRules.ofMul_N, mul_comm, mul_left_comm]⟩
  rw [FusionRules.sum_sum_ofMul] at h
  simp only [FSymbols.ofMul_Finv, R_eq_entry, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, FusionRules.ofMul_N] at h
  simp [mul_comm, mul_left_comm] at h
  exact Units.ext h

theorem entry_one_left (Q : RSymbols (FSymbols.ofMul K M)) (b : M) : entry Q 1 b = 1 := by
  have h := entry_mul_left Q 1 1 b
  rw [mul_one] at h
  exact left_eq_mul.mp h

/-- The bicharacter of R-symbols over the trivial associator: `(a, b) ↦ R^{ab}_{ab}`. -/
def toBichar (Q : RSymbols (FSymbols.ofMul K M)) : M →* M →* Kˣ where
  toFun a :=
    { toFun := entry Q a
      map_one' := entry_one_right Q a
      map_mul' := entry_mul_right Q a }
  map_one' := by ext b : 1; exact entry_one_left Q b
  map_mul' a b := by ext c : 1; exact entry_mul_left Q a b c

theorem toBichar_apply (Q : RSymbols (FSymbols.ofMul K M)) (a b : M) :
    toBichar Q a b = entry Q a b := rfl

@[simp]
theorem toBichar_ofBichar (β : M →* M →* Kˣ) : toBichar (ofBichar K β) = β := by
  ext a b
  rfl

variable (K M) in
/-- **R-symbols over the trivial associator are bicharacters.** For a finite commutative monoid
`M`, the braidings of `M`-graded modules with the standard associator correspond to bicharacters
`β : M × M → Kˣ`, through `R^{ab}_{ab} = β(a, b)`: the forward hexagon is multiplicativity in the
second variable, the reverse hexagon in the first. -/
def rSymbolsEquivBichar : RSymbols (FSymbols.ofMul K M) ≃ (M →* M →* Kˣ) where
  toFun := toBichar
  invFun := ofBichar K
  left_inv Q := by
    ext a b c i j
    rw [ofBichar_R, toBichar_apply, R_eq_entry]
  right_inv := toBichar_ofBichar

end TauTrack.Braiding
