# Construction sheet: the four-curve identities read on the BSD curves

15 Dec 2026. A sheet in the sense of `docs/STRUCTURES.md`: objects, interactions, what is missing, checks. The checks
are in `scripts/four_curves_bsd_checks.py` (PARI through `cypari2`).

## Objects

The base case (S43, the key fact): on `E_i × E_i` the classes of `E × 0`, `0 × E`, the diagonal `Δ` and the graph
`Γ_i` span `NS` over `ℤ`. Its identities, as found in S43–S75:

- **(A)** `rank NS(E₁ × E₂) = 2 + rank Hom(E₁, E₂)`, and over a field `F` the number of Galois-fixed classes is the pole
  order of `L(H², s)` at `s = 2` (S75: `ρ_F = 2 + rank End_F`).
- **(B)** The swap is the Rosati involution, which is Galois: fixed classes give `ζ(s − 1)`, negated ones twisted
  factors (`Γ_i` gives `L(χ₋₄, s − 1)`).
- **(C)** Frobenius on `H²` has eigenvalues `±p` exactly on the algebraic classes; the rest is a cusp form (`η(4z)⁶`).
- **(D)** `Δ · Γ_φ = deg(1 − φ)` (S47).
- **(E)** The glue group of `NS(E_i × E_{Ni})` is a braiding with discriminant form `⟨2N⟩ ⊕ ⟨2N⟩` (S75).

The BSD curves in circulation (11a, 17a, 19a, 37b) have `End = ℤ`: on `E × E` they sit on the rung `ρ = 3`, one below
`E_i` (`ρ = 4` over `ℚ(i)`).

## Interactions, one per identity

1. **(D) gives the coefficients.** Over `𝔽_p`, `Δ · Γ_Frob = deg(1 − Frob) = #E(𝔽_p) = p + 1 − a_p` (Weil, recalled).
   Every `a_p` hypothesis of the BSD theorems (`a₂ ≢ 3 (mod p)`, point counts) is an intersection number on `E × E`.
   TauCeti has the degree half: `deg(1 − π) = #E(𝔽_q)`
   (`degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount`, `Isogeny/Frobenius/Trace.lean`), and defines
   `frobeniusTrace` by the count. Missing: `deg(1 − φ)` read as the intersection number `Δ · Γ_φ` on `E × E` in
   Lean, which S47 has over `ℂ`.

2. **(C) without CM.** For `E` without CM, `L(H²(E × E), s) = ζ(s − 1)³ · L(Sym² E, s)`: the three classes and the
   symmetric square. The Petersson norm `⟨f, f⟩` is the value of `L(Sym² f, s)` at the edge `s = 2` of the critical
   strip, up to elementary factors (Shimura, recalled; the corpus's normalisation in 1.156 and 1.173). For a
   parametrisation `φ` with `φ*(dz) = c·2πi f dτ`, `deg φ · vol(Λ_E) = c²·4π²‖f‖²` (Zagier, recalled), which in
   PARI's normalisation of `⟨f, f⟩` reads `deg/c² = 4π²·[SL₂(ℤ) : Γ₀(N)]·⟨f, f⟩_PARI / vol(Λ_E)`.
   **Check: passed, with a correction.** The formula returns `1, 1, 1, 2, 2` for 11a1, 17a1, 19a1, 37b1, 37a1, to
   38 digits. PARI's `ellmoddegree` is itself `deg/c²` (its documentation), so the agreement does not test `c`.
   `ellmaninconstant` gives `c = 1` for all five, so the degrees are `1, 1, 1, 2, 2`.
   In the corpus: at level 11 both are in Lean. Zagier's degree formula (1.156) and the lattice equality
   `2πi·Λ_f = Λ_{11a1}` (1.173), which is Manin's constant 1 for 11a1, proved by lifting `(℘, ℘′)` along the Eichler
   integral (`Szpiro/CurveLift.lean`) and an index-one argument with a weight-0 modular function.
   For a `PeriodBridge` (1.290), `φ = exp_W ∘ 𝓔_f` has `φ*(dz) = 2πi f dτ` by construction, so `deg φ · vol(Λ_W) =
   4π²‖f‖²` holds with no Manin constant. Equality `2πi·Λ_f = Λ_W`, which gives `d = 1`, is Manin's constant 1 for an
   optimal `W`. At 37b1 the inclusion is S1's target; the index-one step of 1.173 does not transfer as it stands,
   because the coordinates have poles in `ℍ`.

3. **(A) on isogeny classes.** `NS(E₁ × E₂) = ℤ² ⊕ Hom(E₁, E₂)`, and `Γ_φ` is the edge `φ` of the isogeny graph.
   **Check: the speculation collapses.** On the 17a class `Ω·∏c/t²` is the same number, `0.3867699383877800433…`,
   for all four curves, and that number is `L(17a, 1)`: with `Ш = 1` the BSD formula reads `Ω·∏c/t² = L(E, 1)` at
   every vertex, and `L` is an isogeny invariant. T010's identity `|c|·r_ℝ(φ)·c(E₂)·t₁² = c(E₁)·t₂²` is the edge form
   of the same statement, so this table is a check on T010's data, not a new constraint. Since `Ш = 1` throughout, Cassels' transfer factor along an edge is the ratio of a function
   on the vertices, so products along paths are automatic. What remains of the idea is the factorisation
   `|c|·r_ℝ = Ω₂/Ω₁` (TauCeti) read as `Γ_φ · Γ_{φ̂} = deg φ`; not yet sharp enough to test.

4. **S4 as a degeneration.** At split multiplicative reduction the component group `ℤ/v(q)` is the cokernel of
   Grothendieck's monodromy pairing (SGA 7, recalled). 1.289 used `c_w = v_w(Δ_min)`; S46 computed limiting mixed
   Hodge structures of the four curves. These are the same object at a finite and an infinite place. Missing: the
   monodromy pairing of `E × E` at a split prime, compared with `c_w`, in Lean or by script.

5. **(E) against Tunnell's ternaries.** **Check: no match at this level.** Doubled to even lattices, Tunnell's
   `x² + 2y² + 8z²`, `x² + 2y² + 32z²`, `x² + 4y² + 8z²`, `x² + 4y² + 32z²` have discriminant groups
   `ℤ/2 × ℤ/4 × ℤ/16`, `ℤ/2 × ℤ/4 × ℤ/64`, `ℤ/2 × ℤ/8 × ℤ/16`, `ℤ/2 × ℤ/8 × ℤ/64`; the glue groups of
   `E_i × E_{Ni}` are `(ℤ/2N)²` (three generators against two). A link, if any, goes through the ternary lattice
   as the trace-zero part of a quaternion order (Gross's formula, 1.281), not through `NS`.

## Ranking

2 is confirmed, is in Lean at level 11 (1.156, 1.173), and has a concrete target at 37b1: the lattice equality, after
S1's inclusion. 4 is classical and joins the Hodge and BSD strands. 1 is half in TauCeti; the intersection reading
remains. 3 reduced to the isogeny invariance of `L(E, 1)` plus one open reading. 5 failed in its naive form.

Checked in the main session on 15 Dec 2026: the script rerun with the sign of the lattice area corrected and
assertions added; PARI's documentation of `ellmoddegree`; STRUCTURES 1.156, 1.173, 1.289, 1.290; TauCeti's
`Isogeny/Frobenius/Trace.lean`.
