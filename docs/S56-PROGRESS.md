# S56 progress: the lattice-point path

Plan: `docs/S56-PLAN.md`. Loop: `docs/RALPH-S56.md`. Lean: `tau-track/TauTrack/S56/`.

## The owner's words

27 Nov 2026 (evening, side session forked after S54's level-27 results), verbatim, in order:

> Do you think we'll be ready for a Palomar entry soon?

> Is this an entry which will garner attention from the community, or is it relatively trivial?

> I'm not looking for attention, just something to be proud of which I might lead with, should I want to engage with
> the community.
>
> Is there more we can show? It's a different path which might lead to new places, after all.

> Good, please record this whole list as you've stated it, since this is a solid roadmap and target to aim for. Write
> it ready for a loop I can give to the other session

27 Nov 2026 (evening, same side session), after the blackboard pictures of the lattice points (`α + ᾱ = a_p` on the
circle of radius `√p`; the six eigenvalues on `H²(E × E)` with the four curves at 1), verbatim:

> Yes, exactly! This is exactly what we're interested in. What happens when we include all 4 curves here?

> Yes this is brilliant, I'd imagine then you could draw it like a spiral, right? With the four curves interwining?
> Each lattice point corresponds to some fourier coefficient, so it would look great drawn as a vector field.
>
> Also, since this looks like a circle and we're talking about vector fields, can't we expand this out, with the
> moments from each lattice point contributing. It also occurs to me that we can twist this around and place it
> under relative-action by using the lattice.

Readings given to him (the assistant's, to be checked against what he meant):

- **Spiral.** Multiplication by `α` is a rotation by `θ` and a scaling by `√p`; its orbit `1, α, α², …` is a
  logarithmic spiral, and `ᾱ` gives the mirror spiral. Ring `n` carries the products `αʲᾱⁿ⁻ʲ`, the eigenvalues on
  `H¹(E)^{⊗n}`; the two families of strands cross on the positive real axis exactly at `j = n/2`, with multiplicity
  `C(n, n/2)`: the Hodge classes. The ladder of S56 is this spiral.
- **Vector field and moments.** The weight `αᵏ` is the vector field `z ↦ zᵏ` sampled on the lattice. Summed over
  the circle of radius `√N` it is `N^{k/2}·Σ e^{ikθ}`: the `k`-th Fourier coefficient (trigonometric moment) of the
  angles of the lattice points on that circle. So the ladder of forms is the Fourier expansion, in the angle, of the
  lattice's points; the `q`-expansion is the expansion in the radius. Term corrected: a lattice point is a term of a
  Fourier coefficient; the coefficient at `N` is the sum over the circle.
- **Twisting by the lattice.** Read as: the lattice acts on itself by multiplication (complex multiplication). The
  six units rotate by 60°, and `1 + 3ℤ[ω]` is one representative per orbit of that rotation
  (`(ℤ[ω]/3)^× ≅ μ₆`): that choice is the twist (Hecke's Grössencharacter). Multiplication by `α` is Frobenius
  itself. "Relative action" is not a standard term; his meaning is to be confirmed.
- **Lead.** Equidistribution of the angles is the vanishing of every non-zero moment on average (Weyl), which is
  non-vanishing of `L(ψᵏ, s)` on `Re s = 1`; the corpus has Hecke non-vanishing on `Re s ≥ 1`. Candidate rung for
  stage 1 or a new stage: the two-variable object `Σ_α q^{N(α)}e^{ik·arg α}` (radius and angle together).

27 Nov 2026 (evening, same side session), in answer to "is relative action the lattice multiplying itself?",
verbatim:

> Sorry I basically meant a shear force, or some transformation. By the way this is perfect, and you need to save
> these visuals and give me the equations for the curves so that I can explicitly save and remember them.

Done: `docs/figures/s56_lattice_blackboard.html` (the three pictures, standalone) and `docs/S56-PICTURES.md` (the
equations, graded). His "shear" is read as `τ ↦ τ + b`: a fractional shear multiplies the term of a point of norm
`N` by `e^{2πi·bN}`, a twist by a character (`S56-PICTURES.md` §5, `[hand]`). This replaces the reading "the
lattice multiplying itself" above, which was the assistant's guess.

27 Nov 2026 (evening, same side session), verbatim:

> This is absolutely key to our arguments because clearly there is a continuation here. What comes next here? We
> recall that Riemann's Zeta is proven to encode where the primes are, where does it fit in here? It's obviously the
> perfectly correct symmetry in the 4 curves, but that implies continuation here doesn't it?

Answer given (the assistant's; grades as marked):

- **Where zeta is.** A point pinned at 1 at every prime is an Euler factor `(1 − p·p^{−s})^{−1}`, a factor
  `ζ(s − 1)`. So `L(H²(E_ρ × E_ρ), s) = ζ(s − 1)³·L(s − 1, χ₋₃)·L(ψ², s)`: the four curves are three zetas and one
  Dirichlet `L`-function. `[script]` at `i` (`s54_cm_ladder.py`); `[hand]` at `ρ`; the prime-by-prime statement is
  `[Lean]` (`trace_H2_curve27`). Tate's conjecture reads: the order of the pole at `s = 2` is the number of curves.
- **Zeta is also ring 0.** The moment `k = 0` (count of lattice points) has Dirichlet series `6ζ(s)L(s, χ₋₃)`, the
  zeta function of `ℚ(ω)` (S56 stage 4).
- **Continuation.** Each rung `k` has `L(ψᵏ, s) = Σ M_k(N)N^{−s}`. Hecke (1918–20): it continues to the plane with
  `s ↔ k + 1 − s`. In the picture, locally: `α ↦ p/α = ᾱ`, inversion in the circle of radius `√p`, which swaps the
  two families of strands. Globally: the inversion `τ ↦ −1/τ` of the theta series (Poisson summation on the
  lattice). With the owner's shear `τ ↦ τ + b` these generate the modular group.
- **What it would say about primes.** `ζ` locates the primes; `L(ψᵏ, s)` locates the angles of the lattice points
  above them. No zero on `Re s = 1 + k/2` gives equidistribution of the angles (Hecke); the Riemann hypothesis for
  `L(ψᵏ)` would give the square-root error. The certified proof of 20 Nov 2026 covers Dirichlet `L`-functions, not
  these. No claim is made here.
- **Next, proposed for the loop:** stage 4 (ring 0 = Dedekind zeta), then a new stage "the `L`-function of a rung":
  `L(ψᵏ, s)` as the Mellin transform of `F_k`, the functional equation from the inversion, search TauCeti first.

28 Nov 2026 (just after midnight, same side session), on the proposal to add "the `L`-function of a rung",
verbatim:

> Yes exactly! I understand now, it's like zooming out a level. Add it please

Added as stage 4(c)–(g) in `docs/S56-PLAN.md`, the loop prompt and the steps table (numbered inside stage 4 so that
no existing row changes number).

The list he refers to is the four directions and the limit in `docs/S56-PLAN.md`, recorded as stated to him.
`~/Math/private/ideas/IDEAS-LOG.md` was not consulted for this entry (the directions are the assistant's, the
judgement that the path "might lead to new places" is his).

Answers given to him, for the record: the two closing edges are solid and classical (the CM case of modularity);
an entry needs a Mathlib-only challenge statement, checked sources, a cold-read review and a timed comparator;
Palomar's render stage was failing for every `tau-track` entry as of 18 Nov 2026 and has not been rechecked.

## Steps

| stage | what | status |
|---|---|---|
| 0 | calibration script: `F_k` for `k ≤ 6` at both tori, product formulas, `Hᵏ(Eᵏ)` traces | open |
| 1(a) | `α³` at `ρ` | open |
| 1(b) | every `k` at `ρ`: `c_k(p) = πᵏ + π̄ᵏ`, recurrence | open |
| 1(c) | product formulas for the rungs at `ρ` | open |
| 2 | the ladder at `i` in the lattice-series language | open |
| 3 | the Hodge reading on `Eⁿ` against the S51/S52 counts | open |
| 4(a) | lattice counts `6Σχ₋₃(d)`, `4Σχ₋₄(d)` | open |
| 4(b) | `Σ r(N)N^{−s} = 6ζ(s)L(s, χ₋₃)` | open |
| 4(c) | Euler factors of `L(H²(E × E))`: three zetas, one Dirichlet `L`, and `L(ψ²)`, at `ρ` and `i` | open |
| 4(d) | `L(ψᵏ, s)` as the Dirichlet series of the moments; Euler product | open |
| 4(e) | continuation and functional equation `s ↔ k + 1 − s` from the inversion | open |
| 4(f) | the local symmetry `α ↦ p/α`; the shear `τ ↦ τ + b` as a twist | open |
| 4(g) | equidistribution of the angles: statement and lead | open |
| 5 | levels 36, 64, 144; the uniform statement | open |
| 6(a) | BSD for 27a3 stated, modularity and rank discharged | open |
| 6(b) | `L(E, 1)/Ω` from the lattice sum (sheet, then attempt) | open |
| 6(c) | torsion, Tamagawa numbers, period; inputs remaining | open |
| 7 | package, Palomar entry prepared (not submitted), dictionary, roadmap | open |

## Questions for the owner

None yet.

## Ledger (implications of each result, with status)

Empty.

## Entries

None yet.
